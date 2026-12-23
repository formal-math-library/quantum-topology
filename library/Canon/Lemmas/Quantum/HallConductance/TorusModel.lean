/-
The even charge-conserving observables of lattice fermions on a torus form a charged net.
-/
import Canon.Quantum.HallConductance
import Canon.Lemmas.LatticeDynamics.ChargedNet
import Canon.Lemmas.LatticeDynamics.GappedSmearing
import Canon.Lemmas.LatticeDynamics.TorusLocalGround
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Lattice fermions on a torus as a net with integer charges

The anticommutation relations show that the operators supported in a set of modes that commute
with the total charge are even, commute with the operators supported away from the set and with
the charge of the set.  The flux-twisted Hamiltonian is a smooth self-adjoint family.

* `Quantum.Fermion.commute_charge_iff`: locality of charge-conserving operators.
* `Quantum.HallTorus.chargedNet`, `Quantum.HallTorus.isChargedNet_chargedNet`: the net.
* `Quantum.HallTorus.lineDeriv_spreadTwistedHamiltonian`: the first derivative at zero flux.
-/

open Finset
open scoped ContDiff

namespace Quantum

/-- A product of two elements that anticommute with a third commutes with it. -/
theorem commute_mul_of_anticommute {R : Type*} [Ring R] {a b c : R} (hb : b * a = -(a * b))
    (hc : c * a = -(a * c)) : Commute (b * c) a := by
  show b * c * a = a * (b * c)
  rw [mul_assoc, hc, mul_neg, ← mul_assoc, hb, neg_mul, neg_neg, mul_assoc]

/-- Adjoints of anticommuting elements anticommute. -/
theorem anticommute_star {R : Type*} [Ring R] [StarRing R] {a b : R}
    (h : a * b = -(b * a)) : star a * star b = -(star b * star a) := by
  rw [← star_mul, ← star_mul, h, star_neg, neg_neg]

/-- The derivative at zero of a conjugation by the exponentials of `i t a`. -/
theorem hasDerivAt_exp_conj {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (a b : R) : HasDerivAt (fun t : ℝ => NormedSpace.exp (Complex.I • ((t : ℂ) • a)) * b *
      NormedSpace.exp (-(Complex.I • ((t : ℂ) • a)))) (Complex.I • (a * b - b * a)) 0 := by
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℂ R
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • a) 0
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(Complex.I • a)) 0
  have ht : ∀ t : ℝ, Complex.I • ((t : ℂ) • a) = t • (Complex.I • a) := fun t => by
    rw [smul_comm, Complex.coe_smul]
  have h := ((h1.mul_const b).mul h2).congr_deriv (g' := Complex.I • (a * b - b * a))
    (by simp [sub_eq_add_neg])
  simp only [Pi.mul_def, smul_neg] at h
  simpa only [ht] using h

/-- Conjugation by the exponential of zero is trivial. -/
theorem exp_conj_zero {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] (b : R) :
    NormedSpace.exp (Complex.I • (0 : R)) * b * NormedSpace.exp (-(Complex.I • (0 : R))) = b := by
  simp

namespace Fermion

variable {M : Type*} [Fintype M] [LinearOrder M]

/-- The matrix of an annihilation operator. -/
def annihilationMatrix (i : M) : Matrix (Finset M) (Finset M) ℂ :=
  Matrix.of fun T S => if i ∈ S ∧ T = S.erase i then (-1) ^ (S.filter (· < i)).card else 0

omit [Fintype M] in
/-- Erasing a mode lowers the number of occupied modes before `i` if it is one of them. -/
theorem card_filter_lt_erase (S : Finset M) (i j : M) :
    ((S.erase j).filter (· < i)).card + (if j ∈ S ∧ j < i then 1 else 0) =
      (S.filter (· < i)).card := by
  rw [filter_erase]
  split_ifs with h
  · exact card_erase_add_one (mem_filter.2 h)
  · rw [erase_eq_of_notMem (fun hm => h (mem_filter.1 hm)), add_zero]

/-- A product with an annihilation matrix has one term in each entry. -/
theorem mul_annihilationMatrix (A : Matrix (Finset M) (Finset M) ℂ) (i : M) (T S : Finset M) :
    (A * annihilationMatrix i) T S =
      if i ∈ S then A T (S.erase i) * (-1) ^ (S.filter (· < i)).card else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [sum_eq_single (S.erase i) (fun U _ hU => by simp [annihilationMatrix, hU])
      (fun h' => absurd (mem_univ _) h')]
    simp [annihilationMatrix, h]
  · exact sum_eq_zero fun U _ => by simp [annihilationMatrix, h]

/-- A product with a creation matrix has one term in each entry. -/
theorem mul_conjTranspose_annihilationMatrix (A : Matrix (Finset M) (Finset M) ℂ) (i : M)
    (T S : Finset M) :
    (A * (annihilationMatrix i).conjTranspose) T S =
      if i ∈ S then 0 else A T (insert i S) * (-1) ^ (S.filter (· < i)).card := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · refine sum_eq_zero fun U _ => ?_
    have : ¬ (i ∈ U ∧ S = U.erase i) := fun hU => by
      rw [hU.2] at h
      exact notMem_erase i U h
    simp [annihilationMatrix, Matrix.conjTranspose_apply, this]
  · rw [sum_eq_single (insert i S) (fun U _ hU => ?_) (fun h' => absurd (mem_univ _) h')]
    · simp [annihilationMatrix, Matrix.conjTranspose_apply, h, filter_insert]
    · have : ¬ (i ∈ U ∧ S = U.erase i) := fun hh => hU (by rw [hh.2, insert_erase hh.1])
      simp [annihilationMatrix, Matrix.conjTranspose_apply, this]

/-- Annihilation operators of different modes anticommute. -/
theorem annihilation_mul_annihilation {i j : M} (hij : i ≠ j) :
    annihilation i * annihilation j = -(annihilation j * annihilation i) := by
  suffices h : annihilationMatrix i * annihilationMatrix j =
      -(annihilationMatrix j * annihilationMatrix i) by
    show Matrix.toEuclideanCLM (𝕜 := ℂ) (annihilationMatrix i) *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (annihilationMatrix j) =
      -(Matrix.toEuclideanCLM (𝕜 := ℂ) (annihilationMatrix j) *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (annihilationMatrix i))
    rw [← map_mul, ← map_mul, ← map_neg, h]
  ext T S
  simp only [mul_annihilationMatrix, Matrix.neg_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [annihilationMatrix, hi, hj, hij, hij.symm, erase_right_comm (a := i) (b := j)]
  split_ifs with hT <;> try simp
  rw [← card_filter_lt_erase S i j, ← card_filter_lt_erase S j i]
  rcases lt_or_gt_of_ne hij with h | h <;> simp [hi, hj, h, h.not_gt, pow_add] <;> ring

/-- A creation and an annihilation operator of different modes anticommute. -/
theorem star_annihilation_mul_annihilation {i j : M} (hij : i ≠ j) :
    star (annihilation i) * annihilation j = -(annihilation j * star (annihilation i)) := by
  suffices h : (annihilationMatrix i).conjTranspose * annihilationMatrix j =
      -(annihilationMatrix j * (annihilationMatrix i).conjTranspose) by
    show star (Matrix.toEuclideanCLM (𝕜 := ℂ) (annihilationMatrix i)) *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (annihilationMatrix j) =
      -(Matrix.toEuclideanCLM (𝕜 := ℂ) (annihilationMatrix j) *
        star (Matrix.toEuclideanCLM (𝕜 := ℂ) (annihilationMatrix i)))
    rw [← map_star, ← map_mul, ← map_mul, ← map_neg, Matrix.star_eq_conjTranspose, h]
  ext T S
  simp only [mul_annihilationMatrix, mul_conjTranspose_annihilationMatrix, Matrix.neg_apply]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S <;>
      simp [annihilationMatrix, Matrix.conjTranspose_apply, hi, hj]
    intro hiT hT
    have : i ∈ T.erase i := hT ▸ mem_erase.2 ⟨hij, hi⟩
    exact absurd this (notMem_erase i T)
  · by_cases hj : j ∈ S
    · simp only [annihilationMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, hi, hj,
        if_true, if_false, mem_insert, or_true, true_and]
      have hiff : (i ∈ T ∧ S.erase j = T.erase i) ↔ T = (insert i S).erase j := by
        constructor
        · rintro ⟨hT, he⟩
          rw [erase_insert_of_ne hij, he, insert_erase hT]
        · rintro rfl
          refine ⟨mem_erase.2 ⟨hij, mem_insert_self i S⟩, ?_⟩
          rw [erase_right_comm, erase_insert hi]
      by_cases hT : T = (insert i S).erase j
      · rw [if_pos (hiff.2 hT), if_pos hT, hT]
        have h1 := card_filter_lt_erase (insert i S) i j
        have h2 := card_filter_lt_erase (insert i S) j i
        rw [erase_insert hi] at h2
        have h3 : ((insert i S).filter (· < i)).card = (S.filter (· < i)).card := by
          simp [filter_insert]
        rw [h3] at h1
        simp only [map_pow, map_neg, map_one, RCLike.star_def]
        rw [← h1, ← h2]
        rcases lt_or_gt_of_ne hij with h | h <;>
          simp [hj, h, h.not_gt, pow_add, mul_comm]
      · rw [if_neg (mt hiff.1 hT), if_neg hT]
        simp
    · simp [annihilationMatrix, hi, hj, hij.symm]

/-- The number operator of a mode is diagonal. -/
theorem star_annihilation_mul_self (i : M) : star (annihilation i) * annihilation i =
    Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun S : Finset M => if i ∈ S then (1 : ℂ) else 0) := by
  show star (Matrix.toEuclideanCLM (𝕜 := ℂ) (annihilationMatrix i)) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (annihilationMatrix i) = _
  rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose]
  congr 1
  ext T S
  rw [mul_annihilationMatrix, Matrix.diagonal_apply]
  by_cases hT : T = S
  · subst hT
    by_cases hi : i ∈ T <;>
      simp [annihilationMatrix, Matrix.conjTranspose_apply, hi, ← mul_pow]
  · by_cases hi : i ∈ S <;> simp [annihilationMatrix, Matrix.conjTranspose_apply, hi, hT]
    exact fun hiT he => absurd (by rw [← insert_erase hiT, ← he, insert_erase hi]) hT

/-- The charge of a set of modes is diagonal. -/
theorem charge_eq_diagonal (X : Finset M) : charge X = Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun S : Finset M => ((X.filter (· ∈ S)).card : ℂ)) := by
  rw [charge]
  simp only [star_annihilation_mul_self, ← map_sum]
  congr 1
  ext T S
  rw [Matrix.sum_apply]
  by_cases h : T = S <;> simp [h, filter_mem_eq_inter]

/-- A charge is self-adjoint. -/
theorem isSelfAdjoint_charge (X : Finset M) : IsSelfAdjoint (charge X) := by
  unfold charge
  exact isSelfAdjoint_sum (R := EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M)) X
    fun i _ => IsSelfAdjoint.star_mul_self (annihilation i)

/-- The charge of a set of modes is supported in it. -/
theorem charge_mem_operatorsOn (X : Finset M) : charge X ∈ operatorsOn X :=
  sum_mem fun _ hi => mul_mem (star_mem (StarAlgebra.subset_adjoin ℂ _ ⟨_, hi, rfl⟩))
    (StarAlgebra.subset_adjoin ℂ _ ⟨_, hi, rfl⟩)

/-- The exponential of `2 π i` times a charge is one. -/
theorem exp_two_pi_I_smul_charge (X : Finset M) :
    NormedSpace.exp ((2 * Real.pi * Complex.I) • charge X) = 1 := by
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Finset M) ℂ).toBasis.ext
    fun S => ?_)
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  simp only [ContinuousLinearMap.coe_coe, one_apply_eq_self]
  rw [LatticeDynamics.exp_apply_eigenvector
    (z := 2 * Real.pi * Complex.I * (X.filter (· ∈ S)).card)]
  · rw [mul_comm, Complex.exp_nat_mul_two_pi_mul_I, one_smul]
  · refine (EuclideanSpace.basisFun (Finset M) ℂ).toBasis.ext_elem fun T => ?_
    by_cases h : T = S <;>
      simp [charge_eq_diagonal, Matrix.mulVec_diagonal, h, mul_comm]

/-- An operator supported in `Y` commutes with the charge of a disjoint set. -/
theorem commute_charge_of_disjoint {X Y : Finset M} (hXY : Disjoint X Y)
    {A : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M)}
    (hA : A ∈ operatorsOn Y) : Commute (charge X) A := by
  have hle : operatorsOn Y ≤ StarSubalgebra.centralizer ℂ {charge X} := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨j, hj, rfl⟩
    have hc : Commute (charge X) (annihilation j) := by
      refine Commute.sum_left _ _ _ fun i hi => ?_
      have hij : i ≠ j := fun h => disjoint_left.1 hXY hi (h ▸ mem_coe.1 hj)
      exact commute_mul_of_anticommute (star_annihilation_mul_annihilation hij)
        (annihilation_mul_annihilation hij)
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    rintro g rfl
    rw [(isSelfAdjoint_charge X).star_eq]
    exact ⟨hc.eq, hc.eq⟩
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 (hle hA) _ rfl).1

/-- An operator supported in `Y` commutes with the charge of `Y` if and only if it conserves the
total charge. -/
theorem commute_charge_iff {Y : Finset M}
    {A : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M)}
    (hA : A ∈ operatorsOn Y) : Commute (charge Y) A ↔ Commute (charge univ) A := by
  have hc : Commute (charge (univ \ Y)) A := commute_charge_of_disjoint sdiff_disjoint hA
  have hsum : charge (univ \ Y) + charge Y = charge univ := sum_sdiff (subset_univ Y)
  rw [← hsum]
  exact ⟨fun h => hc.add_left h, fun h => by simpa using h.sub_left hc⟩

/-- An operator that conserves the total charge is even. -/
theorem isEven_of_commute_charge
    {A : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M)}
    (h : Commute (charge univ) A) : IsEven A := by
  obtain ⟨B, rfl⟩ : ∃ B, Matrix.toEuclideanCLM (𝕜 := ℂ) B = A :=
    ⟨_, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset M)).apply_symm_apply A⟩
  rw [IsEven, Commute, SemiconjBy, ← map_mul, ← map_mul]
  rw [charge_eq_diagonal, Commute, SemiconjBy, ← map_mul, ← map_mul] at h
  have h' := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset M)).injective h
  congr 1
  ext T S
  have hTS := congrArg (fun C : Matrix (Finset M) (Finset M) ℂ => C T S) h'
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, filter_univ_mem] at hTS ⊢
  by_cases hB : B T S = 0
  · simp [hB]
  · have : (T.card : ℂ) = S.card := mul_right_cancel₀ hB (by rw [hTS]; ring)
    rw [Nat.cast_inj.1 this, mul_comm]

/-- An even operator supported in `Y` commutes with the operators supported away from `Y`. -/
theorem commute_of_isEven {Y Z : Finset M} (hYZ : Disjoint Y Z)
    {A B : EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M)}
    (hA : A ∈ operatorsOn Y) (hev : IsEven A) (hB : B ∈ operatorsOn Z) : Commute A B := by
  set G := Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun S : Finset M => ((-1 : ℂ) ^ S.card)) with hG
  have hGG : G * G = 1 := by
    rw [hG, ← map_mul, Matrix.diagonal_mul_diagonal]
    simp [← mul_pow]
  have hGsa : star G = G := by
    rw [hG, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 2
    funext S
    simp
  have hGa : ∀ i : M, G * annihilation i = -(annihilation i * G) := by
    intro i
    show G * Matrix.toEuclideanCLM (𝕜 := ℂ) (annihilationMatrix i) =
      -(Matrix.toEuclideanCLM (𝕜 := ℂ) (annihilationMatrix i) * G)
    rw [hG, ← map_mul, ← map_mul, ← map_neg]
    congr 1
    ext T S
    simp only [Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal, annihilationMatrix,
      Matrix.of_apply]
    split_ifs with h
    · rw [h.2, ← card_erase_add_one h.1, pow_succ]
      ring
    · simp
  have hGa' : ∀ i : M, G * star (annihilation i) = -(star (annihilation i) * G) := fun i => by
    simpa only [hGsa] using anticommute_star (hGa i)
  have key : ∀ j ∈ Z, ∀ b ∈ ({annihilation j, star (annihilation j)} : Set _), Commute A b := by
    intro j hj b hb
    have hle : operatorsOn Y ≤ StarSubalgebra.centralizer ℂ {b * G} := by
      refine StarAlgebra.adjoin_le ?_
      rintro _ ⟨i, hi, rfl⟩
      have hij : j ≠ i := fun h => disjoint_left.1 hYZ (mem_coe.1 hi) (h ▸ hj)
      have hb' : b * annihilation i = -(annihilation i * b) ∧
          star b * annihilation i = -(annihilation i * star b) := by
        rcases hb with rfl | rfl
        · exact ⟨annihilation_mul_annihilation hij, star_annihilation_mul_annihilation hij⟩
        · rw [star_star]
          exact ⟨star_annihilation_mul_annihilation hij, annihilation_mul_annihilation hij⟩
      rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
      rintro g rfl
      refine ⟨(commute_mul_of_anticommute hb'.1 (hGa i)).eq, ?_⟩
      rw [star_mul, hGsa]
      exact (commute_mul_of_anticommute (hGa i) hb'.2).eq
    have h : Commute (b * G) A :=
      ((StarSubalgebra.mem_centralizer_iff ℂ).1 (hle hA) _ rfl).1
    have h' := h.mul_left (hev : Commute G A)
    rw [mul_assoc, hGG, mul_one] at h'
    exact h'.symm
  have hle : operatorsOn Z ≤ StarSubalgebra.centralizer ℂ {A} := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    rintro g rfl
    refine ⟨(key j (mem_coe.1 hj) _ (Or.inl rfl)).eq, ?_⟩
    have h := (key j (mem_coe.1 hj) _ (Or.inr rfl)).star_star
    rw [star_star] at h
    exact h.eq
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 (hle hB) _ rfl).1

/-- The charge of a set of modes has norm at most its size. -/
theorem norm_charge_le (X : Finset M) : ‖charge X‖ ≤ X.card := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans_eq
    (by simp : ∑ _i ∈ X, (1 : ℝ) = _))
  refine IsStarProjection.norm_le _ ⟨?_, IsSelfAdjoint.star_mul_self _⟩
  rw [IsIdempotentElem, star_annihilation_mul_self, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext S
  split_ifs <;> simp

end Fermion

namespace HallTorus

/-- The operators on the Fock space of the fermions on a torus. -/
abbrev Observable (L m : ℕ) : Type :=
  EuclideanSpace ℂ (Finset (Mode L m)) →L[ℂ] EuclideanSpace ℂ (Finset (Mode L m))

variable {L m : ℕ}

variable (L m) in
/-- The observables at a set of sites that conserve the charge. -/
noncomputable def chargedNet (S : Finset (Fin 2 → ZMod L)) : StarSubalgebra ℂ (Observable L m) :=
  Fermion.operatorsOn (siteModes S) ⊓ StarSubalgebra.centralizer ℂ {Fermion.charge univ}

/-- Membership in the net. -/
theorem mem_chargedNet {S : Finset (Fin 2 → ZMod L)} {a : Observable L m} :
    a ∈ chargedNet L m S ↔ a ∈ Fermion.operatorsOn (siteModes S) ∧
      Commute (Fermion.charge (univ : Finset (Mode L m))) a := by
  simp [chargedNet, StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff,
    (Fermion.isSelfAdjoint_charge _).star_eq, Commute, SemiconjBy]

/-- The charge of a set of sites is the sum over its sites. -/
theorem charge_siteModes (S : Finset (Fin 2 → ZMod L)) :
    Fermion.charge (siteModes (m := m) S) = ∑ x ∈ S, Fermion.charge (siteModes {x}) := by
  simp only [Fermion.charge]
  rw [← sum_fiberwise_of_maps_to (t := S) (g := siteOf) fun p hp => by simpa [siteModes] using hp]
  refine sum_congr rfl fun x hx => sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [siteModes, mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩

/-- A site carries at most `m` modes. -/
theorem card_siteModes_singleton_le (x : Fin 2 → ZMod L) :
    (siteModes (m := m) {x}).card ≤ m := by
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin m))) (fun p => (ofLex (ofLex p).2).2)
    (fun p _ => mem_coe.2 (mem_univ _)) ?_).trans_eq (by simp)
  intro p hp q hq hpq
  simp only [siteModes, mem_coe, mem_filter, mem_univ, true_and, mem_singleton] at hp hq
  have hs : ∀ k, siteOf p k = siteOf q k := fun k => by rw [hp, hq]
  have h0 := hs 0
  have h1 := hs 1
  simp only [siteOf, Matrix.cons_val_zero, Matrix.cons_val_one, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (Fin.is_lt _)] at h0 h1
  exact ofLex.injective (Prod.ext (Fin.ext h0)
    (ofLex.injective (Prod.ext (Fin.ext h1) hpq)))

/-- The site charges have norm at most `m`. -/
theorem norm_charge_site_le (x : Fin 2 → ZMod L) :
    ‖Fermion.charge (siteModes (m := m) {x})‖ ≤ m :=
  (Fermion.norm_charge_le _).trans (by exact_mod_cast card_siteModes_singleton_le x)

/-- A charge-conserving term is in the net at its set of sites. -/
theorem IsChargeConservingTerm.mem_chargedNet {X : Finset (Fin 2 → ZMod L)}
    {A : Observable L m}
    (hA : IsChargeConservingTerm X A) : A ∈ chargedNet L m X :=
  HallTorus.mem_chargedNet.2 ⟨hA.2.1, (Fermion.commute_charge_iff hA.2.1).1 hA.2.2⟩

/-- An unrolling keeps the differences of the sites taken modulo `L`. -/
theorem IsShortLift.sub_eq {X : Finset (Fin 2 → ZMod L)}
    {lift : (Fin 2 → ZMod L) → Fin 2 → ℤ} (h : IsShortLift X lift) {x y : Fin 2 → ZMod L}
    (hx : x ∈ X) (hy : y ∈ X) (k : Fin 2) : lift x k - lift y k = (x k - y k).valMinAbs := by
  have h2 := h.2 x hx y hy k
  have : NeZero L := ⟨fun h0 => by subst h0; simp at h2; linarith [abs_nonneg (lift x k - lift y k)]⟩
  have h3 := ZMod.natAbs_valMinAbs_le (x k - y k)
  have hd : (L : ℤ) ∣ (lift x k - lift y k) - (x k - y k).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sub, ZMod.coe_valMinAbs,
      congrFun (h.1 x hx) k, congrFun (h.1 y hy) k, sub_self]
  have habs := Int.eq_zero_of_abs_lt_dvd hd (by
    rw [abs_lt]
    rcases abs_cases (lift x k - lift y k) with h' | h' <;> omega)
  omega

/-- A short lift of two sites at distance at most `R` moves them apart by at most `R` in each
coordinate. -/
theorem IsShortLift.abs_sub_le {X : Finset (Fin 2 → ZMod L)}
    {lift : (Fin 2 → ZMod L) → Fin 2 → ℤ} (h : IsShortLift X lift) {x y : Fin 2 → ZMod L}
    (hx : x ∈ X) (hy : y ∈ X) {R : ℕ} (hxy : torusDist x y ≤ R) (k : Fin 2) :
    |lift x k - lift y k| ≤ (R : ℤ) := by
  rw [h.sub_eq hx hy k, Int.abs_eq_natAbs]
  exact_mod_cast (LatticeDynamics.torusDist_le_iff x y R).1 hxy k

/-- On a torus of size `L > 3 R` a set of `ℓ∞` diameter at most `R` has a short lift. -/
theorem exists_isShortLift [NeZero L] {R : ℕ} (hL : 3 * R < L) {X : Finset (Fin 2 → ZMod L)}
    (hX : ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R) : ∃ lift, IsShortLift X lift := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
  · exact ⟨fun _ _ => 0, by simp [IsShortLift]⟩
  refine ⟨fun x k => (x₀ k).val + (x k - x₀ k).valMinAbs, fun x _ => funext fun k => by simp,
    fun x hx y hy k => ?_⟩
  have h1 := (LatticeDynamics.torusDist_le_iff x x₀ R).1 (hX x hx x₀ h₀) k
  have h2 := (LatticeDynamics.torusDist_le_iff y x₀ R).1 (hX y hy x₀ h₀) k
  have h3 := (LatticeDynamics.torusDist_le_iff x y R).1 (hX x hx y hy) k
  have hdvd : (L : ℤ) ∣ ((x k - x₀ k).valMinAbs - (y k - x₀ k).valMinAbs) -
      (x k - y k).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  beta_reduce
  have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
  rcases abs_cases (((x₀ k).val + (x k - x₀ k).valMinAbs : ℤ) -
    ((x₀ k).val + (y k - x₀ k).valMinAbs)) with h | h <;> omega

/-- The generator of a site phase is self-adjoint. -/
theorem isSelfAdjoint_sum_smul_charge (a : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L)) :
    IsSelfAdjoint (∑ x ∈ X, (a x : ℂ) • Fermion.charge (siteModes (m := m) {x})) :=
  isSelfAdjoint_sum (R := (Observable L m)) X fun x _ => by
    rw [isSelfAdjoint_iff, star_smul, (Fermion.isSelfAdjoint_charge _).star_eq, Complex.star_def,
      Complex.conj_ofReal]

/-- The adjoint of a site phase is the exponential of the opposite generator. -/
theorem star_sitePhase (a : (Fin 2 → ZMod L) → ℝ) (X : Finset (Fin 2 → ZMod L)) :
    star (sitePhase (m := m) a X) =
      NormedSpace.exp (-(Complex.I • ∑ x ∈ X, (a x : ℂ) • Fermion.charge (siteModes {x}))) := by
  rw [sitePhase, NormedSpace.star_exp, star_smul, (isSelfAdjoint_sum_smul_charge a X).star_eq,
    Complex.star_def, Complex.conj_I]
  exact congrArg NormedSpace.exp (neg_smul (R := ℂ) (M := (Observable L m)) Complex.I _)

/-- Phases that differ by a constant on a set of sites twist a term that commutes with its charge
alike. -/
theorem sitePhase_conj_congr {X : Finset (Fin 2 → ZMod L)} {A : Observable L m}
    (hA : Commute (Fermion.charge (siteModes X)) A) {a b : (Fin 2 → ZMod L) → ℝ} {c : ℝ}
    (hab : ∀ x ∈ X, a x = b x + c) :
    sitePhase a X * A * star (sitePhase a X) = sitePhase b X * A * star (sitePhase b X) := by
  let +nondep : NormedAlgebra ℚ (Observable L m) := .restrictScalars ℚ ℂ _
  set G : Observable L m := ∑ x ∈ X, (b x : ℂ) • Fermion.charge (siteModes {x}) with hG
  set Q : Observable L m := Fermion.charge (siteModes X) with hQ
  have hsum : ∑ x ∈ X, (a x : ℂ) • Fermion.charge (siteModes (m := m) {x}) = G + (c : ℂ) • Q := by
    rw [hG, hQ, charge_siteModes, smul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => by
      rw [hab x hx, Complex.ofReal_add]
      exact add_smul (R := ℂ) (M := Observable L m) _ _ _
  have hdiag : ∀ Y Z : Finset (Mode L m), Commute (Fermion.charge Y) (Fermion.charge Z) :=
    fun Y Z => by
      rw [Fermion.charge_eq_diagonal, Fermion.charge_eq_diagonal]
      exact (Matrix.commute_diagonal _ _).map (Matrix.toEuclideanCLM (𝕜 := ℂ))
  have hGQ : Commute (Complex.I • G) (Complex.I • ((c : ℂ) • Q)) :=
    ((Commute.sum_left _ _ _ fun x _ => (hdiag _ _).smul_left _).smul_left _).smul_right _
      |>.smul_right _
  have hA' : Commute (NormedSpace.exp (Complex.I • ((c : ℂ) • Q))) A :=
    ((hA.smul_left _).smul_left _).exp_left
  have hinv : NormedSpace.exp (Complex.I • ((c : ℂ) • Q)) *
      NormedSpace.exp (-(Complex.I • ((c : ℂ) • Q))) = 1 :=
    (NormedSpace.exp_add_of_commute ((Commute.refl (Complex.I • ((c : ℂ) • Q))).neg_right)).symm.trans
      ((congrArg NormedSpace.exp (add_neg_cancel _)).trans NormedSpace.exp_zero)
  rw [star_sitePhase, star_sitePhase, sitePhase, sitePhase, hsum, smul_add, neg_add_rev,
    NormedSpace.exp_add_of_commute hGQ,
    NormedSpace.exp_add_of_commute hGQ.symm.neg_left.neg_right,
    show ∀ u v x y z : Observable L m, u * v * x * (y * z) = u * (v * x * y) * z from
      fun u v x y z => by simp only [mul_assoc], hA'.eq, mul_assoc A, hinv, mul_one]

/-- A term in the setting is twisted along any of the short lifts of its set. -/
theorem twistTerm_eq [NeZero L] {X : Finset (Fin 2 → ZMod L)} {A : Observable L m}
    (hX : (∃ lift, IsShortLift X lift) ∧ IsChargeConservingTerm X A)
    {lift : (Fin 2 → ZMod L) → Fin 2 → ℤ} (hlift : IsShortLift X lift) (θ : Fin 2 → ℝ) :
    sitePhase (fun x => (∑ k, θ k * (hX.1.choose x k : ℝ)) / L) X * A *
        star (sitePhase (fun x => (∑ k, θ k * (hX.1.choose x k : ℝ)) / L) X) =
      sitePhase (fun x => (∑ k, θ k * (lift x k : ℝ)) / L) X * A *
        star (sitePhase (fun x => (∑ k, θ k * (lift x k : ℝ)) / L) X) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
  · simp [sitePhase]
  set f := hX.1.choose
  refine sitePhase_conj_congr hX.2.2.2
    (c := (∑ k, θ k * ((f x₀ k - lift x₀ k : ℤ) : ℝ)) / L) fun x hx => ?_
  have hfg : ∀ k, f x k = lift x k + (f x₀ k - lift x₀ k) := fun k => by
    have h1 : f x k - f x₀ k = _ := hX.1.choose_spec.sub_eq hx h₀ k
    have h2 := hlift.sub_eq hx h₀ k
    omega
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_add, ← Int.cast_add, ← hfg k]

/-- The charge-conserving observables form a net with integer charges at the sites. -/
theorem isChargedNet_chargedNet : LatticeDynamics.IsChargedNet (chargedNet L m)
    fun x => Fermion.charge (siteModes (m := m) {x}) where
  mono S T hST a ha := by
    rw [mem_chargedNet] at ha ⊢
    refine ⟨StarAlgebra.adjoin_mono (Set.image_mono fun p hp => ?_) ha.1, ha.2⟩
    simp only [siteModes, mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
    exact hST hp
  commute S T hST a ha b hb := by
    rw [mem_chargedNet] at ha hb
    refine Fermion.commute_of_isEven ?_ ha.1 (Fermion.isEven_of_commute_charge ha.2) hb.1
    rw [disjoint_left] at hST ⊢
    intro p hp hp'
    simp only [siteModes, mem_filter, mem_univ, true_and] at hp hp'
    exact hST hp hp'
  isClosed S := (Subalgebra.toSubmodule (chargedNet L m S).toSubalgebra).closed_of_finiteDimensional
  isSelfAdjoint_charge x := Fermion.isSelfAdjoint_charge _
  charge_mem x := by
    refine mem_chargedNet.2 ⟨Fermion.charge_mem_operatorsOn _, ?_⟩
    exact ((Fermion.commute_charge_iff (Fermion.charge_mem_operatorsOn _)).1 (Commute.refl _))
  exp_charge x := Fermion.exp_two_pi_I_smul_charge _
  commute_charge S a ha := by
    rw [mem_chargedNet] at ha
    rw [← charge_siteModes]
    exact (Fermion.commute_charge_iff ha.1).2 ha.2

variable [NeZero L] (h : Finset (Fin 2 → ZMod L) → (Observable L m))

/-- At zero flux the twisted Hamiltonian is the sum of the terms. -/
theorem spreadTwistedHamiltonian_zero : spreadTwistedHamiltonian h 0 = ∑ X, h X := by
  refine sum_congr rfl fun X _ => ?_
  split_ifs with hd
  · have h0 : ∑ x ∈ X, (((∑ k, (0 : Fin 2 → ℝ) k * (hd.1.choose x k : ℝ)) / L : ℝ) : ℂ) •
        Fermion.charge (siteModes (m := m) {x}) = 0 :=
      sum_eq_zero fun x _ => by
        rw [show (((∑ k, (0 : Fin 2 → ℝ) k * (hd.1.choose x k : ℝ)) / L : ℝ) : ℂ) = 0 by simp]
        exact zero_smul ℂ (Fermion.charge (siteModes (m := m) {x}))
    rw [star_sitePhase, sitePhase, h0]
    exact exp_conj_zero (R := (Observable L m)) (h X)
  · rfl

/-- The twisted Hamiltonian is self-adjoint when the terms are. -/
theorem isSelfAdjoint_spreadTwistedHamiltonian (hh : ∀ X, IsSelfAdjoint (h X))
    (θ : Fin 2 → ℝ) : IsSelfAdjoint (spreadTwistedHamiltonian h θ) :=
  isSelfAdjoint_sum (R := (Observable L m)) _ fun X _ => by
    split_ifs
    exacts [(hh X).conjugate _, hh X]

/-- The twisted Hamiltonian is smooth in the fluxes. -/
theorem contDiff_spreadTwistedHamiltonian : ContDiff ℝ ∞ (spreadTwistedHamiltonian h) := by
  let +nondep : NormedAlgebra ℚ (Observable L m) := .restrictScalars ℚ ℂ _
  unfold spreadTwistedHamiltonian
  refine ContDiff.sum fun X _ => ?_
  split_ifs with hd
  · have hexp : ContDiff ℝ ∞ (NormedSpace.exp : (Observable L m) → (Observable L m)) :=
      contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
    have hgen : ContDiff ℝ ∞ fun θ : Fin 2 → ℝ => Complex.I •
        ∑ x ∈ X, (((∑ k, θ k * (hd.1.choose x k : ℝ)) / L : ℝ) : ℂ) •
          Fermion.charge (siteModes (m := m) {x}) :=
      (ContDiff.sum fun x _ => (((ContDiff.sum fun k _ => (contDiff_apply ℝ ℝ k).mul
        contDiff_const).div_const _).smul contDiff_const)).const_smul Complex.I
    simp only [star_sitePhase]
    simp only [sitePhase]
    exact ((hexp.comp hgen).mul contDiff_const).mul (hexp.comp hgen.neg)
  · exact contDiff_const

/-- The derivative at zero flux along a cycle: the commutators of the lifted positions with the
terms. -/
theorem lineDeriv_spreadTwistedHamiltonian (hh : ∀ X, IsChargeConservingTerm X (h X))
    (lift : Finset (Fin 2 → ZMod L) → (Fin 2 → ZMod L) → Fin 2 → ℤ)
    (hlift : ∀ X, h X ≠ 0 → IsShortLift X (lift X)) (k : Fin 2) :
    lineDeriv ℝ (spreadTwistedHamiltonian h) 0 (Pi.single k 1) =
      ∑ X, Complex.I •
        ((∑ x ∈ X, (((lift X x k : ℝ) / L : ℝ) : ℂ) • Fermion.charge (siteModes {x})) * h X -
          h X * ∑ x ∈ X, (((lift X x k : ℝ) / L : ℝ) : ℂ) • Fermion.charge (siteModes {x})) := by
  let +nondep : NormedAlgebra ℚ (Observable L m) := .restrictScalars ℚ ℂ _
  unfold spreadTwistedHamiltonian
  refine HasLineDerivAt.lineDeriv (HasDerivAt.fun_sum fun X _ => ?_)
  by_cases hX : h X = 0
  · simpa [hX] using hasDerivAt_const (0 : ℝ) (0 : Observable L m)
  have hd : (∃ f, IsShortLift X f) ∧ IsChargeConservingTerm X (h X) := ⟨⟨_, hlift X hX⟩, hh X⟩
  simp only [dif_pos hd, twistTerm_eq hd (hlift X hX)]
  set a : Observable L m := ∑ x ∈ X, (((lift X x k : ℝ) / L : ℝ) : ℂ) •
    Fermion.charge (siteModes {x}) with ha
  refine (hasDerivAt_exp_conj (R := (Observable L m)) a (h X)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_)
  have hgen : ∑ x ∈ X,
      (((∑ j, ((0 : Fin 2 → ℝ) + t • (Pi.single k (1 : ℝ) : Fin 2 → ℝ)) j *
        (lift X x j : ℝ)) / L : ℝ) : ℂ) •
        Fermion.charge (siteModes (m := m) {x}) = (t : ℂ) • a := by
    refine (smul_sum.trans (sum_congr rfl fun x _ => ?_)).symm
    refine (mul_smul _ _ _).symm.trans (congrArg (· • Fermion.charge (siteModes {x})) ?_)
    simp [Pi.single_apply, mul_div_assoc, -Fin.sum_univ_two]
  simp only [star_sitePhase]
  simp only [sitePhase, hgen]

end HallTorus

end Quantum
