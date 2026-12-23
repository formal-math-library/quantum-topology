/-
One-dimensional representations of the Borel algebra of quantum affine sl(2).
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalVerma
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.Lemmas.RootSystem.Highest
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.QuantumAffineBorel
import Mathlib.Algebra.Polynomial.Roots

/-!
# The characters of the Borel algebra of quantum affine `sl(2)`

In the evaluation Verma modules the Borel algebra maps families of vectors that depend
polynomially on the point `a` to such families, and multiplies the top vector by a scalar modulo
`a`.  That scalar is the value of the character with `k ↦ μ`, `e_0, e_1 ↦ 0`.  Also every
`φ^+_{1,m}` is shown to lie in the Borel algebra.
-/

namespace QuantumGroup

namespace QuantumAffine

open Polynomial

variable {q : ℂˣ}

/-- Families of vectors that depend polynomially on the point. -/
def IsPolyFamily (F : ℂˣ → ℕ → ℂ) : Prop :=
  ∀ j, ∃ P : ℂ[X], ∀ a : ℂˣ, F a j = P.eval (a : ℂ)

/-- The path to the highest root of `sl(2)` is empty. -/
theorem isHighestRootPath_slTwo {l : List (Fin 1)} {j : Fin 1}
    (h : IsHighestRootPath CartanDatum.slTwo l j) : l = [] ∧ j = 0 := by
  refine ⟨?_, Fin.eq_zero j⟩
  have h' := congrFun h.2 0
  rw [CartanDatum.slTwo, CartanDatum.typeA1_highestRoot] at h'
  simp [pathSum, Fin.eq_zero j] at h'
  refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
  have := List.count_pos_iff.2 hx
  rw [Fin.eq_zero x] at this
  omega

/-- The empty path reaches the highest root of `sl(2)`. -/
theorem isHighestRootPath_nil : IsHighestRootPath CartanDatum.slTwo [] 0 := by
  have h : pathSum ([] : List (Fin 1)) 0 = CartanDatum.slTwo.highestRoot := by
    rw [CartanDatum.slTwo, CartanDatum.typeA1_highestRoot]
    funext x
    simp [pathSum, Fin.eq_zero x]
  refine ⟨fun l' hl => ?_, h⟩
  rw [List.suffix_nil.1 hl]
  exact ⟨pathSum [] 0, ⟨0, by simp [pathSum], fun j hj => absurd (Fin.eq_zero j) hj⟩,
    Relation.ReflTransGen.refl⟩

/-- The element `e_0` of `sl(2)` is `x^-_1 k⁻¹`. -/
theorem eZero_slTwo :
    eZero CartanDatum.slTwo q [] 0 = x CartanDatum.slTwo q (-1) 0 1 * k CartanDatum.slTwo q (-1) 0 := by
  have h : (Finsupp.equivFunOnFinite.symm fun y : Fin 1 =>
      ((-1 : ℤˣ) : ℤ) * pathSum [] 0 y) = Finsupp.single 0 (-1) := by
    refine Finsupp.ext fun y => ?_
    simp [pathSum, Fin.eq_zero y]
  rw [eZero, kTheta, h, kMonomial_single, zpow_neg_one]
  rfl

variable (hv : (qPow CartanDatum.slTwo q 0 : ℂ) - ((qPow CartanDatum.slTwo q 0)⁻¹ : ℂˣ) ≠ 0)
  (μ : ℂˣ)

/-- The evaluation Verma module of the quantum loop algebra. -/
noncomputable def loopVerma (a : ℂˣ) :
    QuantumLoop CartanDatum.slTwo q →ₐ[ℂ] Module.End ℂ (ℕ → ℂ) :=
  RingQuot.liftAlgHom ℂ ⟨vermaRep CartanDatum.slTwo q μ a hv, by
    rintro _ _ ⟨rfl, rfl⟩
    rw [map_one, vermaRep, cHalf, lift_mk, freeC, FreeAlgebra.lift_ι_apply]
    rfl⟩

/-- The values on elements coming from the quantum affine algebra. -/
theorem loopVerma_toLoop (a : ℂˣ) (u : QuantumAffine CartanDatum.slTwo q) :
    loopVerma hv μ a (toLoop CartanDatum.slTwo q u) = vermaRep CartanDatum.slTwo q μ a hv u :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- The family of the top vector. -/
def topVector : ℂˣ → ℕ → ℂ := fun _ => Pi.single 0 1

/-- The elements that keep polynomial families and scale the top vector by `c` modulo `a`. -/
def IsTopEigen (b : QuantumLoop CartanDatum.slTwo q) (c : ℂ) : Prop :=
  ∃ G, IsPolyFamily G ∧ ∀ a : ℂˣ,
    loopVerma hv μ a b (topVector a) = c • topVector a + (a : ℂ) • G a

/-- Sums of polynomial families. -/
theorem IsPolyFamily.add {F G : ℂˣ → ℕ → ℂ} (hF : IsPolyFamily F) (hG : IsPolyFamily G) :
    IsPolyFamily fun a => F a + G a := fun j => by
  obtain ⟨P, hP⟩ := hF j
  obtain ⟨Q, hQ⟩ := hG j
  exact ⟨P + Q, fun a => by simp [hP, hQ]⟩

/-- Multiples of polynomial families. -/
theorem IsPolyFamily.smul {F : ℂˣ → ℕ → ℂ} (hF : IsPolyFamily F) (c : ℂ) :
    IsPolyFamily fun a => c • F a := fun j => by
  obtain ⟨P, hP⟩ := hF j
  exact ⟨Polynomial.C c * P, fun a => by simp [hP]⟩

/-- The elements with the two properties form a subalgebra. -/
def topSubalgebra : Subalgebra ℂ (QuantumLoop CartanDatum.slTwo q) where
  carrier := {b | (∀ F, IsPolyFamily F → IsPolyFamily fun a => loopVerma hv μ a b (F a)) ∧
    ∃ c, IsTopEigen hv μ b c}
  mul_mem' := by
    rintro b b' ⟨hb, c, G, hG, hbc⟩ ⟨hb', c', G', hG', hbc'⟩
    refine ⟨fun F hF => by simpa [Module.End.mul_apply] using hb _ (hb' F hF), c' * c,
      fun a => c' • G a + loopVerma hv μ a b (G' a), (hG.smul c').add (hb G' hG'), fun a => ?_⟩
    rw [map_mul, Module.End.mul_apply, hbc', map_add, map_smul, map_smul, hbc, smul_add,
      smul_smul, smul_add, smul_comm c' (a : ℂ) (G a), add_assoc]
  add_mem' := by
    rintro b b' ⟨hb, c, G, hG, hbc⟩ ⟨hb', c', G', hG', hbc'⟩
    refine ⟨fun F hF => by simpa using (hb F hF).add (hb' F hF), c + c', fun a => G a + G' a,
      hG.add hG', fun a => ?_⟩
    rw [map_add, LinearMap.add_apply, hbc, hbc', add_smul, smul_add]
    abel
  algebraMap_mem' r := by
    refine ⟨fun F hF => by simpa [Algebra.algebraMap_eq_smul_one] using hF.smul r, r,
      fun _ => 0, fun j => ⟨0, by simp⟩, fun a => ?_⟩
    simp [Algebra.algebraMap_eq_smul_one]

/-- The generators of the Borel algebra have the properties. -/
theorem borel_le_topSubalgebra :
    borel CartanDatum.slTwo q ≤ topSubalgebra hv μ := by
  refine Algebra.adjoin_le ?_
  have hk : ∀ s : ℤˣ, toLoop CartanDatum.slTwo q (k CartanDatum.slTwo q s 0) ∈ topSubalgebra hv μ := by
    intro s
    refine ⟨fun F hF j => ?_, ((μ ^ (s : ℤ) : ℂˣ) : ℂ), fun _ => 0, fun j => ⟨0, by simp⟩,
      fun a => ?_⟩
    · obtain ⟨P, hP⟩ := hF j
      refine ⟨Polynomial.C ((vermaWeight CartanDatum.slTwo q μ j ^ (s : ℤ) : ℂˣ) : ℂ) * P,
        fun a => ?_⟩
      simp [loopVerma_toLoop, vermaRep, k, freeK, vermaGen, hP]
    · funext j
      rcases j with _ | j <;>
        simp [loopVerma_toLoop, vermaRep, k, freeK, vermaGen, topVector, vermaWeight]
  rintro b (⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, hlj, rfl⟩)
  · rw [Fin.eq_zero i]; exact hk s
  · refine ⟨fun F hF j => ?_, 0, fun _ => 0, fun j => ⟨0, by simp⟩, fun a => ?_⟩
    · obtain ⟨P, hP⟩ := hF (j + 1)
      refine ⟨Polynomial.C (vermaCoeff CartanDatum.slTwo q μ j) * P, fun a => ?_⟩
      simp [loopVerma_toLoop, vermaRep, x, freeX, vermaGen, Fin.eq_zero i, vermaRaise, hP]
    · funext j
      simp [loopVerma_toLoop, vermaRep, x, freeX, vermaGen, Fin.eq_zero i, vermaRaise, topVector]
  · obtain ⟨rfl, rfl⟩ := isHighestRootPath_slTwo hlj
    rw [eZero_slTwo, map_mul]
    refine mul_mem ?_ (hk (-1))
    refine ⟨fun F hF j => ?_, 0, fun _ => Pi.single 1 1, fun j => ⟨Polynomial.C
      (if j = 1 then 1 else 0), fun a => by rcases eq_or_ne j 1 with rfl | hj <;> simp [*]⟩, fun a => ?_⟩
    · rcases j with _ | j
      · exact ⟨0, fun a => by simp [loopVerma_toLoop, vermaRep, x, freeX, vermaGen, vermaLower]⟩
      · obtain ⟨P, hP⟩ := hF j
        refine ⟨Polynomial.C ((qPow CartanDatum.slTwo q 0 ^ (-2 * (j : ℤ)) : ℂˣ) : ℂ) *
          Polynomial.X * P, fun a => ?_⟩
        simp [loopVerma_toLoop, vermaRep, x, freeX, vermaGen, vermaLower, vermaPoint, hP]
        left; ring
    · funext j
      rcases j with _ | _ | j <;>
        simp [loopVerma_toLoop, vermaRep, x, freeX, vermaGen, vermaLower, vermaPoint, topVector]

/-- The scalar of an element is unique. -/
theorem IsTopEigen.unique {b : QuantumLoop CartanDatum.slTwo q} {c c' : ℂ}
    (h : IsTopEigen hv μ b c) (h' : IsTopEigen hv μ b c') : c = c' := by
  obtain ⟨G, hG, hb⟩ := h
  obtain ⟨G', hG', hb'⟩ := h'
  obtain ⟨P, hP⟩ := hG 0
  obtain ⟨P', hP'⟩ := hG' 0
  have : Polynomial.C c + Polynomial.X * P = Polynomial.C c' + Polynomial.X * P' := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono
      fun z (hz : z ≠ 0) => ?_)
    have := congrFun ((hb (Units.mk0 z hz)).symm.trans (hb' (Units.mk0 z hz))) 0
    simpa [topVector, hP, hP'] using this
  simpa using congrArg (Polynomial.eval 0) this

/-- The character of the Borel algebra with `k ↦ μ`. -/
noncomputable def borelCharacter : borel CartanDatum.slTwo q →ₐ[ℂ] ℂ where
  toFun b := (borel_le_topSubalgebra hv μ b.2).2.choose
  map_one' := by
    refine IsTopEigen.unique hv μ (borel_le_topSubalgebra hv μ (1 : borel _ q).2).2.choose_spec ?_
    exact ⟨fun _ => 0, fun j => ⟨0, by simp⟩, fun a => by simp⟩
  map_mul' b b' := by
    refine IsTopEigen.unique hv μ (borel_le_topSubalgebra hv μ (b * b').2).2.choose_spec ?_
    obtain ⟨G, hG, hb⟩ := (borel_le_topSubalgebra hv μ b.2).2.choose_spec
    obtain ⟨G', hG', hb'⟩ := (borel_le_topSubalgebra hv μ b'.2).2.choose_spec
    refine ⟨fun a => (borel_le_topSubalgebra hv μ b'.2).2.choose • G a +
      loopVerma hv μ a b (G' a),
      (hG.smul _).add ((borel_le_topSubalgebra hv μ b.2).1 G' hG'), fun a => ?_⟩
    rw [Subalgebra.coe_mul, map_mul, Module.End.mul_apply, hb', map_add, map_smul, map_smul, hb,
      smul_add, smul_smul, smul_add, smul_comm _ (a : ℂ) (G a), add_assoc, mul_comm]
  map_zero' := by
    refine IsTopEigen.unique hv μ (borel_le_topSubalgebra hv μ (0 : borel _ q).2).2.choose_spec ?_
    exact ⟨fun _ => 0, fun j => ⟨0, by simp⟩, fun a => by simp⟩
  map_add' b b' := by
    refine IsTopEigen.unique hv μ (borel_le_topSubalgebra hv μ (b + b').2).2.choose_spec ?_
    obtain ⟨G, hG, hb⟩ := (borel_le_topSubalgebra hv μ b.2).2.choose_spec
    obtain ⟨G', hG', hb'⟩ := (borel_le_topSubalgebra hv μ b'.2).2.choose_spec
    refine ⟨fun a => G a + G' a, hG.add hG', fun a => ?_⟩
    rw [Subalgebra.coe_add, map_add, LinearMap.add_apply, hb, hb', add_smul, smul_add]
    abel
  commutes' r := by
    refine IsTopEigen.unique hv μ
      (borel_le_topSubalgebra hv μ (algebraMap ℂ (borel _ q) r).2).2.choose_spec ?_
    exact ⟨fun _ => 0, fun j => ⟨0, by simp⟩, fun a => by simp [Algebra.algebraMap_eq_smul_one]⟩

/-- The character from a scaling of the top vector. -/
theorem borelCharacter_eq {b : borel CartanDatum.slTwo q} {c : ℂ}
    (h : IsTopEigen hv μ (b : QuantumLoop CartanDatum.slTwo q) c) :
    borelCharacter hv μ b = c :=
  IsTopEigen.unique hv μ (borel_le_topSubalgebra hv μ b.2).2.choose_spec h

/-- The character at `k`. -/
theorem borelCharacter_k (s : ℤˣ) (i : Fin 1) :
    borelCharacter hv μ (Borel.k CartanDatum.slTwo q s i) = ((μ ^ (s : ℤ) : ℂˣ) : ℂ) := by
  refine borelCharacter_eq hv μ ⟨fun _ => 0, fun j => ⟨0, by simp⟩, fun a => funext fun j => ?_⟩
  rcases j with _ | j <;> simp [Borel.k, loopVerma_toLoop, vermaRep, k, freeK, vermaGen,
    topVector, vermaWeight, Fin.eq_zero i]

/-- The character at `e`. -/
theorem borelCharacter_e (i : Fin 1) :
    borelCharacter hv μ (Borel.e CartanDatum.slTwo q i) = 0 := by
  refine borelCharacter_eq hv μ ⟨fun _ => 0, fun j => ⟨0, by simp⟩, fun a => funext fun j => ?_⟩
  simp [Borel.e, loopVerma_toLoop, vermaRep, x, freeX, vermaGen, topVector, vermaRaise]

include hv in
/-- The Borel algebra of `sl(2)` does not contain `f = x^-_0`. -/
theorem x_minus_zero_notMem_borel :
    toLoop CartanDatum.slTwo q (x CartanDatum.slTwo q (-1) 0 0) ∉ borel CartanDatum.slTwo q := by
  intro hmem
  obtain ⟨-, c, G, hG, h⟩ := borel_le_topSubalgebra hv 1 hmem
  obtain ⟨P, hP⟩ := hG 1
  have : Polynomial.X * P = Polynomial.C 1 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono
      fun z (hz : z ≠ 0) => ?_)
    have := congrFun (h (Units.mk0 z hz)) 1
    simpa [loopVerma_toLoop, vermaRep, x, freeX, vermaGen, vermaLower, topVector, hP] using this.symm
  simpa using congrArg (Polynomial.eval 0) this

include hv in
/-- `φ^+_m` lies in the Borel algebra of `sl(2)`. -/
theorem phi_mem_borel (hv2 : qInt (qPow CartanDatum.slTwo q 0) 2 ≠ 0) (i : Fin 1) (m : ℕ) :
    toLoop CartanDatum.slTwo q (phi CartanDatum.slTwo q 1 i m) ∈ borel CartanDatum.slTwo q := by
  rw [Fin.eq_zero i]
  set C := CartanDatum.slTwo
  set B := borel C q
  set c := (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) with hc
  have hk : ∀ s : ℤˣ, toLoop C q (k C q s 0) ∈ B := fun s =>
    Algebra.subset_adjoin (Or.inl ⟨s, 0, rfl⟩)
  have he : toLoop C q (x C q 1 0 0) ∈ B := Algebra.subset_adjoin (Or.inr (Or.inl ⟨0, rfl⟩))
  have hC : toLoop C q (cHalf C q 1) = 1 := by
    rw [← map_one (toLoop C q)]
    exact RingQuot.mkAlgHom_rel ℂ ⟨rfl, rfl⟩
  have hC' : toLoop C q (cHalf C q (-1)) = 1 := by
    have h1 := congrArg (toLoop C q) (mk_eq_of_rel (C := C) (q := q)
      (u := freeC 1 * freeC (-1)) (v := 1) (.inl ⟨1, rfl, rfl⟩))
    rw [map_mul, map_mul, map_one, map_one, show mk C q (freeC 1) = cHalf C q 1 from rfl, hC,
      one_mul] at h1
    exact h1
  have hpow : ∀ n : ℤ, toLoop C q (mk C q (freeCPow n)) = 1 := by
    intro n
    unfold freeCPow
    split_ifs
    · rw [map_pow, map_pow, show mk C q (freeC 1) = cHalf C q 1 from rfl, hC, one_pow]
    · rw [map_pow, map_pow, show mk C q (freeC (-1)) = cHalf C q (-1) from rfl, hC', one_pow]
  have hx1 : toLoop C q (x C q (-1) 0 1) ∈ B := by
    have := mul_mem (Algebra.subset_adjoin (R := ℂ) (s := borelGenerators C q)
      (Or.inr (Or.inr ⟨[], 0, isHighestRootPath_nil, rfl⟩))) (hk 1)
    rwa [eZero_slTwo, map_mul, mul_assoc, ← map_mul (toLoop C q) (k C q (-1) 0),
      show k C q (-1) 0 * k C q 1 0 = 1 by simpa using k_mul_k_neg (C := C) (q := q) (-1) 0,
      map_one, mul_one] at this
  -- the commutator of the currents
  have hphi : ∀ n : ℕ, toLoop C q (x C q (-1) 0 (n + 1 : ℕ)) ∈ B →
      toLoop C q (phi C q 1 0 (n + 1 : ℕ)) ∈ B := by
    intro n hn
    have hrel := congrArg (toLoop C q) (mk_eq_of_rel (C := C) (q := q)
      (u := freeX 1 0 0 * freeX (-1) 0 (n + 1 : ℕ) - freeX (-1) 0 (n + 1 : ℕ) * freeX 1 0 0)
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
        ⟨0, 0, ((n + 1 : ℕ) : ℤ), rfl, rfl⟩))
    have hneg : freePhi C q (-1) 0 ((n + 1 : ℕ) : ℤ) = 0 := by
      rw [freePhi, if_neg]
      push_cast
      simp
      omega
    simp only [map_sub, map_mul, map_smul, hpow, one_mul, zero_add] at hrel
    simp only [hneg, map_zero, sub_zero] at hrel
    have : toLoop C q (phi C q 1 0 (n + 1 : ℕ)) =
        c • (toLoop C q (x C q 1 0 0) * toLoop C q (x C q (-1) 0 (n + 1 : ℕ)) -
          toLoop C q (x C q (-1) 0 (n + 1 : ℕ)) * toLoop C q (x C q 1 0 0)) := by
      rw [x, x, hrel, ← hc, smul_smul, mul_inv_cancel₀ hv, one_smul]
      rfl
    rw [this]
    exact Subalgebra.smul_mem _ (sub_mem (mul_mem he hn) (mul_mem hn he)) _
  -- the first imaginary root vector
  have hh1 : toLoop C q (h C q 0 ⟨1, one_ne_zero⟩) ∈ B := by
    have h1 : phi C q 1 0 ((1 : ℕ) : ℤ) = c • (k C q 1 0 * h C q 0 ⟨1, one_ne_zero⟩) := by
      rw [phi, freePhi, if_pos (by simp), show (((1 : ℤˣ) : ℤ) * ((1 : ℕ) : ℤ)).toNat = 1 from rfl]
      simp [expCoeff, Finset.sum_range_succ, k, h, map_smul, c, smul_smul, mul_comm]
    have h2 := mul_mem (hk (-1)) (hphi 0 hx1)
    rw [zero_add, h1, map_smul, mul_smul_comm, ← map_mul, ← mul_assoc,
      show k C q (-1) 0 * k C q 1 0 = 1 by simpa using k_mul_k_neg (C := C) (q := q) (-1) 0,
      one_mul] at h2
    simpa [smul_smul, inv_mul_cancel₀ hv] using Subalgebra.smul_mem _ h2 c⁻¹
  -- the currents x^-_{n+1}
  have hxm : ∀ n : ℕ, toLoop C q (x C q (-1) 0 (n + 1 : ℕ)) ∈ B := by
    intro n
    induction n with
    | zero => simpa using hx1
    | succ n ih =>
      have hrel := congrArg (toLoop C q) (mk_eq_of_rel (C := C) (q := q)
        (u := freeH 0 ⟨1, one_ne_zero⟩ * freeX (-1) 0 (n + 1 : ℕ) -
          freeX (-1) 0 (n + 1 : ℕ) * freeH 0 ⟨1, one_ne_zero⟩)
        (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
          ⟨-1, 0, 0, ⟨1, one_ne_zero⟩, ((n + 1 : ℕ) : ℤ), rfl, rfl⟩))
      simp only [map_sub, map_mul, map_smul, hpow, one_mul] at hrel
      set σ : ℂ := (((-1 : ℤˣ) : ℤ) : ℂ) * ((1 : ℤ) : ℂ)⁻¹ *
        qInt (qPow C q 0) (C.cartan 0 0)
      have hσ : σ ≠ 0 := by
        simpa [σ, show C.cartan 0 0 = 2 from C.cartan_diag 0] using hv2
      have key : toLoop C q (x C q (-1) 0 ((n + 1 : ℕ) + 1 : ℕ)) =
          σ⁻¹ • (toLoop C q (h C q 0 ⟨1, one_ne_zero⟩) * toLoop C q (x C q (-1) 0 (n + 1 : ℕ)) -
            toLoop C q (x C q (-1) 0 (n + 1 : ℕ)) * toLoop C q (h C q 0 ⟨1, one_ne_zero⟩)) := by
        rw [h, x, x, hrel, smul_smul, inv_mul_cancel₀ hσ, one_smul,
          show ((((n + 1 : ℕ) + 1 : ℕ)) : ℤ) = 1 + ((n + 1 : ℕ) : ℤ) by push_cast; ring]
      rw [key]
      exact Subalgebra.smul_mem _ (sub_mem (mul_mem hh1 ih) (mul_mem ih hh1)) _
  rcases m with _ | m
  · have : phi C q 1 0 ((0 : ℕ) : ℤ) = k C q 1 0 := by
      simp [phi, freePhi, expCoeff, k]
    rw [this]
    exact hk 1
  · exact hphi m (hxm m)

/-- The character at `φ^+_m`. -/
theorem borelCharacter_phi (i : Fin 1) (m : ℕ)
    (h : toLoop CartanDatum.slTwo q (phi CartanDatum.slTwo q 1 i m) ∈ borel CartanDatum.slTwo q) :
    borelCharacter hv μ ⟨_, h⟩ = if m = 0 then (μ : ℂ) else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [if_pos rfl]
    refine borelCharacter_eq hv μ ⟨fun _ => 0, fun j => ⟨0, by simp⟩, fun a => funext fun j => ?_⟩
    rcases j with _ | j <;>
      simp [loopVerma_toLoop, vermaRep, phi, verma_freePhi hv, topVector, vermaWeight,
        Fin.eq_zero i]
  · rw [if_neg hm]
    refine borelCharacter_eq hv μ ⟨fun a => Pi.single 0
      ((a : ℂ) ^ (m - 1) * (((qPow CartanDatum.slTwo q 0 : ℂ) -
        ((qPow CartanDatum.slTwo q 0)⁻¹ : ℂˣ)) * vermaCoeff CartanDatum.slTwo q μ 0)),
      fun j => ?_, fun a => funext fun j => ?_⟩
    · exact ⟨Polynomial.C (if j = 0 then ((qPow CartanDatum.slTwo q 0 : ℂ) -
        ((qPow CartanDatum.slTwo q 0)⁻¹ : ℂˣ)) * vermaCoeff CartanDatum.slTwo q μ 0 else 0) *
        Polynomial.X ^ (m - 1), fun a => by rcases j with _ | j <;> simp [mul_comm]⟩
    · rcases j with _ | j
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        simp [loopVerma_toLoop, vermaRep, phi, verma_freePhi hv, topVector, vermaPoint,
          vermaCoeff_neg_one, Fin.eq_zero i, pow_succ]
        rw [if_neg (by omega), if_neg (by omega)]
        rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_succ']
        ring
      · simp [loopVerma_toLoop, vermaRep, phi, verma_freePhi hv, topVector, Fin.eq_zero i]

end QuantumAffine

end QuantumGroup
