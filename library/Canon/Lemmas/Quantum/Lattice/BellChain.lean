/-
A pure state of the qubit chain that does not split between the half chains.
-/
import Canon.Lemmas.LatticeDynamics.Propagator
import Canon.Lemmas.Quantum.Lattice.ProductState
import Canon.Lemmas.Quantum.Lattice.SplitStructure
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# A pure state that does not split

Pairing the site `m` of the right half chain with the site `-m-1` in a maximally entangled state
gives pure states of the chain.  Their stabilisers `σᶻσᶻ` and `σˣσˣ` on the pairs are one in the
state and tend strongly to one in its representation, while in a product of two half chains they
have the value zero, so the state does not split.

## Main results

* `Quantum.Lattice.BellChain.not_isSplit_of_stabilised`.
* `Quantum.Lattice.BellChain.exists_isPureState_not_isSplit`.
-/

open Filter Topology LatticeDynamics
open scoped InnerProductSpace ComplexOrder

namespace CStarAlgebra

variable {A : Type*} [CStarAlgebra A]

/-- A state with value of real part at least one on a self-adjoint unitary has value one. -/
theorem IsState.apply_eq_one {χ : A →ₗ[ℂ] ℂ} (hχ : IsState χ) {S : A} (hS : S ∈ unitary A)
    (h : 1 ≤ (χ S).re) : χ S = 1 := by
  have h1 : ‖χ S‖ ≤ 1 := (hχ.norm_apply_le S).trans (norm_le_one_of_mem_unitary hS)
  have h2 : ‖χ S‖ ^ 2 = (χ S).re * (χ S).re + (χ S).im * (χ S).im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h3 : (χ S).im = 0 := by nlinarith [norm_nonneg (χ S)]
  exact Complex.ext (by simp; nlinarith [norm_nonneg (χ S)]) (by simpa using h3)

end CStarAlgebra

namespace Quantum.Lattice.BellChain

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- A matrix at one site. -/
noncomputable def siteOp (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A) (x : ℤ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : A :=
  ι {x} (productOp fun _ => M)

/-- The matrix `σᶻ`. -/
def flipSign : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The matrix `σˣ`. -/
def flipBit : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The stabiliser of the pair of `m` and `-m-1` made from one matrix. -/
noncomputable def pairOp (ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (m : ℕ) : A :=
  siteOp ι m M * siteOp ι (-(m : ℤ) - 1) M

/-- A site operator of a product. -/
theorem siteOp_mul (x : ℤ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp ι x (M * N) = siteOp ι x M * siteOp ι x N := by
  rw [siteOp, siteOp, siteOp, ← map_mul, productOp_mul]

/-- A site operator of the identity. -/
theorem siteOp_one (x : ℤ) : siteOp ι x 1 = 1 := by
  rw [siteOp, productOp_one, map_one]

/-- A site operator of a negation. -/
theorem siteOp_neg (x : ℤ) (M : Matrix (Fin 2) (Fin 2) ℂ) : siteOp ι x (-M) = -siteOp ι x M := by
  rw [siteOp, siteOp, ← map_neg]
  refine congrArg (ι {x}) (opMatrix_injective (Matrix.ext fun a b => ?_))
  simp [opMatrix, productOp]

/-- The adjoint of a site operator. -/
theorem star_siteOp (x : ℤ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    star (siteOp ι x M) = siteOp ι x (star M) := by
  rw [siteOp, siteOp, ← map_star, star_productOp]

/-- Site operators at different sites commute. -/
theorem commute_siteOp (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {x y : ℤ} (h : x ≠ y)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) : Commute (siteOp ι x M) (siteOp ι y N) :=
  hι.commute_apply (Finset.disjoint_singleton.2 h) _ _

/-- Half of one plus a self-adjoint involution is a star projection. -/
theorem isStarProjection_half {S : A} (hs : star S = S) (h2 : S * S = 1) :
    IsStarProjection ((1 / 2 : ℂ) • (1 + S)) := by
  refine ⟨?_, by simp [IsSelfAdjoint, star_smul, star_add, hs]⟩
  rw [IsIdempotentElem, smul_mul_smul_comm, mul_add, add_mul, add_mul, one_mul, mul_one, h2,
    one_mul, show (1 : A) + S + (S + 1) = (2 : ℂ) • (1 + S) by rw [two_smul]; abel, smul_smul]
  norm_num

/-- The matrices are self-adjoint involutions and anticommute. -/
theorem flip_relations : flipSign * flipSign = 1 ∧ flipBit * flipBit = 1 ∧
    star flipSign = flipSign ∧ star flipBit = flipBit ∧
    flipSign * flipBit = -(flipBit * flipSign) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [flipSign, flipBit, Matrix.mul_apply, Fin.sum_univ_two]

/-- Cancellation with two signs: if `p (1 + S) (1 + T) = 0`, some involution commuting with `p`
and `S` negates `T`, and another commuting with `p` negates `S`, then `p = 0`. -/
theorem eq_zero_of_mul_eq_zero {R : Type*} [Ring R] [Algebra ℂ R] {p S T c c' : R}
    (hc : c * c = 1) (hc' : c' * c' = 1) (hcp : Commute c p) (hcS : Commute c S)
    (hcT : c * T = -(T * c)) (hc'p : Commute c' p) (hc'S : c' * S = -(S * c'))
    (h : p * (1 + S) * (1 + T) = 0) : p = 0 := by
  have h1 : p * (1 + S) * (1 - T) = 0 := by
    have e : c * (p * (1 + S) * (1 + T)) * c = p * (1 + S) * (c * (1 + T) * c) := by
      rw [← mul_assoc c (p * (1 + S)), (hcp.mul_right ((Commute.one_right c).add_right hcS)).eq]
      simp only [mul_assoc]
    rw [h, mul_zero, zero_mul, show c * (1 + T) * c = 1 - T by
      rw [mul_add, mul_one, add_mul, hc, hcT, neg_mul, mul_assoc T, hc, mul_one,
        ← sub_eq_add_neg]] at e
    exact e.symm
  have h2 : p * (1 + S) = 0 := by
    have e : (2 : ℂ) • (p * (1 + S)) = 0 := by
      rw [two_smul, ← mul_one (p * (1 + S))]
      linear_combination (norm := noncomm_ring) h + h1
    exact (smul_eq_zero.1 e).resolve_left two_ne_zero
  have h3 : p * (1 - S) = 0 := by
    have e : c' * (p * (1 + S)) * c' = p * (c' * (1 + S) * c') := by
      rw [← mul_assoc c', hc'p.eq]
      simp only [mul_assoc]
    rw [h2, mul_zero, zero_mul, mul_add, mul_one, add_mul, hc', hc'S, neg_mul, mul_assoc S, hc',
      mul_one, ← sub_eq_add_neg] at e
    exact e.symm
  have e : (2 : ℂ) • p = 0 := by
    rw [two_smul]
    linear_combination (norm := noncomm_ring) h2 + h3
  exact (smul_eq_zero.1 e).resolve_left two_ne_zero

variable (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
include hι

/-- The stabiliser of a self-adjoint involution is a self-adjoint involution. -/
theorem pairOp_relations {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M * M = 1) (hMs : star M = M)
    (m : ℕ) : star (pairOp ι M m) = pairOp ι M m ∧ pairOp ι M m * pairOp ι M m = 1 := by
  have hc := commute_siteOp hι (show (m : ℤ) ≠ -(m : ℤ) - 1 by omega) M M
  constructor
  · rw [pairOp, star_mul, star_siteOp, star_siteOp, hMs, hc.eq]
  · rw [pairOp, mul_assoc, ← mul_assoc (siteOp ι (-(m : ℤ) - 1) M), ← hc.eq,
      mul_assoc (siteOp ι (m : ℤ) M), ← siteOp_mul, hM, siteOp_one, mul_one, ← siteOp_mul, hM,
      siteOp_one]

/-- The stabilisers commute. -/
theorem commute_pairOp (j k : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ)
    (h : j ≠ k ∨ M = N ∨ M * N = -(N * M)) : Commute (pairOp ι M j) (pairOp ι N k) := by
  rcases eq_or_ne j k with rfl | hjk
  · rcases h with h | rfl | h
    · exact absurd rfl h
    · exact Commute.refl _
    · have hne : (j : ℤ) ≠ -(j : ℤ) - 1 := by omega
      show pairOp ι M j * pairOp ι N j = pairOp ι N j * pairOp ι M j
      rw [pairOp, pairOp, mul_assoc, ← mul_assoc (siteOp ι (-(j : ℤ) - 1) M),
        (commute_siteOp hι hne.symm M N).eq, mul_assoc (siteOp ι (j : ℤ) N), ← siteOp_mul, h,
        siteOp_neg, mul_neg, mul_neg, ← mul_assoc, ← neg_mul, ← siteOp_mul, h, siteOp_neg, neg_neg,
        siteOp_mul, siteOp_mul, mul_assoc, ← mul_assoc (siteOp ι (j : ℤ) M),
        (commute_siteOp hι hne M N).eq]
      simp only [mul_assoc]
  · refine Commute.mul_left ?_ ?_ <;> refine Commute.mul_right ?_ ?_ <;>
      exact commute_siteOp hι (by omega) _ _

/-- Some pure state has value one on all the stabilisers. -/
theorem exists_isPureState_stabilised : ∃ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsPureState ω ∧
    ∀ m, ω (pairOp ι flipSign m) = 1 ∧ ω (pairOp ι flipBit m) = 1 := by
  classical
  obtain ⟨hZ, hX, hZs, hXs, hZX⟩ := flip_relations
  set q : ℕ → A := fun j =>
    ((1 / 2 : ℂ) • (1 + pairOp ι flipSign j)) * ((1 / 2 : ℂ) • (1 + pairOp ι flipBit j)) with hq
  let p : ℕ → A := fun k => Nat.rec 1 (fun j P => P * q j) k
  have hqp : ∀ j, IsStarProjection (q j) := fun j =>
    (isStarProjection_half (pairOp_relations hι hZ hZs j).1 (pairOp_relations hι hZ hZs j).2).mul
      (isStarProjection_half (pairOp_relations hι hX hXs j).1 (pairOp_relations hι hX hXs j).2)
      ((((Commute.one_left _).add_left ((Commute.one_right _).add_right
        (commute_pairOp hι j j _ _ (.inr (.inr hZX))))).smul_left _).smul_right _)
  have hcp : ∀ (x : A) k, (∀ j < k, Commute x (pairOp ι flipSign j) ∧
      Commute x (pairOp ι flipBit j)) → Commute x (p k) := fun x k hx => by
    induction k with
    | zero => exact Commute.one_right _
    | succ k ih =>
      exact (ih fun j hj => hx j (hj.trans k.lt_succ_self)).mul_right
        ((((Commute.one_right _).add_right (hx k k.lt_succ_self).1).smul_right _).mul_right
          (((Commute.one_right _).add_right (hx k k.lt_succ_self).2).smul_right _))
  have hcq : ∀ (x : A) j, Commute x (pairOp ι flipSign j) → Commute x (pairOp ι flipBit j) →
      Commute x (q j) := fun x j hx hx' =>
    (((Commute.one_right _).add_right hx).smul_right _).mul_right
      (((Commute.one_right _).add_right hx').smul_right _)
  have hpp : ∀ k, IsStarProjection (p k) := fun k => by
    induction k with
    | zero => exact .one A
    | succ k ih => exact ih.mul (hqp k) (hcp _ _ fun j hj =>
        ⟨(hcq _ k (commute_pairOp hι j k _ _ (.inl hj.ne))
            (commute_pairOp hι j k _ _ (.inl hj.ne))).symm,
          (hcq _ k (commute_pairOp hι j k _ _ (.inl hj.ne))
            (commute_pairOp hι j k _ _ (.inl hj.ne))).symm⟩).symm
  have hnt : Nontrivial A := (hι.injective ∅).nontrivial
  have hne : ∀ k, p k ≠ 0 := fun k => by
    induction k with
    | zero => exact one_ne_zero
    | succ k ih =>
      intro h0
      have hsq : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, M * M = 1 →
          siteOp ι (k : ℤ) M * siteOp ι (k : ℤ) M = 1 := fun hM => by
        rw [← siteOp_mul, hM, siteOp_one]
      have hcomm : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ), Commute (siteOp ι (k : ℤ) M) (p k) := fun M =>
        hcp _ _ fun j hj =>
          ⟨(commute_siteOp hι (by omega) _ _).mul_right (commute_siteOp hι (by omega) _ _),
            (commute_siteOp hι (by omega) _ _).mul_right (commute_siteOp hι (by omega) _ _)⟩
      have hanti : ∀ {M N : Matrix (Fin 2) (Fin 2) ℂ}, M * N = -(N * M) →
          siteOp ι (k : ℤ) M * pairOp ι N k = -(pairOp ι N k * siteOp ι (k : ℤ) M) := fun h => by
        rw [pairOp, ← mul_assoc, ← siteOp_mul, h, siteOp_neg, siteOp_mul, neg_mul, mul_assoc,
          mul_assoc, (commute_siteOp hι (by omega) _ _).eq]
      refine ih (eq_zero_of_mul_eq_zero (hsq hZ) (hsq hX) (hcomm _) ?_ (hanti hZX) (hcomm _)
        (hanti (by rw [hZX, neg_neg])) ?_)
      · exact (Commute.refl _).mul_right (commute_siteOp hι (by omega) _ _)
      · have h4 : ((1 / 2 : ℂ) * (1 / 2)) •
            (p k * (1 + pairOp ι flipSign k) * (1 + pairOp ι flipBit k)) = 0 := by
          rw [mul_assoc, ← mul_smul_comm, ← smul_mul_smul_comm]
          exact h0
        exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  have := hι.separableSpace
  obtain ⟨ω₀, r, η, hr, hη, hlim⟩ := exists_limit_of_supported hpp hne
  have hω₀ : CStarAlgebra.IsState ω₀ :=
    ⟨fun a => ge_of_tendsto' (hlim _) fun k => (hη k).1.apply_star_mul_self_nonneg a,
      tendsto_nhds_unique (hlim 1) (tendsto_const_nhds.congr fun k => (hη k).1.apply_one.symm)⟩
  have hfix : ∀ m k, m < k →
      pairOp ι flipSign m * p k = p k ∧ pairOp ι flipBit m * p k = p k := fun m k hmk => by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hmk with h | rfl
      · refine ⟨?_, ?_⟩
        · show _ * (p k * q k) = p k * q k
          rw [← mul_assoc, (ih h).1]
        · show _ * (p k * q k) = p k * q k
          rw [← mul_assoc, (ih h).2]
      · have e : ∀ {S : A}, S * S = 1 → S * (1 + S) = 1 + S := fun hS => by
          rw [mul_add, mul_one, hS, add_comm]
        have hcS : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ), Commute (pairOp ι M m) (p m) := fun M =>
          hcp _ _ fun j hj => ⟨commute_pairOp hι m j _ _ (.inl hj.ne'),
            commute_pairOp hι m j _ _ (.inl hj.ne')⟩
        have hZm := e (pairOp_relations hι hZ hZs m).2
        have hXm := e (pairOp_relations hι hX hXs m).2
        have hc' : Commute (pairOp ι flipBit m) ((1 / 2 : ℂ) • (1 + pairOp ι flipSign m)) :=
          ((Commute.one_right _).add_right
            (commute_pairOp hι m m _ _ (.inr (.inr (by rw [hZX, neg_neg]))))).smul_right _
        refine ⟨?_, ?_⟩
        · show _ * (p m * q m) = p m * q m
          rw [← mul_assoc, (hcS _).eq, mul_assoc]
          refine congrArg (p m * ·) ?_
          show pairOp ι flipSign m * (_ * _) = _ * _
          rw [← mul_assoc (pairOp ι flipSign m), mul_smul_comm (1 / 2 : ℂ) (pairOp ι flipSign m),
            hZm]
        · show _ * (p m * q m) = p m * q m
          rw [← mul_assoc, (hcS _).eq, mul_assoc]
          refine congrArg (p m * ·) ?_
          show pairOp ι flipBit m * (_ * _) = _ * _
          rw [← mul_assoc (pairOp ι flipBit m), hc'.eq, mul_assoc,
            mul_smul_comm (1 / 2 : ℂ) (pairOp ι flipBit m), hXm]
  have hval : ∀ m S, (∀ k, m < k → S * p k = p k) → ω₀ S = 1 := fun m S hS => by
    refine tendsto_nhds_unique (hlim S) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hr.eventually (eventually_gt_atTop m)] with k hk
    rw [← ((hη k).1.apply_compress (hpp _) (hη k).2 S).2, hS _ hk, (hη k).2]
  set C : Set (WeakDual ℂ A) := {φ | CStarAlgebra.IsState (WeakDual.toStrongDual φ).toLinearMap ∧
    ∀ m, φ (pairOp ι flipSign m) = 1 ∧ φ (pairOp ι flipBit m) = 1}
  have hC : IsCompact C := CStarAlgebra.isCompact_states.of_isClosed_subset (by
    have hCeq : C = {φ | CStarAlgebra.IsState (WeakDual.toStrongDual φ).toLinearMap} ∩
        ⋂ m, ({φ | φ (pairOp ι flipSign m) = 1} ∩ {φ | φ (pairOp ι flipBit m) = 1}) := by
      ext φ
      simp [C]
    rw [hCeq]
    exact CStarAlgebra.isCompact_states.isClosed.inter (isClosed_iInter fun m =>
      (isClosed_eq (WeakDual.eval_continuous _) continuous_const).inter
        (isClosed_eq (WeakDual.eval_continuous _) continuous_const))) fun φ hφ => hφ.1
  have hC0 : C.Nonempty := ⟨StrongDual.toWeakDual (ω₀.mkContinuous 1 fun a => by
    simpa using hω₀.norm_apply_le a), hω₀, fun m =>
      ⟨hval m _ fun k hk => (hfix m k hk).1, hval m _ fun k hk => (hfix m k hk).2⟩⟩
  have : LocallyConvexSpace ℝ (WeakDual ℂ A) := WeakBilin.locallyConvexSpace
  obtain ⟨φ, hφ⟩ := hC.extremePoints_nonempty hC0
  refine ⟨(WeakDual.toStrongDual φ).toLinearMap, ⟨hφ.1.1,
    fun χ hχ ψ hψ ⟨s, t, hs, ht, hst, he⟩ => ?_⟩, fun m => hφ.1.2 m⟩
  have lift : ∀ {χ : A →ₗ[ℂ] ℂ}, CStarAlgebra.IsState χ →
      ∃ χ' : WeakDual ℂ A, ∀ a, χ' a = χ a := fun {χ} h =>
    ⟨StrongDual.toWeakDual (χ.mkContinuous 1 fun a => by simpa using h.norm_apply_le a),
      fun a => rfl⟩
  obtain ⟨χ', hχ'⟩ := lift hχ
  obtain ⟨ψ', hψ'⟩ := lift hψ
  have hU : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, M * M = 1 → star M = M → ∀ m,
      pairOp ι M m ∈ unitary A := fun hM hMs m => Unitary.mem_iff.2
    ⟨by rw [(pairOp_relations hι hM hMs m).1, (pairOp_relations hι hM hMs m).2],
      by rw [(pairOp_relations hι hM hMs m).1, (pairOp_relations hι hM hMs m).2]⟩
  have both : ∀ {S : A}, S ∈ unitary A → φ S = 1 → χ S = 1 ∧ ψ S = 1 := fun {S} hS h1 => by
    have e : s * (χ S).re + t * (ψ S).re = 1 := by
      have := congrArg Complex.re (LinearMap.congr_fun he S)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.add_re, Complex.smul_re,
        smul_eq_mul] at this
      rw [this]
      exact (congrArg Complex.re h1).trans Complex.one_re
    have b : ∀ {θ : A →ₗ[ℂ] ℂ}, CStarAlgebra.IsState θ → (θ S).re ≤ 1 := fun hθ =>
      (Complex.re_le_norm _).trans ((hθ.norm_apply_le S).trans (norm_le_one_of_mem_unitary hS))
    exact ⟨hχ.apply_eq_one hS (by nlinarith [b hχ, b hψ]),
      hψ.apply_eq_one hS (by nlinarith [b hχ, b hψ])⟩
  have hχC : χ' ∈ C := ⟨by
      rwa [show (WeakDual.toStrongDual χ').toLinearMap = χ from LinearMap.ext hχ'],
    fun m => by
    simp only [hχ']
    exact ⟨(both (hU hZ hZs m) (hφ.1.2 m).1).1, (both (hU hX hXs m) (hφ.1.2 m).2).1⟩⟩
  have hψC : ψ' ∈ C := ⟨by
      rwa [show (WeakDual.toStrongDual ψ').toLinearMap = ψ from LinearMap.ext hψ'],
    fun m => by
    simp only [hψ']
    exact ⟨(both (hU hZ hZs m) (hφ.1.2 m).1).2, (both (hU hX hXs m) (hφ.1.2 m).2).2⟩⟩
  have := hφ.2 hχC hψC ⟨s, t, hs, ht, hst, DFunLike.ext _ _ fun a => by
    show s • χ' a + t • ψ' a = φ a
    rw [hχ', hψ']
    exact LinearMap.congr_fun he a⟩
  exact LinearMap.ext fun a => (hχ' a).symm.trans (DFunLike.congr_fun this a)

omit hι in
/-- Stabilised states vanish on the single-site `σᶻ`. -/
theorem apply_site_eq_zero (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {ω : A →ₗ[ℂ] ℂ}
    (hω : CStarAlgebra.IsState ω) {m : ℕ} (hX : ω (pairOp ι flipBit m) = 1) {x : ℤ}
    (hx : x = m ∨ x = -(m : ℤ) - 1) : ω (siteOp ι x flipSign) = 0 := by
  obtain ⟨-, hX2, -, hXs, hZX⟩ := flip_relations
  obtain ⟨hs, h2⟩ := pairOp_relations hι hX2 hXs m
  set S := pairOp ι flipBit m
  set z := siteOp ι x flipSign
  have hp := isStarProjection_half hs h2
  have h1 : ω ((1 / 2 : ℂ) • (1 + S)) = 1 := by
    rw [map_smul, map_add, hω.apply_one, hX]
    norm_num
  have hanti : S * z = -(z * S) := by
    have hne : (m : ℤ) ≠ -(m : ℤ) - 1 := by omega
    have hXZ : flipBit * flipSign = -(flipSign * flipBit) := by rw [hZX, neg_neg]
    rcases hx with rfl | rfl
    · show siteOp ι (m : ℤ) flipBit * siteOp ι (-(m : ℤ) - 1) flipBit * _ = _
      rw [mul_assoc, (commute_siteOp hι hne.symm _ _).eq, ← mul_assoc, ← siteOp_mul, hXZ,
        siteOp_neg, siteOp_mul, neg_mul, mul_assoc]
      rfl
    · show siteOp ι (m : ℤ) flipBit * siteOp ι (-(m : ℤ) - 1) flipBit * _ = _
      rw [mul_assoc, ← siteOp_mul, hXZ, siteOp_neg, siteOp_mul, mul_neg, ← mul_assoc,
        (commute_siteOp hι hne _ _).eq, mul_assoc]
      rfl
  have e : ω (((1 / 2 : ℂ) • (1 + S)) * z * ((1 / 2 : ℂ) • (1 + S))) = 0 := by
    rw [smul_mul_assoc, smul_mul_smul_comm, add_mul, one_mul, hanti, mul_add, mul_one,
      show (z + -(z * S)) * S = z * S + -(z * (S * S)) by rw [add_mul, neg_mul, mul_assoc], h2,
      mul_one, show z + -(z * S) + (z * S + -z) = (0 : A) by abel, smul_zero, map_zero]
  rwa [(hω.apply_compress hp h1 _).2, (hω.apply_compress hp h1 _).1] at e

/-- A pure state with value one on all the stabilisers does not split. -/
theorem not_isSplit_of_stabilised {ω : A →ₗ[ℂ] ℂ} (hω : CStarAlgebra.IsPureState ω)
    (hstab : ∀ m, ω (pairOp ι flipSign m) = 1 ∧ ω (pairOp ι flipBit m) = 1) :
    ¬ hι.IsSplit (Set.Ici 0) ω := by
  intro hs
  obtain ⟨hZ, -, hZs, -, -⟩ := flip_relations
  obtain ⟨H, _, _, _, π, Ω, hπ⟩ := IsQuasiLocalAlgebra.IsSplit.exists_isGNSTriple_of_isState hω.1
  obtain ⟨κ, ξ, hξ0, hξ⟩ := IsQuasiLocalAlgebra.IsSplit.exists_vecSum hs hω hπ
  set S := pairOp ι flipSign with hS
  have hSu : ∀ m, S m ∈ unitary A := fun m => Unitary.mem_iff.2
    ⟨by rw [(pairOp_relations hι hZ hZs m).1, (pairOp_relations hι hZ hZs m).2],
      by rw [(pairOp_relations hι hZ hZs m).1, (pairOp_relations hι hZ hZs m).2]⟩
  have hπn : ∀ m, ‖π (S m)‖ ≤ 1 := fun m =>
    (NonUnitalStarAlgHom.norm_apply_le π _).trans (norm_le_one_of_mem_unitary (hSu m))
  have hΩ : ∀ m, π (S m) Ω = Ω := fun m => by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right,
      inner_sub_right]
    have hc := hπ.inner_apply_apply
    have h1 : ⟪π (S m) Ω, π (S m) Ω⟫_ℂ = 1 := by
      rw [hc, (pairOp_relations hι hZ hZs m).1, (pairOp_relations hι hZ hZs m).2, hω.1.apply_one]
    have h2 : ⟪Ω, π (S m) Ω⟫_ℂ = 1 := by rw [hπ.inner_apply]; exact (hstab m).1
    have h3 : ⟪π (S m) Ω, Ω⟫_ℂ = 1 := by rw [← inner_conj_symm, h2, map_one]
    have h4 : ⟪Ω, Ω⟫_ℂ = 1 := by simpa [hω.1.apply_one] using hπ.inner_apply 1
    rw [h1, h2, h3, h4]
    ring
  have hlocal : ∀ X a, ∀ᶠ m in atTop, π (S m) (π (ι X a) Ω) = π (ι X a) Ω := fun X a => by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ X, x < (N : ℤ) ∧ -(N : ℤ) ≤ x :=
      ⟨X.sup Int.natAbs + 1, fun x hx => by
        have := Finset.le_sup (f := Int.natAbs) hx
        omega⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    have hcm : Commute (S m) (ι X a) :=
      (hι.commute_apply (Finset.disjoint_left.2 fun x hx hxX => by
          have := hN x hxX; have := Finset.mem_singleton.1 hx; omega) _ _).mul_left
        (hι.commute_apply (Finset.disjoint_left.2 fun x hx hxX => by
          have := hN x hxX; have := Finset.mem_singleton.1 hx; omega) _ _)
    rw [← mul_apply_eq_comp, ← map_mul, hcm.eq, map_mul, mul_apply_eq_comp, hΩ]
  have hstrong : ∀ v, Tendsto (fun m => π (S m) v) atTop (𝓝 v) := fun v => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 hπ.denseRange v (ε / 4) (by positivity)
    have hcont : Continuous fun b => π b Ω :=
      (ContinuousLinearMap.apply ℂ H Ω).continuous.comp
        (AddMonoidHomClass.continuous_of_bound π 1 fun b => by
          simpa using NonUnitalStarAlgHom.norm_apply_le π b)
    obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.1
      (hcont.range_subset_closure_image_dense hι.dense ⟨a, rfl⟩) (ε / 4) (by positivity)
    obtain ⟨c, hc, rfl⟩ := hb
    obtain ⟨X, x, rfl⟩ := Set.mem_iUnion.1 hc
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlocal X x)
    refine ⟨N, fun m hm => ?_⟩
    have hvw : dist v (π (ι X x) Ω) < ε / 2 :=
      (dist_triangle _ (π a Ω) _).trans_lt (by linarith)
    calc dist (π (S m) v) v
        ≤ dist (π (S m) v) (π (S m) (π (ι X x) Ω)) + dist (π (S m) (π (ι X x) Ω)) v :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add_of_le_of_lt (le_trans ?_ hvw.le) ?_
          · rw [dist_eq_norm, dist_eq_norm, ← map_sub]
            exact ((π (S m)).le_opNorm _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (hπn m))
          · rw [hN m hm, dist_comm]; exact hvw
      _ = ε := by ring
  have hlim : Tendsto (fun m => VonNeumannAlgebra.vecSum ξ (π (S m))) atTop
      (𝓝 (∑' i, ⟪ξ i, ξ i⟫_ℂ)) := by
    simp only [VonNeumannAlgebra.vecSum_eq_tsum]
    refine tendsto_tsum_of_dominated_convergence (bound := fun i => ‖ξ i‖ ^ 2)
      (by simpa using (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ENNReal).toReal))
      (fun i => tendsto_const_nhds.inner (hstrong (ξ i))) (.of_forall fun m i => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (((π (S m)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hπn m))) (norm_nonneg _)
  have hzero : ∀ m, VonNeumannAlgebra.vecSum ξ (π (S m)) = 0 := fun m => by
    have hr : siteOp ι (m : ℤ) flipSign ∈ hι.regionAlgebra (Set.Ici 0) :=
      hι.apply_mem_regionAlgebra (by simp) _
    have hl : siteOp ι (-(m : ℤ) - 1) flipSign ∈ hι.regionAlgebra (Set.Ici 0)ᶜ :=
      hι.apply_mem_regionAlgebra (by simp; omega) _
    rw [hS, pairOp, (commute_siteOp hι (by omega) _ _).eq, map_mul, (hξ _ hr _ hl).1,
      apply_site_eq_zero hι hω.1 (hstab m).2 (.inr rfl), zero_mul]
  have hone : ∑' i, ⟪ξ i, ξ i⟫_ℂ = 1 := by
    have := (hξ 1 (one_mem _) 1 (one_mem _)).1
    simpa [hω.1.apply_one, VonNeumannAlgebra.vecSum_eq_tsum, mul_one, map_one π] using this
  simp only [hzero, hone] at hlim
  exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- **A pure state that does not split.** -/
theorem exists_isPureState_not_isSplit :
    ∃ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsPureState ω ∧ ¬ hι.IsSplit (Set.Ici 0) ω := by
  obtain ⟨ω, hω, hstab⟩ := exists_isPureState_stabilised hι
  exact ⟨ω, hω, not_isSplit_of_stabilised hι hω hstab⟩

end Quantum.Lattice.BellChain
