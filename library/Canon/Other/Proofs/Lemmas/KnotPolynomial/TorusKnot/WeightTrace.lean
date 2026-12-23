import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.CutScalar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.HighestWeight
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Traces on weight spaces

A map of a module of quantum `sl₂` that keeps the weight and commutes with both operators has the
same trace in opposite weights, and the difference of its traces in the weights `μ` and `μ + 2`
with `μ ≥ 0` is its trace on the highest weight vectors of weight `μ`. A power of an endomorphism
with `T ^ p = r ^ p` has as its trace the same power of `r` times a constant.

## Main results

* `Canon.QHolonomicity.WeightModule.weightTrace_neg`
* `Canon.QHolonomicity.WeightModule.weightTrace_sub_eq_trace_highest`
* `Canon.QHolonomicity.trace_pow_eq_algebraMap_mul`
-/

noncomputable section

open Matrix Finset

namespace Canon.QHolonomicity

/-- The trace of a power of an endomorphism with `T ^ p = r ^ p` is a constant times that power of
`r`, the constants containing a primitive root of unity of order `p`. -/
theorem trace_pow_eq_algebraMap_mul {k K V : Type*} [Field k] [Field K] [Algebra k K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {p : ℕ} {ζ : k}
    (hζ : IsPrimitiveRoot ζ p) (hp : p ≠ 0) {T : Module.End K V} {r : K} (hr : r ≠ 0)
    (hT : T ^ p = r ^ p • 1) (q : ℕ) :
    ∃ c : k, LinearMap.trace K V (T ^ q) = algebraMap k K c * r ^ q := by
  set U : Module.End K V := r⁻¹ • T
  have hU : U ^ p = 1 := by
    rw [smul_pow, hT, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr), one_smul]
  set z : K := algebraMap k K ζ
  have hz : IsPrimitiveRoot z p := hζ.map_of_injective (algebraMap k K).injective
  let e : ℕ → Module.End K V := fun j => (p : K)⁻¹ • ∑ i ∈ range p, (z ^ j) ^ i • U ^ i
  have hzero : z ≠ 0 := hz.ne_zero hp
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp
  have hmul : ∀ j, U * e j = (z ^ j)⁻¹ • e j := by
    intro j
    have hω : (z ^ j) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    refine (inv_smul_smul₀ (pow_ne_zero j hzero) _).symm.trans (congrArg _ ?_)
    simp only [e, mul_smul_comm, smul_comm (z ^ j) ((p : K)⁻¹)]
    congr 1
    simp only [mul_sum, smul_sum, mul_smul_comm, smul_smul, ← pow_succ']
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    conv_rhs => rw [sum_range_succ']
    rw [sum_range_succ, hω, hU, one_smul, pow_zero, pow_zero, one_smul]
  have hpow : ∀ j i, U ^ i * e j = (z ^ j)⁻¹ ^ i • e j := by
    intro j i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_assoc, hmul, mul_smul_comm, ih, smul_smul, ← pow_succ']
  have hidem : ∀ j, IsIdempotentElem (e j) := by
    intro j
    change e j * e j = e j
    conv_lhs => arg 1; simp only [e]
    rw [smul_mul_assoc, sum_mul]
    simp only [smul_mul_assoc, hpow, smul_smul, ← mul_pow,
      mul_inv_cancel₀ (pow_ne_zero j hzero), one_pow, one_smul, sum_const, card_range]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hpK, one_smul]
  have hsum : ∑ j ∈ range p, e j = 1 := by
    simp only [e, ← smul_sum]
    rw [sum_comm]
    simp only [← sum_smul]
    rw [sum_eq_single 0 ?_ fun h => absurd (mem_range.2 (Nat.pos_of_ne_zero hp)) h]
    · simp only [pow_zero, sum_const, card_range, nsmul_eq_mul, mul_one]
      rw [smul_smul, inv_mul_cancel₀ hpK, one_smul]
    intro i hi hi0
    suffices ∑ j ∈ range p, (z ^ j) ^ i = 0 by rw [this, zero_smul]
    simp only [fun j : ℕ => pow_right_comm z j i]
    have hne : z ^ i ≠ 1 := hz.pow_ne_one_of_pos_of_lt hi0 (mem_range.1 hi)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow, sub_self,
      zero_div]
  refine ⟨∑ j ∈ range p, (ζ ^ j)⁻¹ ^ q * (Module.finrank K (LinearMap.range (e j)) : k), ?_⟩
  have hTU : T ^ q = r ^ q • U ^ q := by
    rw [smul_pow, smul_smul, ← mul_pow, mul_inv_cancel₀ hr, one_pow, one_smul]
  rw [hTU, map_smul, ← mul_one (U ^ q), ← hsum, mul_sum, map_sum, smul_eq_mul, mul_comm]
  congr 1
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hpow, map_smul, smul_eq_mul,
    (LinearMap.IsIdempotentElem.isProj_range (e j) (hidem j)).trace]
  simp [z]

namespace WeightModule

variable {K : Type*} [Field K] {A : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (M : WeightModule K ι)

/-- The trace of a matrix on the basis vectors of one weight. -/
def weightTrace (X : Matrix ι ι K) (μ : ℤ) : K := ∑ i with M.wt i = μ, X i i

variable {M} {X : Matrix ι ι K}

omit [DecidableEq ι] in
theorem mulVec_mem_weightVectors (hX : PreservesWeight M.wt X) {μ : ℤ} {x : ι → K}
    (hx : x ∈ M.weightVectors μ) : X *ᵥ x ∈ M.weightVectors μ := fun i hi => by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : X i j = 0
  · simp [h]
  · simp [hx j (hX h ▸ hi)]

/-- The vectors of one weight as functions on the basis vectors of that weight. -/
def weightVectorsEquiv (μ : ℤ) : M.weightVectors μ ≃ₗ[K] ({i // M.wt i = μ} → K) where
  toFun x i := x.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨fun i => if h : M.wt i = μ then y ⟨i, h⟩ else 0, fun i hi => dif_neg hi⟩
  left_inv x := by
    refine Subtype.ext (funext fun i => ?_)
    by_cases h : M.wt i = μ
    · simp [h]
    · simp [h, x.2 i h]
  right_inv y := funext fun i => dif_pos i.2

/-- The trace on the vectors of one weight is the sum of those diagonal entries. -/
theorem trace_restrict_weightVectors (hX : PreservesWeight M.wt X) (μ : ℤ) :
    LinearMap.trace K _ (X.mulVecLin.restrict fun _ hx => mulVec_mem_weightVectors hX hx :
      M.weightVectors μ →ₗ[K] M.weightVectors μ) = M.weightTrace X μ := by
  rw [← LinearMap.trace_conj' _ (weightVectorsEquiv μ),
    show (weightVectorsEquiv μ).conj (X.mulVecLin.restrict fun _ hx =>
        mulVec_mem_weightVectors hX hx) =
      Matrix.toLin' (X.submatrix Subtype.val Subtype.val) from ?_,
    Matrix.trace_toLin'_eq]
  · exact (Finset.sum_subtype _ (by simp) fun i => X i i).symm
  refine LinearMap.ext fun y => funext fun i => ?_
  simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, submatrix_apply]
  change ∑ j, X i j * (if h : M.wt j = μ then y ⟨j, h⟩ else 0) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun j => M.wt j = μ,
    Finset.sum_eq_zero (s := Finset.univ.filter fun j => ¬ M.wt j = μ)
      (fun j hj => by rw [dif_neg (Finset.mem_filter.1 hj).2, mul_zero]), add_zero,
    Finset.sum_subtype _ (p := fun j => M.wt j = μ) (by simp)]
  exact Finset.sum_congr rfl fun j _ => by rw [dif_pos j.2]

variable (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (hM : M.HasCommutatorRelation A)

include hA hM in
/-- The `k`th power of the lowering operator maps weight `k` onto weight `-k`. -/
theorem surjective_lower_pow (k : ℕ) :
    ∀ y ∈ M.weightVectors (-(k : ℤ)),
      ∃ x ∈ M.weightVectors (k : ℤ), (M.lower ^ k) *ᵥ x = y := by
  intro y hy
  suffices M.lowered (-(k : ℤ)) ≤ (M.weightVectors (k : ℤ)).map (M.lower ^ k).mulVecLin by
    obtain ⟨x, hx, he⟩ := this (weightVectors_le_lowered hA hM _ hy)
    exact ⟨x, hx, he⟩
  refine iSup_le fun j => ?_
  rintro _ ⟨h, hh, rfl⟩
  rw [mulVecLin_apply]
  by_cases hjk : k ≤ j
  · refine ⟨(M.lower ^ (j - k)) *ᵥ h, ?_, ?_⟩
    · have := lower_pow_mem_weightVectors hh.1 (j - k)
      rwa [show -(k : ℤ) + 2 * j - 2 * ((j - k : ℕ) : ℤ) = k by omega] at this
    · rw [mulVecLin_apply, mulVec_mulVec, ← pow_add, Nat.add_sub_cancel' hjk]
  · rw [lower_pow_highest_eq_zero hA hM hh (by omega)]
    exact zero_mem _

variable (hX : PreservesWeight M.wt X) (hF : Commute X M.lower)

include hA hM hX hF in
/-- Opposite weights have equal traces. -/
theorem weightTrace_neg (μ : ℤ) : M.weightTrace X (-μ) = M.weightTrace X μ := by
  suffices ∀ k : ℕ, M.weightTrace X (-(k : ℤ)) = M.weightTrace X k by
    obtain ⟨k, rfl | rfl⟩ := μ.eq_nat_or_neg
    · exact this k
    · rw [neg_neg, this]
  intro k
  have hmem : ∀ x ∈ M.weightVectors (k : ℤ),
      (M.lower ^ k).mulVecLin x ∈ M.weightVectors (-(k : ℤ)) := fun x hx => by
    have h := lower_pow_mem_weightVectors hx k
    rwa [show (k : ℤ) - 2 * k = -(k : ℤ) by ring] at h
  set f := (M.lower ^ k).mulVecLin.restrict hmem
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨x, hx, he⟩ := surjective_lower_pow hA hM k y.1 y.2
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have hle : Module.finrank K (M.weightVectors (k : ℤ)) ≤
      Module.finrank K (M.weightVectors (-(k : ℤ))) := by
    have hmem' : ∀ x ∈ M.weightVectors (-(k : ℤ)),
        (M.raise ^ k).mulVecLin x ∈ M.weightVectors (k : ℤ) := fun x hx => by
      have h := raise_pow_mem_weightVectors hx k
      rwa [show -(k : ℤ) + 2 * k = (k : ℤ) by ring] at h
    have hs : Function.Surjective ((M.raise ^ k).mulVecLin.restrict hmem') := fun y => by
      obtain ⟨x, hx, he⟩ := surjective_lower_pow (M := M.flip) hA hM.flip k y.1
        (by rw [M.weightVectors_flip, neg_neg]; exact y.2)
      exact ⟨⟨x, by rwa [M.weightVectors_flip] at hx⟩, Subtype.ext he⟩
    exact LinearMap.finrank_le_finrank_of_surjective hs
  have hinj : Function.Injective f := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj
    exact le_antisymm hle (LinearMap.finrank_le_finrank_of_surjective hsurj)
  set e := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  rw [← trace_restrict_weightVectors hX, ← trace_restrict_weightVectors hX,
    ← LinearMap.trace_conj' _ e]
  congr 1
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  refine Subtype.ext ?_
  change X *ᵥ ((M.lower ^ k) *ᵥ x.1) = (M.lower ^ k) *ᵥ (X *ᵥ x.1)
  rw [mulVec_mulVec, mulVec_mulVec, (hF.pow_right k).eq]

variable (hE : Commute X M.raise)

omit [DecidableEq ι] in
include hX hE in
theorem mulVec_mem_highest {μ : ℤ} {x : ι → K} (hx : x ∈ M.highest μ) :
    X *ᵥ x ∈ M.highest μ := by
  refine (mem_highest _).2 ⟨mulVec_mem_weightVectors hX hx.1, ?_⟩
  rw [mulVec_mulVec, ← hE.eq, ← mulVec_mulVec, ((mem_highest _).1 hx).2, mulVec_zero]

include hA hM hF in
/-- The difference of the traces in weights `μ` and `μ + 2` is the trace on the highest weight
vectors of weight `μ`, when `μ + 2` is positive. -/
theorem weightTrace_sub_eq_trace_highest {μ : ℤ} (hμ : 0 < μ + 2) :
    M.weightTrace X μ - M.weightTrace X (μ + 2) =
      LinearMap.trace K _ (X.mulVecLin.restrict fun _ hx => mulVec_mem_highest hX hE hx :
        M.highest μ →ₗ[K] M.highest μ) := by
  set V := M.weightVectors μ
  set V' := M.weightVectors (μ + 2)
  set e : V →ₗ[K] V' := M.raise.mulVecLin.restrict fun _ hx => raise_mem_weightVectors hx
  set f : V' →ₗ[K] V := M.lower.mulVecLin.restrict fun x hx => by
    simpa using lower_mem_weightVectors (M := M) hx
  set T : V →ₗ[K] V := X.mulVecLin.restrict fun _ hx => mulVec_mem_weightVectors hX hx
  set T' : V' →ₗ[K] V' := X.mulVecLin.restrict fun _ hx => mulVec_mem_weightVectors hX hx
  set TH : M.highest μ →ₗ[K] M.highest μ :=
    X.mulVecLin.restrict fun _ hx => mulVec_mem_highest hX hE hx
  have hsurj : Function.Surjective (e ∘ₗ f) := fun y => by
    have hy := weightVectors_le_lowered hA hM (μ + 2) y.2
    obtain ⟨x, hx, he⟩ := exists_raise_lower_eq hA hM (by omega) hy
    have hxw : x ∈ V' := by
      refine (iSup_le fun j => ?_ : M.lowered (μ + 2) ≤ _) hx
      rintro _ ⟨h, hh, rfl⟩
      simpa using lower_pow_mem_weightVectors hh.1 j
    exact ⟨⟨x, hxw⟩, Subtype.ext he⟩
  set G := (LinearEquiv.ofBijective (e ∘ₗ f)
    ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩).symm
  have hG : ∀ y, e (f (G y)) = y := fun y =>
    (LinearEquiv.ofBijective (e ∘ₗ f) _).apply_symm_apply y
  have hG' : ∀ x, G (e (f x)) = x := fun x =>
    (LinearEquiv.ofBijective (e ∘ₗ f) _).symm_apply_apply x
  have heT : ∀ x, e (T x) = T' (e x) := fun x => Subtype.ext <| by
    change M.raise *ᵥ (X *ᵥ x.1) = X *ᵥ (M.raise *ᵥ x.1)
    rw [mulVec_mulVec, mulVec_mulVec, hE.eq]
  have hfT : ∀ x, f (T' x) = T (f x) := fun x => Subtype.ext <| by
    change M.lower *ᵥ (X *ᵥ x.1) = X *ᵥ (M.lower *ᵥ x.1)
    rw [mulVec_mulVec, mulVec_mulVec, hF.eq]
  let incl : M.highest μ →ₗ[K] V := Submodule.inclusion inf_le_left
  let proj : V →ₗ[K] M.highest μ :=
    (V.subtype - V.subtype ∘ₗ f ∘ₗ (G : V' →ₗ[K] V') ∘ₗ e).codRestrict _ fun x =>
      (mem_highest _).2 ⟨Submodule.sub_mem _ x.2 (f (G (e x))).2, by
        change M.raise *ᵥ (x.1 - (f (G (e x))).1) = 0
        rw [mulVec_sub]
        exact sub_eq_zero.2 (congrArg Subtype.val (hG (e x))).symm⟩
  have hdec : T = T ∘ₗ incl ∘ₗ proj + T ∘ₗ f ∘ₗ (G : V' →ₗ[K] V') ∘ₗ e := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ← map_add]
    exact congrArg T (Subtype.ext (sub_add_cancel _ _).symm)
  have h1 : LinearMap.trace K _ (T ∘ₗ incl ∘ₗ proj) = LinearMap.trace K _ TH := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    congr 1
    refine LinearMap.ext fun h => Subtype.ext ?_
    change X *ᵥ h.1 - (f (G (e (T (incl h))))).1 = X *ᵥ h.1
    have h0 : e (T (incl h)) = 0 := Subtype.ext
      ((mem_highest _).1 (mulVec_mem_highest hX hE h.2)).2
    simp [h0]
  have h2 : LinearMap.trace K _ (T ∘ₗ f ∘ₗ (G : V' →ₗ[K] V') ∘ₗ e) =
      LinearMap.trace K _ T' := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    congr 1
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← hfT, hG']
  rw [← trace_restrict_weightVectors hX, ← trace_restrict_weightVectors hX, sub_eq_iff_eq_add]
  change LinearMap.trace K V T = LinearMap.trace K _ TH + LinearMap.trace K _ T'
  rw [← h1, ← h2, ← map_add, ← hdec]

end WeightModule

end Canon.QHolonomicity

end
