/-
Symmetric operators with compact resolvent, given as maps from their domain.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Banach
import Canon.Lemmas.SpectralFlow.Flow

/-!
# Symmetric operators with compact resolvent

An unbounded self-adjoint operator with compact resolvent on a real Hilbert space `𝓗` is handled
here through its domain with the graph norm: a Banach space `X`, the inclusion `j : X → 𝓗` and
the operator `T : X → 𝓗`, both bounded.  The structure `SpectralFlow.CompactResolvent j T` asks
that `j` be compact and injective, that `T` be symmetric and that `T - c j` be bijective for
some real `c`.  By the Fredholm alternative it is then bijective for every `c` which is not an
eigenvalue, the eigenvalues have finite multiplicity and only finitely many of them lie in a
bounded window, and all this survives the addition of a compact symmetric operator.

## Main results

* `SpectralFlow.CompactResolvent.bijective_of_injective`: the Fredholm alternative.
* `SpectralFlow.CompactResolvent.exists_norm_le`: the a priori inequality.
* `SpectralFlow.CompactResolvent.exists_norm_apply_le`: a compact symmetric operator has
  relative bound zero.
* `SpectralFlow.CompactResolvent.finite_eigenvalues`: windows hold finitely many eigenvalues.
* `SpectralFlow.CompactResolvent.add`: stability under compact symmetric perturbations.
-/

open Module Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The operator `T` on the domain `X`, included by `j`, is symmetric, its domain is compactly
included and some real shift of it is bijective: it is self-adjoint with compact resolvent. -/
structure CompactResolvent (j T : X →L[ℝ] 𝓗) : Prop where
  /-- The inclusion of the domain is compact. -/
  isCompactOperator : IsCompactOperator j
  /-- The inclusion of the domain is injective. -/
  injective : Function.Injective j
  /-- The operator is symmetric. -/
  symm : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫
  /-- Some shift of the operator is bijective. -/
  exists_bijective : ∃ c : ℝ, Function.Bijective (T - c • j)

namespace CompactResolvent

variable [CompleteSpace X] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}

/-- A bijective bounded operator between Banach spaces as a continuous linear equivalence. -/
def equivOfBijective {A : X →L[ℝ] 𝓗} (hA : Function.Bijective A) : X ≃L[ℝ] 𝓗 :=
  ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hA.1)
    (LinearMap.range_eq_top.mpr hA.2)

/-- The equivalence of a bijective operator is the operator. -/
@[simp]
theorem equivOfBijective_apply {A : X →L[ℝ] 𝓗} (hA : Function.Bijective A) (a : X) :
    equivOfBijective hA a = A a :=
  rfl

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- Symmetry of the shifted operators. -/
theorem symm_sub_smul (h : CompactResolvent j T) (c : ℝ) (a b : X) :
    ⟪(T - c • j) a, j b⟫ = ⟪j a, (T - c • j) b⟫ := by
  simp only [_root_.sub_apply, _root_.smul_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, h.symm a b]

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The range of the inclusion has no non-zero vector orthogonal to it. -/
theorem eq_zero_of_forall_inner_incl (h : CompactResolvent j T) {y : 𝓗}
    (hy : ∀ b, ⟪y, j b⟫ = 0) : y = 0 := by
  obtain ⟨c, hc⟩ := h.exists_bijective
  obtain ⟨a, rfl⟩ := hc.2 y
  have h0 : j a = 0 := by
    refine ext_inner_right ℝ fun w => ?_
    obtain ⟨b, rfl⟩ := hc.2 w
    rw [inner_zero_left, ← h.symm_sub_smul]
    exact hy b
  rw [h.injective (h0.trans (map_zero j).symm), map_zero]

/-- The a priori inequality `‖a‖ ≤ C (‖T a‖ + ‖j a‖)`. -/
theorem exists_norm_le (h : CompactResolvent j T) :
    ∃ C, 0 ≤ C ∧ ∀ a, ‖a‖ ≤ C * (‖T a‖ + ‖j a‖) := by
  obtain ⟨c, hc⟩ := h.exists_bijective
  set e := equivOfBijective hc
  refine ⟨‖(e.symm : 𝓗 →L[ℝ] X)‖ * (1 + |c|), by positivity, fun a => ?_⟩
  calc ‖a‖ = ‖(e.symm : 𝓗 →L[ℝ] X) (e a)‖ := by simp
    _ ≤ ‖(e.symm : 𝓗 →L[ℝ] X)‖ * ‖e a‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(e.symm : 𝓗 →L[ℝ] X)‖ * ((1 + |c|) * (‖T a‖ + ‖j a‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h1 : ‖e a‖ ≤ ‖T a‖ + |c| * ‖j a‖ := by
          simp only [e, equivOfBijective_apply, _root_.sub_apply, _root_.smul_apply]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
        nlinarith [norm_nonneg (T a), norm_nonneg (j a), abs_nonneg c]
    _ = _ := by ring

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The compression `j ∘ (T - c j)⁻¹` of the inverse is compact. -/
theorem isCompactOperator_comp_symm (h : CompactResolvent j T) (e : X ≃L[ℝ] 𝓗) :
    IsCompactOperator (j ∘L (e.symm : 𝓗 →L[ℝ] X)) :=
  h.isCompactOperator.comp_clm (e.symm : 𝓗 →L[ℝ] X)

omit [InnerProductSpace ℝ 𝓗] [CompleteSpace X] in
/-- Fredholm alternative: an injective compact perturbation of a bijection is bijective. -/
theorem bijective_add_of_isCompactOperator {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (e : X ≃L[ℝ] Y) {K : X →L[ℝ] Y} (hK : IsCompactOperator K)
    (hinj : Function.Injective ((e : X →L[ℝ] Y) + K)) :
    Function.Bijective ((e : X →L[ℝ] Y) + K) := by
  refine ⟨hinj, ?_⟩
  set S : Y →L[ℝ] Y := K ∘L (e.symm : Y →L[ℝ] X) with hS
  have hS' : IsCompactOperator S := hK.comp_clm (e.symm : Y →L[ℝ] X)
  have hne : ¬ End.HasEigenvalue (S : End ℝ Y) (-1) := by
    intro hev
    obtain ⟨w, hw, hw0⟩ := hev.exists_hasEigenvector
    rw [End.mem_eigenspace_iff] at hw
    have : ((e : X →L[ℝ] Y) + K) (e.symm w) = 0 := by
      simp only [hS, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, neg_smul, one_smul] at hw
      simp [hw]
    exact hw0 (by simpa using hinj (this.trans (map_zero _).symm))
  have hres := (hS'.hasEigenvalue_or_mem_resolventSet (by norm_num : (-1 : ℝ) ≠ 0)).resolve_left hne
  rw [spectrum.mem_resolventSet_iff, ← IsUnit.neg_iff,
    ContinuousLinearMap.isUnit_iff_bijective] at hres
  intro w
  obtain ⟨v, hv⟩ := hres.2 w
  refine ⟨e.symm v, ?_⟩
  rw [← hv]
  simp [hS, Algebra.algebraMap_eq_smul_one, add_comm]

/-- **Fredholm alternative**: a shift of the operator is bijective once it is injective. -/
theorem bijective_of_injective (h : CompactResolvent j T) {c : ℝ}
    (hc : Function.Injective (T - c • j)) : Function.Bijective (T - c • j) := by
  obtain ⟨c₀, hc₀⟩ := h.exists_bijective
  have heq : T - c • j = (equivOfBijective hc₀ : X →L[ℝ] 𝓗) + (c₀ - c) • j := by
    ext a
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.add_apply, ContinuousLinearEquiv.coe_coe,
      equivOfBijective_apply, sub_smul]
    abel
  rw [heq] at hc ⊢
  exact bijective_add_of_isCompactOperator _ (h.isCompactOperator.smul (c₀ - c)) hc

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- A compact symmetric operator has relative bound zero. -/
theorem exists_norm_apply_le (h : CompactResolvent j T) {K : X →L[ℝ] 𝓗} (hK : IsCompactOperator K)
    (hKs : ∀ a b, ⟪K a, j b⟫ = ⟪j a, K b⟫) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ a, ‖K a‖ ≤ ε * ‖a‖ + C * ‖j a‖ := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ a : X, ‖a‖ = 1 ∧ ε + n * ‖j a‖ < ‖K a‖ := by
    intro n
    obtain ⟨a, ha⟩ := hcon n n.cast_nonneg
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    refine ⟨‖a‖⁻¹ • a, norm_smul_inv_norm ha0, ?_⟩
    have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    rw [map_smul, map_smul, norm_smul, norm_smul, norm_inv, norm_norm]
    field_simp
    linarith
  choose u hu hlt using hseq
  obtain ⟨S, hS, hS'⟩ := hK.image_closedBall_subset_compact 1
  obtain ⟨y, -, φ, hφ, hy⟩ := hS.tendsto_subseq (x := fun n => K (u n))
    fun n => hS' ⟨u n, by simp [hu n], rfl⟩
  have hjb : ∀ n : ℕ, (n : ℝ) * ‖j (u n)‖ ≤ ‖K‖ := fun n => by
    have h1 := K.le_opNorm (u n)
    rw [hu n, mul_one] at h1
    linarith [hlt n]
  have hj : Tendsto (fun n => j (u n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat ‖K‖)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀' (by exact_mod_cast hn)]
    exact hjb n
  have hy0 : y = 0 := h.eq_zero_of_forall_inner_incl fun b => by
    refine tendsto_nhds_unique (hy.inner (𝕜 := ℝ) (tendsto_const_nhds (x := j b))) ?_
    simp only [Function.comp_def, hKs]
    have h0 := ((hj.comp hφ.tendsto_atTop).inner (𝕜 := ℝ) (tendsto_const_nhds (x := K b)))
    rw [inner_zero_left] at h0
    exact h0
  have hn := hy.norm
  rw [hy0, norm_zero] at hn
  have : ε ≤ 0 := ge_of_tendsto hn (Eventually.of_forall fun n => by
    have h1 := hlt (φ n)
    have h2 : 0 ≤ (φ n : ℝ) * ‖j (u (φ n))‖ := by positivity
    simp only [Function.comp_apply]
    linarith)
  linarith

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- Eigenvectors of a symmetric operator for different eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_apply_eq_smul (hsymm : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫) {a b : X}
    {μ ν : ℝ} (ha : T a = μ • j a) (hb : T b = ν • j b) (hne : μ ≠ ν) : ⟪j a, j b⟫ = 0 := by
  have h := hsymm a b
  rw [ha, hb, real_inner_smul_left, real_inner_smul_right] at h
  by_contra h0
  exact hne (mul_right_cancel₀ h0 h)

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- Under the a priori inequality and compact inclusion, a symmetric operator has only finitely
many eigenvalues in a bounded window. -/
theorem finite_setOf_eigenvalue (hj : IsCompactOperator j) (hinj : Function.Injective j)
    (hsymm : ∀ a b, ⟪T a, j b⟫ = ⟪j a, T b⟫) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ a, ‖a‖ ≤ C * (‖T a‖ + ‖j a‖)) (x y : ℝ) :
    {μ : ℝ | μ ∈ Set.Icc x y ∧ ∃ a, a ≠ 0 ∧ T a = μ • j a}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  set f := hinf.natEmbedding
  have hdata : ∀ n, ∃ a, ‖j a‖ = 1 ∧ T a = (f n : ℝ) • j a := fun n => by
    obtain ⟨-, a, ha0, ha⟩ := (f n).2
    have hja : j a ≠ 0 := fun h0 => ha0 (hinj (h0.trans (map_zero j).symm))
    refine ⟨‖j a‖⁻¹ • a, ?_, ?_⟩
    · rw [map_smul]
      exact norm_smul_inv_norm hja
    · rw [map_smul, map_smul, ha, smul_comm]
  choose a ha1 ha using hdata
  have hb : ∀ n, ‖a n‖ ≤ C * (max |x| |y| + 1) := fun n => by
    refine (hC (a n)).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [ha n, norm_smul, ha1 n, mul_one, Real.norm_eq_abs]
    have := (f n).2.1
    gcongr
    exact abs_le_max_abs_abs this.1 this.2
  obtain ⟨S, hS, hS'⟩ := hj.image_closedBall_subset_compact (C * (max |x| |y| + 1))
  obtain ⟨w, -, φ, hφ, hw⟩ := hS.tendsto_subseq (x := fun n => j (a n))
    fun n => hS' ⟨a n, by simpa using hb n, rfl⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hw.cauchySeq 1 one_pos
  have h1 := hN (N + 1) N.le_succ
  have hne : (f (φ (N + 1)) : ℝ) ≠ f (φ N) :=
    fun h => N.succ_ne_self (hφ.injective (f.injective (Subtype.ext h)))
  have h2 := inner_eq_zero_of_apply_eq_smul hsymm (ha (φ (N + 1))) (ha (φ N)) hne
  rw [dist_eq_norm, Function.comp_apply, Function.comp_apply] at h1
  have h3 : ‖j (a (φ (N + 1))) - j (a (φ N))‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, h2, ha1, ha1]
    norm_num
  nlinarith [norm_nonneg (j (a (φ (N + 1))) - j (a (φ N)))]

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- A shift which is not an eigenvalue gives an injective operator. -/
theorem injective_sub_smul_iff {c : ℝ} :
    Function.Injective (T - c • j) ↔ ¬ ∃ a, a ≠ 0 ∧ T a = c • j a := by
  rw [injective_iff_map_eq_zero]
  simp only [_root_.sub_apply, _root_.smul_apply, sub_eq_zero]
  exact ⟨fun h ⟨a, ha, he⟩ => ha (h a he), fun h a he => by_contra fun ha => h ⟨a, ha, he⟩⟩

/-- Only finitely many eigenvalues lie in a bounded window. -/
theorem finite_eigenvalues (h : CompactResolvent j T) (x y : ℝ) :
    {μ : ℝ | μ ∈ Set.Icc x y ∧ ¬ Function.Injective (T - μ • j)}.Finite := by
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_le
  refine (finite_setOf_eigenvalue h.isCompactOperator h.injective h.symm hC0 hC x y).subset ?_
  rintro μ ⟨hμ, hinj⟩
  exact ⟨hμ, not_not.mp fun hn => hinj (injective_sub_smul_iff.mpr hn)⟩

/-- A compact symmetric perturbation of a self-adjoint operator with compact resolvent is one. -/
theorem add (h : CompactResolvent j T) {K : X →L[ℝ] 𝓗} (hK : IsCompactOperator K)
    (hKs : ∀ a b, ⟪K a, j b⟫ = ⟪j a, K b⟫) : CompactResolvent j (T + K) := by
  have hs : ∀ a b, ⟪(T + K) a, j b⟫ = ⟪j a, (T + K) b⟫ := fun a b => by
    simp only [_root_.add_apply, inner_add_left, inner_add_right, h.symm, hKs]
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_le
  obtain ⟨D, hD0, hD⟩ := h.exists_norm_apply_le hK hKs (ε := (2 * (C + 1))⁻¹) (by positivity)
  have hC' : ∀ a, ‖a‖ ≤ 2 * C * (1 + D) * (‖(T + K) a‖ + ‖j a‖) := fun a => by
    have h1 : ‖T a‖ ≤ ‖(T + K) a‖ + ‖K a‖ := by
      have := norm_sub_le ((T + K) a) (K a)
      simpa using this
    have h2 : C * ((2 * (C + 1))⁻¹ * ‖a‖) ≤ ‖a‖ / 2 := by
      rw [← mul_assoc, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
      field_simp
      linarith
    nlinarith [hC a, hD a, norm_nonneg ((T + K) a), norm_nonneg (j a), norm_nonneg a,
      mul_nonneg hC0 hD0, mul_le_mul_of_nonneg_left (hD a) hC0,
      mul_le_mul_of_nonneg_left h1 hC0, mul_nonneg (mul_nonneg hC0 hD0) (norm_nonneg ((T + K) a))]
  obtain ⟨c, hc, hcn⟩ := (Set.Icc_infinite (zero_lt_one (α := ℝ))).exists_notMem_finite
    (finite_setOf_eigenvalue h.isCompactOperator h.injective hs (by positivity) hC' 0 1)
  refine ⟨h.isCompactOperator, h.injective, hs, c, ?_⟩
  obtain ⟨c₀, hc₀⟩ := h.exists_bijective
  have hinj : Function.Injective (T + K - c • j) :=
    injective_sub_smul_iff.mpr fun hex => hcn ⟨hc, hex⟩
  have heq : T + K - c • j = (equivOfBijective hc₀ : X →L[ℝ] 𝓗) + (K + (c₀ - c) • j) := by
    ext a
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.add_apply, ContinuousLinearEquiv.coe_coe,
      equivOfBijective_apply, sub_smul]
    abel
  rw [heq] at hinj ⊢
  exact bijective_add_of_isCompactOperator _ (hK.add (h.isCompactOperator.smul (c₀ - c))) hinj

end CompactResolvent

end SpectralFlow
