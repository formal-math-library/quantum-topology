/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KhovanovRozansky.IsotopyCalculus
import Canon.Lemmas.Knot.Cobordism.Straightening
import Canon.Topology.Knot.Khovanov.Cobordism

/-!
# The unit bivectors of a parametrized surface

A surface of the four-space with parametrizations on which a pair of forms is positive has a
continuous field of unit bivectors that span its tangent planes and on which the pair of forms is
positive.  The same holds for a part of the surface with boundary and corners.

## Main definitions

* `FurtherTheorems.TangleMovieBall.orientation`: the field of bivectors, as an orientation.

## Main results

* `FurtherTheorems.TangleMovieBall.exists_tangentBivector_eq`: its value in terms of any positive pair
  of tangent vectors.
-/

open Set Filter Topology Knot KhovanovRozansky.IsotopyCalculus
open scoped ContDiff

namespace FurtherTheorems.TangleMovieBall

/-- The exterior product of two vectors of the four-space, as a matrix. -/
def bivector (u v : ((ℝ × ℝ) × ℝ) × ℝ) : Fin 4 → Fin 4 → ℝ := fun i j =>
  coords u i * coords v j - coords u j * coords v i

/-- The square of the length of a matrix. -/
def size (A : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem wedge_eq_sum (ab : ((((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ) × ((((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ))
    (u v : ((ℝ × ℝ) × ℝ) × ℝ) :
    wedge ab u v = ∑ i, ∑ j, ab.1 (basis i) * ab.2 (basis j) * bivector u v i j := by
  have h : ∀ (f : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ) w, f w = ∑ i, coords w i * f (basis i) := by
    intro f w
    conv_lhs => rw [eq_sum_coords_smul_basis w]
    simp [map_sum]
  rw [wedge, h ab.1 u, h ab.2 v, h ab.1 v, h ab.2 u]
  simp only [Fin.sum_univ_four, bivector]
  ring

theorem size_pos {ab : ((((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ) × ((((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ)}
    {u v : ((ℝ × ℝ) × ℝ) × ℝ} (h : 0 < wedge ab u v) : 0 < size (bivector u v) := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    fun h0 => h.ne' ?_
  have h1 : ∀ i j, bivector u v i j = 0 := fun i j => by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      sq_nonneg (bivector u v i j)).1 h0.symm i (Finset.mem_univ i)
    exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h2 j
      (Finset.mem_univ j))
  rw [wedge_eq_sum]
  simp [h1]

theorem bivector_comb (u v : ((ℝ × ℝ) × ℝ) × ℝ) (a b c d : ℝ) :
    bivector (a • u + c • v) (b • u + d • v) = (a * d - b * c) • bivector u v := by
  funext i j
  simp only [bivector, coords_add, coords_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The exterior product of two vectors, scaled to the length of that of two orthogonal unit
vectors. -/
noncomputable def unitBivector (u v : ((ℝ × ℝ) × ℝ) × ℝ) : Fin 4 → Fin 4 → ℝ :=
  √(2 / size (bivector u v)) • bivector u v

theorem size_smul (r : ℝ) (A : Fin 4 → Fin 4 → ℝ) : size (r • A) = r ^ 2 * size A := by
  simp [size, Finset.mul_sum, mul_pow]

theorem unitBivector_comb (u v : ((ℝ × ℝ) × ℝ) × ℝ) {a b c d : ℝ} (h : 0 < a * d - b * c) :
    unitBivector (a • u + c • v) (b • u + d • v) = unitBivector u v := by
  rw [unitBivector, bivector_comb, size_smul, smul_smul, unitBivector]
  congr 1
  have h1 : 2 / ((a * d - b * c) ^ 2 * size (bivector u v)) =
      ((a * d - b * c)⁻¹) ^ 2 * (2 / size (bivector u v)) := by
    field_simp
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 h.le)]
  field_simp

theorem continuous_bivector :
    Continuous fun x : (((ℝ × ℝ) × ℝ) × ℝ) × (((ℝ × ℝ) × ℝ) × ℝ) => bivector x.1 x.2 := by
  have h : ∀ i, Continuous fun v : ((ℝ × ℝ) × ℝ) × ℝ => coords v i := by
    intro i
    fin_cases i <;> simp only [coords] <;> fun_prop
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (((h i).comp continuous_fst).mul ((h j).comp continuous_snd)).sub
    (((h j).comp continuous_fst).mul ((h i).comp continuous_snd))

theorem continuous_size : Continuous size :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp (continuous_apply i)).pow 2

theorem continuousAt_unitBivector {u v : ((ℝ × ℝ) × ℝ) × ℝ} (h : size (bivector u v) ≠ 0) :
    ContinuousAt (fun x : (((ℝ × ℝ) × ℝ) × ℝ) × (((ℝ × ℝ) × ℝ) × ℝ) => unitBivector x.1 x.2)
      (u, v) := by
  have h1 : ContinuousAt (fun A => √(2 / size A) • A) (bivector u v) :=
    (continuousAt_const.div continuous_size.continuousAt h).sqrt.smul continuousAt_id
  exact ContinuousAt.comp (g := fun A => √(2 / size A) • A)
    (f := fun x : (((ℝ × ℝ) × ℝ) × ℝ) × (((ℝ × ℝ) × ℝ) × ℝ) => bivector x.1 x.2) h1
    continuous_bivector.continuousAt

section Orientation

variable {M C : Set (((ℝ × ℝ) × ℝ) × ℝ)}
  {c : ((ℝ × ℝ) × ℝ) × ℝ → ((((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ) × ((((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ)}
  {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ((ℝ × ℝ) × ℝ) × ℝ} {q : ℝ × ℝ}

/-- The unit bivector of the partial derivatives of a parametrization. -/
noncomputable def chartBivector (φ : ℝ × ℝ → ((ℝ × ℝ) × ℝ) × ℝ) (q : ℝ × ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  unitBivector (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1))

open Classical in
variable (M c) in
/-- The unit bivector of the tangent plane of `M` at `p` on which the pair of forms is positive. -/
noncomputable def tangentBivector (p : ((ℝ × ℝ) × ℝ) × ℝ) : Fin 4 → Fin 4 → ℝ :=
  if h : ∃ x : Set (ℝ × ℝ) × (ℝ × ℝ → ((ℝ × ℝ) × ℝ) × ℝ) × (ℝ × ℝ),
      IsPositiveChart M c x.1 x.2.1 ∧ x.2.2 ∈ x.1 ∧ x.2.1 x.2.2 = p then
    chartBivector h.choose.2.1 h.choose.2.2
  else 0

theorem tangentBivector_eq (hφ : IsPositiveChart M c V φ) (hq : q ∈ V) :
    tangentBivector M c (φ q) = chartBivector φ q := by
  have h : ∃ x : Set (ℝ × ℝ) × (ℝ × ℝ → ((ℝ × ℝ) × ℝ) × ℝ) × (ℝ × ℝ),
      IsPositiveChart M c x.1 x.2.1 ∧ x.2.2 ∈ x.1 ∧ x.2.1 x.2.2 = φ q := ⟨(V, φ, q), hφ, hq, rfl⟩
  rw [tangentBivector, dif_pos h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  obtain ⟨a, b, c', d, hd, e1, e2⟩ := h1.exists_fderiv_eq hφ h2 hq h3
  rw [chartBivector, e1, e2, unitBivector_comb _ _ hd, chartBivector]

theorem continuousOn_tangentBivector
    (hM : ∀ p ∈ M, ∃ V φ, IsPositiveChart M c V φ ∧ p ∈ φ '' V) :
    ContinuousOn (tangentBivector M c) M := by
  intro p hp
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := hM p hp
  obtain ⟨Γ, hqs, hΓ, -, -, hmem⟩ := hφ.exists_straightening (by simp) hq
  have hq' : (Γ (φ q)).1 = q := hφ.injOn (hmem _ hqs hp).1 hq (hmem _ hqs hp).2
  have hc : ContinuousWithinAt (fun x => chartBivector φ (Γ x).1) M (φ q) := by
    have h1 : ContinuousAt (fun x => (Γ x).1) (φ q) :=
      continuous_fst.continuousAt.comp (hΓ.continuousOn.continuousAt (Γ.open_source.mem_nhds hqs))
    have h2 : ContinuousAt (fderiv ℝ φ) (Γ (φ q)).1 := by
      rw [hq']
      exact (hφ.contDiffOn.continuousOn_fderiv_of_isOpen hφ.isOpen (by simp)).continuousAt
        (hφ.isOpen.mem_nhds hq)
    have h3 : ContinuousAt (fun x => fderiv ℝ φ (Γ x).1) (φ q) :=
      ContinuousAt.comp (g := fderiv ℝ φ) (f := fun x => (Γ x).1) h2 h1
    have h4 : ContinuousAt (fun x => (fderiv ℝ φ (Γ x).1 (1, 0), fderiv ℝ φ (Γ x).1 (0, 1)))
        (φ q) := (h3.clm_apply continuousAt_const).prodMk (h3.clm_apply continuousAt_const)
    refine (ContinuousAt.comp (f := fun x => (fderiv ℝ φ (Γ x).1 (1, 0),
      fderiv ℝ φ (Γ x).1 (0, 1))) (continuousAt_unitBivector ?_) h4).continuousWithinAt
    rw [hq']
    exact (size_pos (hφ.wedge_pos hq)).ne'
  refine hc.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Γ.open_source.mem_nhds hqs)]
      with x hx hxs
    obtain ⟨h1, h2⟩ := hmem x hxs hx
    rw [← tangentBivector_eq hφ h1, h2]
  · rw [hq', tangentBivector_eq hφ hq]

theorem size_chartBivector (hφ : IsPositiveChart M c V φ) (hq : q ∈ V) :
    size (chartBivector φ q) = 2 := by
  have h := size_pos (hφ.wedge_pos hq)
  rw [chartBivector, unitBivector, size_smul, Real.sq_sqrt (by positivity)]
  field_simp

/-- The tangent plane of a part of the surface that has two independent tangent vectors. -/
theorem span_tangentConeAt_eq (hφ : IsPositiveChart M c V φ) (hq : q ∈ V) (hCM : C ⊆ M)
    {u v : ((ℝ × ℝ) × ℝ) × ℝ} (hu : u ∈ tangentConeAt ℝ C (φ q)) (hv : v ∈ tangentConeAt ℝ C (φ q))
    (huv : LinearIndependent ℝ ![u, v]) : Submodule.span ℝ (tangentConeAt ℝ C (φ q)) =
      Submodule.span ℝ {fderiv ℝ φ q (1, 0), fderiv ℝ φ q (0, 1)} := by
  have h1 : LinearMap.range (fderiv ℝ φ q : ℝ × ℝ →ₗ[ℝ] ((ℝ × ℝ) × ℝ) × ℝ) =
      Submodule.span ℝ {fderiv ℝ φ q (1, 0), fderiv ℝ φ q (0, 1)} := by
    ext w
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨x, y, (continuousLinearMap_apply_prodMk _ x y).symm⟩
    · rintro ⟨x, y, rfl⟩
      exact ⟨(x, y), continuousLinearMap_apply_prodMk _ x y⟩
  rw [← h1]
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 fun w hw => ?_) ?_
  · obtain ⟨z, hz⟩ := hφ.tangentConeAt_subset_range (by simp) hq (tangentConeAt_mono hCM hw)
    exact ⟨z, hz⟩
  · have h2 : Module.finrank ℝ (Submodule.span ℝ (range ![u, v])) = 2 := by
      simpa using finrank_span_eq_card huv
    refine (LinearMap.finrank_range_le _).trans ((by simp : Module.finrank ℝ (ℝ × ℝ) ≤ 2).trans
      (h2.symm.le.trans (Submodule.finrank_mono (Submodule.span_mono ?_))))
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty]
    simp [insert_subset_iff, hu, hv]

/-- A pair of tangent vectors on which the pair of forms is positive spans the same bivector, up to
a positive factor. -/
theorem exists_tangentBivector_eq (hφ : IsPositiveChart M c V φ) (hq : q ∈ V)
    {u v : ((ℝ × ℝ) × ℝ) × ℝ} (hu : u ∈ tangentConeAt ℝ M (φ q)) (hv : v ∈ tangentConeAt ℝ M (φ q))
    (h : 0 < wedge (c (φ q)) u v) :
    ∃ r : ℝ, 0 < r ∧ tangentBivector M c (φ q) = r • bivector u v := by
  obtain ⟨⟨a, c'⟩, rfl⟩ := hφ.tangentConeAt_subset_range (by simp) hq hu
  obtain ⟨⟨b, d⟩, rfl⟩ := hφ.tangentConeAt_subset_range (by simp) hq hv
  have hs := size_pos (hφ.wedge_pos hq)
  have hw := hφ.wedge_pos hq
  rw [continuousLinearMap_apply_prodMk _ a c', continuousLinearMap_apply_prodMk _ b d] at h ⊢
  have hd : 0 < a * d - b * c' := by
    refine pos_of_mul_pos_left (b := wedge (c (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)))
      ?_ hw.le
    refine h.trans_eq ?_
    simp only [wedge, map_add, map_smul, smul_eq_mul]
    ring
  rw [tangentBivector_eq hφ hq, chartBivector, unitBivector, bivector_comb]
  refine ⟨√(2 / size (bivector (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)))) / (a * d - b * c'),
    div_pos (Real.sqrt_pos.2 (by positivity)) hd, ?_⟩
  rw [smul_smul, div_mul_cancel₀ _ hd.ne']

/-- A tangent vector is a combination of any two independent ones. -/
theorem exists_eq_smul_add_smul (hφ : IsPositiveChart M c V φ) (hq : q ∈ V)
    {u v w : ((ℝ × ℝ) × ℝ) × ℝ} (hu : u ∈ tangentConeAt ℝ M (φ q))
    (hv : v ∈ tangentConeAt ℝ M (φ q)) (huv : LinearIndependent ℝ ![u, v])
    (hw : w ∈ tangentConeAt ℝ M (φ q)) : ∃ x y : ℝ, x • u + y • v = w := by
  have h1 : Submodule.span ℝ {u, v} = Submodule.span ℝ (tangentConeAt ℝ M (φ q)) := by
    refine Submodule.eq_of_le_of_finrank_le
      (Submodule.span_mono (by simp [insert_subset_iff, hu, hv])) ?_
    have h2 : Module.finrank ℝ (Submodule.span ℝ (range ![u, v])) = 2 := by
      simpa using finrank_span_eq_card huv
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
      singleton_union] at h2
    rw [h2, span_tangentConeAt_eq hφ hq subset_rfl hu hv huv]
    exact (finrank_span_le_card _).trans (by
      classical
      rw [toFinset_insert, toFinset_singleton]
      exact Finset.card_le_two)
  exact Submodule.mem_span_pair.1 (h1 ▸ Submodule.subset_span hw)

/-- The scalar products with the partial derivatives of a parametrization. -/
noncomputable def normalMap (u v : ((ℝ × ℝ) × ℝ) × ℝ) : (((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => (∑ i, coords w i * coords u i, ∑ i, coords w i * coords v i)
      map_add' := fun w w' => by simp [coords_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w => by simp [coords_smul, Finset.mul_sum, mul_assoc] }

theorem coords_eq_zero {w : ((ℝ × ℝ) × ℝ) × ℝ} (h : ∑ i, coords w i * coords w i = 0) : w = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (coords w i)).1 h
  rw [eq_sum_coords_smul_basis w]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [mul_self_eq_zero.1 (h1 i hi), zero_smul]

/-- Near a point of the surface, two of its points are equal if the difference is orthogonal to the
tangent plane at this point. -/
theorem eventually_eq (hφ : IsPositiveChart M c V φ) (hq : q ∈ V) :
    ∀ᶠ x : (((ℝ × ℝ) × ℝ) × ℝ) × (((ℝ × ℝ) × ℝ) × ℝ) in 𝓝 (φ q, φ q), x.1 ∈ M → x.2 ∈ M →
      normalMap (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) (x.1 - x.2) = 0 → x.1 = x.2 := by
  set u := fderiv ℝ φ q (1, 0) with hu
  set v := fderiv ℝ φ q (0, 1) with hv
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (normalMap u v).comp (fderiv ℝ φ q)
  have hA : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ h
    refine hφ.injective_fderiv hq ((coords_eq_zero ?_).trans (map_zero _).symm)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 : fderiv ℝ φ q (x, y) = x • u + y • v := continuousLinearMap_apply_prodMk _ x y
    have h1' : ∑ i, coords (fderiv ℝ φ q (x, y)) i * coords u i = 0 := h1
    have h2' : ∑ i, coords (fderiv ℝ φ q (x, y)) i * coords v i = 0 := h2
    have h4 : ∑ i, coords (fderiv ℝ φ q (x, y)) i * coords (fderiv ℝ φ q (x, y)) i =
        x * ∑ i, coords (fderiv ℝ φ q (x, y)) i * coords u i +
          y * ∑ i, coords (fderiv ℝ φ q (x, y)) i * coords v i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [h3, coords_add, coords_smul, coords_smul]
      rw [h3, coords_add, coords_smul, coords_smul]
      ring
    rw [h4, h1', h2', mul_zero, mul_zero, add_zero]
  let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hA).toContinuousLinearEquiv
  have hd : HasFDerivAt (fun z => normalMap u v (φ z)) (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) q :=
    (normalMap u v).hasFDerivAt.comp q (hφ.differentiableAt hq).hasFDerivAt
  obtain ⟨Γ, hqs, hsub, hΓ, -, -⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hφ.isOpen hq
    ((normalMap u v).contDiff.comp_contDiffOn hφ.contDiffOn) hd
  obtain ⟨U, hU, hUeq⟩ := hφ.exists_isOpen_image hsub Γ.open_source
  have hqU : φ q ∈ U := by
    have : φ q ∈ φ '' Γ.source := ⟨q, hqs, rfl⟩
    rw [hUeq] at this
    exact this.2
  filter_upwards [prod_mem_nhds (hU.mem_nhds hqU) (hU.mem_nhds hqU)] with x hx h1 h2 h
  obtain ⟨z, hz, hzx⟩ : x.1 ∈ φ '' Γ.source := hUeq ▸ ⟨h1, hx.1⟩
  obtain ⟨z', hz', hzx'⟩ : x.2 ∈ φ '' Γ.source := hUeq ▸ ⟨h2, hx.2⟩
  rw [map_sub, sub_eq_zero, ← hzx, ← hzx'] at h
  rw [← hzx, ← hzx', Γ.injOn hz hz' ((hΓ z).trans (h.trans (hΓ z').symm))]

theorem normalMap_eq_zero (hφ : IsPositiveChart M c V φ) (hq : q ∈ V) {x y : ((ℝ × ℝ) × ℝ) × ℝ}
    (h : ∀ j, ∑ i, (coords x i - coords y i) * chartBivector φ q i j = 0) :
    normalMap (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) (x - y) = 0 := by
  have hs := size_pos (hφ.wedge_pos hq)
  have hi := hφ.injective_fderiv hq
  obtain ⟨r, hr0, hr⟩ : ∃ r > 0, chartBivector φ q =
      r • bivector (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) :=
    ⟨_, Real.sqrt_pos.2 (by positivity), rfl⟩
  have hA := fun s t => continuousLinearMap_apply_prodMk (fderiv ℝ φ q) s t
  have hc : ∀ i, coords (x - y) i = coords x i - coords y i := by
    intro i
    fin_cases i <;> rfl
  set u := fderiv ℝ φ q (1, 0)
  set v := fderiv ℝ φ q (0, 1)
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, coords (x - y) i * coords u i := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ i, coords (x - y) i * coords v i := ⟨_, rfl⟩
  have h1 : ∀ j, coords (-t • u + s • v) j = 0 := by
    intro j
    have h2 : r * (s * coords v j - t * coords u j) = 0 := by
      rw [← h j, hr, hs, ht, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc]
      simp only [bivector, Pi.smul_apply, smul_eq_mul]
      ring
    rw [coords_add, coords_smul, coords_smul]
    linarith [(mul_eq_zero.1 h2).resolve_left hr0.ne']
  have h2 : (-t, s) = (0 : ℝ × ℝ) := hi ((hA _ _).trans ((coords_eq_zero (Finset.sum_eq_zero
    fun i _ => by rw [h1, mul_zero])).trans (map_zero _).symm))
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
  exact Prod.ext (hs.symm.trans h4) (ht.symm.trans (neg_eq_zero.1 h3))

variable (c) in
/-- The orientation of a part `C` of a surface `M` by the unit bivectors on which the pair of forms
is positive.  The part has two independent tangent vectors at every point. -/
noncomputable def orientation (hM : ∀ p ∈ M, ∃ V φ, IsPositiveChart M c V φ ∧ p ∈ φ '' V)
    (hCM : C ⊆ M) (hC : ∀ p ∈ C, ∃ u ∈ tangentConeAt ℝ C p, ∃ v ∈ tangentConeAt ℝ C p,
      LinearIndependent ℝ ![u, v]) : Khovanov.SurfaceOrientation C where
  toFun p := tangentBivector M c p
  continuous_toFun := (continuousOn_tangentBivector hM).comp_continuous continuous_subtype_val
    fun p => hCM p.2
  exists_frame p := by
    obtain ⟨p, hp⟩ := p
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := hM p (hCM hp)
    obtain ⟨u, hu, v, hv, huv⟩ := hC _ hp
    have hs := size_pos (hφ.wedge_pos hq)
    set r := √(2 / size (bivector (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)))) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    refine ⟨r • fderiv ℝ φ q (1, 0), fderiv ℝ φ q (0, 1), ?_, ?_, ?_⟩
    · rw [span_tangentConeAt_eq hφ hq hCM hu hv huv, Submodule.span_insert,
        Submodule.span_singleton_smul_eq hr0.ne'.isUnit, ← Submodule.span_insert]
    · rw [tangentBivector_eq hφ hq, chartBivector, unitBivector]
      have h1 := bivector_comb (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) r 0 0 1
      rw [zero_smul, zero_smul, add_zero, zero_add, one_smul, mul_one, zero_mul, sub_zero] at h1
      exact h1.symm
    · rw [tangentBivector_eq hφ hq]
      exact size_chartBivector hφ hq
  locally_graph p := by
    obtain ⟨p, hp⟩ := p
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := hM p (hCM hp)
    have hs := size_pos (hφ.wedge_pos hq)
    have hc : Continuous fun x : C × C => (x.1.1, x.2.1) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (eventually_eq hφ hq)] with x hx h
    exact Subtype.ext (hx (hCM x.1.2) (hCM x.2.2) (normalMap_eq_zero hφ hq fun j => by
      rw [← tangentBivector_eq hφ hq]
      exact h j))

end Orientation

end FurtherTheorems.TangleMovieBall
