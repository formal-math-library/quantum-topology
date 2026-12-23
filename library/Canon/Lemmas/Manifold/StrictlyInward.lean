/-
Strictly inward vectors of convex sets and of manifolds with corners.
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Strictly inward vectors

A vector `v` at the point `z` of a convex set `C` of a normed space is *strictly inward* when it
is a positive multiple of `w - z` for an interior point `w` of `C`.  The strictly inward vectors
at `z` form an open convex cone.  For the range of a model with corners they are the vectors
that point from a point of the model into its interior: the velocities, read in a chart, of the
curves that leave the boundary of a manifold with corners transversally.

## Main results

* `Manifold.convex_setOf_exists_smul_sub`, `Manifold.isOpen_setOf_exists_smul_sub`: the strictly
  inward vectors at a point form a convex open set.
* `Manifold.exists_smul_sub_of_hasFDerivWithinAt`: a map of a convex set into a convex set whose
  derivative at a point is surjective carries strictly inward vectors to strictly inward
  vectors.
* `Manifold.exists_smul_sub_fderivWithin_of_rightInverse`: a map of manifolds with corners with
  a right inverse of class `C¹`, read in charts, carries strictly inward vectors to strictly
  inward vectors.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Manifold

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- The open cone over the interior of a convex set, seen from the point `z`, is convex. -/
theorem convex_setOf_exists_smul_sub {C : Set E} (hC : Convex ℝ C) (z : E) :
    Convex ℝ {y : E | ∃ c : ℝ, 0 < c ∧ ∃ w ∈ interior C, y = c • (w - z)} := by
  rintro _ ⟨c₁, hc₁, w₁, hw₁, rfl⟩ _ ⟨c₂, hc₂, w₂, hw₂, rfl⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    exact ⟨c₂, hc₂, w₂, hw₂, by simp⟩
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have ha1 : a = 1 := by linarith
    subst ha1
    exact ⟨c₁, hc₁, w₁, hw₁, by simp⟩
  have hpos : 0 < a * c₁ + b * c₂ := by positivity
  refine ⟨a * c₁ + b * c₂, hpos, (a * c₁ / (a * c₁ + b * c₂)) • w₁ +
    (b * c₂ / (a * c₁ + b * c₂)) • w₂, ?_, ?_⟩
  · refine hC.interior hw₁ hw₂ (by positivity) (by positivity) ?_
    field_simp
  · have h1 : (a * c₁ + b * c₂) * (a * c₁ / (a * c₁ + b * c₂)) = a * c₁ := by field_simp
    have h2 : (a * c₁ + b * c₂) * (b * c₂ / (a * c₁ + b * c₂)) = b * c₂ := by field_simp
    calc a • c₁ • (w₁ - z) + b • c₂ • (w₂ - z)
        = (a * c₁) • w₁ + (b * c₂) • w₂ - (a * c₁ + b * c₂) • z := by module
      _ = ((a * c₁ + b * c₂) * (a * c₁ / (a * c₁ + b * c₂))) • w₁ +
            ((a * c₁ + b * c₂) * (b * c₂ / (a * c₁ + b * c₂))) • w₂ -
            (a * c₁ + b * c₂) • z := by rw [h1, h2]
      _ = _ := by module

/-- The open cone over the interior of a set, seen from the point `z`, is open. -/
theorem isOpen_setOf_exists_smul_sub (C : Set E) (z : E) :
    IsOpen {y : E | ∃ c : ℝ, 0 < c ∧ ∃ w ∈ interior C, y = c • (w - z)} := by
  have h : {y : E | ∃ c : ℝ, 0 < c ∧ ∃ w ∈ interior C, y = c • (w - z)} =
      ⋃ c ∈ Ioi (0 : ℝ), (fun y : E => c⁻¹ • y + z) ⁻¹' interior C := by
    ext y
    constructor
    · rintro ⟨c, hc, w, hw, rfl⟩
      refine mem_iUnion₂.2 ⟨c, hc, ?_⟩
      change c⁻¹ • c • (w - z) + z ∈ interior C
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, sub_add_cancel]
      exact hw
    · intro hy
      obtain ⟨c, hc, hw⟩ := mem_iUnion₂.1 hy
      refine ⟨c, hc, _, hw, ?_⟩
      rw [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]
  rw [h]
  refine isOpen_biUnion fun c _ => isOpen_interior.preimage ?_
  fun_prop

/-- **A map with surjective derivative carries strictly inward vectors to strictly inward
vectors.**  Let `C` and `C'` be convex sets, `C'` with interior points, and let `Θ` map the
points of `C` near `z` into `C'` and have the surjective derivative `A` at `z` within `C`.  If
the vector `v` is a positive multiple of `w - z` for an interior point `w` of `C`, then `A v`
is a positive multiple of `w' - Θ z` for an interior point `w'` of `C'`. -/
theorem exists_smul_sub_of_hasFDerivWithinAt {C : Set E} {C' : Set E'} (hC : Convex ℝ C)
    (hC' : Convex ℝ C') (hne : (interior C').Nonempty) {Θ : E → E'} {A : E →L[ℝ] E'} {z : E}
    (hz : z ∈ C) (hΘ : HasFDerivWithinAt Θ A C z) (hmaps : ∀ᶠ x in 𝓝[C] z, Θ x ∈ C')
    (hA : Function.Surjective A) {v : E}
    (hv : ∃ c : ℝ, 0 < c ∧ ∃ w ∈ interior C, v = c • (w - z)) :
    ∃ c : ℝ, 0 < c ∧ ∃ w ∈ interior C', A v = c • (w - Θ z) := by
  by_contra hu
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_open_point (convex_setOf_exists_smul_sub hC' (Θ z))
    (isOpen_setOf_exists_smul_sub C' (Θ z)) hu
  obtain ⟨w₀, hw₀⟩ := hne
  -- the functional is nonpositive on the cone and nonnegative at `A v`
  have hcone : ∀ w ∈ interior C', ℓ (w - Θ z) ≤ 0 := by
    intro w hw
    by_contra hpos
    push Not at hpos
    have h := hℓ _ ⟨(|ℓ (A v)| + 1) / ℓ (w - Θ z), by positivity, w, hw, rfl⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at h
    linarith [le_abs_self (ℓ (A v))]
  have hAv : 0 ≤ ℓ (A v) := by
    by_contra hneg
    push Not at hneg
    have h0 := hcone w₀ hw₀
    rcases eq_or_lt_of_le h0 with h0 | h0
    · have h := hℓ _ ⟨1, one_pos, w₀, hw₀, rfl⟩
      rw [one_smul, h0] at h
      linarith
    · have h := hℓ _ ⟨ℓ (A v) / (2 * ℓ (w₀ - Θ z)), div_pos_of_neg_of_neg hneg (by linarith),
        w₀, hw₀, rfl⟩
      rw [map_smul, smul_eq_mul] at h
      have hne : ℓ (w₀ - Θ z) ≠ 0 := h0.ne
      have h2 : ℓ (A v) / (2 * ℓ (w₀ - Θ z)) * ℓ (w₀ - Θ z) = ℓ (A v) / 2 := by
        field_simp
      rw [h2] at h
      linarith
  have hC'le : ∀ w ∈ C', ℓ (w - Θ z) ≤ 0 := by
    intro w hw
    have hcl : w ∈ closure (interior C') := by
      rw [hC'.closure_interior_eq_closure_of_nonempty_interior ⟨w₀, hw₀⟩]
      exact subset_closure hw
    have hclosed : IsClosed {w : E' | ℓ (w - Θ z) ≤ 0} :=
      isClosed_le (by fun_prop) continuous_const
    exact hclosed.closure_subset_iff.2 (fun w hw => hcone w hw) hcl
  -- the functional composed with the map has a local maximum at `z`
  have hmax : IsLocalMaxOn (fun x => ℓ (Θ x - Θ z)) C z := by
    filter_upwards [hmaps] with x hx
    simpa using hC'le _ hx
  have hder : HasFDerivWithinAt (fun x => ℓ (Θ x - Θ z)) (ℓ.comp A) C z :=
    ℓ.hasFDerivAt.comp_hasFDerivWithinAt z (hΘ.sub_const (Θ z))
  have hle : ∀ w ∈ C, ℓ (A (w - z)) ≤ 0 := fun w hw =>
    hmax.hasFDerivWithinAt_nonpos hder
      (sub_mem_posTangentConeAt_of_segment_subset (hC.segment_subset hz hw))
  -- at the strictly inward vector the functional vanishes, hence it vanishes on the range
  obtain ⟨c, hc, w, hw, rfl⟩ := hv
  have hw0 : ℓ (A (w - z)) = 0 := by
    have h1 := hle w (interior_subset hw)
    have h2 : 0 ≤ c * ℓ (A (w - z)) := by simpa using hAv
    nlinarith
  have hzero : ∀ d : E, ℓ (A d) = 0 := by
    intro d
    have hev : ∀ᶠ t : ℝ in 𝓝 0, w + t • d ∈ C := by
      have hcont : ContinuousAt (fun t : ℝ => w + t • d) 0 := by fun_prop
      have hmem : interior C ∈ 𝓝 (w + (0 : ℝ) • d) := by
        rw [zero_smul, add_zero]
        exact isOpen_interior.mem_nhds hw
      exact (hcont.eventually_mem hmem).mono fun t ht => interior_subset ht
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have key : ∀ t : ℝ, |t| < ε → t * ℓ (A d) ≤ 0 := by
      intro t ht
      have h1 := hle (w + t • d) (hball (by simpa [Real.dist_eq] using ht))
      have h2 : w + t • d - z = (w - z) + t • d := by abel
      rw [h2, map_add, map_add, hw0, zero_add, map_smul, map_smul, smul_eq_mul] at h1
      exact h1
    have h1 := key (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    have h2 := key (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    nlinarith
  obtain ⟨y, hy⟩ := hA (w₀ - Θ z)
  have h := hℓ _ ⟨1, one_pos, w₀, hw₀, rfl⟩
  rw [one_smul, ← hy, hzero y] at h
  have : ℓ (A (c • (w - z))) = 0 := hzero _
  linarith


variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- **Local diffeomorphisms carry strictly inward vectors to strictly inward vectors.**  Let
the map `Φ` be of class `C¹` at `m`, with a right inverse `Ψ` near `Φ m` which is of class `C¹`
at `Φ m` and sends `Φ m` to `m`.  Read `Φ` in the chart at `y₀` around `m` and the chart at
`x₀` around `Φ m`.  If the vector `v` is a positive multiple of `w - z` for an interior point
`w` of the range of the model and the image `z` of `m` in the chart, then the derivative of `Φ`
in the charts sends `v` to a positive multiple of `w' - z'` for an interior point `w'` of the
range of the model and the image `z'` of `Φ m`. -/
theorem exists_smul_sub_fderivWithin_of_rightInverse {Φ : M → M'} {Ψ : M' → M} {m y₀ : M}
    {x₀ : M'} (hm : m ∈ (chartAt H y₀).source) (hx : Φ m ∈ (chartAt H' x₀).source)
    (hΦ : ContMDiffAt I I' 1 Φ m) (hΨ : ContMDiffAt I' I 1 Ψ (Φ m)) (hΨm : Ψ (Φ m) = m)
    (hinv : ∀ᶠ x in 𝓝 (Φ m), Φ (Ψ x) = x) {v : E}
    (hv : ∃ c : ℝ, 0 < c ∧ ∃ w ∈ interior (range I), v = c • (w - extChartAt I y₀ m)) :
    ∃ c : ℝ, 0 < c ∧ ∃ w ∈ interior (range I'),
      fderivWithin ℝ (extChartAt I' x₀ ∘ Φ ∘ (extChartAt I y₀).symm) (range I)
        (extChartAt I y₀ m) v = c • (w - extChartAt I' x₀ (Φ m)) := by
  set Θ : E → E' := extChartAt I' x₀ ∘ Φ ∘ (extChartAt I y₀).symm with hΘdef
  set Θ' : E' → E := extChartAt I y₀ ∘ Ψ ∘ (extChartAt I' x₀).symm with hΘ'def
  set z₀ : E := extChartAt I y₀ m with hz₀
  set z : E' := extChartAt I' x₀ (Φ m) with hz
  have hm' : m ∈ (extChartAt I y₀).source := by rwa [extChartAt_source]
  have hx' : Φ m ∈ (extChartAt I' x₀).source := by rwa [extChartAt_source]
  have hΘz₀ : Θ z₀ = z := by
    simp only [hΘdef, Function.comp_apply, hz₀, (extChartAt I y₀).left_inv hm', hz]
  have hΘ'z : Θ' z = z₀ := by
    simp only [hΘ'def, Function.comp_apply, hz, (extChartAt I' x₀).left_inv hx', hΨm, hz₀]
  have hΘ : HasFDerivWithinAt Θ (fderivWithin ℝ Θ (range I) z₀) (range I) z₀ :=
    (((contMDiffAt_iff_of_mem_source hm hx).1 hΦ).2.differentiableWithinAt
      one_ne_zero).hasFDerivWithinAt
  have hΨ' : Ψ (Φ m) ∈ (chartAt H y₀).source := by rwa [hΨm]
  have hΘ' : HasFDerivWithinAt Θ' (fderivWithin ℝ Θ' (range I') z) (range I') z :=
    (((contMDiffAt_iff_of_mem_source hx hΨ').1 hΨ).2.differentiableWithinAt
      one_ne_zero).hasFDerivWithinAt
  -- the composition is the identity near `z` within the range of the model
  have hid : Θ ∘ Θ' =ᶠ[𝓝[range I'] z] id := by
    have hcont : ContinuousAt (extChartAt I' x₀).symm z := continuousAt_extChartAt_symm' hx'
    have hsymm : (extChartAt I' x₀).symm z = Φ m := (extChartAt I' x₀).left_inv hx'
    have h1 : ∀ᶠ y in 𝓝 z, Φ (Ψ ((extChartAt I' x₀).symm y)) = (extChartAt I' x₀).symm y := by
      have h := hcont.eventually (hsymm ▸ hinv)
      exact h
    have h2 : ∀ᶠ y in 𝓝 z, Ψ ((extChartAt I' x₀).symm y) ∈ (extChartAt I y₀).source := by
      have hΨc : ContinuousAt (Ψ ∘ (extChartAt I' x₀).symm) z :=
        ContinuousAt.comp (by rw [hsymm]; exact hΨ.continuousAt) hcont
      refine hΨc.eventually_mem ((isOpen_extChartAt_source y₀).mem_nhds ?_)
      simp only [Function.comp_apply, hsymm, hΨm]
      exact hm'
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2,
      extChartAt_target_mem_nhdsWithin' hx'] with y hy1 hy2 hy3
    simp only [hΘdef, hΘ'def, Function.comp_apply, id]
    rw [(extChartAt I y₀).left_inv hy2, hy1, (extChartAt I' x₀).right_inv hy3]
  have hmapsΘ' : MapsTo Θ' (range I') (range I) := fun y _ => by
    simp only [hΘ'def, Function.comp_apply, extChartAt_coe]
    exact mem_range_self _
  have hmapsΘ : ∀ᶠ y in 𝓝[range I] z₀, Θ y ∈ range I' :=
    Filter.Eventually.of_forall fun y => by
      simp only [hΘdef, Function.comp_apply, extChartAt_coe]
      exact mem_range_self _
  -- the derivative in the charts has a right inverse
  have hcomp : HasFDerivWithinAt (Θ ∘ Θ')
      ((fderivWithin ℝ Θ (range I) z₀).comp (fderivWithin ℝ Θ' (range I') z)) (range I') z :=
    HasFDerivWithinAt.comp z (hΘ'z ▸ hΘ) hΘ' hmapsΘ'
  have hzmem : z ∈ range I' := by
    simp only [hz, extChartAt_coe, Function.comp_apply]
    exact mem_range_self _
  have hidd : HasFDerivWithinAt (Θ ∘ Θ') (ContinuousLinearMap.id ℝ E') (range I') z :=
    (hasFDerivWithinAt_id z (range I')).congr_of_eventuallyEq hid (by
      simp only [Function.comp_apply, hΘ'z, hΘz₀, id])
  have hAB : (fderivWithin ℝ Θ (range I) z₀).comp (fderivWithin ℝ Θ' (range I') z) =
      ContinuousLinearMap.id ℝ E' :=
    (I'.uniqueDiffOn z hzmem).eq hcomp hidd
  have hsurj : Function.Surjective (fderivWithin ℝ Θ (range I) z₀) := fun y =>
    ⟨fderivWithin ℝ Θ' (range I') z y, by
      have h := DFunLike.congr_fun hAB y
      simpa using h⟩
  have hz₀mem : z₀ ∈ range I := by
    simp only [hz₀, extChartAt_coe, Function.comp_apply]
    exact mem_range_self _
  have key := exists_smul_sub_of_hasFDerivWithinAt I.convex_range I'.convex_range
    I'.nonempty_interior hz₀mem hΘ hmapsΘ hsurj hv
  rw [hΘz₀] at key
  exact key

end Manifold
