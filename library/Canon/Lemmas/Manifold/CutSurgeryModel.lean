/-
Model maps for surgery along a cut: the product `E × ℝ` cut along `E × {0}`.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# The product model of surgery along a cut

The product `E × ℝ` is cut along `E × {0}`, with the identity as bicollar.  Twisting the open
upper half of `E × ℝ` by a diffeomorphism `g` of `E` is the map `Manifold.halfTwist g`.  This file
holds the facts about these maps that do not mention surgery.

## Main results

* `IsLocalDiffeomorphAt.congr_of_eventuallyEq`: a map that agrees near a point with a local
  diffeomorphism at that point is a local diffeomorphism at that point.
* `Manifold.isLocalDiffeomorphOn_halfTwist`: the half twist by `g` is a local diffeomorphism off
  the support of `g` in `E × {0}`.
* `Manifold.image_halfTwist_compl`: the half twist maps the complement of `S × {0}` onto itself.
-/

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold

section LocalDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I : ModelWithCorners 𝕜 E₁ H₁} {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {J : ModelWithCorners 𝕜 E₂ H₂} {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N]
  {n : WithTop ℕ∞}

/-- A map that agrees near `x` with a local diffeomorphism at `x` is a local diffeomorphism
at `x`. -/
theorem _root_.IsLocalDiffeomorphAt.congr_of_eventuallyEq {f : M → N} {x : M} {f' : M → N}
    (hf : IsLocalDiffeomorphAt I J n f x) (h : f' =ᶠ[𝓝 x] f) :
    IsLocalDiffeomorphAt I J n f' x := by
  obtain ⟨Φ, hx, heq⟩ := hf
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.mp h
  let e := Φ.toOpenPartialHomeomorph.restr U
  refine ⟨{ toPartialEquiv := e.toPartialEquiv
            open_source := e.open_source
            open_target := e.open_target
            contMDiffOn_toFun := Φ.contMDiffOn.mono inter_subset_left
            contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }, ?_, ?_⟩
  · exact ⟨hx, hUo.interior_eq.symm ▸ hxU⟩
  · rintro y ⟨hy, hyU⟩
    exact (hU y (interior_subset hyU)).trans (heq hy)

/-- A map that agrees near `x` with a diffeomorphism is a local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_eventuallyEq (h : Diffeomorph I J M N n) {g : M → N} {x : M}
    (hg : g =ᶠ[𝓝 x] h) : IsLocalDiffeomorphAt I J n g x :=
  (h.isLocalDiffeomorph x).congr_of_eventuallyEq hg

end LocalDiffeomorph

section HalfTwist

variable {E : Type*}

/-- The half twist of `E × ℝ` by a self-map `g` of `E`: the identity on the closed lower half
`t ≤ 0`, and `(y, t) ↦ (g y, t)` on the open upper half `0 < t`. -/
noncomputable def halfTwist (g : E → E) (p : E × ℝ) : E × ℝ :=
  if p.2 ≤ 0 then p else (g p.1, p.2)

/-- The half twist by `g` fixes the points `(y, t)` of the closed lower half `t ≤ 0`. -/
theorem halfTwist_of_nonpos (g : E → E) {p : E × ℝ} (hp : p.2 ≤ 0) : halfTwist g p = p :=
  if_pos hp

/-- On the open upper half `0 < t` the half twist by `g` is `(y, t) ↦ (g y, t)`. -/
theorem halfTwist_of_pos (g : E → E) {p : E × ℝ} (hp : 0 < p.2) :
    halfTwist g p = (g p.1, p.2) :=
  if_neg (not_le.2 hp)

/-- The half twist by `g` preserves the second coordinate. -/
theorem snd_halfTwist (g : E → E) (p : E × ℝ) : (halfTwist g p).2 = p.2 := by
  unfold halfTwist
  split_ifs <;> rfl

/-- The half twist by an injective map is injective. -/
theorem halfTwist_injective {g : E → E} (hg : Injective g) : Injective (halfTwist g) := by
  intro p q h
  have h2 : p.2 = q.2 := by rw [← snd_halfTwist g p, ← snd_halfTwist g q, h]
  rcases le_or_gt p.2 0 with hp | hp
  · rwa [halfTwist_of_nonpos g hp, halfTwist_of_nonpos g (h2 ▸ hp)] at h
  · rw [halfTwist_of_pos g hp, halfTwist_of_pos g (h2 ▸ hp)] at h
    exact Prod.ext (hg (congrArg Prod.fst h)) h2

/-- The half twist by a surjective map sends the complement of `S × {0}` onto itself. -/
theorem image_halfTwist_compl {g : E → E} (hg : Surjective g) (S : Set E) :
    halfTwist g '' (S ×ˢ ({0} : Set ℝ))ᶜ = (S ×ˢ ({0} : Set ℝ))ᶜ := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩ hq
    rcases le_or_gt p.2 0 with h | h
    · rw [halfTwist_of_nonpos g h] at hq
      exact hp hq
    · rw [halfTwist_of_pos g h] at hq
      exact h.ne' hq.2
  · intro hq
    rcases le_or_gt q.2 0 with h | h
    · exact ⟨q, hq, halfTwist_of_nonpos g h⟩
    · obtain ⟨y, hy⟩ := hg q.1
      refine ⟨(y, q.2), fun hq' => h.ne' hq'.2, ?_⟩
      rw [halfTwist_of_pos g (show 0 < (y, q.2).2 from h), hy]

variable {EE HE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  {J : ModelWithCorners ℝ EE HE} [TopologicalSpace E] [ChartedSpace HE E]

/-- The half twist by a diffeomorphism `g` is a local diffeomorphism at every point outside
`K × {0}`, where `K` is the closure of the set of points moved by `g`. -/
theorem isLocalDiffeomorphOn_halfTwist (g : Diffeomorph J J E E ∞) :
    IsLocalDiffeomorphOn (J.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) ∞ (halfTwist g)
      (closure (fixedPoints g)ᶜ ×ˢ ({0} : Set ℝ))ᶜ := by
  rintro ⟨⟨y, t⟩, hp⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine isLocalDiffeomorphAt_of_eventuallyEq (Diffeomorph.refl _ _ _) ?_
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
      (show (y, t).2 < 0 from ht)] with q hq
    exact halfTwist_of_nonpos g (le_of_lt hq)
  · have hy : y ∉ closure (fixedPoints g)ᶜ := fun hy => hp ⟨hy, rfl⟩
    refine isLocalDiffeomorphAt_of_eventuallyEq (Diffeomorph.refl _ _ _) ?_
    filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_fst).mem_nhds
      (show (y, (0 : ℝ)) ∈ Prod.fst ⁻¹' (closure (fixedPoints g)ᶜ)ᶜ from hy)] with q hq
    rcases le_or_gt q.2 0 with h | h
    · exact halfTwist_of_nonpos g h
    · rw [halfTwist_of_pos g h]
      have hq1 : q.1 ∈ fixedPoints g := by
        by_contra hq1
        exact hq (subset_closure hq1)
      exact Prod.ext hq1 rfl
  · refine isLocalDiffeomorphAt_of_eventuallyEq
      (g.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show 0 < (y, t).2 from ht)] with q hq
    exact halfTwist_of_pos g hq

/-- The half twist by `g` is not continuous at a point `(y, 0)` with `g y ≠ y`. -/
theorem not_continuousAt_halfTwist [T2Space E] {g : E → E} {y : E} (hy : g y ≠ y) :
    ¬ ContinuousAt (halfTwist g) (y, 0) := by
  intro h
  have h1 : Filter.Tendsto (fun t : ℝ => halfTwist g (y, t)) (𝓝[>] 0) (𝓝 (halfTwist g (y, 0))) :=
    (h.tendsto.comp (Continuous.prodMk_right y).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  rw [halfTwist_of_nonpos g (show ((y, (0 : ℝ)) : E × ℝ).2 ≤ 0 from le_refl _)] at h1
  have h2 : Filter.Tendsto (fun t : ℝ => halfTwist g (y, t)) (𝓝[>] 0) (𝓝 (g y, 0)) := by
    have h3 : Filter.Tendsto (fun t : ℝ => (g y, t)) (𝓝[>] 0) (𝓝 (g y, 0)) :=
      ((Continuous.prodMk_right (g y)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (halfTwist_of_pos g (show 0 < ((y, t) : E × ℝ).2 from ht)).symm
  exact hy (congrArg Prod.fst (tendsto_nhds_unique h2 h1))

/-- The half twist by `g` is not a local diffeomorphism at a point `(y₀, 0)` with `y₀` in the
closure of the set of points moved by `g`: the cut cannot be made smaller than the support. -/
theorem not_isLocalDiffeomorphAt_halfTwist [T2Space E] {n : WithTop ℕ∞} {g : E → E} {y₀ : E}
    (hy : y₀ ∈ closure (fixedPoints g)ᶜ) :
    ¬ IsLocalDiffeomorphAt (J.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) n (halfTwist g) (y₀, 0) := by
  rintro ⟨Φ, hΦ, heq⟩
  have ho : IsOpen ((fun y : E => (y, (0 : ℝ))) ⁻¹' Φ.source) :=
    Φ.open_source.preimage (Continuous.prodMk_left (0 : ℝ))
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hy _ ho hΦ
  refine not_continuousAt_halfTwist (show g y ≠ y from hy2) ?_
  exact ((Φ.contMDiffOn_toFun.continuousOn.congr heq).continuousAt
    (Φ.open_source.mem_nhds hy1))

end HalfTwist

section IdCollar

variable {EE HE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  (J : ModelWithCorners ℝ EE HE) (E : Type*) [TopologicalSpace E] [ChartedSpace HE E]

/-- The differential of the identity of `E × ℝ` within `E × [a, b]` is injective, for
`a < b`. -/
theorem injective_mfderivWithin_id_collar {a b : ℝ} (hab : a < b) {p : E × ℝ}
    (hp : p ∈ (univ : Set E) ×ˢ Icc a b) :
    Injective (mfderivWithin (J.prod 𝓘(ℝ)) (J.prod 𝓘(ℝ)) id (univ ×ˢ Icc a b) p) := by
  have h : UniqueMDiffWithinAt (J.prod 𝓘(ℝ)) ((univ : Set E) ×ˢ Icc a b) p :=
    (uniqueMDiffWithinAt_univ J).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_Icc hab p.2 hp.2))
  rw [mfderivWithin_id h]
  exact injective_id

/-- The inclusion of `E × [a, b]` into `E × ℝ` is a closed embedding. -/
theorem isClosedEmbedding_domRestrict_id_collar (a b : ℝ) :
    IsClosedEmbedding (((univ : Set E) ×ˢ Icc a b).domRestrict id) :=
  (isClosed_univ.prod isClosed_Icc).isClosedEmbedding_subtypeVal

end IdCollar

section Double

/-- Multiplication by two, a diffeomorphism of the real line. -/
noncomputable def lineDoubling : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞ :=
  (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 2 two_ne_zero)).toDiffeomorph

/-- The diffeomorphism `lineDoubling` of the real line is `x ↦ x * 2`. -/
theorem lineDoubling_apply (x : ℝ) : lineDoubling x = x * 2 := rfl

/-- The inverse of `lineDoubling` is `x ↦ x * 2⁻¹`. -/
theorem lineDoubling_symm_apply (x : ℝ) : lineDoubling.symm x = x * 2⁻¹ := rfl

/-- Multiplication by two moves every point but `0`, so its support is the whole line. -/
theorem closure_compl_fixedPoints_lineDoubling : closure (fixedPoints lineDoubling)ᶜ = univ := by
  have h : (fixedPoints lineDoubling)ᶜ = {0}ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_fixedPoints, IsFixedPt, lineDoubling_apply, mem_singleton_iff]
    constructor
    · intro h hx
      exact h (by rw [hx, zero_mul])
    · intro h hx
      exact h (by linarith)
  rw [h]
  exact (dense_compl_singleton (0 : ℝ)).closure_eq

/-- Division by two moves every point but `0`, so its support is the whole line. -/
theorem closure_compl_fixedPoints_lineDoubling_symm :
    closure (fixedPoints lineDoubling.symm)ᶜ = univ := by
  have h : (fixedPoints lineDoubling.symm)ᶜ = {0}ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_fixedPoints, IsFixedPt, lineDoubling_symm_apply,
      mem_singleton_iff]
    constructor
    · intro h hx
      exact h (by rw [hx, zero_mul])
    · intro h hx
      exact h (by linarith)
  rw [h]
  exact (dense_compl_singleton (0 : ℝ)).closure_eq

/-- The axisSlip map of the plane: the identity off the horizontal axis, and multiplication by two
on the horizontal axis. -/
noncomputable def axisSlip (p : ℝ × ℝ) : ℝ × ℝ := if p.2 = 0 then (p.1 * 2, 0) else p

/-- The map `axisSlip` fixes the points off the horizontal axis. -/
theorem axisSlip_of_ne {p : ℝ × ℝ} (hp : p.2 ≠ 0) : axisSlip p = p := if_neg hp

/-- On the horizontal axis the map `axisSlip` is `(x, 0) ↦ (x * 2, 0)`. -/
theorem axisSlip_zero (x : ℝ) : axisSlip (x, 0) = (x * 2, 0) := if_pos rfl

/-- The map `axisSlip` preserves the second coordinate. -/
theorem snd_axisSlip (p : ℝ × ℝ) : (axisSlip p).2 = p.2 := by
  unfold axisSlip
  split_ifs with h
  · exact h.symm
  · rfl

/-- The map `axisSlip` of the plane is injective. -/
theorem axisSlip_injective : Injective axisSlip := by
  intro p q h
  have h2 : p.2 = q.2 := by rw [← snd_axisSlip p, ← snd_axisSlip q, h]
  by_cases hp : p.2 = 0
  · have hq : q.2 = 0 := h2 ▸ hp
    obtain ⟨x, t⟩ := p
    obtain ⟨x', t'⟩ := q
    obtain rfl : t = 0 := hp
    obtain rfl : t' = 0 := hq
    rw [axisSlip_zero, axisSlip_zero] at h
    have h1 : x * 2 = x' * 2 := congrArg Prod.fst h
    exact Prod.ext (by linarith) rfl
  · rwa [axisSlip_of_ne hp, axisSlip_of_ne (h2 ▸ hp)] at h

/-- The axisSlip map sends the horizontal axis onto itself. -/
theorem image_axisSlip : axisSlip '' ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = univ ×ˢ {0} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨mem_univ _, (snd_axisSlip p).trans hp.2⟩
  · rintro ⟨-, hq⟩
    obtain ⟨x, t⟩ := q
    obtain rfl : t = 0 := hq
    exact ⟨(x / 2, 0), ⟨mem_univ _, rfl⟩, by rw [axisSlip_zero]; exact Prod.ext (by simp) rfl⟩

/-- The axisSlip map is not continuous at the point `(1, 0)`. -/
theorem not_continuousAt_axisSlip : ¬ ContinuousAt axisSlip (1, 0) := by
  intro h
  have h1 : Filter.Tendsto (fun t : ℝ => axisSlip (1, t)) (𝓝[≠] 0) (𝓝 (axisSlip (1, 0))) :=
    (h.tendsto.comp (Continuous.prodMk_right (1 : ℝ)).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun t : ℝ => axisSlip (1, t)) (𝓝[≠] 0) (𝓝 (1, 0)) := by
    have h3 : Filter.Tendsto (fun t : ℝ => ((1 : ℝ), t)) (𝓝[≠] 0) (𝓝 (1, 0)) :=
      ((Continuous.prodMk_right (1 : ℝ)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (axisSlip_of_ne (show ((1, t) : ℝ × ℝ).2 ≠ 0 from ht)).symm
  have h4 := congrArg Prod.fst (tendsto_nhds_unique h2 h1)
  rw [axisSlip_zero] at h4
  norm_num at h4

end Double

end Manifold
