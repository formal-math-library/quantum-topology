/-
A point where a set touches a flat curve from one side is removed by an isotopy with compact
support.
-/
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.VerticalShear
import Canon.Lemmas.MarkedSurface.PlanarImplant
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Removing a touching point

Let `α` be a subset of a Hausdorff space which is a line in a planar chart at one of its points
`p`, and let a second set `β` stay on one side of `α` near `p`.  A vertical shear in a small
disc of the chart, implanted in the space, pushes `β` off `α` there and moves nothing else.  So
a curve which meets `α` in as few points as the geometric intersection number allows crosses
`α` at each common point.

The two sides of `α` are told apart by the sign of a real function `σ`, continuous near `p`,
whose zeros near `p` are the points of `α` and which takes both signs near `p`.

## Main results

* `Surface.exists_sign_forall_nonneg_mul_im`: a continuous function on a disc of the plane
  whose zeros are the points of the real axis, and which takes both signs, has opposite signs on
  the two half-discs.
* `Surface.exists_isotopic_inter_subset_of_touching`: the touching point is removed by an
  isotopy with compact support, no new common point appearing.
* `Surface.geometricIntersection_lt_encard_inter_of_touching`: an embedded circle which meets
  `α` in finitely many points and touches it at one of them does not realise the geometric
  intersection number.
* `Surface.sign_changes_of_encard_inter_eq_geometricIntersection`: an embedded circle which
  realises the geometric intersection number with `α` crosses `α` at each common point.
-/

open Topology Set

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-! ### The two sides of the axis in a disc -/

/-- A continuous real function without zeros on a preconnected subset of the plane has a
constant sign there. -/
theorem forall_pos_or_forall_neg_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S)
    {τ : ℂ → ℝ} (hτ : ContinuousOn τ S) (h0 : ∀ z ∈ S, τ z ≠ 0) :
    (∀ z ∈ S, 0 < τ z) ∨ ∀ z ∈ S, τ z < 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨z, hz, hz0⟩, w, hw, hw0⟩ := hcon
  obtain ⟨u, hu, hu0⟩ := hS.intermediate_value hz hw hτ (show (0 : ℝ) ∈ Icc (τ z) (τ w) from
    ⟨hz0, hw0⟩)
  exact h0 u hu hu0

/-- **The two sides of the axis.**  Let `τ` be a continuous real function on an open disc
centred at the origin of the plane whose zeros in the disc are the points of the real axis, and
which takes both signs in the disc.  Then `τ` has opposite signs on the two open half-discs:
for one of the two signs `s = ±1`, the points of the disc where `0 ≤ τ` are those with
`0 ≤ s * im`. -/
theorem exists_sign_forall_nonneg_mul_im {τ : ℂ → ℝ} {r : ℝ}
    (hτ : ContinuousOn τ (Metric.ball 0 r))
    (hzero : ∀ z ∈ Metric.ball (0 : ℂ) r, τ z = 0 ↔ z.im = 0)
    (hpos : ∃ z ∈ Metric.ball (0 : ℂ) r, 0 < τ z) (hneg : ∃ z ∈ Metric.ball (0 : ℂ) r, τ z < 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) r, 0 ≤ τ z → 0 ≤ s * z.im := by
  have hup : IsPreconnected (Metric.ball (0 : ℂ) r ∩ {z | 0 < z.im}) :=
    ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hlow : IsPreconnected (Metric.ball (0 : ℂ) r ∩ {z | z.im < 0}) :=
    ((convex_ball (0 : ℂ) r).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hup0 : ∀ z ∈ Metric.ball (0 : ℂ) r ∩ {z | 0 < z.im}, τ z ≠ 0 := fun z hz h =>
    (ne_of_gt hz.2) ((hzero z hz.1).1 h)
  have hlow0 : ∀ z ∈ Metric.ball (0 : ℂ) r ∩ {z | z.im < 0}, τ z ≠ 0 := fun z hz h =>
    (ne_of_lt hz.2) ((hzero z hz.1).1 h)
  have haxis : ∀ z ∈ Metric.ball (0 : ℂ) r, z.im = 0 → τ z = 0 := fun z hz h =>
    (hzero z hz).2 h
  rcases forall_pos_or_forall_neg_of_isPreconnected hup (hτ.mono inter_subset_left) hup0
    with hu | hu <;>
  rcases forall_pos_or_forall_neg_of_isPreconnected hlow (hτ.mono inter_subset_left) hlow0
    with hl | hl
  · -- positive on both sides: no negative value
    obtain ⟨z, hz, hz0⟩ := hneg
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact absurd (hl z ⟨hz, h⟩) (not_lt.2 hz0.le)
    · rw [haxis z hz h] at hz0
      exact absurd hz0 (lt_irrefl 0)
    · exact absurd (hu z ⟨hz, h⟩) (not_lt.2 hz0.le)
  · refine ⟨1, Or.inl rfl, fun z hz hz0 => ?_⟩
    rw [one_mul]
    by_contra h
    exact absurd (hl z ⟨hz, not_le.1 h⟩) (not_lt.2 hz0)
  · refine ⟨-1, Or.inr rfl, fun z hz hz0 => ?_⟩
    rw [neg_one_mul, neg_nonneg]
    by_contra h
    exact absurd (hu z ⟨hz, not_le.1 h⟩) (not_lt.2 hz0)
  · -- negative on both sides: no positive value
    obtain ⟨z, hz, hz0⟩ := hpos
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact absurd (hl z ⟨hz, h⟩) (not_lt.2 hz0.le)
    · rw [haxis z hz h] at hz0
      exact absurd hz0 (lt_irrefl 0)
    · exact absurd (hu z ⟨hz, h⟩) (not_lt.2 hz0.le)

/-! ### Removing a touching point -/

/-- **A touching point is removed by a shear.**  Let `α` be a subset of the Hausdorff space `X`
which is a line in a planar chart at `p`, and let `σ` be a real function, continuous on a
neighbourhood `W` of `p`, whose zeros in `W` are the points of `α` and which takes both signs
near `p`: the two sides of `α` at `p`.  If the points of `β` in `W` all lie on the side
`0 ≤ σ`, then an isotopy of `X` with compact support moves `β` to a set `β'` which meets `α`
only in points where `β` did, and not at `p`. -/
theorem exists_isotopic_inter_subset_of_touching [T2Space X] {α β : Set X} {p : X}
    (hflat : MarkedSurface.PlanarAt α p {z | z.im = 0}) {σ : X → ℝ} {W : Set X} (hW : W ∈ 𝓝 p)
    (hσ : ContinuousOn σ W) (hzero : ∀ x ∈ W, x ∈ α ↔ σ x = 0)
    (hsign : ∀ U ∈ 𝓝 p, (∃ x ∈ U, 0 < σ x) ∧ ∃ x ∈ U, σ x < 0)
    (hside : ∀ x ∈ β ∩ W, 0 ≤ σ x) :
    ∃ β', IsotopicWithCompactSupport β β' ∧ α ∩ β' ⊆ α ∩ β ∧ p ∉ β' := by
  obtain ⟨e, hpe, he0, heα⟩ := hflat
  -- a closed disc of the chart inside the picture of `W`
  have hW₀ : IsOpen (interior W ∩ e.source) := isOpen_interior.inter e.open_source
  have himg : IsOpen (e '' (interior W ∩ e.source)) :=
    e.isOpen_image_of_subset_source hW₀ inter_subset_right
  have h0mem : (0 : ℂ) ∈ e '' (interior W ∩ e.source) :=
    ⟨p, ⟨mem_interior_iff_mem_nhds.2 hW, hpe⟩, he0⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 himg 0 h0mem
  set r : ℝ := ε / 2 with hr
  have hr0 : 0 < r := by positivity
  have hC : Metric.closedBall (0 : ℂ) r ⊆ e '' (interior W ∩ e.source) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hCt : Metric.closedBall (0 : ℂ) r ⊆ e.target := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hC hz
    exact e.map_source hx.2
  have hCW : ∀ z ∈ Metric.closedBall (0 : ℂ) r, e.symm z ∈ W := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hC hz
    rw [e.left_inv hx.2]
    exact interior_subset hx.1
  -- the picture of `α` in the disc is the real axis
  have hα : ∀ z ∈ Metric.closedBall (0 : ℂ) r, e.symm z ∈ α ↔ z.im = 0 := fun z hz => by
    constructor
    · intro h
      have hmem : z ∈ e '' (α ∩ e.source) :=
        ⟨e.symm z, ⟨h, e.map_target (hCt hz)⟩, e.right_inv (hCt hz)⟩
      rw [heα] at hmem
      exact hmem.1
    · intro h
      have hmem : z ∈ e '' (α ∩ e.source) := by
        rw [heα]
        exact ⟨h, hCt hz⟩
      obtain ⟨x, hx, rfl⟩ := hmem
      rw [e.left_inv hx.2]
      exact hx.1
  -- the function `σ` read in the chart, and its sign on the two half-discs
  set τ : ℂ → ℝ := fun z => σ (e.symm z) with hτ
  have hτc : ContinuousOn τ (Metric.closedBall 0 r) :=
    hσ.comp (e.continuousOn_symm.mono hCt) hCW
  have hτ0 : ∀ z ∈ Metric.closedBall (0 : ℂ) r, τ z = 0 ↔ z.im = 0 := fun z hz => by
    rw [← hα z hz, hzero _ (hCW z hz)]
  have hU : e.source ∩ e ⁻¹' Metric.ball (0 : ℂ) r ∈ 𝓝 p :=
    (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hpe, by rw [mem_preimage, he0]; exact Metric.mem_ball_self hr0⟩
  obtain ⟨⟨x₁, hx₁, hx₁0⟩, x₂, hx₂, hx₂0⟩ := hsign _ hU
  obtain ⟨s, hs, hsτ⟩ := exists_sign_forall_nonneg_mul_im
    (hτc.mono Metric.ball_subset_closedBall)
    (fun z hz => hτ0 z (Metric.ball_subset_closedBall hz))
    ⟨e x₁, hx₁.2, lt_of_lt_of_eq hx₁0 (congrArg σ (e.left_inv hx₁.1)).symm⟩
    ⟨e x₂, hx₂.2, lt_of_eq_of_lt (congrArg σ (e.left_inv hx₂.1)) hx₂0⟩
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsabs : |s / 2| < 1 := by rcases hs with rfl | rfl <;> norm_num [abs_lt]
  -- the shear, implanted in `X`
  obtain ⟨Ψ, hΨc, hΨ0, hΨfix, hΨ⟩ := exists_family_verticalShear 0 r hsabs
  obtain ⟨h, hcont, hrefl, hoff, hon⟩ := MarkedSurface.exists_isotopy_of_chart e
    (isCompact_closedBall (0 : ℂ) r) hCt (fun t => Ψ t) (fun t => (Ψ t).symm) hΨc
    (fun t => (Ψ t).symm.continuous) (fun t z => (Ψ t).symm_apply_apply z)
    (fun t z => (Ψ t).apply_symm_apply z)
    (fun t z hz => hΨfix t z fun hb => hz (Metric.ball_subset_closedBall hb))
    (fun z => by rw [hΨ0]; rfl)
  have hcomp : IsCompact (e.symm '' Metric.closedBall (0 : ℂ) r) :=
    (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (e.continuousOn_symm.mono hCt)
  -- a point of `β` is either fixed or leaves `α`
  have key : ∀ x ∈ β, h 1 x ∈ α → h 1 x = x ∧ ¬(x ∈ e.source ∧ e x ∈ Metric.ball (0 : ℂ) r) := by
    intro x hxβ hxα
    by_cases hx : x ∈ e.source ∧ e x ∈ Metric.ball (0 : ℂ) r
    · exfalso
      obtain ⟨hxs, hxb⟩ := hx
      have hxc : e x ∈ Metric.closedBall (0 : ℂ) r := Metric.ball_subset_closedBall hxb
      -- the shear keeps the disc
      have hmem : Ψ 1 (e x) ∈ Metric.ball (0 : ℂ) r := by
        by_contra hout
        have h1 : Ψ 1 (e x) = e x := (Ψ 1).injective (hΨfix 1 _ hout)
        rw [h1] at hout
        exact hout hxb
      have hmemc : Ψ 1 (e x) ∈ Metric.closedBall (0 : ℂ) r := Metric.ball_subset_closedBall hmem
      have him0 : (Ψ 1 (e x)).im = 0 := by
        rw [← hα _ hmemc, ← hon 1 x hxs]
        exact hxα
      -- but the imaginary part has moved off zero
      have hxW : x ∈ W := by
        have := hCW _ hxc
        rwa [e.left_inv hxs] at this
      have hnonneg : 0 ≤ s * (e x).im :=
        hsτ _ hxb (le_of_le_of_eq (hside x ⟨hxβ, hxW⟩) (congrArg σ (e.left_inv hxs)).symm)
      have hlt : ‖e x‖ < r := by simpa using hxb
      rw [hΨ, verticalShear_im, sub_zero, max_eq_right (by linarith)] at him0
      have h2 : s * ((e x).im + ((1 : unitInterval) : ℝ) * (s / 2) * (r - ‖e x‖)) = 0 := by
        rw [him0, mul_zero]
      have h3 : s * ((e x).im + ((1 : unitInterval) : ℝ) * (s / 2) * (r - ‖e x‖)) =
          s * (e x).im + (s * s) * ((r - ‖e x‖) / 2) := by
        simp only [Set.Icc.coe_one]
        ring
      rw [h3, hss] at h2
      linarith
    · refine ⟨?_, hx⟩
      by_cases hxs : x ∈ e.source
      · have hxb : e x ∉ Metric.ball (0 : ℂ) r := fun hb => hx ⟨hxs, hb⟩
        rw [hon 1 x hxs, hΨfix 1 _ hxb, e.left_inv hxs]
      · refine hoff 1 x ?_
        rintro ⟨z, hz, rfl⟩
        exact hxs (e.map_target (hCt hz))
  have hpα : p ∈ α := by
    have := (hα 0 (Metric.mem_closedBall_self hr0.le)).2 Complex.zero_im
    rwa [← he0, e.left_inv hpe] at this
  refine ⟨h 1 '' β, IsotopicWithCompactSupport.of_family h hcont hrefl hcomp hoff β, ?_, ?_⟩
  · rintro _ ⟨hyα, x, hxβ, rfl⟩
    obtain ⟨hfix, -⟩ := key x hxβ hyα
    rw [hfix] at hyα ⊢
    exact ⟨hyα, hxβ⟩
  · rintro ⟨x, hxβ, hxp⟩
    obtain ⟨hfix, hnot⟩ := key x hxβ (hxp ▸ hpα)
    rw [hfix] at hxp
    exact hnot (hxp ▸ ⟨hpe, by rw [he0]; exact Metric.mem_ball_self hr0⟩)

/-- **A touching point is not minimal.**  Let an embedded circle `γ` meet `α` in finitely many
points, one of them `γ ζ`, where `α` is a line in a planar chart with its two sides told apart by
the sign of `σ` as in `exists_isotopic_inter_subset_of_touching`.  If `γ` stays on one side of
`α` near `ζ`, then the number of common points is not the geometric intersection number. -/
theorem geometricIntersection_lt_encard_inter_of_touching [T2Space X] {α : Set X}
    {γ : C(Circle, X)} (hγ : Function.Injective γ) (hfin : (α ∩ range γ).Finite) {ζ : Circle}
    (hflat : MarkedSurface.PlanarAt α (γ ζ) {z | z.im = 0}) {σ : X → ℝ} {W : Set X}
    (hW : W ∈ 𝓝 (γ ζ)) (hσ : ContinuousOn σ W) (hzero : ∀ x ∈ W, x ∈ α ↔ σ x = 0)
    (hsign : ∀ U ∈ 𝓝 (γ ζ), (∃ x ∈ U, 0 < σ x) ∧ ∃ x ∈ U, σ x < 0)
    (hside : (∀ᶠ ξ in 𝓝 ζ, 0 ≤ σ (γ ξ)) ∨ ∀ᶠ ξ in 𝓝 ζ, σ (γ ξ) ≤ 0) :
    geometricIntersection α (range γ) < (α ∩ range γ).encard := by
  -- one side, for any function telling the sides apart
  have main : ∀ σ' : X → ℝ, ContinuousOn σ' W → (∀ x ∈ W, x ∈ α ↔ σ' x = 0) →
      (∀ U ∈ 𝓝 (γ ζ), (∃ x ∈ U, 0 < σ' x) ∧ ∃ x ∈ U, σ' x < 0) →
      (∀ᶠ ξ in 𝓝 ζ, 0 ≤ σ' (γ ξ)) →
      geometricIntersection α (range γ) < (α ∩ range γ).encard := by
    intro σ' hσ' hzero' hsign' hside'
    obtain ⟨N, hN, hNo, hζN⟩ := mem_nhds_iff.1 hside'
    -- the rest of the curve stays away from `γ ζ`
    have hK : IsClosed (γ '' Nᶜ) := (hNo.isClosed_compl.isCompact.image γ.continuous).isClosed
    have hζK : γ ζ ∉ γ '' Nᶜ := by
      rintro ⟨ξ, hξ, hξζ⟩
      exact hξ (hγ hξζ ▸ hζN)
    have hW' : W ∩ (γ '' Nᶜ)ᶜ ∈ 𝓝 (γ ζ) := Filter.inter_mem hW (hK.isOpen_compl.mem_nhds hζK)
    obtain ⟨β', hiso, hsub, hp⟩ := exists_isotopic_inter_subset_of_touching (β := range γ) hflat
      hW' (hσ'.mono inter_subset_left) (fun x hx => hzero' x hx.1)
      (fun U hU => hsign' U hU) (by
        rintro _ ⟨⟨ξ, rfl⟩, -, hξ⟩
        have hξN : ξ ∈ N := by
          by_contra hnot
          exact hξ ⟨ξ, hnot, rfl⟩
        exact hN hξN)
    have hζα : γ ζ ∈ α := by
      obtain ⟨e, hpe, he0, heα⟩ := hflat
      have hmem : (0 : ℂ) ∈ e '' (α ∩ e.source) := by
        rw [heα]
        exact ⟨Complex.zero_im, he0 ▸ e.map_source hpe⟩
      obtain ⟨x, hx, hx0⟩ := hmem
      rw [← he0] at hx0
      exact e.injOn hx.2 hpe hx0 ▸ hx.1
    have hss : α ∩ β' ⊂ α ∩ range γ :=
      ⟨hsub, fun hcon => hp (hcon ⟨hζα, ζ, rfl⟩).2⟩
    exact lt_of_le_of_lt
      (geometricIntersection_le_encard_inter (IsotopicWithCompactSupport.refl α) hiso)
      ((hfin.subset hsub).encard_lt_encard hss)
  rcases hside with hside | hside
  · exact main σ hσ hzero hsign hside
  · refine main (fun x => -σ x) hσ.neg (fun x hx => by rw [hzero x hx, neg_eq_zero])
      (fun U hU => ?_) (hside.mono fun ξ hξ => neg_nonneg.2 hξ)
    obtain ⟨⟨x₁, hx₁, h₁⟩, x₂, hx₂, h₂⟩ := hsign U hU
    exact ⟨⟨x₂, hx₂, neg_pos.2 h₂⟩, x₁, hx₁, neg_lt_zero.2 h₁⟩

/-- **At the minimum every common point is a crossing.**  Let an embedded circle `γ` meet `α` in
finitely many points, as few as the geometric intersection number allows, and let `γ ζ` be one
of them, where `α` is a line in a planar chart with its two sides told apart by the sign of
`σ`.  Then `γ` passes from one side of `α` to the other at `ζ`: the function `σ ∘ γ` takes both
signs in every neighbourhood of `ζ`. -/
theorem sign_changes_of_encard_inter_eq_geometricIntersection [T2Space X] {α : Set X}
    {γ : C(Circle, X)} (hγ : Function.Injective γ) (hfin : (α ∩ range γ).Finite)
    (hmin : (α ∩ range γ).encard = geometricIntersection α (range γ)) {ζ : Circle}
    (hflat : MarkedSurface.PlanarAt α (γ ζ) {z | z.im = 0}) {σ : X → ℝ} {W : Set X}
    (hW : W ∈ 𝓝 (γ ζ)) (hσ : ContinuousOn σ W) (hzero : ∀ x ∈ W, x ∈ α ↔ σ x = 0)
    (hsign : ∀ U ∈ 𝓝 (γ ζ), (∃ x ∈ U, 0 < σ x) ∧ ∃ x ∈ U, σ x < 0) :
    ∀ U ∈ 𝓝 ζ, (∃ x ∈ U, 0 < σ (γ x)) ∧ ∃ x ∈ U, σ (γ x) < 0 := by
  intro U hU
  by_contra hcon
  have hside : (∀ᶠ ξ in 𝓝 ζ, 0 ≤ σ (γ ξ)) ∨ ∀ᶠ ξ in 𝓝 ζ, σ (γ ξ) ≤ 0 := by
    by_cases h1 : ∃ x ∈ U, 0 < σ (γ x)
    · refine Or.inl (Filter.mem_of_superset hU fun ξ hξ => ?_)
      by_contra hneg
      exact hcon ⟨h1, ξ, hξ, not_le.1 hneg⟩
    · refine Or.inr (Filter.mem_of_superset hU fun ξ hξ => ?_)
      by_contra hpos
      exact h1 ⟨ξ, hξ, not_le.1 hpos⟩
  have hlt := geometricIntersection_lt_encard_inter_of_touching hγ hfin hflat hW hσ hzero hsign
    hside
  rw [hmin] at hlt
  exact lt_irrefl _ hlt

end Surface
