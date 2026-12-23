/-
Oriented manifolds that are given by parametrisations.
-/
import Canon.Lemmas.Manifold.SignedZeros.Atlas

/-!
# Oriented manifolds from parametrisations

A set with parametrisations by balls that overlap smoothly and keep the orientation is an oriented
manifold. A part of it is open if it is open in each ball.

## Main result

* `SignedZeros.exists_isOrientedAtlas`
-/

open Filter Metric Set Topology
open scoped ContDiff

namespace SignedZeros

/-- **A set with parametrisations** that overlap smoothly and keep the orientation is an oriented
manifold. -/
theorem exists_isOrientedAtlas {Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Y → E → Y} {r : Y → ℝ} (hr : ∀ x, 0 < r x) (h0 : ∀ x, g x 0 = x)
    (hi : ∀ x, InjOn (g x) (ball 0 (r x)))
    (h : ∀ x y, ∀ a ∈ ball 0 (r x), ∀ b ∈ ball 0 (r y), g x a = g y b →
      ∃ φ : E → E, φ a = b ∧ ContDiffAt ℝ ∞ φ a ∧ 0 < (fderiv ℝ φ a).det ∧
        ∀ᶠ z in 𝓝 a, g y (φ z) = g x z) :
    ∃ (_ : TopologicalSpace Y) (κ : Y → OpenPartialHomeomorph Y E), IsOrientedAtlas κ ∧
      ∀ x, κ x x = 0 ∧ (∀ᶠ z in 𝓝 0, (κ x).symm z = g x z) ∧ 𝓝 x = map (g x) (𝓝 0) := by
  let : TopologicalSpace Y :=
    { IsOpen U := ∀ x, IsOpen (ball 0 (r x) ∩ g x ⁻¹' U)
      isOpen_univ x := by simp
      isOpen_inter U V hU hV x := by
        rw [preimage_inter, inter_inter_distrib_left]
        exact (hU x).inter (hV x)
      isOpen_sUnion s hs x := by
        rw [preimage_sUnion, inter_iUnion₂]
        exact isOpen_biUnion fun U hU => hs U hU x }
  have hg (x : Y) : ContinuousOn (g x) (ball 0 (r x)) :=
    (continuousOn_open_iff isOpen_ball).2 fun U hU => hU x
  have ho (x : Y) {V : Set E} (hV : IsOpen V) (hVx : V ⊆ ball 0 (r x)) : IsOpen (g x '' V) :=
    fun y => isOpen_iff_mem_nhds.2 fun b ⟨hb, a, ha, hab⟩ => by
      obtain ⟨φ, rfl, hφ, -, h1⟩ := h y x b hb a (hVx ha) hab.symm
      filter_upwards [isOpen_ball.mem_nhds hb, hφ.continuousAt (hV.mem_nhds ha), h1] with z h2 h3 h4
        using ⟨h2, φ z, h3, h4⟩
  let e (x : Y) : OpenPartialHomeomorph E Y :=
    .ofContinuousOpenRestrict ((hi x).toPartialEquiv (g x) (ball 0 (r x))) (hg x) (fun V hV =>
      (congrArg IsOpen (image_comp (g x) Subtype.val V)).mpr (ho x
        (isOpen_ball.isOpenMap_subtype_val V hV) (Subtype.coe_image_subset _ V))) isOpen_ball
  have he (x : Y) {z : E} (hz : z ∈ ball 0 (r x)) : (e x).symm (g x z) = z := (e x).left_inv hz
  have h1 {x y z : Y} (hx : z ∈ (e x).target) (hy : z ∈ (e y).target) : ∃ φ : E → E,
      ContDiffAt ℝ ∞ φ ((e x).symm z) ∧ 0 < (fderiv ℝ φ ((e x).symm z)).det ∧
        ((e y).symm ∘ e x : E → E) =ᶠ[𝓝 ((e x).symm z)] φ := by
    obtain ⟨φ, h1, h2, h3, h4⟩ := h x y _ ((e x).map_target hx) _ ((e y).map_target hy)
      (((e x).right_inv hx).trans ((e y).right_inv hy).symm)
    refine ⟨φ, h2, h3, ?_⟩
    filter_upwards [h4, h2.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds
      (h1 ▸ (e y).map_target hy))] with w h5 h6
    exact (congrArg (e y).symm h5.symm).trans (he y h6)
  refine ⟨this, fun x => (e x).symm, ⟨fun x => ?_, fun hx hy => ?_, fun hx hy => ?_⟩, fun x => ?_⟩
  · exact ⟨0, mem_ball_self (hr x), h0 x⟩
  · obtain ⟨φ, h2, -, h3⟩ := h1 hx hy
    exact h2.congr_of_eventuallyEq h3
  · obtain ⟨φ, -, h2, h3⟩ := h1 hx hy
    exact (h3.fderiv_eq (𝕜 := ℝ)).symm ▸ h2
  · have h2 : (0 : E) ∈ (e x).source := mem_ball_self (hr x)
    refine ⟨(congrArg (e x).symm (h0 x).symm).trans (he x h2), .of_forall fun _ => rfl, ?_⟩
    exact (congrArg 𝓝 (h0 x).symm).trans ((e x).map_nhds_eq h2).symm

end SignedZeros
