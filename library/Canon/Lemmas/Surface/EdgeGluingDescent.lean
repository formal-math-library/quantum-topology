/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Surface.EdgeGluingCut
import Canon.Lemmas.Surface.EdgeGluingSection

/-!
# Descent of a family of maps along an edge gluing

Let `pr : S₀ → S` glue two boundary edges of the surface `S₀` (`Surface.IsEdgeGluing`).  A family
of injective orientation-preserving maps of `S₀` which moves only a closed set of interior points
descends to a family of maps of the glued surface `S`, with the same properties, which is the
identity near the seam and near the boundary.

## Main statement

* `Surface.IsEdgeGluing.exists_descent`: the descended family.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Surface.IsEdgeGluing

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}

/-- **A family of maps of the cut surface descends to the glued surface.**  Let `pr : S₀ → S`
glue the boundary edges `a` and `b` of `S₀`, and let `F t : S₀ → S₀` be a family of injective,
orientation preserving maps, smooth in `(t, z)`, which are the identity off a closed set `C` of
interior points and which send no point but itself to a boundary point.  Then there are a
family of maps `Ψ t : S → S` with `pr ∘ F t = Ψ t ∘ pr`, smooth in `(t, x)`, injective and
orientation preserving, and an open set `N` containing the seam and the boundary of `S`, on
which every `Ψ t` is the identity and whose preimage does not meet `C`. -/
theorem exists_descent (hpr : Surface.IsEdgeGluing o₀ o a b pr) {F : ℝ → S₀ → S₀} {C : Set S₀}
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S₀ => F z.1 z.2))
    (hC : IsClosed C) (hCb : Disjoint C ((𝓡∂ 2).boundary S₀))
    (hid : ∀ t, ∀ z ∉ C, F t z = z)
    (hbd : ∀ t z, F t z ∈ (𝓡∂ 2).boundary S₀ → F t z = z)
    (hinj : ∀ t, Function.Injective (F t)) (hpres : ∀ t, o₀.Preserves o₀ (F t)) :
    ∃ (Ψ : ℝ → S → S) (N : Set S),
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S => Ψ z.1 z.2) ∧
      (∀ t, Function.Injective (Ψ t)) ∧ (∀ t, o.Preserves o (Ψ t)) ∧ IsOpen N ∧ pr '' a ⊆ N ∧
      (𝓡∂ 2).boundary S ⊆ N ∧ (∀ t, ∀ x ∈ N, Ψ t x = x) ∧ (∀ z, pr z ∈ N → z ∉ C) ∧
      ∀ t z, pr (F t z) = Ψ t (pr z) := by
  obtain ⟨sa, -, hsa, -, hsm, -, -⟩ := hpr.exists_sections
  have hCab : ∀ z ∈ C, z ∉ a ∧ z ∉ b := fun z hz =>
    ⟨fun ha => Set.disjoint_left.1 hCb hz (hpr.subset_boundary_left ha),
      fun hb => Set.disjoint_left.1 hCb hz (hpr.symm.subset_boundary_left hb)⟩
  -- the maps are the identity on the two edges
  have hFab : ∀ t z, z ∈ a ∪ b → F t z = z := fun t z hz => hid t z fun hzC => by
    rcases hz with h | h
    exacts [(hCab z hzC).1 h, (hCab z hzC).2 h]
  -- so `pr ∘ F t` is constant on the fibres of `pr`
  have hfib : ∀ t z z', pr z = pr z' → pr (F t z) = pr (F t z') := by
    intro t z z' hzz'
    rcases hpr.eq_or_mem_of_eq hzz' with rfl | ⟨hza, hzb⟩ | ⟨hzb, hza⟩
    · rfl
    · rw [hFab t z (Or.inl hza), hFab t z' (Or.inr hzb), hzz']
    · rw [hFab t z (Or.inr hzb), hFab t z' (Or.inl hza), hzz']
  have hcomm : ∀ t z, pr (F t z) = pr (F t (sa (pr z))) := fun t z =>
    hfib t _ _ (hsa (pr z)).1.symm
  -- the closed set is saturated, so its image is closed
  have hsat : pr ⁻¹' (pr '' C) = C := by
    ext z
    constructor
    · rintro ⟨z', hz', hzz'⟩
      rcases hpr.eq_or_mem_of_eq hzz' with rfl | ⟨hza, -⟩ | ⟨hzb, -⟩
      · exact hz'
      · exact absurd hza (hCab z' hz').1
      · exact absurd hzb (hCab z' hz').2
    · exact fun hz => ⟨z, hz, rfl⟩
  have hclosed : IsClosed (pr '' C) := hpr.isQuotientMap.isClosed_preimage.1 (hsat.symm ▸ hC)
  have hseam : pr '' a ⊆ (pr '' C)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hxC
    have hxC' : x ∈ C := by
      rw [← hsat]
      exact hxC
    exact (hCab x hxC').1 hx
  have hfix : ∀ t, ∀ x ∈ (pr '' C)ᶜ, pr (F t (sa x)) = x := by
    intro t x hx
    rw [hid t (sa x) fun hC' => hx ⟨sa x, hC', (hsa x).1⟩]
    exact (hsa x).1
  -- smoothness of the family
  have hsmooth : ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun z : ℝ × S => pr (F z.1 (sa z.2))) := by
    rintro ⟨t, x⟩
    by_cases hx : x ∈ (pr '' C)ᶜ
    · have hev : (fun z : ℝ × S => z.2) =ᶠ[𝓝 (t, x)] fun z : ℝ × S => pr (F z.1 (sa z.2)) := by
        have hmem : {z : ℝ × S | z.2 ∈ (pr '' C)ᶜ} ∈ 𝓝 (t, x) :=
          (hclosed.isOpen_compl.preimage continuous_snd).mem_nhds hx
        filter_upwards [hmem] with z hz
        exact (hfix z.1 z.2 hz).symm
      exact contMDiffAt_snd.congr_of_eventuallyEq hev.symm
    · have hxa : x ∈ (pr '' a)ᶜ := fun hxa => hx (hseam hxa)
      have hsax : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ sa x :=
        (hsm x hxa).contMDiffAt (hpr.isClosed_image.isOpen_compl.mem_nhds hxa)
      have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S => sa z.2) (t, x) :=
        hsax.comp (t, x) contMDiffAt_snd
      have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) (𝓘(ℝ).prod (𝓡∂ 2)) ∞
          (fun z : ℝ × S => (z.1, sa z.2)) (t, x) := contMDiffAt_fst.prodMk h1
      exact hpr.contMDiff.contMDiffAt.comp (t, x) (hF.contMDiffAt.comp (t, x) h2)
  have hslice : ∀ t, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x => pr (F t (sa x)) := fun t =>
    hsmooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hsliceF : ∀ t, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (F t) := fun t =>
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun t x => pr (F t (sa x)), (pr '' C)ᶜ, hsmooth, fun t x x' hxx' => ?_,
    fun t x => ?_, hclosed.isOpen_compl, hseam, fun y hy => ?_, hfix,
    fun z hz hzC => hz ⟨z, hzC, rfl⟩, hcomm⟩
  · -- injectivity
    have hxx'' : pr (F t (sa x)) = pr (F t (sa x')) := hxx'
    have key : pr (sa x) = pr (sa x') := by
      rcases hpr.eq_or_mem_of_eq hxx'' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hinj t h]
      · rwa [hbd t _ (hpr.subset_boundary_left h1),
          hbd t _ (hpr.symm.subset_boundary_left h2)] at hxx''
      · rwa [hbd t _ (hpr.symm.subset_boundary_left h1),
          hbd t _ (hpr.subset_boundary_left h2)] at hxx''
    rwa [(hsa x).1, (hsa x').1] at key
  · -- orientation
    by_cases hx : x ∈ (pr '' C)ᶜ
    · refine (o.preservesAt_id x).congr_of_eventuallyEq ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
      exact (hfix t y hy).symm
    · obtain ⟨z, hzC, rfl⟩ := not_not.1 hx
      have hcomp : (fun x => pr (F t (sa x))) ∘ pr = pr ∘ F t := funext fun w => (hcomm t w).symm
      have hprd : ∀ w, MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) pr w := fun w =>
        hpr.contMDiff.mdifferentiableAt (by simp)
      refine Manifold.Orientation.PreservesAt.of_comp_right (hpr.2.2.2.2.1 z) ?_
        ((hslice t).mdifferentiableAt (by simp)) (hprd z)
      rw [hcomp]
      exact Manifold.Orientation.PreservesAt.comp (hpr.2.2.2.2.1 (F t z)) (hpres t z)
        (hprd _) ((hsliceF t).mdifferentiableAt (by simp))
  · -- the boundary
    rintro ⟨z, hzC, rfl⟩
    have hz : (𝓡∂ 2).IsInteriorPoint z :=
      ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint z).resolve_right fun hb =>
        Set.disjoint_left.1 hCb hzC hb
    rw [← ModelWithCorners.compl_interior] at hy
    exact hy (hpr.isInteriorPoint_apply hz)

end Surface.IsEdgeGluing
