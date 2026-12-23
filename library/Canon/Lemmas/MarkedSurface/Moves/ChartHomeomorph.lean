/-
Implanting a homeomorphism with compact support into a space, through a chart.
-/
import Canon.Lemmas.MarkedSurface.PlanarImplant

/-!
# Implanting a homeomorphism through a chart

A homeomorphism `g` of a space `Y`, for instance the plane or the closed upper half-plane, which
does not move the points outside a compact set `C`, is carried by a chart `e` of a Hausdorff
space `S` into `Y` whose target contains `C` to a homeomorphism of `S`: conjugate by the chart
and extend by the identity.  No isotopy from the identity is asked for; compare
`MarkedSurface.exists_isotopy_of_chart`.

* `MarkedSurface.exists_homeomorph_implant_of_chart`: the implanted homeomorphism.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- **A homeomorphism implanted through a chart.**  A homeomorphism `g` of the space `Y` which
fixes every point outside the compact subset `C` of the target of the chart `e` of the Hausdorff
space `S` is carried to a homeomorphism of `S`: the identity off `e.symm '' C`, and `g` in the
chart. -/
theorem exists_homeomorph_implant_of_chart [T2Space S] {Y : Type*} [TopologicalSpace Y]
    (e : OpenPartialHomeomorph S Y) {C : Set Y} (hC : IsCompact C) (hCt : C ⊆ e.target)
    (g : Y ≃ₜ Y) (hg : ∀ z, z ∉ C → g z = z) :
    ∃ G : S ≃ₜ S, (∀ x, x ∉ e.symm '' C → G x = x) ∧
      ∀ x ∈ e.source, G x ∈ e.source ∧ e (G x) = g (e x) := by
  classical
  have hg' : ∀ z, z ∉ C → g.symm z = z := fun z hz => by
    rw [g.symm_apply_eq, hg z hz]
  have hgC : ∀ z, z ∈ C → g z ∈ C := fun z hz => by
    by_contra h
    have h1 : g (g z) = g z := hg _ h
    rw [g.injective h1] at h
    exact h hz
  have hgC' : ∀ z, z ∈ C → g.symm z ∈ C := fun z hz => by
    by_contra h
    have h1 : g.symm (g.symm z) = g.symm z := hg' _ h
    rw [g.symm.injective h1] at h
    exact h hz
  have hgt : ∀ z ∈ e.target, g z ∈ e.target := fun z hz => by
    by_cases h : z ∈ C
    · exact hCt (hgC z h)
    · rwa [hg z h]
  have hgt' : ∀ z ∈ e.target, g.symm z ∈ e.target := fun z hz => by
    by_cases h : z ∈ C
    · exact hCt (hgC' z h)
    · rwa [hg' z h]
  have hcont : ∀ k : Y ≃ₜ Y, (∀ z, z ∉ C → k z = z) → (∀ z, z ∈ C → k z ∈ C) →
      Continuous fun x : S => if x ∈ e.source then e.symm (k (e x)) else x := fun k hk hkC =>
    (continuous_implant_of_chart e hC hCt (fun _ : Unit => k)
      (k.continuous.comp continuous_snd) (fun _ => hk) (fun _ => hkC)).comp
      (continuous_const.prodMk continuous_id : Continuous fun x : S => ((), x))
  refine ⟨{ toFun := fun x => if x ∈ e.source then e.symm (g (e x)) else x
            invFun := fun x => if x ∈ e.source then e.symm (g.symm (e x)) else x
            left_inv := fun x => ?_
            right_inv := fun x => ?_
            continuous_toFun := hcont g hg hgC
            continuous_invFun := hcont g.symm hg' hgC' }, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ e.source
    · have h1 : g (e x) ∈ e.target := hgt _ (e.map_source hx)
      simp only [if_pos hx, if_pos (e.map_target h1), e.right_inv h1, g.symm_apply_apply,
        e.left_inv hx]
    · simp only [if_neg hx]
  · by_cases hx : x ∈ e.source
    · have h1 : g.symm (e x) ∈ e.target := hgt' _ (e.map_source hx)
      simp only [if_pos hx, if_pos (e.map_target h1), e.right_inv h1, g.apply_symm_apply,
        e.left_inv hx]
    · simp only [if_neg hx]
  · show (if x ∈ e.source then e.symm (g (e x)) else x) = x
    by_cases hxs : x ∈ e.source
    · have h1 : e x ∉ C := fun h => hx ⟨e x, h, e.left_inv hxs⟩
      rw [if_pos hxs, hg _ h1, e.left_inv hxs]
    · rw [if_neg hxs]
  · show (if x ∈ e.source then e.symm (g (e x)) else x) ∈ e.source ∧
      e (if x ∈ e.source then e.symm (g (e x)) else x) = g (e x)
    have h1 : g (e x) ∈ e.target := hgt _ (e.map_source hx)
    rw [if_pos hx]
    exact ⟨e.map_target h1, e.right_inv h1⟩

end MarkedSurface
