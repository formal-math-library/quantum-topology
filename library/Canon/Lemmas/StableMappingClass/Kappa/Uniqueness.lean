/-
The kappa classes of a surface do not depend on the capping.
-/
import Canon.Lemmas.StableMappingClass.Gluing.CappingDiffeo
import Canon.Lemmas.StableMappingClass.Gluing.ComplConnected
import Canon.Lemmas.StableMappingClass.Kappa.CappingTransport

/-!
# The kappa classes do not depend on the capping

Any two cappings of a surface with one boundary circle by discs differ by an orientation
preserving diffeomorphism, which can be moved to carry one marked point to the other without
changing it on the surface.  So for genus at least two there is at most one class of each degree.

## Main results

* `StableMappingClass.IsKappaClass.eq`: there is at most one class `κᵢ`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g i : ℕ}

/-- **The classes do not depend on the choices**: a surface of genus `g` with one boundary circle
has at most one class `κᵢ`, whatever the gluing, the marked point, the capping, the Euler class
and the transfer. -/
theorem IsKappaClass.eq (hS : Surface.IsOfType S g 1 0)
    {κ κ' : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * i)}
    (hκ : IsKappaClass o g i κ) (hκ' : IsKappaClass o g i κ') : κ = κ' := by
  obtain ⟨A, _, _, _, Sg, x, cap, e, he, hx, hcap, hκ⟩ := hκ
  obtain ⟨B, _, _, _, Sg', x', cap', -, -, -, -, hκ'⟩ := hκ'
  obtain ⟨e', he', hx', hcap', -, ⟨-, t, -, ht, -⟩, -⟩ := id hκ'
  have := hS.compactSpace
  have := hS.t2Space
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  have := Sg'.isOfType.t2Space
  have := Sg'.isOfType.compactSpace
  have := Sg'.isOfType.connectedSpace
  have hb : (𝓡∂ 2).boundary S = {y : S | ¬ Surface.IsPlanarAt y} :=
    Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin
  have hpc : IsPathConnected ((𝓡∂ 2).boundary S) := by
    have h := BirmanCraggs.isPathConnected_boundary_of_isOfType hS
    rwa [hS.topManifold_boundary_eq_setOf_not_isPlanarAt, ← hb] at h
  obtain ⟨y, hy⟩ := hpc.nonempty
  have : Nonempty S := ⟨y⟩
  obtain ⟨h, k, hs, hs', ho, hek⟩ := exists_diffeomorph_comp_eq_of_isGluingOn he he'
  obtain ⟨b, hbe, -, -, -, hr, -⟩ :=
    exists_boundaryAction_eq_conj hpc.isConnected.isPreconnected ht hy
  have hhx : h x ∉ range e' := by
    rintro ⟨p, hp⟩
    obtain ⟨p, rfl⟩ := (k : S ≃ₜ S).surjective p
    exact hx ⟨p, h.injective ((hek p).trans hp)⟩
  obtain ⟨φ, hφx, hφe, hφo⟩ := exists_diffeomorph_apply_eq_fixing_range he'.1 he'.2.1 he'.2.2.2.1
    (bottomCircle hbe.continuous) (fun z w hzw => (Prod.ext_iff.1 (hbe.injective hzw)).1) hr
    hhx hx'
  exact hκ.eq_of_diffeomorph hS hcap hcap' (h.trans φ.toHomeomorph) (φ.contMDiff.comp hs)
    (hs'.comp φ.symm.contMDiff)
    (hφo.comp ho (φ.contMDiff.mdifferentiable (by simp)) (hs.mdifferentiable (by simp)))
    hφx k (fun p => (congrArg φ (hek p)).trans (hφe _)) hκ'

end StableMappingClass
