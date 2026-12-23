/-
The maps which glue the handlebodies of a trisection diagram.
-/
import Canon.Lemmas.Trisection.Proofs.Existence.Level
import Canon.Trisection.Proofs.Standard.Extension

/-!
# The maps which glue the handlebodies of a trisection diagram

The curves of the colour `c + 1` bound discs in a handlebody of the boundary of the model of the
colours `c` and `c + 1` and in one of that of the next two colours.  The two handlebodies are
diffeomorphic by a map which is the identity on the surface.

## Main result

* `Trisection.IsLevel.exists_faceMap`
-/

open Set Function Metric Topology Manifold3 HandleCalculus
open scoped Manifold ContDiff

noncomputable section

namespace Trisection

/-- Discs as maps of the plane. -/
private theorem BoundDiscs.exists_plane {T : Diagram} {Y : Type*} [TopologicalSpace Y]
    {C : T.surface.carrier × ℝ → Y} {H : Set Y} {c : Fin 3} (h : BoundDiscs C H (T.curve c))
    (i : Fin T.genus) : ∃ D : ℂ → Y, ContinuousOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) H ∧ InjOn D (sphere 0 1) ∧
      D '' sphere 0 1 = (fun p => C (p, 0)) '' (Standard.colourCurve T c i).range := by
  obtain ⟨G, hG, hGm, -, hGr⟩ := h i
  have : Nonempty Y := ⟨G ⟨0, mem_closedBall_self zero_le_one⟩⟩
  set D : ℂ → Y := extend Subtype.val G fun _ => Classical.arbitrary _
  have hD : ∀ z : closedBall (0 : ℂ) 1, D z = G z := Subtype.val_injective.extend_apply G _
  have hsph : D '' sphere 0 1 = range fun u => C (T.curve c i u, 0) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, ((hD ⟨z, sphere_subset_closedBall hz⟩).trans
        (hGr ⟨z, sphere_subset_closedBall hz⟩ ⟨z, hz⟩ rfl)).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, (hD ⟨u, sphere_subset_closedBall u.2⟩).trans (hGr _ u rfl)⟩
  refine ⟨D, ?_, fun z hz => hD ⟨z, hz⟩ ▸ hGm (mem_range_self _), fun z hz w hw e => ?_, ?_⟩
  · exact continuousOn_iff_continuous_domRestrict.2 (hG.continuous.congr fun z => (hD z).symm)
  · rw [hD ⟨z, sphere_subset_closedBall hz⟩, hD ⟨w, sphere_subset_closedBall hw⟩] at e
    exact congrArg Subtype.val (hG.injective e)
  · rw [hsph, Standard.colourCurve, Canon.SimpleClosedCurve.range_ofCircle, ← range_comp]
    rfl

/-- **The face map.** -/
theorem IsLevel.exists_faceMap {T : Diagram} {c : Fin 3}
    {C : T.surface.carrier × ℝ → (PieceSplitting.boundary (T.k c)).carrier}
    {V : Set (PieceSplitting.boundary (T.k c)).carrier}
    {C' : T.surface.carrier × ℝ → (PieceSplitting.boundary (T.k (c + 1))).carrier}
    {V' : Set (PieceSplitting.boundary (T.k (c + 1))).carrier}
    (h : IsLevel T c C V) (h' : IsLevel T (c + 1) C' V') :
    ∃ (Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) (PieceSplitting.boundary (T.k c)).carrier
        (PieceSplitting.boundary (T.k (c + 1))).carrier ∞) (δ : ℝ), 0 < δ ∧
      closure V ⊆ Ψ.source ∧ Ψ '' V = (closure V')ᶜ ∧
      ∀ p t, |t| < δ → C (p, t) ∈ Ψ.source ∧ Ψ (C (p, t)) = C' (p, -t) := by
  have := compactSpace_diagramSurface T
  let S : Canon.ClosedOrientedManifold 2 :=
    { carrier := T.surface.carrier, orientation := T.surface.orientation.toOther }
  have : ConnectedSpace S.carrier := DiagramModels.connectedSpace_surface T
  obtain ⟨x, hx⟩ := exists_cutVertex_colour T (c + 1)
  have hcl := h'.isSideCollar.closure_compl_closure
  obtain ⟨Ψ, δ, hδ, hΨ, hi, hΨC⟩ := Standard.exists_extension (S := S) (S' := S)
    h.isSideCollar h.isSmoothHandlebody_closure h'.isSideCollar.turn
    (hcl ▸ h'.isSmoothHandlebody_compl) (Diffeomorph.refl (𝓡 2) S.carrier ∞) x
    (fun i => hx ▸ h.boundDiscs_closure.exists_plane i) (fun i => by
      obtain ⟨D, h1, h2, h3, h4⟩ := h'.boundDiscs_compl.exists_plane i
      refine ⟨D, h1, hcl ▸ h2, h3, h4.trans ?_⟩
      simp only [hx, Diffeomorph.coe_refl, image_id, neg_zero]
      rfl)
  refine ⟨Ψ, δ, hδ, hΨ, ?_, hΨC⟩
  have hfr : Ψ '' frontier V = frontier V' := by
    rw [h.isSideCollar.frontier_eq, h'.isSideCollar.frontier_eq, image_image]
    refine image_congr fun z hz => ?_
    have hz : z.2 = 0 := hz.2
    have h1 := (hΨC z.1 z.2 (by simpa [hz] using hδ)).2
    rw [hz, neg_zero] at h1
    rw [← Prod.mk.eta (p := z), hz]
    exact h1
  conv_lhs => rw [← h.isSideCollar.isOpen.interior_eq, ← closure_sdiff_frontier]
  rw [(Ψ.toPartialEquiv.injOn.mono hΨ).image_sdiff_subset frontier_subset_closure, hi, hfr, hcl,
    closure_eq_self_union_frontier, compl_union, sdiff_eq]

end Trisection
