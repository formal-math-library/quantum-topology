/-
Components and cuts along the induction to a tower.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerInputs

/-!
# Components along the tower induction

An embedding onto an open and closed part carries components onto components, so level data pass
along it. A cut along a surface inside an open and closed part restricts to that part.

## Main results

* `Manifold3.Hyperbolisation.nonempty_homeomorph_connectedComponent`
* `Manifold3.Hyperbolisation.LevelDatum.exists_transport`
* `Manifold3.Hyperbolisation.isCutAlong_restrict`
-/

noncomputable section

open Set Topology Manifold3
open NormalSurfaces

namespace Manifold3.Hyperbolisation

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- An embedding onto an open and closed part carries components onto components. -/
theorem nonempty_homeomorph_connectedComponent {ι : X → Y} (hι : IsEmbedding ι)
    (hr : IsClopen (range ι)) (x : X) :
    Nonempty (connectedComponent x ≃ₜ connectedComponent (ι x)) := by
  have himg : ι '' connectedComponent x = connectedComponent (ι x) := by
    refine (hι.continuous.image_connectedComponent_subset x).antisymm fun y hy => ?_
    have hsub : connectedComponent (ι x) ⊆ range ι :=
      hr.connectedComponent_subset (mem_range_self x)
    obtain ⟨z, rfl⟩ := hsub hy
    have hpre : IsPreconnected (ι ⁻¹' connectedComponent (ι x)) := by
      refine hι.isInducing.isPreconnected_image.1 ?_
      rw [image_preimage_eq_of_subset hsub]
      exact isPreconnected_connectedComponent
    exact ⟨z, hpre.subset_connectedComponent mem_connectedComponent hy, rfl⟩
  exact ⟨(hι.homeomorphImage _).trans (Homeomorph.setCongr himg)⟩

/-- A connected space is the component of each of its points. -/
theorem nonempty_homeomorph_connectedComponent_self [PreconnectedSpace X] (x : X) :
    Nonempty (connectedComponent x ≃ₜ X) :=
  ⟨(Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ x)).trans
    (Homeomorph.Set.univ X)⟩

/-- A component in a subset is the component of the point in the subspace. -/
theorem nonempty_homeomorph_connectedComponentIn {A : Set X} (x : A) :
    Nonempty (connectedComponent x ≃ₜ connectedComponentIn A (x : X)) :=
  ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr (connectedComponentIn_eq_image x.2).symm)⟩

/-- Data on a component pass to any homeomorphic component. -/
theorem LevelDatum.exists_transport {Inv : LevelProperty} (d : LevelDatum Inv X) {y : Y}
    (h : Nonempty (connectedComponent d.point ≃ₜ connectedComponent y)) :
    ∃ d' : LevelDatum Inv Y, HasTowers d'.carrier d'.cusp d'.sides d'.graph →
      HasTowers d.carrier d.cusp d.sides d.graph :=
  ⟨{ point := y, E := d.E, carrier := d.carrier, cusp := d.cusp, sides := d.sides,
     graph := d.graph, model := h.some.symm.trans d.model, level := d.level,
     property := d.property }, id⟩

/-- A cut along a surface inside an open and closed part restricts to that part. -/
theorem isCutAlong_restrict {U S Z : Set X} (hU : IsClopen U) (hSU : S ⊆ U)
    (h : IsCutAlong S Z) :
    IsCutAlong (Subtype.val ⁻¹' S : Set U) (Subtype.val ⁻¹' Z) := by
  obtain ⟨c, hc, h0, hcl, rfl⟩ := exists_collar_of_isCutAlong h
  have hmem : ∀ p : S × ℝ, c p ∈ U := fun p => by
    have hline : IsPreconnected (range fun t : ℝ => c (p.1, t)) :=
      isPreconnected_range (hc.continuous.comp (by fun_prop))
    refine hline.subset_isClopen hU ⟨p.1, ⟨0, h0 p.1⟩, hSU p.1.2⟩ ⟨p.2, rfl⟩
  let κ : (Subtype.val ⁻¹' S : Set U) ≃ₜ S :=
    { toFun := fun z => ⟨(z : U), z.2⟩
      invFun := fun z => ⟨⟨z, hSU z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let c' : (Subtype.val ⁻¹' S : Set U) × ℝ → U := fun p => ⟨c (κ p.1, p.2), hmem _⟩
  have hc' : IsOpenEmbedding c' := IsOpenEmbedding.of_comp _ hU.2.isOpenEmbedding_subtypeVal
    (hc.comp (κ.isOpenEmbedding.prodMap IsOpenEmbedding.id))
  have himg : ∀ J : Set ℝ, c' '' {p | p.2 ∈ J} = Subtype.val ⁻¹' (c '' {p | p.2 ∈ J}) := fun J => by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(κ p.1, p.2), hp, rfl⟩
    · rintro ⟨p, hp, hpz⟩
      exact ⟨(κ.symm p.1, p.2), hp, Subtype.ext (by simpa [c'] using hpz)⟩
  rw [show (Subtype.val ⁻¹' (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ : Set U) =
      (c' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ by rw [himg]; rfl]
  refine isCutAlong_of_collar hc' (fun z => Subtype.ext ?_) ?_
  · exact h0 (κ z)
  · rw [himg]
    exact hcl.preimage continuous_subtype_val

end Manifold3.Hyperbolisation

end
