/-
Surgery presentations of manifolds with coloured graphs, read by graphs in space.
-/
import Canon.Bridge.Proofs.CGP.PresentationCarried
import Canon.Bridge.Proofs.CGP.PresentationExistence
import Canon.Bridge.Proofs.CGP.PresentationGluing
import Canon.Bridge.Proofs.CGP.PresentationTriple.Core
import Canon.Bridge.Proofs.CGP.PresentationTriple.SmallModel
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lyubashenko.RenormalizedInvariant
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClosedDrawing

/-!
# Presentations as gluings with graphs in space

The rest of a surgery presentation, labelled by its own colours, is a closed graph in space off the
framed link of its annuli. The gluings of all presentations of one graph go onto one copy of the
manifold and carry these graphs onto one graph there. A presentation followed by a diffeomorphism
of pairs presents the second pair, so the same holds for two presentations of diffeomorphic pairs.

## Main definitions

* `Lyubashenko.restGraph`: the rest of a presentation as a closed graph in space.

## Main results

* `Lyubashenko.exists_reading`: one target for all presentations of a graph.
* `Lyubashenko.isSurgeryPresentation_comp_of_isPairDiffeomorphism`: presentations follow
  diffeomorphisms of pairs.
* `Lyubashenko.exists_reading_of_isPairDiffeomorphism`: presentations of diffeomorphic pairs are
  read alike.
* `Lyubashenko.exists_ribbon_of_mem_strands`: the colours of the graph are on the rest.
-/

open CategoryTheory MonoidalCategory Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C}

/-- Coupons with the same ends and the same arrow have the same label. -/
theorem colourLabelling_lab_eq (D : Diagram A B) (D' : Diagram A' B') {c : Fin D.graph.coupons}
    {c' : Fin D'.graph.coupons} (he : ∀ top, D.ends c top = D'.ends c' top)
    (hf : Arrow.mk (D.colouring.coupon c) = Arrow.mk (D'.colouring.coupon c')) :
    D.colourLabelling.lab c = D'.colourLabelling.lab c' := by
  have key : ∀ (s t s' t' : List (Canon.TangleEnd C)) (X Y X' Y' : C) (g : X ⟶ Y) (g' : X' ⟶ Y')
      (hX : RibbonSkein.OtherBridge.lineObj s = X) (hY : Y = RibbonSkein.OtherBridge.lineObj t)
      (hX' : RibbonSkein.OtherBridge.lineObj s' = X')
      (hY' : Y' = RibbonSkein.OtherBridge.lineObj t'), s = s' → t = t' →
      Arrow.mk g = Arrow.mk g' →
      Canon.CouponLabel.mk (Coupon := Canon.CouponColour C) s t
          ((RibbonSkein.OtherBridge.lineObjIso s).inv ≫ eqToHom hX ≫ g ≫ eqToHom hY ≫
            (RibbonSkein.OtherBridge.lineObjIso t).hom) =
        Canon.CouponLabel.mk (Coupon := Canon.CouponColour C) s' t'
          ((RibbonSkein.OtherBridge.lineObjIso s').inv ≫ eqToHom hX' ≫ g' ≫ eqToHom hY' ≫
            (RibbonSkein.OtherBridge.lineObjIso t').hom) := by
    intro s t s' t' X Y X' Y' g g' hX hY hX' hY' hs ht h
    subst hs ht hX hY hX' hY'
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff g g').1 h
    obtain rfl : g = g' := by simpa using h
    rfl
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ (he false) (he true) hf

end RibbonGraphB.Diagram

namespace Lyubashenko

open CGP Canon.Skein.RibbonLevel

universe u

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin G.graph.ribbons} {T : RibbonGraphB.InManifold C o}

/-- The rest of a presentation, labelled by its colours, as a closed graph in space. -/
def restGraph (h : IsSurgeryPresentation Tb φ G κ T) (R : h.rest.Realisation) : ClosedGraph C :=
  R.embedded h.rest.colourLabelling RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _)
    h.rest.not_isFree_empty

/-- The rest covers its points. -/
theorem image_restGraph (h : IsSurgeryPresentation Tb φ G κ T) (R : h.rest.Realisation) :
    (restGraph h R).1.image = Skein.ofCoords3 '' h.rest.support :=
  R.image_embedded _ _ _ _

/-- The link of the annuli misses the graph of the rest. -/
theorem disjoint_image_restGraph (h : IsSurgeryPresentation Tb φ G κ T) (R : h.rest.Realisation) :
    Disjoint (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.image (restGraph h R).1.image :=
  (image_restGraph h R).symm ▸ h.disjoint_image_rest

/-- A colour of the presented graph is that of a ribbon of the presentation off the link. -/
theorem exists_ribbon_of_mem_strands (h : IsSurgeryPresentation Tb φ G κ T)
    {e : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} (he : e ∈ T.strands) :
    ∃ ρ, ρ ∉ range κ ∧ G.colouring.ribbon ρ = e.2.2.2 := by
  have hT : T.strands = (RibbonGraphB.Figure.image (𝓡 3) (φ ∘ sphereChart)
      ({z ∈ G.figure.1 | ∀ i s, z.1 ≠ G.strand (κ i) s}, G.figure.2)).1 :=
    congrArg Prod.fst h.2.2.2
  rw [hT] at he
  obtain ⟨z, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hne⟩, rfl⟩ := he
  refine ⟨ρ, ?_, rfl⟩
  rintro ⟨i, rfl⟩
  exact hne i s rfl

/-- **All presentations of one graph are read alike**: in one copy of the manifold there is one
closed graph onto which the gluing of every presentation carries the graph of its rest. -/
theorem exists_reading [T2Space M] [CompactSpace M] [Nonempty M]
    (T : RibbonGraphB.InManifold C o) :
    ∃ (X : Canon.ClosedOrientedManifold 3) (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
      (Y : Canon.ClosedEmbeddedRibbonGraph C (Canon.CouponColour C) (𝓡 3) X.carrier),
      Canon.IsOrientationPreserving X.orientation o.toOther e ∧
      e '' Y.1.image = T.support ∧
      ∀ {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
        {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
        {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
          RibbonGraphB.Boundary.empty}
        {κ : Fin n → Fin G.graph.ribbons} (h : IsSurgeryPresentation Tb φ G κ T)
        (R : h.rest.Realisation),
        Canon.EmbeddedRibbonGraph.IsCarriedBy ((e.symm ∘ φ) ∘ Canon.toSphereThree)
            (restGraph h R).1 Y.1 ∧
          ∃ (τ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (σ : Fin n → ℝ × ℂ → X.carrier),
            (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.HasTubeFramings τ
              (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).framingNumber ∧
            (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.IsSurgeryGluing X.orientation τ
              (e.symm ∘ φ) σ := by
  obtain ⟨Q, hQ⟩ := T.exists_graph_eq
  obtain ⟨X, e, he⟩ := exists_smallModel o
  obtain ⟨RQ⟩ := Q.diagram.exists_realisation
  refine ⟨X, e, RQ.embedded Q.diagram.colourLabelling (Q.isEmbeddingOn_comp e.symm)
    Q.support_subset_nhd Q.diagram.not_isFree_empty, he, ?_, fun h R => ⟨?_,
      h.exists_gluing_copy he⟩⟩
  · rw [RQ.image_embedded, ← hQ, Q.support_graph, image_image]
    exact image_congr fun p _ => e.apply_symm_apply _
  · exact h.isCarriedBy_embedded R Q hQ RQ e h.rest.colourLabelling Q.diagram.colourLabelling id
      (fun _ => rfl) (fun _ => rfl)
      fun c c' hl ha => Q.diagram.colourLabelling_lab_eq h.rest hl ha

section Pairs

variable {C : Type*} [Category C] [MonoidalCategory C] [RigidCategory C]
  {o : Manifold.Orientation (𝓡 3) M}
  {G : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin G.graph.ribbons} {T : RibbonGraphB.InManifold C o}

variable {M' : Type u} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {o' : Manifold.Orientation (𝓡 3) M'}
  {T' : RibbonGraphB.InManifold C o'} {f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'}

/-- A presentation followed by a diffeomorphism of pairs presents the second pair. -/
theorem isSurgeryPresentation_comp_of_isPairDiffeomorphism
    (h : IsSurgeryPresentation Tb φ G κ T) (hf : IsPairDiffeomorphism f T T') :
    IsSurgeryPresentation Tb (f ∘ φ) G κ T' := by
  obtain ⟨hp', hcarr⟩ := hf
  have hp : o.Preserves o' f := hp'
  obtain ⟨hs, hc⟩ := RibbonGraphB.InManifold.carries_iff.1 hcarr
  refine ⟨h.1.comp_diffeomorph f hp, h.2.1, h.2.2.1, ?_⟩
  have hT : T' = (h.drawing.mapDiffeomorph f hp).graph := by
    rw [RibbonGraphB.InManifold.Drawing.mapDiffeomorph_graph, h.drawing_graph]
    exact RibbonGraphB.InManifold.ext_figure (Prod.ext hs hc)
  rw [hT, RibbonGraphB.InManifold.Drawing.figure_graph]
  show RibbonGraphB.Figure.image (𝓡 3) (f ∘ φ ∘ sphereChart)
    (G.withoutAnnuli h.annular_of_mem).figure = _
  rw [RibbonGraphB.Diagram.figure_withoutAnnuli]
  refine congrArg (RibbonGraphB.Figure.image (𝓡 3) (f ∘ φ ∘ sphereChart)) (Prod.ext ?_ rfl)
  refine Set.ext fun z => and_congr Iff.rfl ?_
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- **Presentations of diffeomorphic pairs are read alike**: both are gluings onto one manifold
that carry the graphs of the rests onto one graph. -/
theorem exists_reading_of_isPairDiffeomorphism [T2Space M'] [CompactSpace M'] [Nonempty M']
    (hf : IsPairDiffeomorphism f T T') (h : IsSurgeryPresentation Tb φ G κ T)
    {n' : ℕ} {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    {Tb' : Knot.Tube L'} {φ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M'}
    {G' : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    {κ' : Fin n' → Fin G'.graph.ribbons} (h' : IsSurgeryPresentation Tb' φ' G' κ' T')
    (R : h.rest.Realisation) (R' : h'.rest.Realisation) :
    ∃ (X : Canon.ClosedOrientedManifold 3)
      (Y : Canon.ClosedEmbeddedRibbonGraph C (Canon.CouponColour C) (𝓡 3) X.carrier)
      (τ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (ψ : Canon.SphereThree → X.carrier)
      (σ : Fin n → ℝ × ℂ → X.carrier)
      (τ' : Fin n' → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (ψ' : Canon.SphereThree → X.carrier)
      (σ' : Fin n' → ℝ × ℂ → X.carrier),
      ((G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.HasTubeFramings τ
          (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).framingNumber ∧
        (G.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.IsSurgeryGluing X.orientation τ ψ σ ∧
        Canon.EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ Canon.toSphereThree) (restGraph h R).1 Y.1) ∧
      (G'.annuliLink h'.2.1 fun j => (h'.2.2.1 j).1).toLink.HasTubeFramings τ'
          (G'.annuliLink h'.2.1 fun j => (h'.2.2.1 j).1).framingNumber ∧
        (G'.annuliLink h'.2.1 fun j => (h'.2.2.1 j).1).toLink.IsSurgeryGluing X.orientation τ' ψ'
          σ' ∧
        Canon.EmbeddedRibbonGraph.IsCarriedBy (ψ' ∘ Canon.toSphereThree) (restGraph h' R').1
          Y.1 := by
  have h₁ := isSurgeryPresentation_comp_of_isPairDiffeomorphism h hf
  obtain ⟨X, e, Y, -, -, hY⟩ := exists_reading T'
  obtain ⟨hc, τ, σ, hτ, hg⟩ := hY h₁ R
  obtain ⟨hc', τ', σ', hτ', hg'⟩ := hY h' R'
  exact ⟨X, Y, τ, _, σ, τ', _, σ', ⟨hτ, hg, hc⟩, hτ', hg', hc'⟩

end Pairs

end Lyubashenko

end
