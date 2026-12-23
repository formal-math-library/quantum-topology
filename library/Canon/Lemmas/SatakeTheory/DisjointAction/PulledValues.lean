import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.PartChange

/-!
# Arrows of a section pulled back to other points

Let the points over the parts of one chain of operators lie over those of another.  The arrow of a
transport of a section pulled back along this map is the pullback of the arrow of the section along
a transport of the image that extends it.

## Main results

* `SatakeTheory.DisjointAction.valueEdge_partChange`, `SatakeTheory.DisjointAction.valueHom_partChange`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory.DisjointAction

variable {B E : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {O O' : Type w} [Category.{0} O]
  [Category.{0} O'] {π : O ⥤ FinPtd.{w}} {π' : O' ⥤ FinPtd.{w}} {n m : ℕ}
  {σ : ComposableArrows O n} {σ' : ComposableArrows O' m} {W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (Φ : partPoints ω σ ⟶ partPoints ω' σ') (F : SubOperation π σ ⥤ SubOperation π' σ')
  (hΦ : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap F)
  (hΦβ : Φ ≫ pullback.snd _ _ ≫ β' = pullback.snd _ _ ≫ β)
  (hF : F ⋙ SubOperation.toFinPtd σ' = SubOperation.toFinPtd σ)
  {s : partPoints ω σ ⟶ E} {s' : partPoints ω' σ' ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s) (hs' : IsCorrespondenceSection ω' β' p σ' s')
  (hss : Φ ≫ s' = s) {x y : SubOperation π σ} {f : x ⟶ y} (h : PartTransport ω β f)
  (h' : PartTransport ω' β' (F.map f))
  (hp : partsPoints (partEdge f) h.path h.path_toOperation ≫ Φ ≫ pullback.snd _ _ =
    partChange Φ F hΦ x ▷ Δ[1] ≫ h'.path)

include hF hss hp in
/-- **The arrow of a transport is the pullback of the arrow of its image.** -/
theorem valueEdge_partChange :
    (sectionsPullback p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)).app _
        (h'.valueEdge hs').edge = (h.valueEdge hs).edge := by
  refine edgeFamily_ext ?_ ?_
  · rw [proj_sectionsPullback, proj_valueEdge, proj_valueEdge, ← partEdge_comp_nerveMap F]
    exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      (congrArg (partEdge f ≫ ·) (congrArg nerveMap hF)))
  · rw [edgeFamily_sectionsPullback, edgeFamily_valueEdge, edgeFamily_valueEdge, ← hss,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ s') (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, whiskerRight_snd_assoc, Category.assoc, hΦ,
        pullback.lift_fst_assoc, Category.assoc, partEdge_comp_nerveMap F]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hp]

include hF hss hp in
/-- The same in homotopy categories. -/
theorem valueHom_partChange : h.valueHom hs ≍ (sectionsFunctor p (partChange Φ F hΦ x)
    (partChange_base Φ F hΦ hΦβ x)).map (h'.valueHom hs') :=
  homMk_heq_of_edge_eq _ (h'.valueEdge hs') (h.valueEdge hs)
    (valueEdge_partChange Φ F hΦ hΦβ hF hs hs' hss h h' hp)

end SatakeTheory.DisjointAction

end
