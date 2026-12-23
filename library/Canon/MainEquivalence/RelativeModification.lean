import Canon.Lemmas.MainEquivalence.Hecke.LoopSections
import Canon.MainEquivalence.FramedPoint

/-!
# One modification of a bundle as a modification of another

Two modifications of a bundle over the same algebra agree with it off the points, so the second is a
modification of the first. If they have frames on the disc at a point that come from that of the
bundle by the loops `g` and `h`, then the loop of the second from the first is `g⁻¹ h`.

## Main definitions

* `LanglandsStatement.Modification.relative`: the second modification as one of the first.
* `SatakeTheory.MainEquivalence.FramedPoint.IsMoved`: frames of a modification that come from that of
  the bundle by a loop.
* `SatakeTheory.MainEquivalence.FramedPoint.atSource`: framed points of a modification.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.PointFibre (puncture)

namespace LanglandsStatement.Modification

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {y : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- The second of two modifications over the same algebra as a modification of the first. -/
def relative (M M' : Modification A y P) (h : (AlgHom.id k A).comp M'.map = M.map) :
    Modification A (paramTuple y M.map) M.source where
  map := AlgHom.id k A
  source := M'.source
  off := (M.off.lift (.ofPullback M.source _) (graphsComplementMap (algHomEquivSpec (AlgHom.id k A))
    (paramTuple y M.map) _ fun _ => rfl) (graphsComplementMap_ι ..)).compOver
      ((offMap y P h).compOver M'.off rfl) (by
        rw [complementMap_ι, graphsComplementMap_ι_assoc, whiskerLeft_algHomEquivSpec_id,
          Category.comp_id, Category.comp_id])

end LanglandsStatement.Modification

namespace SatakeTheory.MainEquivalence.FramedPoint

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {P : BunPoint X (hopfGroup k H)} (F : FramedPoint P) {I : Type u} [Fintype I]
  {y : I → (testScheme P.algebra ⟶ X)} {A : CommAlgCat.{u} k} (M : Modification A y P.torsor)

/-- A frame of the modified bundle on the disc at the point *comes from* that of the bundle by a
loop: on the punctured disc it is the image of the latter, moved by the loop. -/
def IsMoved (g : LoopGroup k H A)
    (τ : PointSection (⟨A, M.source⟩ : BunPoint X (hopfGroup k H)) (movedPoint F.point M.map)) :
    Prop :=
  ∃ t : testScheme (PuncturedDiscData.functionsFunctor.obj
      (PointFibre.allPunctured (pointDisc (movedPoint F.point M.map)))) ⟶
        (P.torsor.pullback (offToBase y M.map)).tot,
    t ≫ P.torsor.pullbackFst (offToBase y M.map) = F.band M.map ∧
      functionsTestHom X (puncture (pointDisc (movedPoint F.point M.map))) ≫ τ.hom =
        lift (t ≫ M.off.hom) (discLoop F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) g) ≫
          M.source.act

/-- The framed point of the modified bundle with a given frame. -/
def atSource
    (τ : PointSection (⟨A, M.source⟩ : BunPoint X (hopfGroup k H)) (movedPoint F.point M.map)) :
    FramedPoint (⟨A, M.source⟩ : BunPoint X (hopfGroup k H)) where
  point := movedPoint F.point M.map
  frame := τ
  chart := F.chart
  isAffineOpen := F.isAffineOpen
  coord := F.coord
  isCoordinate := F.isCoordinate
  le_preimage _ _ := F.le_preimage trivial

end SatakeTheory.MainEquivalence.FramedPoint

end
