import Canon.LanglandsStatement.Hecke.Projections
import Canon.Lemmas.LanglandsSpectral.HK.HeckeModification
import Canon.Lemmas.SatakeTheory.Tori.Modification.Proofs.Unique
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Degrees

/-!
# Maps of modified bundles

Over a reduced algebra, a map of the modified bundles of two modifications for a torus at one moving
point comes from one of the modifications if their first bundles have the same degrees.

## Main results

* `SatakeTheory.Tori.exists_heckeModified_map_eq`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I]

/-- The maps of modified bundles determine those of modifications. -/
theorem injective_heckeModified_map (A C : HeckePoint X (hopfGroup k H) I) :
    Function.Injective ((heckeModified X (hopfGroup k H) I).map : (A ⟶ C) → _) := fun _ _ e =>
  heckePointHom_ext (congrArg BunPoint.Hom.map e)
    (congrArg (fun m : BunPoint.Hom _ _ => m.torsor.hom) e)

/-- **Maps of modified bundles lift** to modifications at one moving point whose first bundles have
the same degrees, over a reduced algebra. -/
theorem exists_heckeModified_map_eq [Unique I] {r : ℕ}
    (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {A C : HeckePoint X (hopfGroup k H) I}
    (hr : _root_.IsReduced C.algebra) {d : Fin r → ℤ}
    (hA : HasDegrees (coordinate f) d ⟨A.algebra, A.source⟩)
    (hC : HasDegrees (coordinate f) d ⟨C.algebra, C.source⟩)
    (n : (⟨A.algebra, A.target⟩ : BunPoint X (hopfGroup k H)) ⟶ ⟨C.algebra, C.target⟩)
    (hp : ∀ i, C.points i = (algSpec (CommRingCat.of k)).map n.map.op ≫ A.points i) :
    ∃ m : A ⟶ C, (heckeModified X (hopfGroup k H) I).map m = n := by
  have hid : ∀ i, A.points i = paramTuple A.points (AlgHom.id k A.algebra) i := fun i =>
    ((congrArg (· ≫ A.points i) (Over.OverMorphism.ext (Spec.map_id _))).trans
      (Category.id_comp _)).symm
  let M : Modification A.algebra A.points A.target := modificationOf A (AlgHom.id k _) (funext hid)
    (MapOver.idMap _ Modification.whiskerLeft_algHomEquivSpec_id)
  let M' : Modification C.algebra A.points A.target :=
    modificationOf C n.map.hom (funext hp) n.torsor
  let p : (⟨A.algebra, A.source⟩ : BunPoint X (hopfGroup k H)) ⟶
      ⟨C.algebra, (M.push n.map.hom).source⟩ := ⟨n.map, MapOver.ofPullback _ _⟩
  have h : Modification.IsPush n.map.hom M M' :=
    AlgHom.id_comp n.map.hom ▸ (M.isPush_push n.map.hom).comp (isPush_id_of_degrees f
      (M := M.push n.map.hom) (M' := M') (AlgHom.comp_id _) fun i => ⟨d i, hA.of_hom p i, hC i⟩)
  obtain ⟨s, hs⟩ := exists_of_isPush_modificationOfData h hp n.torsor (Category.comp_id _)
  exact ⟨⟨n.map, hp, s, n.torsor, hs⟩, rfl⟩

end SatakeTheory.Tori

end
