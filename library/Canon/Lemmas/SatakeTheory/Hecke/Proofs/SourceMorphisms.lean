import Canon.Lemmas.SatakeTheory.Hecke.Proofs.ModificationSlice

/-!
# Morphisms of modifications from maps of the bundles before them

A map of the bundles before two modifications of a bundle `b` that commutes with the modifications
comes from a morphism of the points of the Hecke stack over `b`.

## Main result

* `SatakeTheory.Hecke.exists_sliceOf_hom_source`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.Hecke

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {ι : Type u} [Fintype ι] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

section Data

variable {R A B : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] {x : ι → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- Maps that commute with modifications off the graphs are compatible with the isomorphisms. -/
theorem comm_isoOfOff {g : A →ₐ[k] B} {f : R →ₐ[k] A} {f' : R →ₐ[k] B} (hf : g.comp f = f')
    {S : SchemeTorsor G (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    (E : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) S)
    {S' T' : SchemeTorsor G (X ⊗ (Spec (.of B)).asOver (Spec (.of k)))}
    {y' : ι → ((Spec (.of B)).asOver (Spec (.of k)) ⟶ X)} (hx' : y' = paramTuple x f')
    (α' : S'.pullback (graphsComplementι y') ≅ T'.pullback (graphsComplementι y'))
    {e' : MapOver (X ◁ algHomEquivSpec f') T' P} (s : MapOver (X ◁ algHomEquivSpec g) S' S)
    {t : MapOver (X ◁ algHomEquivSpec g) T' (P.pullback (X ◁ algHomEquivSpec f))}
    (ht : t.hom ≫ P.pullbackFst _ = e'.hom) (hp : ∀ i, y' i = algHomEquivSpec g ≫ paramTuple x f i)
    (hs : (offOfIso e' (tupleMap_ι_whiskerLeft hx') (tupleMap_ι hx') α').hom ≫ s.hom =
      (offMap x P hf).hom ≫ E.hom) :
    α'.hom.hom ≫ T'.pullbackFst (graphsComplementι y') ≫ t.hom =
      (s.restrict (graphsComplementMap _ (paramTuple x f) y' hp)
        (graphsComplementMap_ι _ (paramTuple x f) y' hp)).hom ≫
        (isoOfOff (X ◁ algHomEquivSpec f) (graphsComplementι (paramTuple x f)) E).hom.hom ≫
          (P.pullback _).pullbackFst (graphsComplementι (paramTuple x f)) := by
  have h1 := offOfIso_isoOfOff E (graphsComplement.hom_ext
    ((tupleMap_ι (x := x) (f := f) rfl).trans (Category.id_comp _).symm))
    (tupleMap_ι_whiskerLeft rfl) (tupleMap_ι rfl)
  refine comm_of_offOfIso_comp (e := .ofPullback P _) (e' := e') ht (tupleMap_ι_whiskerLeft rfl)
    (tupleMap_ι_whiskerLeft hx') (offMap x P hf) (offMap_hom_fst hf) (tupleMap_comp hp hf rfl hx')
    (tupleMap_ι rfl) (tupleMap_ι hx') ?_
  rw [hs]
  exact congrArg ((offMap x P hf).hom ≫ ·) h1.symm

end Data

/-- A map of the bundles before modifications that commutes with these comes from a morphism of
points of the Hecke stack. -/
theorem exists_heckePointOf_hom {R A : CommAlgCat.{u} k}
    {x : ι → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
    {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} (M : Modification A x P)
    {h : HeckePoint X G ι} {f : R →ₐ[k] h.algebra} {hx : h.points = paramTuple x f}
    {e : MapOver (X ◁ algHomEquivSpec f) h.target P} (g : A ⟶ h.algebra)
    (hg : g.hom.comp M.map = f) (s : MapOver (X ◁ algHomEquivSpec g.hom) h.source M.source)
    (hs : (offOfIso e (tupleMap_ι_whiskerLeft hx) (tupleMap_ι hx) h.modification).hom ≫ s.hom =
      (offMap x P hg).hom ≫ M.off.hom) :
    ∃ m : HeckePoint.Hom (heckePointOf M) h, (heckeSource X G ι).map m = ⟨g, s⟩ ∧
      m.target.hom ≫ P.pullbackFst (X ◁ algHomEquivSpec M.map) = e.hom := by
  have hpts : ∀ i, h.points i = algHomEquivSpec g.hom ≫ paramTuple x M.map i :=
    fun i => (congrFun hx i).trans (paramTuple_comp hg i)
  have hw : (X ◁ algHomEquivSpec g.hom) ≫ X ◁ algHomEquivSpec M.map = X ◁ algHomEquivSpec f := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← algHomEquivSpec_comp, hg]
  let t : MapOver (X ◁ algHomEquivSpec g.hom) h.target (P.pullback (X ◁ algHomEquivSpec M.map)) :=
    (MapOver.ofPullback P _).lift e _ hw
  have ht : t.hom ≫ P.pullbackFst (X ◁ algHomEquivSpec M.map) = e.hom :=
    MapOver.lift_hom_fst _ _ _ hw
  have h1 := comm_isoOfOff hg M.off hx h.modification s ht hpts
  have h2 := by with_reducible exact h1 hs
  exact ⟨⟨g, hpts, s, t, h2⟩, rfl, ht⟩

variable {b : BunPoint X G} {x : ι → ((algSpec (CommRingCat.of k)).obj (op b.algebra) ⟶ X)}

/-- **A map of the bundles before modifications** of `b` that commutes with these comes from a
morphism. -/
theorem exists_sliceOf_hom_source {A : CommAlgCat.{u} k} (M : Modification A x b.torsor)
    {y : (targetSlice b x).obj} (g : A ⟶ (heckePt y).algebra)
    (hg : g.hom.comp M.map = (paramHom y).hom)
    (s : MapOver (X ◁ algHomEquivSpec g.hom) (heckePt y).source M.source)
    (hs : (offOfIso (bundleHom y).torsor (tupleMap_ι_whiskerLeft y.2.2) (tupleMap_ι y.2.2)
      (heckePt y).modification).hom ≫ s.hom = (offMap x b.torsor hg).hom ≫ M.off.hom) :
    ∃ φ : sliceOf M ⟶ y, (heckeSource X G ι).map φ.1 = ⟨g, s⟩ := by
  have h1 := exists_heckePointOf_hom M (hx := y.2.2) (e := (bundleHom y).torsor) g hg s
  obtain ⟨m, hm, ht⟩ := by with_reducible exact h1 hs
  refine ⟨CategoryOfElements.homMk _ _ m (Subtype.ext (BunPoint.Hom.ext ?_ ht)), hm⟩
  exact CommAlgCat.hom_ext ((congrArg (fun f => f.hom.comp M.map)
    (congrArg BunPoint.Hom.map hm)).trans hg)

end SatakeTheory.Hecke

end
