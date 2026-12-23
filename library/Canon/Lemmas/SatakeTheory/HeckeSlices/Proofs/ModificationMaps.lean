import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.CompatibleModifications

/-!
# Maps of the bundles before modifications

A morphism of modifications of a bundle gives a map of the bundles before them that commutes with
the modifications. Such maps factor through inverse images of modifications.

## Main results

* `SatakeTheory.HeckeSlices.IsPushBy.exists_lift`
* `SatakeTheory.HeckeSlices.isPushBy_modification`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands LanglandsStatement LanglandsSpectral

namespace SatakeTheory.HeckeSlices

section Push

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {ι : Type u} [Fintype ι] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

section Tuples

variable {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {B : Type u} [CommRing B] [Algebra k B] {C : Type u} [CommRing C] [Algebra k C]
  {x : ι → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- A map to a modification factors through its inverse images. -/
theorem IsPushBy.exists_lift {M : Modification A x P} {M' : Modification B x P}
    {M'' : Modification C x P} {g : A →ₐ[k] B} {g' : B →ₐ[k] C} {q : A →ₐ[k] C}
    (hq : g'.comp g = q) {n : MapOver (X ◁ algHomEquivSpec g) M'.source M.source}
    (hn : IsPushBy n) {m : MapOver (X ◁ algHomEquivSpec q) M''.source M.source}
    (hm : IsPushBy m) : ∃ l : MapOver (X ◁ algHomEquivSpec g') M''.source M'.source,
      l.hom ≫ n.hom = m.hom ∧ IsPushBy l := by
  subst hq
  obtain ⟨hg, hn⟩ := hn
  obtain ⟨h, hm⟩ := hm
  have hg' : g'.comp M'.map = M''.map := by rw [← hg, ← h, AlgHom.comp_assoc]
  have hw : (X ◁ algHomEquivSpec g') ≫ X ◁ algHomEquivSpec g =
      X ◁ algHomEquivSpec (g'.comp g) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← algHomEquivSpec_comp]
  refine ⟨n.lift m _ hw, MapOver.lift_hom_fst _ _ _ hw, hg', n.isPullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, MapOver.lift_hom_fst, hm, Category.assoc, hn, ← Category.assoc,
      Modification.offMap_comp hg hg' h]
  · rw [Category.assoc, (n.lift m _ hw).isPullback.w, reassoc_of% M''.off.isPullback.w,
      Category.assoc, M'.off.isPullback.w, reassoc_of% (offMap x P hg').isPullback.w,
      complementMap_ι]

/-- A modification maps to its inverse image. -/
theorem isPushBy_push (M : Modification A x P) (g : A →ₐ[k] B) :
    IsPushBy (M := M) (M' := M.push g) (.ofPullback M.source _) :=
  ⟨rfl, MapOver.lift_hom_fst _ _ _ rfl⟩

variable {y : ι → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
  {y' : ι → ((Spec (.of B)).asOver (Spec (.of k)) ⟶ X)}
  {S T : SchemeTorsor G (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {S' T' : SchemeTorsor G (X ⊗ (Spec (.of B)).asOver (Spec (.of k)))}
  {g : A →ₐ[k] B} {f : R →ₐ[k] A} {f' : R →ₐ[k] B}

/-- Maps of the bundles before two modifications, by their parts. -/
theorem isPushBy_mk_iff
    {E : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) S}
    {E' : MapOver (graphsComplementι (paramTuple x f')) (P.pullback (offToBase x f')) S'}
    {s : MapOver (X ◁ algHomEquivSpec g) S' S} :
    IsPushBy (M := ⟨f, S, E⟩) (M' := ⟨f', S', E'⟩) s ↔
      ∃ hf : g.comp f = f', E'.hom ≫ s.hom = (offMap x P hf).hom ≫ E.hom :=
  Iff.rfl

variable {hx : y = paramTuple x f} {hx' : y' = paramTuple x f'}
  {α : S.pullback (graphsComplementι y) ≅ T.pullback (graphsComplementι y)}
  {α' : S'.pullback (graphsComplementι y') ≅ T'.pullback (graphsComplementι y')}
  {e : MapOver (X ◁ algHomEquivSpec f) T P} {e' : MapOver (X ◁ algHomEquivSpec f') T' P}

/-- Maps of bundles that commute with isomorphisms off the graphs. -/
theorem isPushBy_modificationOfData (hp : ∀ i, y' i = algHomEquivSpec g ≫ y i)
    (hf : g.comp f = f') (s : MapOver (X ◁ algHomEquivSpec g) S' S)
    (t : MapOver (X ◁ algHomEquivSpec g) T' T)
    (comm : α'.hom.hom ≫ T'.pullbackFst (graphsComplementι y') ≫ t.hom =
      (s.restrict (graphsComplementMap _ y y' hp) (graphsComplementMap_ι _ y y' hp)).hom ≫
        α.hom.hom ≫ T.pullbackFst (graphsComplementι y))
    (he : t.hom ≫ e.hom = e'.hom) :
    IsPushBy (M := modificationOfData f hx α e) (M' := modificationOfData f' hx' α' e') s :=
  isPushBy_mk_iff.2 ⟨hf, offOfIso_comp comm he (tupleMap_ι_whiskerLeft hx)
    (tupleMap_ι_whiskerLeft hx') (offMap x P hf) (offMap_hom_fst hf) (tupleMap_comp hp hf hx hx')
    (tupleMap_ι hx) (tupleMap_ι hx')⟩

end Tuples

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Morphisms of points of the Hecke stack over a bundle. -/
theorem isPushBy_modificationOf {R : CommAlgCat.{u} k}
    {x : ι → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
    {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {h h' : HeckePoint X G ι}
    (m : HeckePoint.Hom h h') {f : R →ₐ[k] h.algebra} {f' : R →ₐ[k] h'.algebra}
    (hf : m.map.hom.comp f = f') (hx : h.points = paramTuple x f)
    (hx' : h'.points = paramTuple x f') (e : MapOver (X ◁ algHomEquivSpec f) h.target P)
    (e' : MapOver (X ◁ algHomEquivSpec f') h'.target P) (he : m.target.hom ≫ e.hom = e'.hom) :
    IsPushBy (M := modificationOf h f hx e) (M' := modificationOf h' f' hx' e') m.source :=
  isPushBy_modificationOfData (g := m.map.hom) m.points_eq hf m.source m.target
    m.modification_comm he

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **A morphism of modifications** is given by a map of the bundles before them. -/
theorem isPushBy_modification {b : BunPoint X G} {x : ι → (specOver b.algebra ⟶ X)}
    {y y' : (Hecke.targetSlice b x).obj} (φ : y ⟶ y') :
    IsPushBy (M := Hecke.modification y) (M' := Hecke.modification y')
      (show HeckePoint.Hom _ _ from φ.1).source := by
  have h := Hecke.bundleHom_comp φ
  refine isPushBy_modificationOf (show HeckePoint.Hom _ _ from φ.1) ?_ _ _ _ _ ?_
  · exact congrArg CommAlgCat.Hom.hom (congrArg BunPoint.Hom.map h)
  · exact congrArg (fun m : BunPoint.Hom b _ => m.torsor.hom) h

end Push

end SatakeTheory.HeckeSlices

end
