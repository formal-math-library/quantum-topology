import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.EquivalentCategories

/-!
# Functors of two complexes on injective complexes, in equivalent abelian categories

Let functors `H` and `H'` of two complexes `K` and `L` correspond to each other under an equivalence
of abelian categories. If `H` respects the quasi-isomorphisms between pairs such that `L` consists
of injective objects, so does `H'`.

## Main results

* `WebsterWilliamson.derives_of_equivalentCategories`
-/

open CategoryTheory Functor DerivedCategory HomotopicalAlgebra

noncomputable section

namespace WebsterWilliamson

instance {C D : Type*} [Category* C] [Category* D] (W : MorphismProperty C)
    (W' : MorphismProperty D) [W.RespectsIso] [W'.RespectsIso] : (W.prod W').RespectsIso :=
  inferInstanceAs (W.inverseImage (CategoryTheory.Prod.fst C D) ⊓
    W'.inverseImage (CategoryTheory.Prod.snd C D)).RespectsIso

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {T : A ⥤ B}
  [T.Additive] [T.IsEquivalence]

instance : (CochainComplex.Plus.quasiIso A).RespectsIso :=
  inferInstanceAs ((HomologicalComplex.quasiIso A (.up ℤ)).inverseImage _).RespectsIso

theorem quasiIsoPairs_map_iff {K L : (CochainComplex.Plus A)ᵒᵖ × CochainComplex.Plus A}
    (f : K ⟶ L) :
    quasiIsoPairs B ((T.mapCochainComplexPlus.op.prod T.mapCochainComplexPlus).map f) ↔
      quasiIsoPairs A f :=
  and_congr (HomologicalComplex.quasiIso_map_iff_of_preservesHomology f.1.unop.hom T)
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology f.2.hom T)

theorem injective_of_iso {K : CochainComplex.Plus A} {L : CochainComplex.Plus B}
    (e : T.mapCochainComplexPlus.obj K ≅ L) (hL : ∀ n, Injective (L.obj.X n)) (n : ℤ) :
    Injective (K.obj.X n) :=
  (T.asEquivalence.map_injective_iff _).1 (.of_iso
    ((HomologicalComplex.eval _ _ n).mapIso ((CochainComplex.Plus.ι B).mapIso e.symm)) (hL n))

variable [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] [EnoughInjectives B]
  {H : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤ CochainComplex A ℤ}
  {H' : (CochainComplex B ℤ)ᵒᵖ × CochainComplex B ℤ ⥤ CochainComplex B ℤ}

open CochainComplex.Plus.modelCategoryQuillen

/-- If a functor of two complexes respects quasi-isomorphisms between pairs whose second complex
consists of injective objects, so does a functor that corresponds to it under an equivalence of
abelian categories. -/
theorem derives_of_equivalentCategories
    (φ : (T.mapHomologicalComplex _).op.prod (T.mapHomologicalComplex _) ⋙ H' ≅
      H ⋙ T.mapHomologicalComplex _)
    (h : (injectivePairs A).Derives ((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙
      H ⋙ Q)) :
    (injectivePairs B).Derives ((CochainComplex.Plus.ι B).op.prod (CochainComplex.Plus.ι B) ⋙
      H' ⋙ Q) := by
  intro P P' f hf
  let E := T.mapCochainComplexPlus.op.prod T.mapCochainComplexPlus
  let F := (CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q
  let F' := (CochainComplex.Plus.ι B).op.prod (CochainComplex.Plus.ι B) ⋙ H' ⋙ Q
  let K P := E.objPreimage ((injectivePairs B).functor.obj P)
  let i P : E.obj (K P) ≅ (injectivePairs B).functor.obj P := E.objObjPreimageIso _
  let g := (i P).hom ≫ (injectivePairs B).functor.map f ≫ (i P').inv
  let K' P : (CochainComplex.Plus A)ᵒᵖ × FibrantObject (CochainComplex.Plus A) :=
    ((K P).1, ⟨(K P).2, (CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff _).2
      (injective_of_iso ((CategoryTheory.Prod.snd _ _).mapIso (i P))
        ((CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff _).1 P.2.property))⟩)
  let g' : K' P ⟶ K' P' := ((E.preimage g).1, ObjectProperty.homMk (E.preimage g).2)
  have hg : quasiIsoPairs B g := ((quasiIsoPairs B).cancel_left_of_respectsIso _ _).2
    (((quasiIsoPairs B).cancel_right_of_respectsIso _ _).2 ((injectivePairs B).map _ hf))
  have : IsIso (F.map (E.preimage g)) :=
    h g' ((quasiIsoPairs_map_iff (T := T) _).1 (by rwa [E.map_preimage]))
  have : IsIso ((E ⋙ F').map (E.preimage g)) := (NatIso.isIso_map_iff (boundedPairsIso T φ) _).1
    (inferInstanceAs (IsIso (T.mapDerivedCategory.map (F.map (E.preimage g)))))
  have hg' : F'.map g = F'.map (i P).hom ≫ F'.map ((injectivePairs B).functor.map f) ≫
    F'.map (i P').inv := (F'.map_comp _ _).trans (congrArg _ (F'.map_comp _ _))
  exact (isIso_comp_right_iff _ (F'.map (i P').inv)).1 ((isIso_comp_left_iff (F'.map (i P).hom) _).1
    (hg' ▸ E.map_preimage g ▸ this))

end WebsterWilliamson
