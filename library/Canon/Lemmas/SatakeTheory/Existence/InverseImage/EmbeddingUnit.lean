import Canon.Lemmas.SatakeTheory.IndProper.ClosedImmersion.Devissage

/-!
# Functors that undo closed direct images

A functor that agrees with the derived adjoint of a closed direct image on complexes bounded above
undoes the direct image of modules, as the unit of the adjunction is invertible there.

## Main results

* `SatakeTheory.nonempty_embeddingImage_comp_iso`.
-/

noncomputable section

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite ClassicalLanglands DerivedCategory
  SatakeTheory.ClosedImmersion

namespace SatakeTheory

/-- If `L` lies over `P` and its right adjoint `R` is `S` on the image of `P`, then `S` undoes `P`
where the unit is invertible. -/
theorem nonempty_comp_iso_of_unit {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {P : A ⥤ B} {sA : A ⥤ C} {sB : B ⥤ D} {L : C ⥤ D} {R S : D ⥤ C}
    (i : sA ⋙ L ≅ P ⋙ sB) (adj : L ⊣ R) (hu : ∀ M, IsIso (adj.unit.app (sA.obj M)))
    {t : ObjectProperty D} (ht : ∀ M, t (sB.obj M)) (e : t.ι ⋙ R ≅ t.ι ⋙ S) :
    Nonempty (P ⋙ sB ⋙ S ≅ sA) :=
  have : IsIso (Functor.whiskerLeft sA adj.unit) := (NatTrans.isIso_iff_isIso_app _).2 hu
  ⟨(Functor.isoWhiskerLeft (P ⋙ t.lift sB ht) e).symm ≪≫ Functor.isoWhiskerRight i.symm R ≪≫
    (asIso (Functor.whiskerLeft sA adj.unit)).symm⟩

/-- A module in one degree is bounded. -/
theorem bounded_singleFunctor_obj {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    (n : ℤ) (M : C) : TStructure.t.bounded ((singleFunctor C n).obj M) :=
  ⟨⟨n, inferInstanceAs (((singleFunctor C n).obj M).IsGE n)⟩,
    ⟨n, inferInstanceAs (((singleFunctor C n).obj M).IsLE n)⟩⟩

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)] [HasDerivedCategory.{w'} (SheafOfModules.{u} R')]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]

/-- A functor that is the derived adjoint of a closed direct image on complexes bounded above undoes
the direct image. -/
theorem nonempty_embeddingImage_comp_iso (hf : Topology.IsClosedEmbedding f)
    (hT : ∀ N : SheafOfModules.{u} R', IsAnnihilated (T.sheafTensorOnSheaves.obj N))
    (hflat : T.IsStalkFlat) (h : IsKashiwaraNear T)
    {S : DerivedCategory (SheafOfModules.{u} R) ⥤ DerivedCategory (SheafOfModules.{u} R')}
    (e : (TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙
        kInjectiveDerived T.embeddingRestriction ≅ TStructure.t.minus.ι ⋙ S) (n : ℤ) :
    Nonempty (T.embeddingImage ⋙ singleFunctor _ n ⋙ S ≅ singleFunctor _ n) := by
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  exact nonempty_comp_iso_of_unit (T.embeddingImage.mapDerivedCategorySingleFunctor n)
    (T.derivedEmbeddingAdjunction hf hT)
    (fun M => isIso_derivedEmbeddingAdjunction_unit_app T hf _ hflat h
      (bounded_singleFunctor_obj n M))
    (fun M => (bounded_singleFunctor_obj n M).2) e

end SatakeTheory
