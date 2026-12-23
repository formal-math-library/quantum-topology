import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.Criterion

/-!
# Right derived functors of functors of two complexes, after an exact embedding

Let `ι` be an exact embedding of abelian categories, and `H` a functor of two complexes. Suppose that
the cohomology of `ι (H K L)` has natural maps to the values `ι (X K L)` of functors in the derived
category, which are isomorphisms if `L` consists of injective objects. Then `H` has a right derived
functor in both variables, and the functors `X` are its cohomology.

## Main results

* `WebsterWilliamson.hasRightDerivedFunctor_of_embedding`: the right derived functor exists.
* `WebsterWilliamson.isIso_rightDerived_of_embedding`: its values, if `L` consists of injective
  objects.
* `WebsterWilliamson.nonempty_homology_iso_of_embedding`: its cohomology.
-/

open CategoryTheory DerivedCategory Functor Limits Opposite

noncomputable section

namespace WebsterWilliamson

variable {A B V : Type*} [Category* A] [Category* B] [Category* V] [Abelian A] [Abelian B]
  [Abelian V] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory V] {ι : B ⥤ V}
  [ι.Full] [ι.Faithful] [ι.Additive] [PreservesFiniteLimits ι] [PreservesFiniteColimits ι]
  {H : (CochainComplex A ℤ)ᵒᵖ × CochainComplex A ℤ ⥤ CochainComplex B ℤ}
  {X : ℤ → (Plus A)ᵒᵖ × Plus A ⥤ B} {T : ℤ → (Plus A)ᵒᵖ × Plus A ⥤ V} (c : ∀ j, X j ⋙ ι ≅ T j)
  (t : ∀ j, ((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙
    (H ⋙ ι.mapHomologicalComplex _) ⋙ Q) ⋙ homologyFunctor V j ⟶ derivedPairs A ⋙ T j)
  (ht : ∀ j (K I : CochainComplex.Plus A), (∀ n, Injective (I.obj.X n)) →
    IsIso ((t j).app (op K, I)))

/-- The cohomology of `ι (H K L)` is that of `H K L`. -/
def embeddedHomologyIso (j : ℤ) : (((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙
      H ⋙ Q) ⋙ homologyFunctor B j) ⋙ ι ≅
    ((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙
      (H ⋙ ι.mapHomologicalComplex _) ⋙ Q) ⋙ homologyFunctor V j :=
  isoWhiskerLeft ((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H)
    (isoWhiskerLeft Q (ι.mapDerivedHomologyIso j).symm ≪≫
      isoWhiskerRight ι.mapDerivedCategoryFactors (homologyFunctor V j))

/-- The maps from the cohomology of `H K L`, before the embedding. -/
def embeddedMap (j : ℤ) : ((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q) ⋙
    homologyFunctor B j ⟶ derivedPairs A ⋙ X j :=
  ((FullyFaithful.ofFullyFaithful ι).whiskeringRight _).preimage
    ((embeddedHomologyIso j).hom ≫ t j ≫ whiskerLeft (derivedPairs A) (c j).inv)

theorem whiskerRight_embeddedMap (j : ℤ) : whiskerRight (embeddedMap c t j) ι =
    (embeddedHomologyIso j).hom ≫ t j ≫ whiskerLeft (derivedPairs A) (c j).inv :=
  ((FullyFaithful.ofFullyFaithful ι).whiskeringRight _).map_preimage _

include ht

theorem isIso_embeddedMap (j : ℤ) (K I : CochainComplex.Plus A) (hI : ∀ n, Injective (I.obj.X n)) :
    IsIso ((embeddedMap c t j).app (op K, I)) := by
  have : IsIso ((t j).app (op K, I)) := ht j K I hI
  have h : ι.map ((embeddedMap c t j).app (op K, I)) = (embeddedHomologyIso j).hom.app (op K, I) ≫
      (t j).app (op K, I) ≫ (c j).inv.app ((derivedPairs A).obj (op K, I)) :=
    congr_app (whiskerRight_embeddedMap c t j) _
  have : IsIso (ι.map ((embeddedMap c t j).app (op K, I))) := by
    rw [h]
    infer_instance
  exact isIso_of_reflects_iso _ ι

variable [EnoughInjectives A]

include c

/-- A functor of two complexes has a right derived functor in both variables, if its cohomology on
complexes of injective objects is a functor in the derived category. -/
theorem hasRightDerivedFunctor_of_embedding :
    ((CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q).HasRightDerivedFunctor
      (quasiIsoPairs A) :=
  hasRightDerivedFunctor_of_isIso (embeddedMap c t) (isIso_embeddedMap c t ht)

variable {RF : (Plus A)ᵒᵖ × Plus A ⥤ DerivedCategory B}
  (α : (CochainComplex.Plus.ι A).op.prod (CochainComplex.Plus.ι A) ⋙ H ⋙ Q ⟶ derivedPairs A ⋙ RF)
  [RF.IsRightDerivedFunctor α (quasiIsoPairs A)]

/-- A right derived functor does not change the values on complexes of injective objects. -/
theorem isIso_rightDerived_of_embedding {P} (hP : ∀ n, Injective (P.2.obj.X n)) :
    IsIso (α.app P) :=
  isIso_rightDerived_app (embeddedMap c t) (isIso_embeddedMap c t ht) α P.1.unop hP

include α in
/-- The functors `T j` are the cohomology of the right derived functor. -/
theorem nonempty_homology_iso_of_embedding (j : ℤ) :
    Nonempty (RF ⋙ homologyFunctor B j ⋙ ι ≅ T j) :=
  let ⟨e, _⟩ :=
    exists_homology_rightDerived_iso (embeddedMap c t) (isIso_embeddedMap c t ht) RF α j
  ⟨isoWhiskerRight e ι ≪≫ c j⟩

end WebsterWilliamson
