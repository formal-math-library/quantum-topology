import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.DerivedPointModel
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.MultiplicativeWeights

/-!
# Sheaves on a product with the classifying stack of the multiplicative group

## Main result

* `MainEquivalence.full_faithful_pullbackColourMap_fst`: sheaves on a prestack are a full
  subcategory of those on its product with the classifying stack of the multiplicative group.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral SatakeTheory

namespace MainEquivalence

/-- **Inverse images along the projection from a product with the classifying stack** of the
multiplicative group are full and faithful. -/
theorem full_faithful_pullbackColourMap_fst {k : Type u} [Field k] [CharZero k]
    [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {BL : Prestack k}
    {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
    (hηL : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ηL) (Y : Prestack k) :
    (pullbackColourMap hm (prod.fst Y BL)).Full ∧
      (pullbackColourMap hm (prod.fst Y BL)).Faithful := by
  obtain ⟨L, hL⟩ := RK1.exists_isGeneratingLineBundle hηL
  obtain ⟨g, hg, -⟩ := hL.1.exists_sheafClass_zpow
  have h : IsPointwiseEquivalence (prod.lift (prod.snd Y BL) (prod.fst Y BL)) :=
    have h (A B : Prestack k) : prod.lift (prod.snd A B) (prod.fst A B) ≫
        prod.lift (prod.snd B A) (prod.fst B A) = 𝟙 _ :=
      prod.hom_ext (by rw [Category.assoc, prod.lift_fst, prod.lift_snd, Category.id_comp])
        (by rw [Category.assoc, prod.lift_snd, prod.lift_fst, Category.id_comp])
    have : IsIso (prod.lift (prod.snd Y BL) (prod.fst Y BL)) := ⟨_, h Y BL, h BL Y⟩
    isPointwiseEquivalence_of_isIso _
  have hw := Tori.hasWeights_zpow hηL hL hg (prod.snd Y BL) (prod.fst Y BL) h
  obtain ⟨o, ho⟩ := Tori.exists_toSkeleton_eq fun l : ℤ =>
    pullbackClass (prod.snd Y BL) (Units.val (g ^ l))
  have h₁ := (hw o ho).full 0
  have h₂ := (hw o ho).faithful 0
  obtain ⟨e⟩ : Nonempty (o 0 ≅ 𝟙_ _) := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
    rw [ho, zpow_zero, Units.val_one, map_one]
    rfl)
  let i : LanglandsSpectral.colourPullback (prod.fst Y BL) ⋙ tensorRight (o 0) ≅
      pullbackColourMap hm (prod.fst Y BL) := Functor.isoWhiskerLeft _
    ((tensoringRight _).mapIso e ≪≫ rightUnitorNatIso _) ≪≫ Functor.rightUnitor _
  exact ⟨.of_iso i, .of_iso i⟩

end MainEquivalence

end
