import Canon.Lemmas.Subfactor.UnitaryBimodEquivalenceLift
import Canon.Lemmas.TensorCat.UnitaryEquivalenceInverse

/-!
# Comparison of unitary monoidal equivalences onto bimodules

A unitary monoidal equivalence onto a class of bimodules is unique up to a unitary monoidal
equivalence of its source, and this holds for the even part of a subfactor.

## Main results

* `Subfactor.EvenPart.UnitaryMonoidalEquivalence.exists_comparison`: two unitary monoidal
  equivalences onto the even part differ by a unitary monoidal equivalence.
* `Subfactor.EvenPart.UnitaryMonoidalEquivalence.compLeft`: a unitary monoidal equivalence may be
  put before one onto the even part.
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory TensorProduct TensorCat

namespace Subfactor

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  {K : ObjectProperty (BimodCatB ℂ A)} [K.IsMonoidal]
  {U : Type u₁} [Category.{v₁} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
  [DaggerCategory U]
  {U' : Type u₂} [Category.{v₂} U'] [Preadditive U'] [Linear ℂ U'] [MonoidalCategory U']
  [DaggerCategory U']
  {G : U ⥤ K.FullSubcategory} [G.Monoidal] {φ : ∀ u, BimodPairing (G.obj u).obj.toModuleCat}
  {G' : U' ⥤ K.FullSubcategory} [G'.Monoidal] {φ' : ∀ u, BimodPairing (G'.obj u).obj.toModuleCat}

omit [StarModule ℂ A] [Preadditive U] [Linear ℂ U] [DaggerCategory U] in
/-- The unit of the image of an algebra. -/
theorem mapMon_lift_one (m : Mon U) :
    ((FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ).mapMon.obj m).mon.one.hom =
      (G.mapMon.obj m).mon.one :=
  ObjectProperty.hom_ext _ (congrArg (· ≫ (G.map m.mon.one).hom) (Category.id_comp _))

omit [StarModule ℂ A] [Preadditive U] [Linear ℂ U] [DaggerCategory U] in
/-- The product of the image of an algebra. -/
theorem mapMon_lift_mul (m : Mon U) :
    ((FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ).mapMon.obj m).mon.mul.hom =
      (G.mapMon.obj m).mon.mul :=
  ObjectProperty.hom_ext _ (congrArg (· ≫ (G.map m.mon.mul).hom) (Category.id_comp _))

omit [StarModule ℂ A] [Preadditive U] [Linear ℂ U] [DaggerCategory U] [Preadditive U']
  [Linear ℂ U'] [DaggerCategory U'] in
/-- Algebras with isomorphic images remain so when the images have inner products. -/
theorem nonempty_mapMon_lift_iso (m : Mon U) (m' : Mon U')
    (i : G.mapMon.obj m ≅ G'.mapMon.obj m') : Nonempty
      ((FormBimod.lift K (G ⋙ K.ι) (fun u => (G.obj u).property) φ).mapMon.obj m ≅
        (FormBimod.lift K (G' ⋙ K.ι) (fun u => (G'.obj u).property) φ').mapMon.obj m') :=
  ⟨Mon.mkIso (InducedCategory.isoMk ((Mon.forget _).mapIso i))
    (InducedCategory.hom_ext ((congrArg (· ≫ i.hom.hom) (mapMon_lift_one m)).trans
      ((IsMonHom.one_hom i.hom.hom).trans (mapMon_lift_one m').symm)))
    (InducedCategory.hom_ext ((congrArg (· ≫ i.hom.hom) (mapMon_lift_mul m)).trans
      ((IsMonHom.mul_hom i.hom.hom).trans
        (congrArg ((i.hom.hom ⊗ₘ i.hom.hom) ≫ ·) (mapMon_lift_mul m').symm))))⟩

/-- **Two unitary monoidal equivalences onto the same bimodules** differ by a unitary monoidal
equivalence, which carries along algebras. -/
theorem IsUnitaryBimodEquivalence.exists_comparison (h : IsUnitaryBimodEquivalence G φ)
    (h' : IsUnitaryBimodEquivalence G' φ') :
    ∃ (F : U ⥤ U') (_ : F.Monoidal), IsUnitaryMonoidalEquivalence F ∧
      ∀ (m : Mon U) (m' : Mon U'), Nonempty (G.mapMon.obj m ≅ G'.mapMon.obj m') →
        Nonempty (F.mapMon.obj m ≅ m') := by
  have h₁ := ((isUnitaryBimodEquivalence_iff_isUnitaryMonoidalEquivalence_lift G φ).1 h).2
  have h₂ := ((isUnitaryBimodEquivalence_iff_isUnitaryMonoidalEquivalence_lift G' φ').1 h').2
  obtain ⟨I, _, hI, -, hm⟩ := h₂.exists_inverse FormBimod.dagger_tensorHom
  refine ⟨_ ⋙ I, inferInstance, h₁.comp hI, fun m m' ⟨i⟩ => ?_⟩
  obtain ⟨j⟩ := nonempty_mapMon_lift_iso (φ := φ) (φ' := φ') m m' i
  obtain ⟨k⟩ := hm m'
  exact ⟨(Functor.mapMonCompIso (G := I)).app m ≪≫ I.mapMon.mapIso j ≪≫ k⟩

/-- **A unitary monoidal equivalence followed by one onto bimodules** is one onto bimodules. -/
theorem IsUnitaryBimodEquivalence.comp_left (h : IsUnitaryBimodEquivalence G φ) (F : U' ⥤ U)
    [F.Monoidal] (hF : IsUnitaryMonoidalEquivalence F) :
    IsUnitaryBimodEquivalence (F ⋙ G) fun u => φ (F.obj u) :=
  have h1 := (isUnitaryBimodEquivalence_iff_isUnitaryMonoidalEquivalence_lift G φ).1 h
  (isUnitaryBimodEquivalence_iff_isUnitaryMonoidalEquivalence_lift (F ⋙ G) _).2
    ⟨h1.1, hF.comp h1.2⟩

section EvenPart

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {hN : N.IsIIOneFactor} {hM : M.IsIIOneFactor} {hNM : N ≤ M}
  {hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤}

/-- **Two unitary monoidal equivalences onto the even part** of a subfactor differ by a unitary
monoidal equivalence, which carries along algebras. -/
theorem EvenPart.UnitaryMonoidalEquivalence.exists_comparison
    (L : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin)
    (L' : EvenPart.UnitaryMonoidalEquivalence U' N M hN hM hNM hfin) :
    ∃ (F : U ⥤ U') (_ : F.Monoidal), IsUnitaryMonoidalEquivalence F ∧
      ∀ (m : Mon U) (m' : Mon U'), Nonempty (L.functor.mapMon.obj m ≅ L'.functor.mapMon.obj m') →
        Nonempty (F.mapMon.obj m ≅ m') :=
  @IsUnitaryBimodEquivalence.exists_comparison _ _ _ (comapStarRing N M)
    (comapCStarAlgebra N M).toStarModule (IsEvenBimodule _) _ U _ _ _ _ _ U' _ _ _ _ _ L.functor
    L.monoidal L.form L'.functor L'.monoidal L'.form L.isUnitaryBimodEquivalence
    L'.isUnitaryBimodEquivalence

/-- A unitary monoidal equivalence followed by one onto the even part. -/
noncomputable def EvenPart.UnitaryMonoidalEquivalence.compLeft
    (L : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) (F : U' ⥤ U) [F.Monoidal]
    (hF : IsUnitaryMonoidalEquivalence F) :
    EvenPart.UnitaryMonoidalEquivalence U' N M hN hM hNM hfin where
  functor := F ⋙ L.functor
  form u := L.form (F.obj u)
  isUnitaryBimodEquivalence := @IsUnitaryBimodEquivalence.comp_left _ _ _ (comapStarRing N M)
    (comapCStarAlgebra N M).toStarModule (IsEvenBimodule _) _ U _ _ _ _ _ U' _ _ _ _ _ L.functor
    L.monoidal L.form L.isUnitaryBimodEquivalence F _ hF

end EvenPart

end Subfactor
