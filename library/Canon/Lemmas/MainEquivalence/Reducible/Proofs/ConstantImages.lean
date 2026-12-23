import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PuncturedImages

/-!
# Images of constant crystals from the complement of the zero section

Let a crystal on a vector bundle of rank `n` come from the base, where it is bounded by `a`.  Then
its image from the complement of the zero section to the base is the given crystal, up to a crystal
that is bounded by `a + 2 - n`.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.exists_retraction`: universal arrows between values of
  one functor.
* `MainEquivalence.exists_retraction_of_isUniversalArrowTo`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry AlgebraicGeometry Opposite Pretriangulated
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (derivedPullback moduleCrystal derivedPullbackCompModuleCrystal
  nonempty_moduleCrystal_shift_iso)

/-- If a functor `F` is bijective on the maps from `C` to the objects of a class, a universal arrow
from `F C` to `F E` gives a map from `E` to `C` with a fibre that the class does not see. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.exists_retraction {D D' : Type*} [Category* D]
    [Category* D'] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {F : D ⥤ D'} {C E : D}
    {u : F.obj C ⟶ F.obj E} (hu : F.IsUniversalArrowTo u) {𝒢 : ObjectProperty D}
    (hC : ∀ Y, 𝒢 Y → Function.Bijective (F.map : (C ⟶ Y) → _)) :
    ∃ φ : E ⟶ C, u ≫ F.map φ = 𝟙 _ ∧ ∀ {Φ Y : D} {i : Φ ⟶ E} {δ : C ⟶ Φ⟦(1 : ℤ)⟧},
      Triangle.mk i φ δ ∈ distTriang _ → 𝒢 Y → 𝒢 (Y⟦(1 : ℤ)⟧) → ∀ f : Φ ⟶ Y, f = 0 := by
  obtain ⟨φ, hφ⟩ := (hu C).2 (𝟙 _)
  replace hφ : u ≫ F.map φ = 𝟙 _ := hφ
  refine ⟨φ, hφ, fun {Φ Y i δ} h hY hY' f => ?_⟩
  have key (Y) (hY : 𝒢 Y) : Function.Bijective fun f : C ⟶ Y => φ ≫ f := by
    refine (Function.Bijective.of_comp_iff' (hu Y) _).1 ((congrArg Function.Bijective
      (funext fun f => ?_)).mp (hC Y hY))
    change _ = u ≫ F.map (φ ≫ f)
    rw [F.map_comp, reassoc_of% hφ]
  have h₁ : δ ≫ f⟦(1 : ℤ)⟧' = 0 := (key _ hY').1 <| by
    have h₂ : φ ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ h
    simp [reassoc_of% h₂]
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ h) (f⟦(1 : ℤ)⟧' ) h₁
  obtain ⟨g, rfl⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective g
  obtain ⟨g, rfl⟩ := (key Y hY).2 g
  have h₂ : i ≫ φ = 0 := comp_distTriang_mor_zero₁₂ _ h
  refine (shiftFunctor _ (1 : ℤ)).map_injective (hg.trans ?_)
  change (-i⟦(1 : ℤ)⟧' ) ≫ (φ ≫ g)⟦(1 : ℤ)⟧' = _
  rw [Preadditive.neg_comp, ← Functor.map_comp, reassoc_of% h₂, Limits.zero_comp, Functor.map_zero,
    neg_zero]

/-- A functor is as bijective on maps as one that equivalences identify with it. -/
theorem CategoryTheory.Functor.bijective_map_of_inv {C D C' D' : Type*} [Category* C]
    [Category* D] [Category* C'] [Category* D'] {F : C ⥤ D} {M : C ⥤ C'} {G : D ⥤ D'} {F' : C' ⥤ D'}
    [M.IsEquivalence] [G.IsEquivalence] (e : F ⋙ G ≅ M ⋙ F') {X Y : C'}
    (h : Function.Bijective (F.map : (M.inv.obj X ⟶ M.inv.obj Y) → _)) :
    Function.Bijective (F'.map : (X ⟶ Y) → _) := by
  refine F'.map_bijective_of_iso (M.asEquivalence.counitIso.app X) (M.asEquivalence.counitIso.app Y)
    ((Function.Bijective.of_comp_iff _ ((Functor.FullyFaithful.ofFullyFaithful M).map_bijective
      (M.inv.obj X) (M.inv.obj Y))).1 ?_)
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    (((e.app _).homCongr (e.app _)).bijective.comp
      (((Functor.FullyFaithful.ofFullyFaithful G).map_bijective _ _).comp h))
  exact (congrArg (e.inv.app _ ≫ ·) (e.hom.naturality f)).trans (Iso.inv_hom_id_app_assoc e _ _)

/-- Objects without maps to a class have no maps to it after an equivalence. -/
theorem CategoryTheory.Functor.eq_zero_of_forall_eq_zero {C C' : Type*} [Category* C] [Category* C']
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms C'] (M : C ⥤ C') [M.IsEquivalence] {Φ : C'}
    {Y : C} (h : ∀ f : Φ ⟶ M.obj Y, f = 0) (f : M.inv.obj Φ ⟶ Y) : f = 0 :=
  (M.asEquivalence.symm.toAdjunction.homEquiv Φ Y).injective ((h _).trans (h _).symm)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R A : CommAlgCat.{u} k} [Algebra.Smooth k R] [Algebra.Smooth k A] {p : R ⟶ A} {n : ℕ}
  {x : Fin n → A} (hx : BunUnipotent.IsFreeExtension p x) {a : ℤ}

include hx

/-- Maps from a complex to high complexes are seen on the complement of the zero section. -/
theorem bijective_map_of_isFreeExtension
    {C : DerivedCategory (ModuleCat.{u} (differentialOperators k R))} (ha : C.IsLE a) {m : ℤ}
    (hm : a - m < n - 1) {Y : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (hY : Y.IsGE m) : Function.Bijective ((derivedPullback p.hom ⋙ derivedPullback
      (IsScalarTower.toAlgHom k A (UnimodularCover x))).map : (C ⟶ Y) → _) := by
  obtain ⟨_, _⟩ := hx.full_faithful_derivedPullback
  let r := derivedPullback (IsScalarTower.toAlgHom k A (UnimodularCover x))
  have h : (Y⟦m⟧).IsGE 0 := DerivedCategory.TStructure.t.isGE_shift Y m _ 0 (by omega)
  let i := (derivedPullback p.hom).mapIso (shiftShiftNeg Y m).symm ≪≫
    ((derivedPullback p.hom).commShiftIso (-m)).app _
  have h₁ := bijective_map_unimodularCover_of_isFreeExtension hx h
    (isLE_derivedPullback p.hom ha) (j := -m) (by omega)
  have h₂ : Function.Bijective (r.map : ((derivedPullback p.hom).obj C ⟶ _) → _) :=
    (Function.Bijective.of_comp_iff' (r.mapIso i).homToEquiv.bijective _).1 ((congrArg
      Function.Bijective (funext fun f => r.map_comp f i.hom)).mp
        (h₁.comp i.homToEquiv.bijective))
  exact h₂.comp ⟨(derivedPullback p.hom).map_injective, (derivedPullback p.hom).map_surjective⟩

/-- **Images of constant crystals from the complement of the zero section** are the given crystal,
up to a crystal that is low if the rank is large. -/
theorem exists_retraction_of_isUniversalArrowTo
    {C E : SchemeCrystals ((algSpec (.of k)).obj (op R))}
    (ha : ((moduleCrystal k R).inv.obj C).IsLE a)
    {u : (schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map p.op)).obj C ⟶
      (schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map p.op)).obj E}
    (hu : (schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map p.op)).IsUniversalArrowTo u) :
    ∃ φ : E ⟶ C, u ≫ (schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map p.op)).map φ = 𝟙 _ ∧
      ∀ {Φ : _} {i : Φ ⟶ E} {δ : C ⟶ Φ⟦(1 : ℤ)⟧}, Triangle.mk i φ δ ∈ distTriang _ →
        ((moduleCrystal k R).inv.obj Φ).IsLE (a + 2 - n) := by
  have := Algebra.Smooth.comp k A (UnimodularCover x)
  let M : _ ⥤ SchemeCrystals ((algSpec (.of k)).obj (op R)) := moduleCrystal k R
  have : M.IsEquivalence := inferInstanceAs (moduleCrystal k R).IsEquivalence
  let r := derivedPullback (IsScalarTower.toAlgHom k A (UnimodularCover x))
  have e : (derivedPullback p.hom ⋙ r) ⋙ moduleCrystal k _ ≅
      M ⋙ schemeInverse (unimodularMap x ≫ (algSpec (.of k)).map p.op) :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (derivedPullback p.hom)
        (derivedPullbackCompModuleCrystal (IsScalarTower.toAlgHom k A (UnimodularCover x))) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (derivedPullbackCompModuleCrystal p.hom) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft M (eqToIso (schemeInverse_comp _ _).symm)
  obtain ⟨φ, h, h'⟩ := hu.exists_retraction (𝒢 := fun Y => (M.inv.obj Y).IsGE (a + 2 - n))
    fun Y hY => Functor.bijective_map_of_inv e
      (bijective_map_of_isFreeExtension hx ha (m := a + 2 - n) (by omega) hY)
  let t : Triangulated.TStructure (DerivedCategory (ModuleCat.{u} (differentialOperators k R))) :=
    DerivedCategory.TStructure.t
  refine ⟨φ, h, fun {Φ i δ} hT => (t.isLE_iff_orthogonal _ (a + 3 - n) (by omega) _).2 fun Y f hY =>
    M.eq_zero_of_forall_eq_zero (h' hT ?_ ?_) f⟩
  · have := t.isGE_of_ge Y (a + 2 - n) (a + 3 - n) (by omega)
    exact t.isGE_of_iso (show Y ≅ _ from M.asEquivalence.unitIso.app Y) _
  · have := t.isGE_shift Y (a + 3 - n) 1 (a + 2 - n) (by omega)
    obtain ⟨j⟩ := nonempty_moduleCrystal_shift_iso k R Y 1
    exact t.isGE_of_iso
      (show Y⟦(1 : ℤ)⟧ ≅ _ from M.asEquivalence.unitIso.app _ ≪≫ M.inv.mapIso j) _

end MainEquivalence
