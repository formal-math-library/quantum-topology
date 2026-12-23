import Canon.Lemmas.LanglandsStatement.RankOne.GmOperators
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientBound
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ConstantImages
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.UnitDegree

/-!
# Sections of crystals at a point

A crystal over a point has no sections if it lies in negative degrees.  So the image of a constant
crystal from the complement of the zero section of a vector bundle of large rank has at each point
the sections of the crystal itself.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_isLE_point`: crystals in negative degrees.
* `SatakeTheory.MainEquivalence.bijective_comp_schemeInverse`: images of constant crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite MonoidalCategory Pretriangulated
open DerivedGeometry.Prestack (schemeDeRham)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint DerivedGeometry.SmoothCrystals

/-- Composition with an arrow that has a retraction is bijective if the retraction is injective. -/
theorem CategoryTheory.Functor.bijective_comp_map_of_retraction {C D S : Type*} [Category* C]
    [Category* D] [Category* S] [Preadditive D] {q : C ⥤ S} {s : S ⥤ D} {o : C ⥤ D} (ho : q ⋙ s = o)
    {X Y : C} {u : q.obj X ⟶ q.obj Y} {φ : Y ⟶ X} (hφ : u ≫ q.map φ = 𝟙 _) {A : D}
    (h : ∀ f : A ⟶ o.obj Y, f ≫ o.map φ = 0 → f = 0) :
    Function.Bijective fun f : A ⟶ s.obj (q.obj X) => f ≫ s.map u := by
  subst ho
  have h₁ : s.map u ≫ (q ⋙ s).map φ = 𝟙 _ := by
    rw [Functor.comp_map, ← s.map_comp, hφ, s.map_id]
  refine ⟨fun f g hfg => ?_, fun g => ⟨g ≫ (q ⋙ s).map φ, (sub_eq_zero.1 (h _ ?_)).symm⟩⟩
  · have h₂ := congrArg (· ≫ (q ⋙ s).map φ) hfg
    simpa only [Category.assoc, h₁, Category.comp_id] using h₂
  · rw [Preadditive.sub_comp, Category.assoc, Category.assoc, h₁, Category.comp_id, sub_self]

namespace SatakeTheory.MainEquivalence

attribute [local instance] functionsModule

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- In coordinates the structure sheaf is the crystal of the functions. -/
theorem nonempty_unitObject_iso_moduleCrystal {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] {n : ℕ} (c : CoordinateSystem k A (Fin n)) :
    Nonempty (unitObject ((schemeDeRham k).obj ((algSpec (.of k)).obj (op (.of k A)))) ≅
      (moduleCrystal k A).obj ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (differentialOperators k A) A))) := by
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k A)
  have := isSeparated_algSpec (CommAlgCat.of k A)
  obtain ⟨b, -, hb, ⟨ψ⟩⟩ := isCrystalFunctor_moduleCrystal k A c
  obtain ⟨i⟩ := nonempty_iso_structureSheaf_crystals (𝟙 _) hb
  exact ⟨i ≪≫ (ψ.app _).symm ≪≫
      (moduleCrystal k A).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm⟩

/-- **Crystals over a point in negative degrees** have no sections. -/
theorem eq_zero_of_isLE_point {I G : SchemeCrystals ((algSpec (.of k)).obj (op (.of k k)))}
    (u : I ≅ CoarseFunctor.unitObject _) {r : ℤ} (hr : r < 0)
    (hG : ((moduleCrystal k k).inv.obj G).IsLE r) (f : I ⟶ G) : f = 0 := by
  let D := differentialOperators k k
  let M : _ ⥤ SchemeCrystals ((algSpec (.of k)).obj (op (.of k k))) := moduleCrystal k k
  have : M.IsEquivalence := inferInstanceAs (moduleCrystal k k).IsEquivalence
  obtain ⟨i⟩ : Nonempty (I ≅ M.obj ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of D k))) :=
    have : Subsingleton Ω[k⁄k] := inferInstance
    (nonempty_unitObject_iso_moduleCrystal (n := 0)
      ⟨Fin.elim0, Module.Basis.empty _, fun i => i.elim0⟩).map (u ≪≫ ·)
  obtain ⟨j⟩ := nonempty_functions_iso_free_base k
  have : Projective (ModuleCat.of D D) := (IsProjective.iff_projective _).1 inferInstance
  have : Projective (ModuleCat.of D k) := Projective.of_iso j inferInstance
  let e : M.obj (M.inv.obj G) ≅ G := M.asEquivalence.counitIso.app G
  obtain ⟨g, hg⟩ := M.map_surjective (i.inv ≫ f ≫ e.inv)
  have h : Limits.IsZero ((DerivedCategory.homologyFunctor _ 0).obj (M.inv.obj G)) :=
    (DerivedCategory.isLE_iff _ _).1 hG 0 hr
  have hg₀ : g = 0 := (DerivedCategory.existsUnique_map_homologyFunctor 0).unique
    (h.eq_of_tgt _ _) (h.eq_of_tgt _ _)
  rw [hg₀, M.map_zero] at hg
  rw [← cancel_epi i.inv, ← cancel_mono e.inv, Category.assoc, ← hg]
  simp

/-- **Inverse images of crystals** keep upper bounds. -/
theorem isLE_inv_schemeInverse {A B : CommAlgCat.{u} k} [Algebra.Smooth k A] [Algebra.Smooth k B]
    (f : A ⟶ B) {G : SchemeCrystals ((algSpec (.of k)).obj (op A))} {r : ℤ}
    (hG : ((moduleCrystal k A).inv.obj G).IsLE r) :
    ((moduleCrystal k B).inv.obj ((schemeInverse ((algSpec (.of k)).map f.op)).obj G)).IsLE r := by
  let M : _ ⥤ SchemeCrystals ((algSpec (.of k)).obj (op A)) := moduleCrystal k A
  have : M.IsEquivalence := inferInstanceAs (moduleCrystal k A).IsEquivalence
  let N : _ ⥤ SchemeCrystals ((algSpec (.of k)).obj (op B)) := moduleCrystal k B
  have : N.IsEquivalence := inferInstanceAs (moduleCrystal k B).IsEquivalence
  let e : derivedPullback f.hom ⋙ N ≅ M ⋙ schemeInverse ((algSpec (.of k)).map f.op) :=
    derivedPullbackCompModuleCrystal f.hom
  have h := MainEquivalence.isLE_derivedPullback f.hom hG
  let i : (derivedPullback f.hom).obj ((moduleCrystal k A).inv.obj G) ≅ _ :=
    N.asEquivalence.unitIso.app _ ≪≫ N.inv.mapIso (e.app _ ≪≫
      (schemeInverse _).mapIso (M.asEquivalence.counitIso.app G))
  exact DerivedCategory.TStructure.t.isLE_of_iso i r

/-- **Sections at a point** are seen by a map with a low fibre. -/
theorem eq_zero_of_comp_eq_zero {I : SchemeCrystals ((algSpec (.of k)).obj (op (.of k k)))}
    (u : I ≅ CoarseFunctor.unitObject _) {A : CommAlgCat.{u} k} [Algebra.Smooth k A]
    (o : A ⟶ .of k k)
    {E C : SchemeCrystals ((algSpec (.of k)).obj (op A))} {φ : E ⟶ C} {r : ℤ} (hr : r < 0)
    (hφ : ∀ {Φ : _} {i : Φ ⟶ E} {δ : C ⟶ Φ⟦(1 : ℤ)⟧}, Triangle.mk i φ δ ∈ distTriang _ →
      ((moduleCrystal k A).inv.obj Φ).IsLE r)
    {f : I ⟶ (schemeInverse ((algSpec (.of k)).map o.op)).obj E}
    (hf : f ≫ (schemeInverse _).map φ = 0) : f = 0 := by
  obtain ⟨Φ, i, δ, hT⟩ := distinguished_cocone_triangle₁ φ
  obtain ⟨_, _⟩ : ∃ _ : (schemeInverse ((algSpec (.of k)).map o.op)).CommShift ℤ,
      (schemeInverse ((algSpec (.of k)).map o.op)).IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _
    ((schemeInverse ((algSpec (.of k)).map o.op)).map_distinguished _ hT) f hf
  exact (congrArg (· ≫ _) (eq_zero_of_isLE_point u hr (isLE_inv_schemeInverse o (hφ hT)) g)).trans
    Limits.zero_comp

/-- **Images of constant crystals at a point.** -/
theorem bijective_comp_schemeInverse {I : SchemeCrystals ((algSpec (.of k)).obj (op (.of k k)))}
    (i : I ≅ CoarseFunctor.unitObject _) {R A : CommAlgCat.{u} k} [Algebra.Smooth k R]
    [Algebra.Smooth k A] {p : R ⟶ A} {n : ℕ} {x : Fin n → A}
    (hx : BunUnipotent.IsFreeExtension p x) {a : ℤ}
    {C E : SchemeCrystals ((algSpec (.of k)).obj (op R))}
    (ha : ((moduleCrystal k R).inv.obj C).IsLE a) (hn : a + 2 < n)
    {u : (schemeInverse (MainEquivalence.unimodularMap x ≫ (algSpec (.of k)).map p.op)).obj C ⟶
      (schemeInverse (MainEquivalence.unimodularMap x ≫ (algSpec (.of k)).map p.op)).obj E}
    (hu : (schemeInverse (MainEquivalence.unimodularMap x ≫
      (algSpec (.of k)).map p.op)).IsUniversalArrowTo u)
    {s : (algSpec (.of k)).obj (op (.of k k)) ⟶
      (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))}
    {o : R ⟶ .of k k} (ho : s ≫ MainEquivalence.unimodularMap x ≫ (algSpec (.of k)).map p.op =
      (algSpec (.of k)).map o.op) :
    Function.Bijective fun f : I ⟶ (schemeInverse s).obj _ => f ≫ (schemeInverse s).map u := by
  obtain ⟨φ, hφ, hφ'⟩ := MainEquivalence.exists_retraction_of_isUniversalArrowTo hx ha hu
  exact Functor.bijective_comp_map_of_retraction
    ((schemeInverse_comp _ _).symm.trans (congrArg schemeInverse ho)) hφ fun f hf =>
      eq_zero_of_comp_eq_zero i o (by omega) hφ' hf

/-- The bound of the crystal of a translate of a complex. -/
theorem isLE_inv_moduleCrystal {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {r : ℤ} (hK : K.IsLE r)
    (q : ℤ) : ((moduleCrystal k A).inv.obj ((moduleCrystal k A).obj (K⟦q⟧))).IsLE (r - q) := by
  have := DerivedCategory.TStructure.t.isLE_shift K r q (r - q) (by omega)
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (show K⟦q⟧ ≅ _ from (moduleCrystal k A).asEquivalence.unitIso.app _) _

/-- The crystal of an inverse image, restricted further. -/
theorem nonempty_schemeInverse_moduleCrystal_iso {A B : CommAlgCat.{u} k} [Algebra.Smooth k A]
    [Algebra.Smooth k B] (f : A ⟶ B)
    {W : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k B))}
    (κ : K ≅ (derivedPullback f.hom).obj W) (q : ℤ) {S : Over (Spec (.of k))}
    (g : S ⟶ (algSpec (.of k)).obj (op B)) :
    Nonempty ((schemeInverse g).obj ((moduleCrystal k B).obj (K⟦q⟧)) ≅
      (schemeInverse (g ≫ (algSpec (.of k)).map f.op)).obj ((moduleCrystal k A).obj (W⟦q⟧))) := by
  let M : _ ⥤ SchemeCrystals ((algSpec (.of k)).obj (op A)) := moduleCrystal k A
  let N : _ ⥤ SchemeCrystals ((algSpec (.of k)).obj (op B)) := moduleCrystal k B
  let e : derivedPullback f.hom ⋙ N ≅ M ⋙ schemeInverse ((algSpec (.of k)).map f.op) :=
    derivedPullbackCompModuleCrystal f.hom
  let i : K⟦q⟧ ≅ (derivedPullback f.hom).obj (W⟦q⟧) := (shiftFunctor _ q).mapIso κ ≪≫
    (((derivedPullback f.hom).commShiftIso q).app W).symm
  rw [schemeInverse_comp]
  exact ⟨(schemeInverse g).mapIso (N.mapIso i ≪≫ e.app (W⟦q⟧))⟩

end SatakeTheory.MainEquivalence

end
