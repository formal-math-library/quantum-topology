import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TwistedCrystals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PointSections

/-!
# Images of twisted constant crystals at a point

The product of a constant crystal with an invertible class from the base has, at the points where
the class is trivial, the same images from the complement of the zero section as the crystal.

## Main results

* `SatakeTheory.MainEquivalence.exists_untwistedCrystal`: universal arrows without the twist.
* `SatakeTheory.MainEquivalence.bijective_comp_schemeInverse_of_twist`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral SatakeTheory.CoarseFunctor DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor.Joint (moduleCrystal)

/-- Composition with an arrow that isomorphisms identify with another one. -/
theorem CategoryTheory.bijective_comp_of_iso {C : Type*} [Category* C] {A X Y X' Y' : C}
    {g : X ⟶ Y} (hg : Function.Bijective fun f : A ⟶ X => f ≫ g) (a : X' ≅ X) (b : Y ≅ Y')
    {g' : X' ⟶ Y'} (h : g' = a.hom ≫ g ≫ b.hom) :
    Function.Bijective fun f : A ⟶ X' => f ≫ g' := by
  subst h
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    ((b.homToEquiv.bijective.comp hg).comp a.homToEquiv.bijective)
  simp

/-- Composition with the value of an arrow under a functor that a twist does not change. -/
theorem CategoryTheory.Functor.bijective_comp_map_of_twist {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {T : C ⥤ C} (ρ : T ⋙ F ≅ F) {K L K' L' : C} {u : K ⟶ L} (i : K' ≅ T.obj K)
    (j : T.obj L ≅ L') {A : D}
    (h : Function.Bijective fun f : A ⟶ F.obj K' => f ≫ F.map (i.hom ≫ T.map u ≫ j.hom)) :
    Function.Bijective fun f : A ⟶ F.obj K => f ≫ F.map u := by
  have h₁ : F.map (T.map u) ≫ ρ.hom.app L = ρ.hom.app K ≫ F.map u := ρ.hom.naturality u
  have h₂ : F.map i.inv ≫ F.map (i.hom ≫ T.map u ≫ j.hom) ≫ F.map j.inv = F.map (T.map u) := by
    rw [← F.map_comp, ← F.map_comp]
    simp
  refine bijective_comp_of_iso h (ρ.symm.app K ≪≫ F.mapIso i.symm)
    (F.mapIso j.symm ≪≫ ρ.app L) ?_
  change _ = (ρ.inv.app K ≫ F.map i.inv) ≫ _ ≫ F.map j.inv ≫ ρ.hom.app L
  rw [Category.assoc, reassoc_of% h₂, h₁, Iso.inv_hom_id_app_assoc]

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {S Y Z : Over (Spec (CommRingCat.of k))}

/-- Products of crystals with a class commute with inverse images. -/
theorem nonempty_hoTensor_comp_schemeInverse_iso (q : S ⟶ Y)
    (c : SheafClasses (LanglandsStatement.schemeDeRham Y)) :
    Nonempty ((hoTensor c : SchemeCrystals Y ⥤ SchemeCrystals Y) ⋙ schemeInverse q ≅
      schemeInverse q ⋙ hoTensor (inverseClass q c)) :=
  Tori.nonempty_tensorClass_comp_sheafPullback_iso ((Prestack.schemeDeRham k).map q) c

/-- Inverse images do not see products with a class that is trivial there. -/
theorem nonempty_hoTensor_comp_schemeInverse_iso_of_eq_one (q : S ⟶ Y)
    {c : SheafClasses (LanglandsStatement.schemeDeRham Y)} (hc : inverseClass q c = 1) :
    Nonempty ((hoTensor c : SchemeCrystals Y ⥤ SchemeCrystals Y) ⋙ schemeInverse q ≅
      schemeInverse q) := by
  obtain ⟨t⟩ := nonempty_hoTensor_comp_schemeInverse_iso q c
  rw [hc] at t
  obtain ⟨o⟩ := Tori.nonempty_tensorClass_one_iso (Y := LanglandsStatement.schemeDeRham S)
  exact ⟨t ≪≫ Functor.isoWhiskerLeft (schemeInverse q) o⟩

/-- Products with classes that are inverse to each other. -/
theorem nonempty_iso_hoTensor_hoTensor {c d : SheafClasses (LanglandsStatement.schemeDeRham S)}
    (h : c * d = 1) (M : SchemeCrystals S) :
    Nonempty (M ≅ (hoTensor d).obj ((hoTensor c).obj M)) := by
  obtain ⟨m⟩ := Tori.nonempty_tensorClass_mul_iso c d
  rw [h] at m
  obtain ⟨o⟩ := Tori.nonempty_tensorClass_one_iso (Y := LanglandsStatement.schemeDeRham S)
  exact ⟨(o.app M).symm ≪≫ m.symm.app M⟩

/-- **Universal arrows from a twist** by a class from the base give universal arrows from the
object. At the points where the class is trivial they do the same. -/
theorem exists_untwistedCrystal (q : S ⟶ Y)
    (w : (SheafClasses (LanglandsStatement.schemeDeRham Y))ˣ) {K : SchemeCrystals S}
    {C E : SchemeCrystals Y}
    (κ : K ≅ (hoTensor (inverseClass q w.val)).obj ((schemeInverse q).obj C))
    {u : K ⟶ (schemeInverse q).obj E} (hu : (schemeInverse q).IsUniversalArrowTo u) :
    ∃ (E' : SchemeCrystals Y) (u₁ : (schemeInverse q).obj C ⟶ (schemeInverse q).obj E'),
      (schemeInverse q).IsUniversalArrowTo u₁ ∧
        ∀ {Z : Over (Spec (CommRingCat.of k))} (s : Z ⟶ S),
          inverseClass s (inverseClass q w.val) = 1 → ∀ {A : SchemeCrystals Z},
            Function.Bijective (fun f : A ⟶ _ => f ≫ (schemeInverse s).map u₁) →
              Function.Bijective fun f : A ⟶ _ => f ≫ (schemeInverse s).map u := by
  let c := inverseClass q w.val
  let d := inverseClass q w⁻¹.val
  have hcd : c * d = 1 := by rw [← map_mul, w.mul_inv, map_one]
  let T : SchemeCrystals S ⥤ SchemeCrystals S := hoTensor d
  let T' : SchemeCrystals Y ⥤ SchemeCrystals Y := hoTensor w⁻¹.val
  obtain ⟨t⟩ := nonempty_hoTensor_comp_schemeInverse_iso q w⁻¹.val
  let t' : schemeInverse q ⋙ T ≅ T' ⋙ schemeInverse q := t.symm
  have : T'.IsEquivalence := Tori.isEquivalence_tensorClass w⁻¹
  have : T.IsEquivalence := Tori.isEquivalence_tensorClass (Units.map (inverseClass q) w⁻¹)
  obtain ⟨i⟩ := nonempty_iso_hoTensor_hoTensor hcd ((schemeInverse q).obj C)
  let j : (schemeInverse q).obj C ≅ T.obj K := i ≪≫ T.mapIso κ.symm
  refine ⟨T'.obj E, j.hom ≫ T.map u ≫ t'.hom.app E,
    (Functor.IsUniversalArrowTo.precomp_iff (G := schemeInverse q) j.hom _).2
      ((Functor.IsUniversalArrowTo.map_equivalence_iff t' u).2 hu), fun {Z} s hs {A} h => ?_⟩
  have hd : inverseClass s d = 1 := by
    have h := congrArg (inverseClass s) hcd
    rwa [map_mul, hs, one_mul, map_one] at h
  obtain ⟨ρ⟩ := nonempty_hoTensor_comp_schemeInverse_iso_of_eq_one s hd
  exact Functor.bijective_comp_map_of_twist ρ j (t'.app E) h

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Images of twisted constant crystals at a point** where the twist is trivial. -/
theorem bijective_comp_schemeInverse_of_twist
    {I : SchemeCrystals ((algSpec (.of k)).obj (op (.of k k)))} (i : I ≅ CoarseFunctor.unitObject _)
    {R A : CommAlgCat.{u} k} [Algebra.Smooth k R] [Algebra.Smooth k A] {p : R ⟶ A} {n : ℕ}
    {x : Fin n → A}
    (hx : BunUnipotent.IsFreeExtension p x) {a : ℤ}
    {C E : SchemeCrystals ((algSpec (.of k)).obj (op R))}
    (ha : ((moduleCrystal k R).inv.obj C).IsLE a) (hn : a + 2 < n)
    (w : (SheafClasses (LanglandsStatement.schemeDeRham ((algSpec (.of k)).obj (op R))))ˣ)
    {K : SchemeCrystals ((algSpec (.of k)).obj (op (.of k (UnimodularCover x))))}
    (κ : K ≅ (hoTensor (inverseClass
      (MainEquivalence.unimodularMap x ≫ (algSpec (.of k)).map p.op) w.val)).obj
        ((schemeInverse (MainEquivalence.unimodularMap x ≫ (algSpec (.of k)).map p.op)).obj C))
    {u : K ⟶ (schemeInverse (MainEquivalence.unimodularMap x ≫ (algSpec (.of k)).map p.op)).obj E}
    (hu : (schemeInverse (MainEquivalence.unimodularMap x ≫
      (algSpec (.of k)).map p.op)).IsUniversalArrowTo u)
    {s : (algSpec (.of k)).obj (op (.of k k)) ⟶
      (algSpec (.of k)).obj (op (.of k (UnimodularCover x)))}
    {o : R ⟶ .of k k} (ho : s ≫ MainEquivalence.unimodularMap x ≫ (algSpec (.of k)).map p.op =
      (algSpec (.of k)).map o.op)
    (hs : inverseClass s (inverseClass
      (MainEquivalence.unimodularMap x ≫ (algSpec (.of k)).map p.op) w.val) = 1) :
    Function.Bijective fun f : I ⟶ (schemeInverse s).obj _ => f ≫ (schemeInverse s).map u := by
  obtain ⟨E', u₁, hu₁, h₁⟩ := exists_untwistedCrystal _ w κ hu
  exact h₁ s hs (bijective_comp_schemeInverse i hx ha hn hu₁ ho)

end SatakeTheory.MainEquivalence

end
