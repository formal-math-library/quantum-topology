import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ForgetParts
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SymmetricParts

/-!
# Parts of the functions near distinct points

Let `W' ⟶ V × T` be an affine family of prestacks whose functions of weight `0` over `V` are the
constants.  The part of the functions near tuples `ι` of points for a class restricts along any map
`v : ι ⟶ κ` to the part of the functions near `κ` distinct points for the restricted class, also if
`v` does not reach all points.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `MainEquivalence.IsDegreePart.of_comp`: parts that two squares give are those of their composite.
* `MainEquivalence.IsDegreePart.distinct`: restriction of parts to distinct points.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  AlgebraicGeometry

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Couniversal arrows from an image under a composite functor. -/
theorem exists_bijective_of_comp_eq {A A₀ A₁ B D : Type*} [Category* A] [Category* A₀]
    [Category* A₁] [Category* B] [Category* D] {t : A ⥤ A₀} {t₁ : A₀ ⥤ A₁} {t₂ : A ⥤ A₁}
    (h : t ⋙ t₁ = t₂) {F : A₁ ⥤ B} {Q : D ⥤ A₁} {c : A} {O : B} {w : F.obj (t₁.obj (t.obj c)) ⟶ O}
    {w₂ : F.obj (t₂.obj c) ⟶ O} (hw : w = F.map (eqToHom (Functor.congr_obj h c)) ≫ w₂)
    (H : ∃ (M : D) (i : Q.obj M ≅ t₁.obj (t.obj c)), ∀ N, Function.Bijective fun x : N ⟶ M =>
      F.map (Q.map x ≫ i.hom) ≫ w) :
    ∃ (M : D) (i : Q.obj M ≅ t₂.obj c), ∀ N, Function.Bijective fun x : N ⟶ M =>
      F.map (Q.map x ≫ i.hom) ≫ w₂ := by
  subst h
  obtain ⟨M, i, hi⟩ := H
  exact ⟨M, i, fun N => by simpa [hw] using hi N⟩

/-- Parts that two squares give are those of their composite. -/
theorem IsDegreePart.of_comp {Y' Y Y₀' Y₀ Y₁' Y₁ D : Prestack k} {f : Y' ⟶ Y} {t' : Y₀' ⟶ Y'}
    {f₀ : Y₀' ⟶ Y₀} {t : Y₀ ⟶ Y} {t₁' : Y₁' ⟶ Y₀'} {f₁ : Y₁' ⟶ Y₁} {t₁ : Y₁ ⟶ Y₀} {p : Y₁ ⟶ D}
    {c : qcohHo.obj (op Y)} {w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y'} {ℓ : SheafClasses Y}
    {sq : t' ≫ f = f₀ ≫ t} {sq₁ : t₁' ≫ f₀ = f₁ ≫ t₁} (hw : IsDegreePart f₁ p
      (pullbackClass t₁ (pullbackClass t ℓ)) (pullFunctions sq₁ (pullFunctions sq w)))
    {t₂' : Y₁' ⟶ Y'} {t₂ : Y₁ ⟶ Y} (h : t₁ ≫ t = t₂) (h' : t₁' ≫ t' = t₂')
    (sq₂ : t₂' ≫ f = f₁ ≫ t₂) : IsDegreePart f₁ p (pullbackClass t₂ ℓ) (pullFunctions sq₂ w) := by
  rw [pullbackClass_pullbackClass, h] at hw
  exact exists_bijective_of_comp_eq (sheafPullback_of_comp h)
    (pullFunctions_pullFunctions sq sq₁ h h' sq₂ w) hw

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {W' V T : Prestack k} {G H : Type u}
  [CommRing G] [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) {f : W' ⟶ prod V T} {ι κ : Type u} [Finite ι]
  [Nonempty ι] [Finite κ] (ha : IsAffineMorphism (Hom.points f))
  (hι : IsAffineMorphism (Hom.points (spreadMap X f ι)))

include hη hG hW hη' hH hV ha hι

/-- **Parts of the functions near tuples of points** restrict to parts near distinct points. -/
theorem IsDegreePart.distinct (hW' : IsDerivedStack W'.obj) (hT : IsDerivedStack T.obj)
    (hT' : IsPerfectArtinStack T) (hF : ∀ Z : Prestack k, Nonempty
      (sheafPullback (prod.map (𝟙 Z) (f ≫ prod.fst V T))).FullyFaithful)
    {ℓ : (SheafClasses (spreadPrestack X (prod V T) ι))ˣ} {c : _}
    {w : (sheafPullback (spreadMap X f ι)).obj c ⟶ Tori.unitSheaf (spreadPrestack X W' ι)}
    (hw : IsDegreePart (spreadMap X f ι) (spreadMap X (prod.fst V T) ι)
      (ℓ : SheafClasses (spreadPrestack X (prod V T) ι)) w) (v : ι → κ) :
    IsDegreePart (distinctSpreadMap X f κ) (distinctSpreadMap X (prod.fst V T) κ)
      (pullbackClass (distinctSpreadInclusion X (prod V T) κ ≫ spreadDiagonal X (prod V T) v)
        (ℓ : SheafClasses (spreadPrestack X (prod V T) ι)))
      (pullFunctions (stratum_spreadMap X f v) w) := by
  have h₁ := hw.stratum hη hG hW hη' hH hV hι hT hT' (Set.rangeFactorization_surjective (f := v))
    (unit_mem_dualisableClasses ℓ)
  have h₂ := IsDegreePart.forget X (κ := κ) (i := ((↑) : Set.range v → κ)) Subtype.val_injective ha
    hW' hη'.2.1 hT hT' hF (Units.map (pullbackClass _) ℓ) h₁
  have e (B : Prestack k) : distinctSpreadForget X B (i := ((↑) : Set.range v → κ))
      Subtype.val_injective ≫ distinctSpreadInclusion X B _ ≫
        spreadDiagonal X B (Set.rangeFactorization v) =
          distinctSpreadInclusion X B κ ≫ spreadDiagonal X B v := by
    rw [← Category.assoc, distinctSpreadForget_inclusion, Category.assoc, ← spreadDiagonal_comp]
    rfl
  exact h₂.of_comp (e _) (e _) (stratum_spreadMap X f v)

end MainEquivalence
