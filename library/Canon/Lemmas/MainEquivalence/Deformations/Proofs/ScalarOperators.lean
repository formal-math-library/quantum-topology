import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointThickening
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ThickenedOperators
import Canon.Lemmas.MainEquivalence.Deformations.ScalarClasses

/-!
# Scalar operators

Let `O` be a split first-order thickening with a map to a prestack `Z`.  A map from the unit to a
constant sheaf on `Y` multiplies the sheaves on the product of `Z` with `Y`.  This operator gives
the class of the inverse image to the thickening if and only if the class is scalar.

## Main results

* `SatakeTheory.MainEquivalence.withCoefficients_rightUnitor`: multiplication, with coefficients.
* `SatakeTheory.MainEquivalence.SplitThickening.givesClassOver_iff_isScalarClass`
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne Functor.LaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

section Formal

variable {AY BZ BO BC : Type*} [Category* AY] [Category* BZ] [Category* BO] [Category* BC]
  [MonoidalCategory AY] [MonoidalCategory BZ] [MonoidalCategory BO] [MonoidalCategory BC]

/-- Multiplication by a map from the unit, with coefficients. -/
theorem withCoefficients_rightUnitor (W : BZ ⥤ BC) [W.Monoidal] [Preadditive BZ] [Preadditive BC]
    [W.Additive] [MonoidalPreadditive BC] (M : BZ) {t : BZ} {L : BC} (c : 𝟙_ BZ ⟶ t)
    (κ : W.obj t ⟶ L) (n : ℤ) : withCoefficients W (n • ((ρ_ M).inv ≫ M ◁ c)) κ =
      (ρ_ _).inv ≫ W.obj M ◁ (n • (ε W ≫ W.map c ≫ κ)) := by
  have h : W.obj M ◁ (n • (ε W ≫ W.map c ≫ κ)) = n • (W.obj M ◁ (ε W ≫ W.map c ≫ κ)) :=
    (tensorLeft (W.obj M)).map_zsmul
  rw [withCoefficients, Functor.map_zsmul, Preadditive.zsmul_comp, h, Preadditive.comp_zsmul]
  simp

variable {A AZ AO AC : Type*} [Category* A] [Category* AZ] [Category* AO] [Category* AC]
  {cY : A ⥤ AY} {cZ : A ⥤ AZ} {cC : A ⥤ AC} {sZ : AY ⥤ BZ} {sO : AY ⥤ BO} {sC : AY ⥤ BC}
  [sZ.LaxMonoidal] [sO.LaxMonoidal] [sC.LaxMonoidal] {fZ : AZ ⥤ BZ} {fO : AO ⥤ BO} {fC : AC ⥤ BC}
  {J₀ : AZ ⥤ AO} {I₀ : AO ⥤ AC} {J : BZ ⥤ BO} {I : BO ⥤ BC} [J.LaxMonoidal] [I.LaxMonoidal]

/-- Inverse images of constant classes, along squares that are identifications. -/
theorem unit_comp_map_constant (i : sO ≅ sZ ⋙ J) (j : sC ≅ sO ⋙ I) [NatTrans.IsMonoidal i.hom]
    [NatTrans.IsMonoidal j.hom] (q₁ : cY ⋙ sZ ≅ cZ ⋙ fZ) (q₂ : cY ⋙ sC ≅ cC ⋙ fC)
    (q₃ : fZ ⋙ J ≅ J₀ ⋙ fO) (q₄ : fO ⋙ I ≅ I₀ ⋙ fC) (hi : ∀ M, ∃ h, i.hom.app M = eqToHom h)
    (hj : ∀ M, ∃ h, j.hom.app M = eqToHom h) (h₁ : ∀ M, ∃ h, q₁.hom.app M = eqToHom h)
    (h₂ : ∀ M, ∃ h, q₂.hom.app M = eqToHom h) (h₃ : ∀ M, ∃ h, q₃.hom.app M = eqToHom h)
    (h₄ : ∀ M, ∃ h, q₄.hom.app M = eqToHom h) {ℓ : A} (s : 𝟙_ AY ⟶ cY.obj ℓ)
    {p : (J₀ ⋙ I₀).obj (cZ.obj ℓ) = cC.obj ℓ} {d : AC} {κ : cC.obj ℓ ⟶ d}
    {κ' : (J₀ ⋙ I₀).obj (cZ.obj ℓ) ⟶ d} (hκ : κ' = eqToHom p ≫ κ) {d' : BC}
    (g : fC.obj d ⟶ d') : ε (J ⋙ I) ≫ (J ⋙ I).map (ε sZ ≫ sZ.map s ≫ q₁.hom.app ℓ) ≫
        I.map (q₃.hom.app (cZ.obj ℓ)) ≫ q₄.hom.app _ ≫ fC.map κ' ≫ g =
      (ε sC ≫ sC.map s ≫ q₂.hom.app ℓ) ≫ fC.map κ ≫ g := by
  obtain ⟨_, hi⟩ := hi (cY.obj ℓ)
  obtain ⟨_, hj⟩ := hj (cY.obj ℓ)
  obtain ⟨_, h₁⟩ := h₁ ℓ
  obtain ⟨_, h₂⟩ := h₂ ℓ
  obtain ⟨_, h₃⟩ := h₃ (cZ.obj ℓ)
  obtain ⟨_, h₄⟩ := h₄ (J₀.obj (cZ.obj ℓ))
  subst hκ
  have hi' := NatTrans.IsMonoidal.unit (τ := i.hom)
  have hj' := NatTrans.IsMonoidal.unit (τ := j.hom)
  have hi'' := i.hom.naturality s
  have hj'' := j.hom.naturality s
  simp only [comp_ε, Functor.comp_map] at hi' hj' hi'' hj'' ⊢
  have e : (ε I ≫ I.map (ε J)) ≫ I.map (J.map (ε sZ ≫ sZ.map s)) =
      ε sC ≫ sC.map s ≫ j.hom.app _ ≫ I.map (i.hom.app _) := by
    rw [reassoc_of% hj'', reassoc_of% hj', ← I.map_comp, hi'', ← I.map_comp, reassoc_of% hi']
    simp
  rw [← Category.assoc (ε sZ), J.map_comp, I.map_comp]
  simp only [Category.assoc] at e ⊢
  rw [reassoc_of% e, hi, hj, h₁, h₂, h₃, h₄]
  simp only [fC.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]

end Formal

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O Y Z : Prestack k}

/-- **Scalar classes from scalar operators.** -/
theorem SplitThickening.givesClassOver_iff_isScalarClass (D : SplitThickening hm O) (f : O ⟶ Z)
    {ℓ : ColoursQCoh hm (point k)} {p : (pullbackColourMap hm f ⋙ pullbackColourMap hm D.incl).obj
      ((pullbackColourMap hm (toPoint Z)).obj ℓ) = (pullbackColourMap hm (toPoint D.closed)).obj ℓ}
    (κ : (pullbackColourMap hm (toPoint D.closed)).obj ℓ ⟶ D.triangle.degree)
    (s : 𝟙_ (ColoursQCoh hm Y) ⟶ (pullbackColourMap hm (toPoint Y)).obj ℓ) (n : ℤ)
    (M : ColoursQCoh hm (prod Z Y)) :
    D.GivesClassOver f (eqToHom p ≫ κ) Y (n • ((ρ_ M).inv ≫ M ◁ constantClass Z s)) ↔
      IsScalarClass (D.triangleProd Y) (D.constants Y)
        ((pullbackColourMap hm (prod.map f (𝟙 Y))).obj M) (n • D.scalar κ s) := by
  have h₁ : prod.map f (𝟙 Y) ≫ prod.snd Z Y = prod.snd O Y :=
    (prod.map_snd f (𝟙 Y)).trans (Category.comp_id _)
  have h₂ : D.inclProd Y ≫ prod.snd O Y = prod.snd D.closed Y :=
    (prod.map_snd D.incl (𝟙 Y)).trans (Category.comp_id _)
  obtain ⟨κ', hκ⟩ : ∃ κ', κ' = eqToHom p ≫ κ := ⟨_, rfl⟩
  have h := unit_comp_map_constant (pullbackColourMapOfEq hm h₁) (pullbackColourMapOfEq hm h₂)
    (pullbackSquare hm (toPoint_ext (prod.fst Z Y ≫ toPoint Z) (prod.snd Z Y ≫ toPoint Y)))
    (pullbackSquare hm (toPoint_ext (prod.fst D.closed Y ≫ toPoint D.closed)
      (prod.snd D.closed Y ≫ toPoint Y))) (pullbackSquare hm (prod.map_fst f (𝟙 Y)).symm)
    (D.square Y) (exists_pullbackColourMapOfEq_app hm _) (exists_pullbackColourMapOfEq_app hm _)
    (pullbackSquare_hom_app hm _) (pullbackSquare_hom_app hm _) (pullbackSquare_hom_app hm _)
    (pullbackSquare_hom_app hm _) s hκ (D.degreeIso Y).hom
  rw [← hκ]
  exact iff_of_eq (congrArg (IsDeformationClass (D.triangleProd Y) (D.constants Y)
    (M := (pullbackColourMap hm (prod.map f (𝟙 Y))).obj M)) ((withCoefficients_rightUnitor
      (pullbackColourMap hm (prod.map f (𝟙 Y)) ⋙ pullbackColourMap hm (D.inclProd Y)) M
      (constantClass Z s) (D.coefficients f κ' Y) n).trans
        (congrArg (fun a => (ρ_ _).inv ≫ _ ◁ (n • a)) h)))

end SatakeTheory.MainEquivalence

end
