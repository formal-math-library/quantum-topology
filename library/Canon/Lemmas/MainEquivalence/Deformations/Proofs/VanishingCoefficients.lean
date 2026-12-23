import Canon.Lemmas.MainEquivalence.Deformations.Proofs.CommutingCoefficients
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SystemVectors

/-!
# Coefficients that vanish on a derivation of representations

Let `σ : S ⟶ Maps(X_dR, W)` be a map and `κ` a map from the inverse image of the sheaf `T` to a
sheaf on `S`.  If `κ` kills the operators with coefficients in `T` on the values at one point, then
it kills the operators on all products of crystals and values, on the integrals of products, and
each operator that continues these.

## Main results

* `SatakeTheory.MainEquivalence.ColourProduct.withCoefficients_eq_zero`: products.
* `SatakeTheory.MainEquivalence.IsOperatorOn.withCoefficients_eq_zero`: integrals of products.
* `SatakeTheory.MainEquivalence.ContinuesDerivation.eq_zero`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry DerivedGeometry.Prestack SatakeTheory.Tori InfinityCat LanglandsSpectral.RankOne
open SSet (hoObj)

namespace SatakeTheory.MainEquivalence

section Squares

open Category Limits Functor.LaxMonoidal Functor.OplaxMonoidal

variable {K K' C C' : Type*} [Category* K] [Category* K'] [Category* C] [Category* C']
  [MonoidalCategory K] [MonoidalCategory K'] [MonoidalCategory C] [MonoidalCategory C']
  [Preadditive C']

/-- A map that kills the coefficients kills the operator. -/
theorem withCoefficients_eq_zero_of_comp [MonoidalPreadditive C'] {G : K' ⥤ C'} [G.Monoidal]
    {N M t t' : K'} {L : C'} {θ : N ⟶ M ⊗ t} {τ : t ⟶ t'} {κ : G.obj t' ⟶ L}
    (h : G.map τ ≫ κ = 0) : withCoefficients G (θ ≫ M ◁ τ) κ = 0 := by
  rw [withCoefficients, G.map_comp, assoc, ← δ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp, h, MonoidalPreadditive.whiskerLeft_zero, comp_zero,
    comp_zero]

variable [Preadditive C] {W : K ⥤ C} [W.Monoidal] {W' : K' ⥤ C'} [W'.Monoidal] {U : K ⥤ K'}
  [U.Monoidal] {G : C ⥤ C'} [G.Monoidal] [G.Additive] (e : U ⋙ W' ≅ W ⋙ G)
  [NatTrans.IsMonoidal e.hom] {N t : K} {L : C}

/-- Coefficients that kill an operator **change base**. -/
theorem withCoefficients_eq_zero_of_square {θ : N ⟶ N ⊗ t} {κ : W.obj t ⟶ L}
    (h : withCoefficients W θ κ = 0) {t' : K'} {τ : U.obj t ⟶ t'} {P : C'} {l : G.obj L ⟶ P}
    {κ₁ : W'.obj t' ⟶ P} (h₁ : W'.map τ ≫ κ₁ = e.hom.app t ≫ G.map κ ≫ l) :
    withCoefficients W' (withCoefficients U θ τ) κ₁ = 0 := by
  have h₂ := app_comp_withCoefficients e.hom θ (G.map κ ≫ l)
  rw [← withCoefficients_comp, h, withCoefficients, G.map_zero, zero_comp, comp_zero] at h₂
  rw [withCoefficients_comp, h₁, ← cancel_mono (e.hom.app N ▷ P), ← h₂, zero_comp]

/-- Coefficients that kill an operator kill its **integral**. -/
theorem withCoefficients_eq_zero_of_universal {M : K'} {η : M ⟶ U.obj N}
    (hη : G.IsUniversalArrowTo (W'.map η ≫ e.hom.app N)) {x : M ⟶ M ⊗ U.obj t} {g : N ⟶ N ⊗ t}
    (hg : η ≫ withCoefficients U g (𝟙 _) = x ≫ η ▷ _) {κ : W.obj t ⟶ L}
    (h : withCoefficients W' x (e.hom.app t ≫ G.map κ) = 0) : withCoefficients W g κ = 0 := by
  have h₁ : W'.map η ≫ withCoefficients (U ⋙ W') g (e.hom.app t ≫ G.map κ) = 0 := by
    have h₂ := withCoefficients_comp_whiskerRight W' x (e.hom.app t ≫ G.map κ) η
    rw [← hg, ← map_comp_withCoefficients, withCoefficients_comp, W'.map_id, h, zero_comp] at h₂
    simpa using h₂.symm
  have h₂ := W'.map η ≫= app_comp_withCoefficients e.hom g (G.map κ ≫ 𝟙 _)
  rw [← withCoefficients_comp, comp_id, reassoc_of% h₁, zero_comp] at h₂
  refine (hη _).1 ?_
  change _ ≫ G.map _ = _ ≫ G.map 0
  rw [G.map_zero, comp_zero, ← cancel_mono (δ G _ _), zero_comp, assoc, assoc]
  simpa [withCoefficients] using h₂

end Squares

section Leibniz

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [Preadditive C] [Preadditive D] {W : C ⥤ D} [W.Additive] {M N T : C} {L : D}

/-- All coefficients kill zero. -/
theorem withCoefficients_zero [W.Monoidal] (κ : W.obj T ⟶ L) :
    withCoefficients W (0 : M ⟶ N ⊗ T) κ = 0 := by
  simp [withCoefficients]

/-- **The Leibniz rule** for coefficients that kill operators. -/
theorem withCoefficients_leibniz_eq_zero [BraidedCategory C] [SymmetricCategory D]
    [MonoidalPreadditive D] [W.Braided] {g : M ⟶ M ⊗ T} {g' : N ⟶ N ⊗ T} {κ : W.obj T ⟶ L}
    (h : withCoefficients W g κ = 0) (h' : withCoefficients W g' κ = 0) :
    withCoefficients W (leibniz (𝟙 M) g (𝟙 N) g') κ = 0 := by
  rw [withCoefficients_leibniz, h, h']
  simp [leibniz, leibnizLeft, leibnizRight]

end Leibniz

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] additiveColours monoidalPreadditive_colours additive_colourPullback

section Products

variable {S Z Y Y' : Prestack k} {σ : S ⟶ Z} {T : ColoursQCoh hm Z} {L : ColoursQCoh hm S}
  {κ : (pullbackColourMap hm σ).obj T ⟶ L}

/-- Coefficients that kill an operator over `Y` kill it over `Y'`. -/
theorem withCoefficients_restrict_eq_zero {g : Y' ⟶ Y} {a : prod Z Y' ⟶ prod Z Y}
    (w : prod.map (𝟙 S) g ≫ prod.map σ (𝟙 Y) = prod.map σ (𝟙 Y') ≫ a)
    (e : (pullbackColourMap hm a).obj ((pullbackColourMap hm (prod.fst Z Y)).obj T) =
      (pullbackColourMap hm (prod.fst Z Y')).obj T) {M : ColoursQCoh hm (prod Z Y)}
    {θ : M ⟶ M ⊗ (pullbackColourMap hm (prod.fst Z Y)).obj T}
    (h : withCoefficients (pullbackColourMap hm (prod.map σ (𝟙 Y))) θ
      (productCoefficients σ κ Y) = 0) :
    withCoefficients (pullbackColourMap hm (prod.map σ (𝟙 Y')))
      (withCoefficients (pullbackColourMap hm a) θ (eqToHom e)) (productCoefficients σ κ Y') = 0 :=
  withCoefficients_eq_zero_of_square (pullbackSquare hm w) h
    (coefficients_restrict (pullbackSquare hm w) (pullbackSquare hm (prod.map_fst σ (𝟙 Y)).symm)
      (pullbackSquare hm (prod.map_fst σ (𝟙 Y')).symm)
      (pullbackColourMapOfEq hm (prodMap_id_fst S g)) (pullbackSquare_hom_app hm _)
      (pullbackSquare_hom_app hm _) (pullbackSquare_hom_app hm _)
      (exists_pullbackColourMapOfEq_app hm _) κ e)

/-- Coefficients that kill an operator over `Y` kill its integral over `Y`. -/
theorem withCoefficients_eq_zero_of_isUniversalArrowTo
    (hY : IsUniversallyLeftAdjointable (prod.fst Z Y)) {M : ColoursQCoh hm (prod Z Y)}
    {N : ColoursQCoh hm Z} {η : M ⟶ (pullbackColourMap hm (prod.fst Z Y)).obj N}
    (hη : (pullbackColourMap hm (prod.fst Z Y)).IsUniversalArrowTo η)
    {θ : M ⟶ M ⊗ (pullbackColourMap hm (prod.fst Z Y)).obj T} {g : N ⟶ N ⊗ T}
    (hg : η ≫ withCoefficients (pullbackColourMap hm (prod.fst Z Y)) g (𝟙 _) = θ ≫ η ▷ _)
    (h : withCoefficients (pullbackColourMap hm (prod.map σ (𝟙 Y))) θ
      (productCoefficients σ κ Y) = 0) :
    withCoefficients (pullbackColourMap hm σ) g κ = 0 :=
  withCoefficients_eq_zero_of_universal (pullbackSquare hm (prod.map_fst σ (𝟙 Y)).symm)
    (isUniversalArrowTo_prodMap hm hY σ hη) hg h

end Products

variable {A : Type*} [Category* A] {X : Over (Spec (CommRingCat.of k))} {W S : Prestack k}
  {V : A ⥤ sheafColours W} {T : sheafColours (localSystems X W)} {σ : S ⟶ localSystems X W}

section Operators

variable {θ : ∀ U : A, (ColourProduct.pointValues X V).obj U ⟶
    (ColourProduct.pointValues X V).obj U ⊗ (colourPullback (forgetTuple X W PUnit)).obj T}
  {L : ColoursQCoh hm S} {κ : (pullbackColourMap hm σ).obj T ⟶ L}
  (h : ∀ U, withCoefficients (pullbackColourMap hm (prod.map σ (𝟙 (tuplesDeRham X PUnit))))
    (θ U) (productCoefficients σ κ _) = 0)

include h

/-- **Coefficients that kill the operators at one point kill those on products.** -/
theorem ColourProduct.withCoefficients_eq_zero {ι : Type u} (M : ColourProduct A X ι) :
    withCoefficients (pullbackColourMap hm (prod.map σ (𝟙 (tuplesDeRham X ι)))) (M.operator θ)
      (productCoefficients σ κ _) = 0 := by
  induction M with
  | crystal P => exact (withCoefficients_zero (W := pullbackColourMap hm _) _ :)
  | value i U =>
    have hi : tupleChange X W (fun _ : PUnit => i) =
        prod.map (𝟙 (localSystems X W)) (tuplesDiagonal X fun _ => i) :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.hom_ext
        ((Limits.pullback.lift_fst _ _ _).trans
          ((Category.comp_id _).symm.trans (Limits.pullback.lift_fst _ _ _).symm))
        ((Limits.pullback.lift_snd _ _ _).trans (Limits.pullback.lift_snd _ _ _).symm)))
    exact withCoefficients_restrict_eq_zero
      ((prodMap_square σ _).trans (congrArg (_ ≫ ·) hi.symm)) _ (h U)
  | tensor M N hM hN => exact withCoefficients_leibniz_eq_zero hM hN

/-- **Coefficients that kill the operators at one point kill those on integrals of products.** -/
theorem IsOperatorOn.withCoefficients_eq_zero [IsProper X.hom]
    {N : sheafColours (localSystems X W)} {g : N ⟶ N ⊗ T} (hg : IsOperatorOn θ g) :
    withCoefficients (pullbackColourMap hm σ) g κ = 0 := by
  obtain ⟨m, M, η, hη, hg⟩ := hg
  exact withCoefficients_eq_zero_of_isUniversalArrowTo
    (isUniversallyLeftAdjointable_prodFst_tuplesDeRham X _) hη hg (M.withCoefficients_eq_zero h)

end Operators

variable [MonoidalCategory A] [V.Monoidal] {Q : A}
  {γ : (ColourProduct.pointValues X V).obj Q ⟶ (colourPullback (forgetTuple X W PUnit)).obj T}

/-- Coefficients that kill `γ` kill the operators that come from maps of representations. -/
theorem withCoefficients_pointValues_eq_zero {L : ColoursQCoh hm S}
    {κ : (pullbackColourMap hm σ).obj T ⟶ L}
    (h : mapOnFamily σ γ ≫ (pullbackColourMap hm (prod.fst S _)).map κ = 0) {U U' : A}
    (θ : U ⟶ U' ⊗ Q) :
    withCoefficients (pullbackColourMap hm (prod.map σ (𝟙 (tuplesDeRham X PUnit))))
      (withCoefficients (ColourProduct.pointValues X V) θ γ) (productCoefficients σ κ _) = 0 :=
  (congrArg (withCoefficients (pullbackColourMap hm (prod.map σ (𝟙 (tuplesDeRham X PUnit)))) · _)
    (Category.assoc _ _ _).symm).trans
      (withCoefficients_eq_zero_of_comp ((Category.assoc _ _ _).symm.trans h))

/-- **Coefficients that kill the derivation of representations** at a point of the curve kill all
operators that continue it. -/
theorem ContinuesDerivation.eq_zero [IsProper X.hom] [BraidedCategory A] [Preadditive A]
    {w : NaturalDerivation (𝟭 A) Q} {M : ColoursQCoh hm (localSystems X W)} {b : M ⟶ M ⊗ T}
    (hb : ContinuesDerivation V w γ b) {L : ColoursQCoh hm S}
    {κ : (pullbackColourMap hm σ).obj T ⟶ L}
    (h : mapOnFamily σ γ ≫ (pullbackColourMap hm (prod.fst S _)).map κ = 0)
    (hM : HasVectorsFrom (Set.range fun i : ℤ => (toColours _).obj
      ((hoObj (structureSheaf (localSystems X W)))⟦i⟧)) (fun _ g => IsOperatorOn
        (fun U => withCoefficients (ColourProduct.pointValues X V) (w.app U) γ) g)
      (pullbackColourMap hm σ) M) : withCoefficients (pullbackColourMap hm σ) b κ = 0 :=
  ContinuesOperators.eq_zero hb hM κ fun hg => hg.withCoefficients_eq_zero fun U =>
    withCoefficients_pointValues_eq_zero h (w.app U)

end SatakeTheory.MainEquivalence

end
