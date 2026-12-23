import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CommutingIntegrals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ExchangedColours
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.ColourIntegrals

/-!
# Integrals of colours in turn

The value of a colour on a half-twisted crystal does not depend on its construction.  The exterior
product of two colours acts on half-twisted crystals as one colour after the other, at different
labels.  So the integral of its value over all points is the integral for the second colour of the
integral for the first.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.IsColourIntegral.of_isColourValue`: any values of colours.
* `SatakeTheory.MainEquivalence.IsColourIntegral.exterior`: exterior products.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Values

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}
  {BG : Prestack k} {m : ℕ}

/-- Integrals of the value of one colour. -/
theorem isColourIntegral_iff {b : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌} {F T : HoHalfTwisted L} :
    IsColourIntegral b O F T ↔ ∃ ξ : (StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwistedProd L _) (lift (SSet.const O) (𝟙 _) ≫ b)).obj F ⟶
        (hoHalfTwistedFst L (pointsStack X (Labels.{u} m))).obj T,
          (hoHalfTwistedFst L _).IsUniversalArrowTo ξ := by
  rw [IsColourIntegral, StableHomotopy.map₂_obj]

end Values

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {n r t : ℕ}
  (hH : HopfAlgebra.IsReductive k H)
  {b₁ : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} n))}
  (hb₁ : IsColourValue hS hG b₁)

include hH hb₁

/-- Integrals of colours do not depend on the construction of their values. -/
theorem IsColourIntegral.of_isColourValue
    {b : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} n))}
    (hb : IsColourValue hS hG b)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌} {F T : HoHalfTwisted L}
    (h : IsColourIntegral b₁ O F T) : IsColourIntegral b O F T := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))).quasicategory
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwistedProd L _) ((isEquivalence_crystalsToFibre (hχ := hχ) hG
      (n + 1)).cancel_right ((hb.isAction O).unique hG hL hA (hb₁.isAction O)))
  obtain ⟨ξ, hξ⟩ := isColourIntegral_iff.1 h
  exact isColourIntegral_iff.2 ⟨i.hom.app F ≫ ξ, (Functor.IsUniversalArrowTo.precomp_iff _ _).2 hξ⟩

variable
  {b₂ : (QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} r))}
  (hb₂ : IsColourValue hS hG b₂)
  {b : (QCoh (spreadPrestack X BG (Labels.{u} t)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} t))}
  (hb : IsColourValue hS hG b)
  {φ : Fin (n + 1) → Fin (t + 1)} {ψ : Fin (r + 1) → Fin (t + 1)}
  (hφψ : Function.Bijective (Sum.elim φ ψ))
  {O₁ : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
  {O₂ : (QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1}) _⦋0⦌}
  {O : (QCoh (spreadPrestack X BG (Labels.{u} t)) : SSet.{u + 1}) _⦋0⦌}
  (hO : sheafClass O =
    pullbackClass (spreadDiagonal X BG fun i : Labels.{u} n => (ULift.up (φ i.down) : Labels.{u} t))
        (sheafClass O₁) *
      pullbackClass (spreadDiagonal X BG fun i : Labels.{u} r =>
        (ULift.up (ψ i.down) : Labels.{u} t)) (sheafClass O₂))

include hb hφψ hO

/-- **The value of an exterior product of colours** is the value of the second colour, at its
labels, on the value of the first. -/
theorem areNaturallyEquivalent_exterior
    {a : (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} t))}
    (ha : IsAction χ hχ ψ (SSet.const O₂ ≫ fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _)
      (labelPullback L φ ≫ crystalsToFibre hG (t + 1)) (a ≫ crystalsToFibre hG (t + 1))) :
    AreNaturallyEquivalent (lift (SSet.const O) (𝟙 (halfTwisted L : SSet.{u + 1})) ≫ b)
      ((lift (SSet.const O₁) (𝟙 _) ≫ b₁) ≫ a) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} t))).quasicategory
  have hid : 𝟙 (halfTwisted L : SSet.{u + 1}) ≫ halfTwistedFst L (pointsStack X (Labels.{u} n)) =
    halfTwistedFst L _ := Category.id_comp _
  have h₁ := isAction_comp_labelPullback hL hA (M := 𝟙 _) (N := lift (SSet.const O₁) (𝟙 _) ≫ b₁)
    (hid.symm ▸ hb₁.isAction O₁) φ
  have h₂ := isAction_comp ha (lift (SSet.const O₁) (𝟙 _) ≫ b₁) (c' := SSet.const O₂ ≫
    fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (comp_const _ _))) rfl
  have hc {m : ℕ} (q : Fin (m + 1) → Fin (t + 1))
      (A : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌) :
      (SSet.const A : (halfTwisted L : SSet.{u + 1}) ⟶ _) ≫ underlyingPullback (spreadDiagonal X BG
        fun i : Labels.{u} m => (ULift.up (q i.down) : Labels.{u} t)) =
          SSet.const ((underlyingPullback _).app _ A) := SSet.const_comp _ _
  have h₃ := IsAction.merge hG hL hA hS (φ := φ) (ψ := ψ) (e := id)
    (hφψ.surjective.comp (unionLabels n r).symm.surjective) (N := SSet.const O) (by
      rw [hc φ O₁, hc ψ O₂]
      exact Tori.isTensorOfSheaves_const (by
        rw [← pullbackClass_sheafClass, ← pullbackClass_sheafClass]
        exact hO)) h₁ h₂
  exact (isEquivalence_crystalsToFibre (hχ := hχ) hG (t + 1)).cancel_right
    ((hb.isAction O).unique hG hL hA ((congrArg (fun f => IsAction χ hχ id _
      (f ≫ crystalsToFibre hG (t + 1)) _) (Category.id_comp _)).mp h₃))

variable (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {η : classifyingPoints k Hd ⟶ BG.obj}
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))

include hb₂ hI hU

/-- **Integrals of exterior products of colours** are integrals of the second colour on those of the
first. -/
theorem IsColourIntegral.exterior {F M N : HoHalfTwisted L} (h₁ : IsColourIntegral b₁ O₁ F M)
    (h₂ : IsColourIntegral b₂ O₂ M N) : IsColourIntegral b O F N := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have h := isStableCategory_halfTwisted L
  have hD (n : ℕ) := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))
  obtain ⟨a, ha⟩ := exists_crystalAction hG hL hA ψ (SSet.const O₂ ≫ fromSpreadSheaves X BG r ≫
    fibreMap S hS.choose _) (labelPullback L φ)
  obtain ⟨a', ha'⟩ := exists_crystalAction hG hL hA φ (fst _ _ ≫ fromSpreadSheaves X BG n ≫
    fibreMap S hS.choose _) (snd (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _ ≫
      labelPullback L ψ)
  obtain ⟨α⟩ := StableHomotopy.nonempty_iso (hC := h) (hD := hD _)
    (hb₁.exchange hL hA (hb₂.isAction O₂) ha ha').1
  rw [StableHomotopy.map_comp (hD := hD n), StableHomotopy.map_comp (hD := hD r)] at α
  obtain ⟨β⟩ := StableHomotopy.nonempty_iso (hC := h) (hD := hD _)
    (areNaturallyEquivalent_exterior hH hb₁ hb hφψ hO ha)
  rw [StableHomotopy.map_comp (hD := hD n) (lift (SSet.const O₁) (𝟙 _) ≫ b₁)] at β
  obtain ⟨ξ₁, h₁⟩ := isColourIntegral_iff.1 h₁
  obtain ⟨ξ₂, h₂⟩ := isColourIntegral_iff.1 h₂
  have e : hoHalfTwistedFst L (pointsStack X (Labels.{u} r)) ⋙
      StableHomotopy.map (hD r) (hD t) (labelPullback L ψ) = hoHalfTwistedFst L _ :=
    (StableHomotopy.map_comp _ _).symm.trans
      (congrArg (StableHomotopy.map h (hD _)) (CoarseFunctor.halfTwistedFst_comp_labelPullback L ψ))
  exact isColourIntegral_iff.2 ⟨_, (Functor.IsUniversalArrowTo.precomp_iff (β.hom.app F) _).2
    ((Functor.IsUniversalArrowTo.comp_iso_iff (eqToIso e) _).2
      (((isUniversalArrowTo_map_action hS hH hI hU hφψ ha (hb₂.isAction O₂) α h₁).comp_iff ξ₂).2
        h₂))⟩

end SatakeTheory.MainEquivalence

end
