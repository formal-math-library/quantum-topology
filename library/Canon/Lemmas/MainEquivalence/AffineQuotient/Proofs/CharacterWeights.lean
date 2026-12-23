import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.TensorSummands
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.MultiplicativeWeights
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StandardLine

/-!
# Weights of products with characters

Sheaves on a product with the classifying stack of the multiplicative group have weights: the powers
of a character of weight `-1`.  So products with different powers have no maps between them.

## Main results

* `MainEquivalence.hasWeights_of_isRepresentationClass`: the weights.
* `MainEquivalence.subsingleton_hom_zpow`: products with different characters.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations
open SatakeTheory.Tori (HasWeights hasWeights_zpow exists_standardLine)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {BL : Prestack k}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}

/-- The trivial representation has the class of the structure sheaf. -/
theorem isRepresentationClass_one {H : Type u} [CommRing H] [HopfAlgebra k H] {B : Prestack k}
    {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η) :
    IsRepresentationClass η (degreeZero (𝟙_ (FDComod.{u, u} k H))) 1 := by
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hη
  rw [← pow_zero (c (degreeZero (𝟙_ (FDComod.{u, u} k H))))]
  exact isRepresentationClass_tensorPow hη (hc _) 0

variable (hηL : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ηL) {c : (SheafClasses BL)ˣ}
  (hc : IsRepresentationClass ηL (degreeZero (characterComodule
    (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
      (c : SheafClasses BL))

include hηL hc

/-- The powers of the class of a character are those of its powers. -/
theorem isRepresentationClass_zpow (n : ℤ) : IsRepresentationClass ηL (degreeZero
    (characterComodule (AddMonoidAlgebra.single (-n) (1 : k))
      (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL) := by
  obtain ⟨E, hE⟩ := exists_weightClass hηL
  obtain rfl : c = E.toHomUnits (.ofAdd (-1)) :=
    Units.ext (hc.unique hηL (hE _ _ (isWeightLine_characterComodule _)))
  rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_neg, mul_one]
  exact hE _ _ (isWeightLine_characterComodule _)

/-- **The powers of a character** give weights. -/
theorem hasWeights_of_isRepresentationClass [IsAlgClosed k] :
    HasWeights BL fun n : ℤ => ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL) := by
  obtain ⟨L, hL, hL'⟩ := exists_standardLine hηL
  obtain ⟨g, hg, -⟩ := hL.1.exists_sheafClass_zpow
  obtain ⟨E, hE⟩ := exists_weightClass hηL
  have h₁ := isWeightLine_characterComodule
    (AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) (1 : ℤ))
  have hg' : g = E.toHomUnits (.ofAdd 1) :=
    Units.ext (hg.trans ((hL' _ h₁).unique hηL (hE _ _ h₁)))
  have hc' : c = E.toHomUnits (.ofAdd (-1)) :=
    Units.ext (hc.unique hηL (hE _ _ (isWeightLine_characterComodule _)))
  refine (hasWeights_zpow hηL hL hg).reindex (Equiv.neg ℤ) fun n => ?_
  have hcg : c = g⁻¹ := by rw [hg', hc', ofAdd_neg, map_inv]
  rw [hcg, inv_zpow']
  rfl

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- The powers of a character are the duals of characters. -/
theorem exists_exactPairing_character {n : ℤ} {χ' : ColoursQCoh hm BL}
    (h : toSkeleton χ' = ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL)) :
    ∃ χ : ColoursQCoh hm BL, Nonempty (ExactPairing χ χ') ∧ IsRepresentationClass ηL (degreeZero
      (characterComodule (AddMonoidAlgebra.single n (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton χ) := by
  obtain ⟨χ, hχ⟩ : ∃ χ : ColoursQCoh hm BL, toSkeleton χ =
      ((c ^ (-n) : (SheafClasses BL)ˣ) : SheafClasses BL) := Quotient.exists_rep _
  obtain ⟨i⟩ : Nonempty (𝟙_ _ ≅ χ ⊗ χ') := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
    rw [Skeleton.toSkeleton_tensorObj, hχ, h, ← Units.val_mul, ← zpow_add, neg_add_cancel,
      zpow_zero]
    rfl)
  obtain ⟨p, -⟩ := ExactPairing.exists_of_tensorIso i ((β_ _ _).symm ≪≫ i.symm)
  refine ⟨χ, ⟨p⟩, hχ ▸ ?_⟩
  convert isRepresentationClass_zpow hηL hc (-n) using 3
  simp

/-- Products with different characters have no maps between them. -/
theorem subsingleton_hom_zpow [IsAlgClosed k] {BG : Prestack k} {n m : ℤ} (hnm : n ≠ m)
    {χ χ' : ColoursQCoh hm BL}
    (h : toSkeleton χ = ((c ^ n : (SheafClasses BL)ˣ) : SheafClasses BL))
    (h' : toSkeleton χ' = ((c ^ m : (SheafClasses BL)ˣ) : SheafClasses BL))
    (M N : ColoursQCoh hm BG) : Subsingleton ((pullbackColourMap hm (prod.fst BG BL)).obj M ⊗
      (pullbackColourMap hm (prod.snd BG BL)).obj χ ⟶
        (pullbackColourMap hm (prod.fst BG BL)).obj N ⊗
          (pullbackColourMap hm (prod.snd BG BL)).obj χ') := by
  classical
  have hs : IsPointwiseEquivalence (prod.lift (prod.snd BG BL) (prod.fst BG BL)) :=
    isPointwiseEquivalence_of_isIso (prodSwap BG BL).hom
  obtain ⟨o, ho⟩ := Tori.exists_toSkeleton_eq fun l : ℤ =>
    pullbackClass (prod.snd BG BL) ((c ^ l : (SheafClasses BL)ˣ) : SheafClasses BL)
  have hi {l : ℤ} {ψ : ColoursQCoh hm BL}
      (h : toSkeleton ψ = ((c ^ l : (SheafClasses BL)ˣ) : SheafClasses BL)) :
      Nonempty (o l ≅ (pullbackColourMap hm (prod.snd BG BL)).obj ψ) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
      rw [ho, ← h]
      exact (RK1.toSkeleton_pullbackColourMap hm _ _).symm)
  obtain ⟨i⟩ := hi h
  obtain ⟨j⟩ := hi h'
  have := (hasWeights_of_isRepresentationClass hηL hc _ _ hs o ho).subsingleton_hom hnm M N
  exact ((whiskerLeftIso _ i).homCongr (whiskerLeftIso _ j)).subsingleton_congr.1 this

end MainEquivalence

end
