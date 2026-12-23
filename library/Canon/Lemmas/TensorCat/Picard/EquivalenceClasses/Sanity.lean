/-
Tests for the groupoid of bimodule categories and classes of their equivalences.
-/
import Canon.Lemmas.FurtherTheory.BrauerPicardSpace.CentreLines
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Lemmas.TensorCat.Picard.EquivalenceClasses
import Canon.Lemmas.TensorCat.Picard.InvertibleBimodule
import Canon.Lemmas.TensorCat.Picard.Presentation
import Canon.Lemmas.TensorCat.Picard.UnitAutomorphisms

/-!
# Tests for the groupoid of bimodule categories

* The objects are the finite bimodule categories, each once; they need not be semisimple.
* The morphisms are the bimodule functors that are equivalences, two of them being one morphism
  exactly if they are isomorphic as bimodule functors; composition is that of functors.
* Two objects are isomorphic exactly if the bimodule categories are equivalent.  Over the lines of
  `ℤ/3` there are objects that are not isomorphic.
* The endomorphisms of the bimodule category `C` are the classes of invertible objects of the
  Drinfeld centre of `C`: the identity alone for vector spaces, and nine for the lines of `ℤ/3`.
-/

noncomputable section

namespace TensorCat.EquivClassCatSanity

open CategoryTheory MonoidalCategory EquivClassCat FinBimodCat

universe u

variable {k : Type u} [Field k] {C D : FinTensorCat.{u, u, u + 1} k}

/-- Every finite bimodule category is that of exactly one object. -/
theorem existsUnique_as_eq (M : FinBimodCat k C D) : ∃! X : EquivClassCat C D, X.as = M :=
  ⟨⟨M⟩, rfl, fun _ h => h ▸ rfl⟩

/-- The modules over the dual numbers, with the vector spaces acting on both sides, are an object
that is not semisimple. -/
theorem exists_not_isSemisimple :
    ∃ M : EquivClassCat (CommModules.commAlg ℚ ℚ) (CommModules.commAlg ℚ ℚ),
      ¬ IsSemisimple M.as.carrier :=
  have := FiniteModules.finite_dualNumber ℚ
  ⟨⟨CommModules.commBimod ℚ ℚ ℚ (DualNumber ℚ)⟩, FiniteModules.not_isSemisimple_dualNumber ℚ⟩

variable {M N L : EquivClassCat C D}

/-- Every morphism is named by an equivalence of bimodule categories. -/
theorem exists_homMk_eq (f : M ⟶ N) :
    ∃ (F : M.as ⟶ N.as) (hF : F.toFunctor.IsEquivalence), homMk F hF = f :=
  ⟨rep f, Class.rep_isEquivalence f, EquivClassCat.hom_ext (rep_homMk _ _)⟩

/-- Two equivalences name one morphism exactly if they are isomorphic as bimodule functors. -/
theorem homMk_eq_homMk_iff {F G : M.as ⟶ N.as} (hF : F.toFunctor.IsEquivalence)
    (hG : G.toFunctor.IsEquivalence) : homMk F hF = homMk G hG ↔ Nonempty (F ≅ G) := by
  obtain ⟨i⟩ := rep_homMk F hF
  obtain ⟨j⟩ := rep_homMk G hG
  refine ⟨fun h => ⟨i.symm ≪≫ eqToIso (congrArg rep h) ≪≫ j⟩, fun ⟨e⟩ => ?_⟩
  exact EquivClassCat.hom_ext ⟨i ≪≫ e ≪≫ j.symm⟩

/-- Composition is that of bimodule functors. -/
theorem homMk_comp_homMk {F : M.as ⟶ N.as} {G : N.as ⟶ L.as} (hF : F.toFunctor.IsEquivalence)
    (hG : G.toFunctor.IsEquivalence) (hFG : (F ≫ G).toFunctor.IsEquivalence) :
    homMk F hF ≫ homMk G hG = homMk (F ≫ G) hFG := by
  obtain ⟨i⟩ := rep_homMk F hF
  obtain ⟨j⟩ := rep_homMk G hG
  exact (homMk_eq_homMk_iff _ _).2
    ⟨Bicategory.whiskerRightIso i _ ≪≫ Bicategory.whiskerLeftIso _ j⟩

/-- Two objects are isomorphic exactly if the bimodule categories are equivalent. -/
theorem nonempty_iso_iff : Nonempty (M ≅ N) ↔ M.as.IsEquivalent N.as :=
  ⟨fun ⟨e⟩ => ⟨rep e.hom, Class.rep_isEquivalence e.hom⟩, fun ⟨F, hF⟩ => ⟨asIso (homMk F hF)⟩⟩

/-- Over the lines of `ℤ/3` there is an object that is not isomorphic to that of the lines. -/
theorem exists_isEmpty_iso_regular :
    ∃ M : EquivClassCat InversionExample.lines InversionExample.lines,
      IsEmpty (M ≅ ⟨regular InversionExample.lines⟩) := by
  obtain ⟨M, -, hM⟩ := InversionExample.exists_isInvertible_not_isEquivalent_regular
  exact ⟨⟨M⟩, not_nonempty_iff.1 fun h => hM (nonempty_iso_iff.1 h)⟩

variable (C) in
/-- The endomorphisms of the bimodule category `C` are the classes of invertible objects of the
Drinfeld centre. -/
theorem nonempty_end_regular_mulEquiv :
    Nonempty (End (⟨regular C⟩ : EquivClassCat C C) ≃* (Skeleton (DrinfeldCenter C.carrier))ˣ) := by
  obtain ⟨θ, -⟩ := (brauerPicardPresentation C).exists_isCentreIdentification
  let R : EquivClassCat C C := ⟨regular C⟩
  let a : End R ≃* Aut R :=
    { toFun := fun f => asIso (X := R) (Y := R) f
      invFun := Iso.hom
      left_inv := fun _ => rfl
      right_inv := fun _ => Iso.ext rfl
      map_mul' := fun _ _ => Iso.ext rfl }
  exact ⟨a.trans (((invertible C).fullyFaithfulι.autMulEquivOfFullyFaithful
    (𝟙_ (invertible C).FullSubcategory)).symm.trans θ.symm)⟩

/-- The bimodule category of vector spaces has no endomorphism but the identity. -/
theorem subsingleton_end_regular_vect :
    Subsingleton (End (⟨regular (.vect k)⟩ : EquivClassCat (.vect k) (.vect k))) := by
  obtain ⟨e⟩ := nonempty_end_regular_mulEquiv (.vect k)
  have := FurtherTheory.nonempty_centreVect_units k
  exact e.toEquiv.subsingleton

/-- The bimodule category of the lines of `ℤ/3` has nine endomorphisms. -/
theorem natCard_end_regular_lines :
    Nat.card (End (⟨regular InversionExample.lines⟩ :
      EquivClassCat InversionExample.lines InversionExample.lines)) = 9 := by
  obtain ⟨e⟩ := nonempty_end_regular_mulEquiv InversionExample.lines
  obtain ⟨f⟩ := FurtherTheory.nonempty_centreLines_units
  rw [Nat.card_congr (e.trans f.symm).toEquiv]
  simp

end TensorCat.EquivClassCatSanity

end
