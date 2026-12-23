import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.FusionFieldTheory.Dualizable.MonoidalZigzag
import Canon.Lemmas.FusionFieldTheory.Dualizable.StandardPairing
import Canon.Lemmas.HigherCat.HoMonoidalComparisons
import Canon.Lemmas.TensorCat.Dual.ProductRigid
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Duals of the labelled objects

For a presentation `P` of `A` the classes of finite bimodule categories compose by relative Deligne
products in the symmetric monoidal homotopy category of `A⟨1⟩` and multiply by Deligne products, so
they form a monoidal reading.  The evaluation and the coevaluation of a finite tensor category are
simply transitive in each factor.  So the object of a finite tensor category is dual to that of its
monoidal opposite, and every object of `A⟨1⟩` has a dual.

## Main results

* `TensorCat.LabelTransport.exists_monoidalReading`: the reading of a presentation.
* `TensorCat.LabelTransport.nonempty_exactPairing`: a finite tensor category and its monoidal
  opposite.
* `TensorCat.LabelTransport.exists_exactPairing`: duals of all objects.
-/

universe w

open CategoryTheory MonoidalCategory HigherCat FusionFieldTheory FusionFieldTheory.Dualizable

namespace TensorCat.LabelTransport

open FinTensorCat (vect)

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
  [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]

/-- In the symmetric monoidal homotopy category the classes of bimodule categories multiply by
external products, along one family of isomorphisms at the Deligne products. -/
theorem exists_tensorIso (h : InducedComparisons A) :
    ∃ χ : ∀ {C D E : FinTensorCat.{w, w, w + 1} k}, FinTensorCat.Product C D E →
        ((hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ⊗ hoCat.mk (P.obj D) ≅ hoCat.mk (P.obj E)),
      ∀ {C C' D D' E E' : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C C'}
        {N : FinBimodCat k D D'} {TA : FinTensorCat.Product C D E}
        {TB : FinTensorCat.Product C' D' E'} {Q : FinBimodCat k E E'},
        FinBimodCat.ExternalProduct M N TA TB Q →
          (oneClass P M ⊗ₘ oneClass P N) ≫ (χ TB).hom = (χ TA).hom ≫ oneClass P Q := by
  obtain ⟨p, a, b, f, hS, -⟩ := P.symmetry.2
  have hg : (foldMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) =
      SegalGamma.ofFun ![1, 1] := SegalGamma.hom_ext (by decide)
  generalize (foldMorphism : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) = g at hg f hS
  subst hg
  refine ⟨fun {C D E} T => ((a ⟨C, D, E, T⟩).symm ⊗ᵢ (b ⟨C, D, E, T⟩).symm) ≪≫
    h.tensorIso.app (p ⟨C, D, E, T⟩) ≪≫ f ⟨C, D, E, T⟩, ?_⟩
  intro C C' D D' E E' M N TA TB Q e
  obtain ⟨u, h₀, h₁, h₂⟩ := @hS ⟨C, D, E, TA⟩ ⟨C', D', E', TB⟩ ⟨M, N, Q, e⟩
  have q₀ : oneClass P M ≫ (a ⟨C', D', E', TB⟩).inv = (a ⟨C, D, E, TA⟩).inv ≫
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map u := by
    rw [Iso.comp_inv_eq, Category.assoc, h₀, Iso.inv_hom_id_assoc]
    rfl
  have q₁ : oneClass P N ≫ (b ⟨C', D', E', TB⟩).inv = (b ⟨C, D, E, TA⟩).inv ≫
      (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map u := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
    rfl
  have n : ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).map u ⊗ₘ
        (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).map u) ≫ h.tensorIso.hom.app _ =
      h.tensorIso.hom.app _ ≫ (hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).map u :=
    h.tensorIso.hom.naturality u
  simp only [Iso.trans_hom, Iso.app_hom, tensorIso_hom, Iso.symm_hom, Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, q₀, q₁, ← tensorHom_comp_tensorHom_assoc, reassoc_of% n, h₂]
  rfl

/-- The labels of a presentation read bimodule categories in the symmetric monoidal homotopy
category. -/
theorem exists_monoidalReading (h : InducedComparisons A) :
    ∃ R : MonoidalReading k (hoCat (A.obj (1 : ℕ))), ∀ C, R.pt C = hoCat.mk (P.obj C) := by
  obtain ⟨-, e, he⟩ := P.obj_vect
  obtain ⟨i⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj he
  obtain ⟨χ, hχ⟩ := exists_tensorIso P h
  obtain ⟨T, -⟩ := FinTensorCat.exists_product_isRightUnit (C := vect.{w} k)
  obtain ⟨ι, hι⟩ := exists_unit_prod (h.unitIso.app (hoCat.mk e) ≪≫ i) (χ T)
  exact ⟨{  pt := fun C => hoCat.mk (P.obj C)
            one := oneClass P
            one_eq_iff := oneClass_eq_iff P
            exists_one := exists_oneClass_eq P
            one_regular := oneClass_regular P
            one_comp := oneClass_comp P
            unit := ι
            prod := χ
            prod_natural := hχ
            unit_prod := ⟨T, hι⟩ }, fun _ => rfl⟩

/-- **The objects of a presentation have duals.** In the symmetric monoidal homotopy category the
object of a finite tensor category is dual to that of its monoidal opposite. -/
theorem nonempty_exactPairing (h : InducedComparisons A) (C : FinTensorCat.{w, w, w + 1} k) :
    Nonempty (ExactPairing (hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ)))
      (hoCat.mk (P.obj C.mop))) := by
  obtain ⟨R, hR⟩ := exists_monoidalReading P h
  obtain ⟨E, ⟨T⟩⟩ := FinTensorCat.exists_product C C.mop
  obtain ⟨E', ⟨T'⟩⟩ := FinTensorCat.exists_product C.mop C
  obtain ⟨n, hn₁, hn₂⟩ := exists_evaluation_transitive T
  obtain ⟨m, hm₁, hm₂⟩ := exists_coevaluation_transitive T'
  obtain ⟨e, -⟩ := R.exists_exactPairing T T' T.evaluation T'.coevaluation n hn₁ hn₂ m hm₁ hm₂
  rw [hR, hR] at e
  exact ⟨BraidedCategory.exactPairing_swap _ _⟩

omit [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] in
include P in
/-- **If `A` has a presentation, then every object of `A⟨1⟩` has a dual** in the symmetric monoidal
homotopy category. -/
theorem exists_exactPairing (hA : SegalDiagram (hoDiagram A)) (x : hoCat (A.obj (1 : ℕ))) :
    letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hA.monoidalCategory
    ∃ y : hoCat (A.obj (1 : ℕ)), Nonempty (ExactPairing x y) := by
  let _ : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hA.monoidalCategory
  let _ : SymmetricCategory (hoCat (A.obj (1 : ℕ))) := hA.symmetricCategory
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 x
  obtain ⟨C, hC⟩ := P.obj_essSurj x
  obtain ⟨i⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj hC
  obtain ⟨τ, ε, hα, hβ, hu⟩ := P.monoidal.1.isSymmetricMonoidalSegal.exists_comparisons
  obtain ⟨e⟩ := nonempty_exactPairing P ⟨P.monoidal.1, τ, ε, hα, hβ, hu⟩ C
  exact ⟨hoCat.mk (P.obj C.mop), ⟨exactPairingCongrLeft i.symm⟩⟩

end TensorCat.LabelTransport
