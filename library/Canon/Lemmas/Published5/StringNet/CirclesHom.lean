import Canon.Lemmas.CategoryTheory.KaroubiLinear
import Canon.Lemmas.Published5.StringNet.SingleGraph
import Canon.Lemmas.TensorCat.MatCompletion
import Canon.Published5.StringNet.CirclesCat
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Morphisms between boundary values on several circles

## Main results

* `Published5.StringNet.homMk_comp_homMk`: graphs are composed by stacking.
* `Published5.StringNet.span_homMk`: the morphisms are spanned by graphs.
* `Published5.StringNet.finrank_circlesHom`: the dimension is the product of the dimensions on the
  single circles.
* `Published5.StringNet.noCirclesEquiv`: without circles the morphisms are numbers.
-/

open CategoryTheory MonoidalCategory TensorCat Idempotents PiTensorProduct

universe w v u

namespace Published5.StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {A : Type} {U V W : A → CircleValue C}

/-- Morphisms of the completion of the category of boundary values have multiples. -/
noncomputable instance : Linear k (Karoubi (Mat_ (CirclesCat k C A))) :=
  letI := matCompletionLinear k (CirclesCat k C A)
  Karoubi.linear k

theorem homMk_comp_homMk (F : ∀ a, AnnulusGraph (U a) (V a)) (G : ∀ a, AnnulusGraph (V a) (W a)) :
    CirclesCat.homMk k F ≫ CirclesCat.homMk k G =
      CirclesCat.homMk k fun a => stackGraph (F a) (G a) :=
  (map₂_tprod_tprod ..).trans (congrArg _ (funext fun a => stackSpace_mk k (F a) (G a)))

/-- The morphisms between boundary values are spanned by graphs. -/
theorem span_homMk : Submodule.span k (Set.range (CirclesCat.homMk k (V := V) (W := W))) = ⊤ := by
  refine eq_top_iff.2 ((span_tprod_eq_top (R := k)).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨f, rfl⟩
  choose F hF using fun a => surjective_mk k (V a) (W a) (f a)
  exact ⟨F, congrArg _ (funext hF)⟩

theorem finrank_circlesHom [Fintype A]
    [∀ a, Module.Finite k (CircleCat.obj k (V a) ⟶ CircleCat.obj k (W a))] :
    Module.finrank k (CirclesCat.obj k V ⟶ CirclesCat.obj k W) =
      ∏ a, Module.finrank k (CircleCat.obj k (V a) ⟶ CircleCat.obj k (W a)) := by
  classical
  refine (Module.finrank_eq_card_basis (Basis.piTensorProduct fun a =>
    Module.finBasis k (CircleCat.obj k (V a) ⟶ CircleCat.obj k (W a)))).trans ?_
  simp

variable [IsEmpty A]

variable (V W) in
/-- Without circles the morphisms are numbers. -/
noncomputable def noCirclesEquiv : (CirclesCat.obj k V ⟶ CirclesCat.obj k W) ≃ₗ[k] k :=
  isEmptyEquiv A

theorem noCirclesEquiv_homMk (F : ∀ a, AnnulusGraph (V a) (W a)) :
    noCirclesEquiv k V W (CirclesCat.homMk k F) = 1 :=
  isEmptyEquiv_apply_tprod _ _

theorem noCirclesEquiv_comp (f : CirclesCat.obj k U ⟶ CirclesCat.obj k V)
    (g : CirclesCat.obj k V ⟶ CirclesCat.obj k W) :
    noCirclesEquiv k U W (f ≫ g) = noCirclesEquiv k U V f * noCirclesEquiv k V W g := by
  have h {V W : A → CircleValue C} (f : CirclesCat.obj k V ⟶ CirclesCat.obj k W) :
      f = noCirclesEquiv k V W f • CirclesCat.homMk k isEmptyElim :=
    (noCirclesEquiv k V W).injective (by rw [map_smul, noCirclesEquiv_homMk, smul_eq_mul, mul_one])
  conv_lhs => rw [h f, h g, Linear.smul_comp, Linear.comp_smul, homMk_comp_homMk, map_smul,
    map_smul, noCirclesEquiv_homMk, smul_eq_mul, smul_eq_mul, mul_one]

end Published5.StringNet
