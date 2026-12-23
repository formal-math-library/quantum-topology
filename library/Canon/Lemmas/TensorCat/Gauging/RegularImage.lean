/-
The algebra of functions on a group inside a category with a Tannakian subcategory.
-/
import Canon.Lemmas.TensorCat.Gauging.ModuleGrading
import Canon.Lemmas.TensorCat.Gauging.RegularAlgebra
import Canon.Lemmas.TensorCat.Gauging.SplittingMap
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The image of the functions on the group

Let `T` be a central functor from the representations of a finite group `G` to a braided
category `D` and suppose that the functor to `D` under it is braided, as for the central functor
of a braided functor.  The image `A` of the functions on `G` is then a commutative algebra with
trivial monodromy with itself, split by the translations, with a retraction of its unit that is
the average of the translations; if the functor is linear, full and faithful, the points of `A`
are the multiples of the unit.

## Main definitions

* `TensorCat.Gauging.braidedOfEq T hb`: the functor to `D`, braided.
* `TensorCat.Gauging.imageSplitting`: the splitting of `A ⊗ A`.
* `TensorCat.Gauging.imageAverage`: the retraction of the unit.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open Functor.LaxMonoidal
open scoped Obj

universe v₁ u₁ u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  (T : CentralFunctor (Rep.FinDim k G) D)

/-- The functor to `D` under a central functor, braided when it carries braidings to braidings. -/
abbrev braidedOfEq
    (hb : ∀ V W, Functor.LaxMonoidal.μ (T.toFunctor ⋙ Center.forget D) V W ≫
        (T.toFunctor ⋙ Center.forget D).map (β_ V W).hom =
      (β_ ((T.toFunctor ⋙ Center.forget D).obj V) ((T.toFunctor ⋙ Center.forget D).obj W)).hom ≫
        Functor.LaxMonoidal.μ (T.toFunctor ⋙ Center.forget D) W V) :
    (T.toFunctor ⋙ Center.forget D).Braided :=
  { (inferInstance : (T.toFunctor ⋙ Center.forget D).Monoidal) with braided := hb }

variable (hb : ∀ V W, Functor.LaxMonoidal.μ (T.toFunctor ⋙ Center.forget D) V W ≫
        (T.toFunctor ⋙ Center.forget D).map (β_ V W).hom =
      (β_ ((T.toFunctor ⋙ Center.forget D).obj V) ((T.toFunctor ⋙ Center.forget D).obj W)).hom ≫
        Functor.LaxMonoidal.μ (T.toFunctor ⋙ Center.forget D) W V)

include hb in
/-- The image of the functions is commutative. -/
theorem isCommMonObj_regularAlgebra : IsCommMonObj T.regularAlgebra.X :=
  letI := braidedOfEq T hb
  isCommMonObj_map (T.toFunctor ⋙ Center.forget D) (A := (Rep.FinDim.regularAlgebraMon k G).X)

include hb in
/-- The image of the functions centralizes itself. -/
theorem monodromy_regularAlgebra :
    Pivotal.monodromy T.regularAlgebra.X T.regularAlgebra.X =
      𝟙 (T.regularAlgebra.X ⊗ T.regularAlgebra.X) :=
  letI := braidedOfEq T hb
  monodromy_map_eq_id (T.toFunctor ⋙ Center.forget D)
    (A := (Rep.FinDim.regularAlgebraMon k G).X) (SymmetricCategory.symmetry _ _)

variable [Preadditive D] [(T.toFunctor ⋙ Center.forget D).Additive]

omit [Finite G] in
/-- The points of a splitting, renumbered. -/
def GaloisSplitting.reindex {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] {A : C} [MonObj A] [Fintype G] [DecidableEq G]
    {σ : G → (A ⟶ A)} (S : GaloisSplitting σ) (e : G ≃ G) :
    GaloisSplitting fun g => σ (e g) where
  e g := S.e (e g)
  mul i j := by rw [S.mul]; simp only [e.injective.eq_iff]
  sum := (e.sum_comp S.e).trans S.sum
  twist i := S.twist (e i)
  diag i j := by rw [S.diag]; simp only [e.injective.eq_iff]

variable [Fintype G] [DecidableEq G]

/-- The splitting of `A ⊗ A` for the translations, the one of degree `g` being that of `g⁻¹`. -/
def imageSplitting : GaloisSplitting (translationEnd T) :=
  letI := braidedOfEq T hb
  ((regularSplitting k G).map (T.toFunctor ⋙ Center.forget D)).reindex (Equiv.inv G)

/-- The average, as a morphism to the unit object. -/
def imageAverage : T.regularAlgebra.X ⟶ 𝟙_ D :=
  (T.toFunctor ⋙ Center.forget D).map regularAverage ≫
    Functor.OplaxMonoidal.η (T.toFunctor ⋙ Center.forget D)

omit [DecidableEq G] [BraidedCategory D] [(T.toFunctor ⋙ Center.forget D).Additive]
  [Preadditive D] in
/-- The average retracts the unit. -/
theorem one_imageAverage (hG : (Fintype.card G : k) ≠ 0) :
    η[T.regularAlgebra.X] ≫ imageAverage T = 𝟙 (𝟙_ D) := by
  have h := congrArg (fun f => (T.toFunctor ⋙ Center.forget D).map f)
    (one_regularAverage (G := G) (k := k) hG)
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
  change (ε (T.toFunctor ⋙ Center.forget D) ≫ (T.toFunctor ⋙ Center.forget D).map _) ≫
    (T.toFunctor ⋙ Center.forget D).map regularAverage ≫ _ = _
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (ε _ ≫ ·) (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).trans
    (Category.id_comp _))).trans ?_
  exact Functor.Monoidal.ε_η _

variable [Linear k D] [(T.toFunctor ⋙ Center.forget D).Linear k]

omit [DecidableEq G] [BraidedCategory D] in
/-- The translations sum to the order of the group times the average followed by the unit. -/
theorem sum_translationEnd (hG : (Fintype.card G : k) ≠ 0) :
    ∑ g : G, translationEnd T g =
      (Fintype.card G : k) • (imageAverage T ≫ η[T.regularAlgebra.X]) := by
  have h := congrArg (fun f => (T.toFunctor ⋙ Center.forget D).map f)
    (sum_regularAlgebraTranslation (G := G) (k := k) hG)
  simp only [Functor.map_sum, Functor.map_smul, Functor.map_comp] at h
  refine (Fintype.sum_equiv (Equiv.inv G) _
    (fun g : G => (T.toFunctor ⋙ Center.forget D).map (Rep.FinDim.regularAlgebraTranslation k G g).hom)
    fun g => rfl).trans (h.trans ?_)
  congr 1
  change _ = ((T.toFunctor ⋙ Center.forget D).map regularAverage ≫ _) ≫
    ε (T.toFunctor ⋙ Center.forget D) ≫ (T.toFunctor ⋙ Center.forget D).map _
  rw [Category.assoc, Functor.Monoidal.η_ε_assoc]

omit [Fintype G] [DecidableEq G] [BraidedCategory D]
  [(T.toFunctor ⋙ Center.forget D).Additive] in
/-- When the functor is full and faithful the points of `A` are the multiples of the unit, each
once. -/
theorem bijective_smul_one [(T.toFunctor ⋙ Center.forget D).Full]
    [(T.toFunctor ⋙ Center.forget D).Faithful] :
    Function.Bijective fun a : k => a • η[T.regularAlgebra.X] := by
  have hη : ∀ a : k, a • η[T.regularAlgebra.X] = ε (T.toFunctor ⋙ Center.forget D) ≫
      (T.toFunctor ⋙ Center.forget D).map (a • η[(Rep.FinDim.regularAlgebraMon k G).X]) := fun a =>
    ((Linear.comp_smul _ _ _ _ _ _).symm.trans
      (congrArg (ε (T.toFunctor ⋙ Center.forget D) ≫ ·) ((T.toFunctor ⋙ Center.forget D).map_smul a _).symm))
  constructor
  · intro a b hab
    simp only [hη] at hab
    exact smul_one_injective (Functor.map_injective _ ((cancel_epi _).1 hab))
  · intro p
    obtain ⟨c, hc⟩ := exists_smul_one_of_point ((T.toFunctor ⋙ Center.forget D).preimage
      (Functor.OplaxMonoidal.η (T.toFunctor ⋙ Center.forget D) ≫ p))
    refine ⟨c, ?_⟩
    simp only [hη]
    rw [← hc, Functor.map_preimage]
    exact Functor.Monoidal.ε_η_assoc _ _

end TensorCat.Gauging
