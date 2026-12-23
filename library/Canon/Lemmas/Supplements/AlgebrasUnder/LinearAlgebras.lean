import Canon.Lemmas.AdditionalLemmas.AlgebraFrom
import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Lemmas.InfinityCat.ModuleCategory.TrivialCentre
import Canon.Lemmas.Supplements.AlgebrasUnder.Modules

/-!
# Symmetric monoidal functors out of the base are algebras over it

Let `B` be a commutative algebra among presentable infinity-categories.  The commutative algebras
among the presentable infinity-categories that are linear over `B` are the presentable symmetric
monoidal infinity-categories with a symmetric monoidal functor from `B`.

## Main results

* `Supplements.AlgebrasUnder.exists_isAlgebraOver_of_through`
* `Supplements.AlgebrasUnder.exists_isAlgebraOver_iff`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open AdditionalLemmas InfinityCat FurtherTheory

namespace Supplements.AlgebrasUnder

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {U : V ⟶ PrLTensor.{w, u}}
  {O A : NFin.{u + 1} ⟶ V} {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}
  {D C : SSet.{u}} {qC : C ⟶ NFin.{u}} {f : D ⟶ C}

/-- **A map of algebras from `B` makes its target an algebra over `B`**, whose underlying algebra is
this target. -/
theorem exists_isAlgebraOver_of_through [IsSymmetricMonoidal q]
    (hU : IsOperadMap q PrLTensor.proj U) (hO : IsOperadMap (𝟙 _) q O) (hA : IsOperadMap (𝟙 _) q A)
    (hB : O ≫ U = algebraSection PrLTensor.proj B) (h : IsFunctorOf q U O A qC f) :
    ∃ H, IsAlgebraFrom B H qC f ∧
      AreNaturallyEquivalent (algebraSection _ H ≫ forgetLinear B) (A ≫ U) := by
  have := PrLTensor.innerFibration_proj.{w, u}
  obtain ⟨G, hG, rfl, rfl, h⟩ := h
  obtain ⟨K, hK, hK₀, hK₁, T, hT₀, hT₁, hT, -⟩ := exists_moduleMap hU hG hO hA hB
  have hKG : AreNaturallyEquivalent _ _ := ⟨T, hT₀, hT₁, hT⟩
  obtain ⟨H, hH⟩ := exists_algebraSection_eq hK₁
  refine ⟨H, isAlgebraFrom_iff.2 ⟨K, hK, hK₀, hH.symm, ?_⟩, hH ▸ hKG.comp_left ι₁⟩
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := quasicategory_cylinder NFin.{u}
  have := Straightening.quasicategory_catInfty.{u}
  obtain ⟨e, he⟩ := exists_isEquivalenceOver_catElements_of_areNaturallyEquivalent
    (((hKG.comp_right (PrLTensor.inclusion ≫ CatInftyTimes.product)).comp_left
      ((LeftStraighten.Family.uliftTensorIso NFin.{u} ⦋1⦌).inv ≫ NFin.ofULift ▷ Δ[1])).symm)
  exact h.of_isEquivalenceOver he (isCoCartesianFibration_catElementsProj _)

/-- An algebra over `B` is a map of algebras from `B`. -/
theorem exists_through_of_isAlgebraOver
    {H : (commutativeAlgebras (commutativeModulesOver.proj PrLTensor.proj.{w, u} B)) _⦋0⦌}
    (h : IsAlgebraFrom B H qC f) : ∃ A : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌,
      algebraSection _ A = algebraSection _ H ≫ forgetLinear B ∧ IsFunctorOf
        PrLTensor.proj (𝟙 _) (algebraSection _ B) (algebraSection _ A) qC f := by
  obtain ⟨G, hG, h₀, h₁, h⟩ := isAlgebraFrom_iff.1 h
  have hF := isOperadMap_forgetLinear B
  have hH := isOperadMap_algebraSection _ H
  obtain ⟨A, hA⟩ := exists_algebraSection_eq (O := algebraSection _ H ≫ forgetLinear B)
    ⟨(Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hF.1).trans hH.1),
      fun e he => hF.2 _ (hH.2 e he)⟩
  refine ⟨A, hA, G ≫ forgetLinear B, ?_, ?_, ?_, h⟩
  · rw [Category.assoc, hF.1, hG]
  · rw [← Category.assoc, h₀, regularAlgebra_comp_forgetLinear]
  · rw [← Category.assoc, h₁, hA]

/-- **The algebras over `B` are the maps of algebras from `B`**: a symmetric monoidal functor is one
exactly when it comes from a map of commutative algebras among presentable infinity-categories. -/
theorem exists_isAlgebraOver_iff [IsSymmetricMonoidal PrLTensor.proj.{w, u}] :
    (∃ H, IsAlgebraFrom B H qC f) ↔ ∃ A : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌,
      IsFunctorOf PrLTensor.proj (𝟙 _) (algebraSection _ B) (algebraSection _ A) qC f :=
  ⟨fun ⟨_, h⟩ => let ⟨A, _, hA⟩ := exists_through_of_isAlgebraOver h; ⟨A, hA⟩, fun ⟨A, hA⟩ =>
    let ⟨H, hH, _⟩ := exists_isAlgebraOver_of_through ⟨Category.id_comp _, fun _ h => h⟩
      (isOperadMap_algebraSection _ B) (isOperadMap_algebraSection _ A) (Category.comp_id _) hA
    ⟨H, hH⟩⟩

end Supplements.AlgebrasUnder
