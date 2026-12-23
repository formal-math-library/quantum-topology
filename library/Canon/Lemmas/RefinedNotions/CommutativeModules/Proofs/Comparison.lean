import Canon.InfinityCat.ModuleForget
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleForgetConservative
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.CommutativeModules.MembersUnique
import Canon.Lemmas.InfinityCat.Proofs.ColimitFibreTransport
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.ComonadicComparison
import Canon.Lemmas.RefinedNotions.CommutativeModules.Proofs.Realisations

/-!
# Functors to the modules over a commutative algebra that are equivalences

Let `q` be a symmetric monoidal infinity-category compatible with geometric realisations and `A` a
commutative algebra object.  The underlying objects of modules over `A` keep realisations and
detect equivalences.  So a functor `K` to the modules over `A` is an equivalence if its underlying
objects also do and have the same universal arrows: both sides are monadic over `q` with the same
free objects (Lurie, *Higher algebra*, Corollary 4.7.3.16).

## Main results

* `InfinityCat.commutativeModulesOver.exists_isColimitCocone_forget`
* `InfinityCat.commutativeModulesOver.isEquivalence_of_moduleForget`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.commutativeModulesOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  [hsm : IsSymmetricMonoidal q]
  (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)

open NerveCone

omit hsm in
/-- The underlying object of a module, as a map to all modules. -/
theorem moduleForget_ι : moduleForget q A ≫ (underlying q).ι =
    (underlying (proj q A)).ι ≫ (commutativeModulesOver q A).ι ≫ commutativeModules.forget q :=
  Subcomplex.lift_ι _ _

include hq

/-- A simplicial module has a colimit cocone that stays one in the underlying objects. -/
theorem exists_isColimitCocone_forget
    (d : nerve (DeltaN.{u} 1)ᵒᵖ ⟶ (underlying (proj q A) : SSet.{u})) :
    ∃ (h : nerve (DeltaN.{u} 1)ᵒᵖ ⊗ Δ[1] ⟶ (underlying (proj q A) : SSet.{u}))
      (x : (underlying (proj q A) : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
        IsColimitCocone (h ≫ moduleForget q A) ((moduleForget q A).app _ x) := by
  have := hsm.isCoCartesianFibration.1
  have := innerFibration_proj q A
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  have : Quasicategory (underlying (proj q A) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨c, hcd, hcp, hc, hcf⟩ := exists_colimitCone hq (A := A) (FinPtd.of 1)
    (d ≫ (underlying (proj q A)).ι) (by
      rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
      rfl)
  let F : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ (underlying (proj q A) : SSet.{u}) :=
    Subcomplex.lift c (range_le_fibre _ _ _ hcp)
  have hF : F ≫ (underlying (proj q A)).ι = c := Subcomplex.lift_ι _ _
  have hFf : (F ≫ moduleForget q A) ≫ (underlying q).ι =
      c ≫ (commutativeModulesOver q A).ι ≫ commutativeModules.forget q :=
    (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) moduleForget_ι).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hF)))
  refine ⟨cylinder _ ≫ F, F.app _ (rightVertex _ 0 0), ?_, ?_, ?_⟩
  · refine (cancel_mono (underlying (proj q A)).ι).1 ?_
    refine (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F)
      ι₀_cylinder))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hF).trans hcd)
  · exact isColimitCocone_of_isColimitOver Limits.terminalIsTerminal (Limits.terminal.from _)
      (IsColimitOver.of_fibre (proj q A) _ (hF.symm ▸ hc))
  · rw [Category.assoc]
    exact isColimitCocone_of_isColimitOver Limits.terminalIsTerminal (Limits.terminal.from _)
      (IsColimitOver.of_fibre q _ (hFf.symm ▸ hcf))

/-- **A functor to the modules over `A` is an equivalence** when the underlying objects are
conservative, keep realisations and have the same universal arrows. -/
theorem isEquivalence_of_moduleForget {D : SSet.{u}} [Quasicategory D]
    (K : D ⟶ (underlying (proj q A) : SSet.{u})) (hK : IsConservative (K ≫ moduleForget q A))
    (hKr : ∀ V : SimplicialObjectIn D, HasPreservedRealization (K ≫ moduleForget q A) V)
    (hfree : ∀ x : (underlying q : SSet.{u}) _⦋0⦌, ∃ (d : D _⦋0⦌)
      (e : Edge x ((K ≫ moduleForget q A).app _ d)), IsUniversalArrow (K ≫ moduleForget q A) e ∧
        IsUniversalArrow (moduleForget q A) (d := K.app _ d) e) :
    InfinityCat.IsEquivalence K := by
  have := hsm.isCoCartesianFibration.1
  have := innerFibration_proj q A
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  have : Quasicategory (underlying (proj q A) : SSet.{u}) := quasicategory_fibre _ _
  let C₀ : QCat.{u} := ⟨underlying q, inferInstance⟩
  let M : QCat.{u} := ⟨underlying (proj q A), inferInstance⟩
  let D₀ : QCat.{u} := ⟨D, inferInstance⟩
  let U : M ⟶ C₀ := ObjectProperty.homMk (moduleForget q A)
  obtain ⟨F, hF⟩ := exists_isLeftAdjoint_of_underObjects U fun x ↦ by
    obtain ⟨d, e, -, he⟩ := hfree x
    exact ⟨_, underObjects.isStronglyInitial_of_isUniversalArrow he⟩
  obtain ⟨adj⟩ := hF.nonempty_adjunction
  exact LanglandsTheory.isEquivalence_of_monadic adj
    (FurtherTheory.isConservative_moduleForget A) (fun V _ ↦ exists_isColimitCocone_forget hq V)
    (ObjectProperty.homMk K : D₀ ⟶ M) hK (fun V _ ↦ hKr V) hfree

end InfinityCat.commutativeModulesOver
