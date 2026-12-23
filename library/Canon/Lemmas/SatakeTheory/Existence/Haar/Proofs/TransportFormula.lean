import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.TransportClasses
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.FibreSheaves

/-!
# Transport of sheaves along operators, on classes

Let the points over an operator at an output be, by transport, those at the output.  On isomorphism
classes, the sheaf at the output of a transported object is then the product of the pullbacks of the
sheaves at the inputs.

## Main results

* `SatakeTheory.pullbackClass_transport`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} (hW : SSet.leftFibrations (lift ω a))
  {P : Set ((operationSheaves ω a) _⦋0⦌)} (hP : IsClosedUnderEquivalences P)
  (hA : IsCoCartesianFibration (fullPartProj P))
  (hend : ∀ e, IsUniversalEdge (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) e →
      (operationSheaves ω a).δ 1 e ∈ P → (operationSheaves ω a).δ 0 e ∈ P)
  {Y Z : O} {f : Y ⟶ Z} (M : ∀ c, OutputMaps hW f c)
  (hM : ∀ c, IsPointwiseEquivalence (M c).toOutput)
  {T : (fibre (fullPartProj P) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
    fibre (fullPartProj P) (nerveEquiv.symm Z)}
  (hT : IsAssociatedFunctor (fullPartProj P) (nerve.edgeMk f) T)
  {S : ∀ i, (fibre (fullPartProj P) (ComposableArrows.mk₀ Y) : SSet.{u + 1}) ⟶
    (QCoh (positionPrestack hW (ComposableArrows.mk₀ Y) i) : SSet.{u + 1})}
  (hS : ∀ i, IsPositionSheaf hW (S i))
  {S' : ∀ c, (fibre (fullPartProj P) (ComposableArrows.mk₀ Z) : SSet.{u + 1}) ⟶
    (QCoh (positionPrestack hW (ComposableArrows.mk₀ Z) c) : SSet.{u + 1})}
  (hS' : ∀ c, IsPositionSheaf hW (S' c))

include hP hA hend hM hT hS hS' in
/-- **The class of a transported sheaf** at an output over which transport is an equivalence. -/
theorem pullbackClass_transport (c : Fin (π.obj Z).card)
    (x : (fibre (fullPartProj P) (ComposableArrows.mk₀ Y) : SSet.{u + 1}) _⦋0⦌) :
    pullbackClass (M c).toOutput (sheafClass ((S' c).app _ (T.app _ x))) =
      ∏ i, pullbackClass ((M c).toInput i) (sheafClass ((S ((M c).input i)).app _ x)) := by
  have := hA.1
  have hQ : ∀ σ₀ : ComposableArrows O 0, Quasicategory (fibre (fullPartProj P) σ₀ : SSet.{u + 1}) :=
    quasicategory_fibre (fullPartProj P)
  choose l hl hc using fun c => exists_inverse_push (hM c)
  obtain ⟨x', pr, b, t, ht, e⟩ := exists_transport_comp hW hP hA hend M hT hS hS' hl c
  refine (congrArg _ (sheafClass_app_eq e x)).trans ((hc c (b.app _ x)).trans ?_)
  refine (sheafClass_eq_prod ht x).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [pullbackClass_sheafClass]
  rfl

end SatakeTheory

end
