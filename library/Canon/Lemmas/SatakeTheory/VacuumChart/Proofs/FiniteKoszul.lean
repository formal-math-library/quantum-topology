import Canon.Lemmas.SatakeTheory.VacuumChart.CharacterSlice
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.Concentration
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceKoszul

/-!
# Finite Koszul cohomology on a chart with a dual frame

Let a noetherian algebra act on a crystal such that its covectors are isolated on a chart with a
dual frame. The Koszul complexes of the operators of the slice on the modules of the crystal are
exact in all degrees but one, and the cohomology in this degree is finitely generated over the
algebra if the module is finitely generated over the operators and the algebra.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isExactAt_chartCohomology`
* `SatakeTheory.CoarseFunctor.Joint.isFiniteAt_chartCohomology`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.MainEquivalence (IsCovectorOf)
open scoped ModuleCat

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] TensorProduct.Algebra.module

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} (hX : X.HasFibreProducts) {a : X.obj} {n : ℕ} {S : SliceChart X a n}
  {c : Fin n → k} (hc : ∀ i, S.weight i ≠ 1 → c i = 0) {I : Finset (Fin n)}
  {v : Fin n → Derivation k (X.p.obj S.point) (X.p.obj S.point)} (hv : S.IsDualFrame c I v)
  {F : StableHomotopy (isStableCategory_qcoh X.deRham)} {K : Type u} [CommRing K]
  [IsNoetherianRing K] [Algebra k K] (α : K →ₐ[k] End F)
  (hα : ∀ ⦃x : X.obj⦄ (ξ : Covector x), IsCovectorOf α ξ → S.Isolates c I ξ) (i : ℤ)

include hX hc hv hα

/-- **The Koszul complex of the operators of the slice** is exact in all degrees but one. -/
theorem isExactAt_chartCohomology {p l : ℕ}
    (hp : p + (I.filter fun l => S.weight l ≤ 0).card = n) (hl : l ≠ p) :
    haveI := S.smooth
    Koszul.IsExactAt (sliceEnd S.coordinates {l | 0 < S.weight l} c
      ((chartCohomology S.point i).obj F)) Finset.univ l :=
  have := S.smooth
  (exactAt_sliceKoszul_iff_isExactAt S hc (fun _ => .rfl) _ (sub_add_cancel _ _)).1
    ((exactAt_sliceKoszul_iff hX hc hv α hα i _).2 (.inl (by omega)))

/-- **The cohomology in this degree** is finitely generated. -/
theorem isFiniteAt_chartCohomology
    (hfin : haveI := S.smooth
      letI := ModuleCat.actionModule (chartAction α S.coordinates i)
      haveI := ModuleCat.isScalarTower_actionModule (chartAction α S.coordinates i)
      haveI := ModuleCat.smulCommClass_actionModule (chartAction α S.coordinates i)
      Module.Finite (K ⊗[k] differentialOperators k (X.p.obj S.point))
        ((chartCohomology S.point i).obj F)) {p : ℕ}
    (hp : p + (I.filter fun l => S.weight l ≤ 0).card = n) :
    haveI := S.smooth
    Koszul.IsFiniteAt (fun r => (chartAction α S.coordinates i r).hom)
      (sliceEnd S.coordinates {l | 0 < S.weight l} c ((chartCohomology S.point i).obj F))
        Finset.univ p := by
  have := S.smooth
  obtain rfl : (I.filter fun l => S.weight l ≤ 0)ᶜ.card = p := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  exact (isFiniteAt_toEnd hX hc hv α hα i hfin).congr
    (g := sliceEnd S.coordinates {l | 0 < S.weight l} c ((chartCohomology S.point i).obj F))
    fun i x => congrArg (· • x) (operator_eq_sliceOperator S hc (fun _ => .rfl) i)

end SatakeTheory.CoarseFunctor.Joint

end
