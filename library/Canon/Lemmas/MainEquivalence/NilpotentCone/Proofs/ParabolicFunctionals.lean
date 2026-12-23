import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.SupportSections
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.MainEquivalence.NilpotentCone.ImageFunctionals

/-!
# Functionals that vanish on deformations of a parabolic local system

A closed point of the singularities of the stack of local systems lies in the global nilpotent cone
if its functional vanishes on the deformations of a reduction of the local system to a parabolic
subgroup.

## Main results

* `SatakeTheory.MainEquivalence.functionalPoint_mem_nilpotentSupport`
-/

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat DerivedGeometry DerivedGeometry.DG
  DerivedGeometry.DGModule DerivedGeometry.FreeGenerators DerivedGeometry.Prestack LanglandsSpectral
  LanglandsStatement HopfAlgebra AlgebraicGeometry ClassicalLanglands
open SSet (hoObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] FreeGenerators.order

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H H' : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommRing H'] [HopfAlgebra k H']
  {π : H →ₐc[k] H'} {BG BP : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {η' : classifyingPoints k H' ⟶ BP.obj} {f : BP ⟶ BG}

/-- **A functional that vanishes on the deformations of a parabolic local system** is a point of
the global nilpotent cone. -/
theorem functionalPoint_mem_nilpotentSupport (hG : IsReductive k H)
    (hη : IsClassifyingStack k H η) (hπ : IsParabolic π) (hη' : IsClassifyingStack k H' η')
    (hf : IsInducedClassifyingMap π η' η f)
    {K : CommAlgCat.{u} k} (hK : IsField K) {σ : (localSystems X BG).points _⦋0⦌}
    {τ : (localSystems X BP).points _⦋0⦌} (hτ : (localSystems X BP).proj.app _ τ = constantVertex K)
    {m : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj σ}
    (hm : ∀ (w : (dgPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌)
      (a : hoObj w.1.1 ⟶ hoObj ((Hom.points (localSystemsMap X f)).app _ τ))
      (θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ w)).1 →ₐ[k] K),
        dgPoints.IsEvaluationAlong a θ → dgPoints.IsEvaluationAlong (a ≫ m) θ)
    (y : (smoothPoints (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) {h : hoObj y.1.1.1 ⟶ hoObj σ}
    (G : FreeGenerators (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1)
    {θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h θ) (hθ : Function.Surjective θ)
    (Λ : singularityFunctionals
      (θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1 →+* K))
    (hΛ : ∀ g (d' : ShiftDeformation K (Fin 1 → K) τ) (d : ShiftDeformation K (Fin 1 → K) σ),
      ShiftDeformation.IsImage (σ' := τ) (localSystemsMap X f) m d' d →
        d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 ↦ g) fun _ ↦ 1) → Λ.1 (homClass g) = 0) :
    haveI : IsDomain K := IsField.isDomain hK
    functionalPoint (θ : zeroHomology
      (algebraOf ((dgPoints.algebra (localSystems X BG)).app _ y.1)).1 →+* K) Λ ∈
        nilpotentSupport X H η y := by
  obtain ⟨v, ⟨b⟩⟩ := exists_dgPoint_iso τ
  obtain ⟨c⟩ := nonempty_smoothChartAt_localSystems_parabolic X hG H' π BP η' hπ hη' τ K hK hτ v ⟨b⟩
  exact nilpotentPoints_subset (mem_nilpotentPoints_of_annihilatesImageAt X
    (isQuasiSmoothStack_and_atlas_localSystems X hG BG η hη).1 hπ hη' hf
    (exists_annihilatesImage_of_isImage (isEquivalence_toAnimated k) hK hm y G hh hθ Λ hΛ c.chart
      (isEvaluationAlong_chartClass (dgPoints.isEvaluationAlong_evaluationEquiv hτ b) c)))

end SatakeTheory.MainEquivalence

end
