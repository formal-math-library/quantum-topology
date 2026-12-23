/-
Level frames of families of torsors and changes of the parameters.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EvaluationBaseChange
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.Basic

/-!
# Base change of level frames

The image of a level frame under a map of families of torsors is a level frame.

## Main result

* `SatakeTheory.MainEquivalence.IsLevelFrame.map`
-/

universe u

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)
open SatakeTheory.CoarseFunctor
open scoped TensorProduct

namespace SatakeTheory

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {n : ℕ} {c : Fin n → Fin n → H}

/-- The restriction of a map of torsors to a closed subscheme is linear over the functions on the
chart. -/
theorem CoarseFunctor.EvalModule.map_smul {A : Type u} [CommRing A] [Algebra k A] {f : R →ₐ[k] R'}
    {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R' ⊗[k] A)} {I : Ideal A}
    (g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P') (a : R ⊗[k] A)
    (x : EvalModule P c I) :
    map g (a • x) = Algebra.TensorProduct.map f (AlgHom.id k A) a • map g x := by
  obtain ⟨v, rfl⟩ := mk_surjective P c I x
  exact congrArg (mk P' c I) (g.mapRows_smul a v)

/-- **Level frames change base.** -/
theorem MainEquivalence.IsLevelFrame.map {C : TwoChartCurve k} {ℓ N : ℕ} {f : R →ₐ[k] R'}
    {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} (hc : FDComod.IsComatrix (k := k) c)
    (h : TwoChartTorsor.Hom f T T') {φ : Fin ℓ → EvalModule T.P₀ c (Ideal.span {C.t ^ N})}
    (hφ : IsLevelFrame T φ) : IsLevelFrame T' fun j ↦ EvalModule.map h.hom₀ (φ j) := by
  obtain ⟨b, hb⟩ := hφ
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq' f.comp_algebraMap.symm
  obtain ⟨e, he⟩ := EvalModule.exists_baseChangeEquiv (R := R) (R' := R') h.hom₀ hc
    (Ideal.span {C.t ^ N})
  refine ⟨(b.baseChange R').map e, fun i ↦ ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, he, one_smul, hb]
  exact (EvalModule.map_smul h.hom₀ _ _).trans (by simp)

end SatakeTheory
