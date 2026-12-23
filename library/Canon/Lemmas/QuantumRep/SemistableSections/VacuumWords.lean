/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.TransitionFactor
import Canon.Lemmas.FurtherProofs.LaszloLoops.Words

/-!
# Words on two forms of the vacuum module

The vacuum module of `sl(N)` is also that of the root datum of `SL(N)`, in another coordinate.  An
isomorphism of the two carries the vector of a word of loops to that of the word in the other
coordinate, so the values of linear forms at words are the same.

## Main results

* `HopfAlgebra.CellDatum.VacuumModule.value_comp_symm`: the values at words.
-/

noncomputable section

open LaszloLoops LieAlgebra LieAlgebra.AffineLaurent QuantumRep.SUn TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- An isomorphism carries the exponential of an endomorphism to that of its conjugate. -/
theorem LieAlgebra.map_expSum {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (G : V ≃ₗ[k] W) {a : Module.End k V} {b : Module.End k W}
    (h : ∀ v, G (a v) = b (G v)) (v : V) : G (expSum a v) = expSum b (G v) := by
  refine (G.toAddEquiv.map_finsum _).trans (finsum_congr fun n => ?_)
  have h1 : G ((a ^ n) v) = (b ^ n) (G v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, h, ih, Module.End.mul_apply]
  exact (map_smul G _ _).trans (congrArg _ h1)

namespace HopfAlgebra.CellDatum.VacuumModule

variable {N K : ℕ} {hN : 2 ≤ N} {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {V : D.VacuumModule hκ hκs K}
  {idx : ι → {p : Fin N × Fin N // p.1 ≠ p.2}} {σ : LaurentSeries ℂ → LaurentSeries ℂ}
  {G : vacuumModule hN K ≃ₗ[ℂ] V.V}
  (hG : ∀ f a u, G ((vacuumRep hN K).toLieHom
      (loop _ _ (f ⊗ₜ SpecialLinear.single (idx a).1.1 (idx a).1.2 (idx a).2 (1 : ℂ))) u) =
    V.ρ.toLieHom (loop hκ hκs (σ f ⊗ₜ D.rootVector a)) (G u))

include hG in
/-- An isomorphism of vacuum modules carries words to words. -/
theorem map_seriesOperator (v : List (ι × LaurentSeries ℂ)) (u : vacuumModule hN K) :
    G (seriesOperator hN K (v.map fun p => (idx p.1, p.2)) u) =
      D.wordApply V.ρ (v.map fun p => (p.1, σ p.2)) (G u) := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    refine Eq.trans ?_ (congrArg (expSum _) ih)
    exact map_expSum G (hG p.2 p.1) _

include hG in
/-- **The values of linear forms at words** on the two forms of the vacuum module. -/
theorem value_comp_symm {C : TwoChartCurve ℂ} (E : C.Disc) {L : C.A → LaurentSeries ℂ}
    (hL : ∀ a, σ (L a) = E.exp a)
    (hv : G (CFT.slHighestVector hN (vacuumWeight hN K)) = V.v₀)
    (φ : Module.Dual ℂ (vacuumModule hN K)) (W : List (ι × ℂ ⊗[ℂ] C.A)) :
    V.value E (φ ∘ₗ G.symm.toLinearMap) W = φ (seriesOperator hN K
      (W.map fun p => (idx p.1, L (Algebra.TensorProduct.lid ℂ C.A p.2)))
        (CFT.slHighestVector hN (vacuumWeight hN K))) := by
  have h1 := map_seriesOperator hG (W.map fun p => (p.1, L (Algebra.TensorProduct.lid ℂ C.A p.2)))
    (CFT.slHighestVector hN (vacuumWeight hN K))
  rw [List.map_map, List.map_map, hv] at h1
  rw [V.value_eq_wordApply, LinearMap.comp_apply]
  refine congrArg φ ((LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_ h1.symm))
  refine congrArg (D.wordApply V.ρ · V.v₀) (List.map_congr_left fun p _ => ?_)
  exact Prod.ext rfl (hL _).symm

end HopfAlgebra.CellDatum.VacuumModule

end
