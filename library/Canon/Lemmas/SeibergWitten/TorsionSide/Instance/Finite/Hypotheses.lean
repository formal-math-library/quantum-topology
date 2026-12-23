/-
Non-degeneracy of regular data at monopoles near a given one.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndOperator
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# Non-degeneracy of regular data at monopoles near a given one

For regular data the monopoles which differ from the reference by a pair of class `L²_1` are
non-degenerate.  So is a smooth solution which differs by such a pair from one of these monopoles,
and its bounded linearised operator is injective.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.isEndMonopole_of_memLp_sub`: such a solution is a
  monopole.
* `SeibergWitten.TorsionSide.TorusManifold.Data.eq_zero_of_linearizationSymbol_eq_zero`: it is
  non-degenerate.
* `SeibergWitten.TorsionSide.TorusManifold.Data.injective_boundedLinearization`: the operator.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)
  {v : P.Field} {c g : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}

/-- A smooth solution which differs from a monopole of its field by a pair of class `L²_1` is a
monopole. -/
theorem isEndMonopole_of_memLp_sub
    (hc : IsEndMonopole d.isFrame v (d.form v) d.reference c)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ g)
    (heq : ∀ x, seibergWittenAt d.isFrame v (d.form v) x
      (g x, fun i => frameDeriv d.frame i g x) = 0)
    (h0 : MemLp (fun x => g x - c x) 2 (frameVolume d.frame))
    (h1 : ∀ i, MemLp (fun x => frameDeriv d.frame i g x - frameDeriv d.frame i c x) 2
      (frameVolume d.frame)) :
    IsEndMonopole d.isFrame v (d.form v) d.reference g where
  contMDiff := hg
  equation := heq
  memLp_sub := (memLp_congr_ae (ae_of_all _ fun _ => (sub_add_sub_cancel _ _ _).symm)).2
    (h0.add hc.memLp_sub)
  memLp_frameDeriv_sub i :=
    (memLp_congr_ae (ae_of_all _ fun _ => (sub_add_sub_cancel _ _ _).symm)).2
      ((h1 i).add (hc.memLp_frameDeriv_sub i))

/-- **A smooth solution which differs from a monopole of its field by a pair of class `L²_1` is
non-degenerate.** -/
theorem eq_zero_of_linearizationSymbol_eq_zero (hv : IsEndField d.isFrame d.endField v)
    (hc : IsEndMonopole d.isFrame v (d.form v) d.reference c)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ g)
    (heq : ∀ x, seibergWittenAt d.isFrame v (d.form v) x
      (g x, fun i => frameDeriv d.frame i g x) = 0)
    (h0 : MemLp (fun x => g x - c x) 2 (frameVolume d.frame))
    (h1 : ∀ i, MemLp (fun x => frameDeriv d.frame i g x - frameDeriv d.frame i c x) 2
      (frameVolume d.frame))
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) d.isFrame))
    (hJ : ∀ᵐ x ∂frameVolume d.frame,
      linearizationSymbol d.isFrame v x (g x).1 (g x).2 (J.1 x) = 0) : J = 0 :=
  d.regular v g hv (d.isEndMonopole_of_memLp_sub hc hg heq h0 h1) J hJ

/-- **The bounded operator at a monopole is injective.** -/
theorem injective_boundedLinearization (hv : IsEndField d.isFrame d.endField v)
    (hc : IsEndMonopole d.isFrame v (d.form v) d.reference c)
    (hb : MemLp (linearizationField d.isFrame v c) ∞ (frameVolume d.frame)) :
    Function.Injective (boundedLinearization d.isFrame v c hb) := by
  refine (injective_iff_map_eq_zero _).2 fun J hJ => d.regular v c hv hc J ?_
  filter_upwards [coeFn_boundedLinearization hb J,
    Lp.coeFn_zero TripleSpace 2 (frameVolume d.frame)] with x hx hx0
  rw [hJ, hx0] at hx
  exact tripleEquiv.injective (hx.symm.trans (map_zero _).symm)

end SeibergWitten.TorsionSide.TorusManifold.Data

end
