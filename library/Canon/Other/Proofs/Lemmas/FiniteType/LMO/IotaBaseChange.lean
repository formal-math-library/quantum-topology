import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaDegree
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.BaseChange
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.Complex.Basic

/-!
# `ι_n` of a rational series is rational

The forests `T^n_m` and the value of a circle without vertices have rational coefficients, so
`ι_n` commutes with change of coefficients and sends rational combinations of chord diagrams to
rational combinations of trivalent graphs.

## Main results

* `Canon.FiniteType.LMO.mapCoeff_iotaDiagram`
* `Canon.FiniteType.LMO.iotaSeries_mem_range`
-/

noncomputable section

namespace Canon.FiniteType.LMO

open LeggedGraph TrivalentSpace
open JacobiModule (mapCoeff)

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

/-- Change of coefficients fixes combs. -/
theorem mapCoeff_comb : ∀ k, mapCoeff f (comb R k) = comb S k
  | 0 => mapCoeff_cls f _
  | k + 1 => by rw [comb, comb, mapCoeff_graftCls, mapCoeff_comb k]

variable [Algebra ℚ R] [Algebra ℚ S]

/-- Change of coefficients fixes the trees `T_b`. -/
theorem mapCoeff_treeOn : ∀ b, mapCoeff f (treeOn R b) = treeOn S b
  | 0 | 1 => map_zero _
  | k + 2 => by
    rw [treeOn, treeOn, combTree, combTree, map_sum]
    simp [map_smulₛₗ, mapCoeff_mapLegsCls, mapCoeff_comb, RingHom.map_rat_algebraMap]

/-- Change of coefficients fixes the forests `T^n_m`. -/
theorem mapCoeff_forest : ∀ n m, mapCoeff f (forest R n m) = forest S n m
  | 0, 0 => by rw [forest, forest, mapCoeff_mapLegsCls, mapCoeff_cls]
  | 0, _ + 1 => map_zero _
  | n + 1, m => by
    rw [forest, forest, map_smulₛₗ, map_sum, RingHom.map_rat_algebraMap]
    simp [mapCoeff_mapLegsCls, mapCoeff_unionCls, mapCoeff_treeOn, mapCoeff_forest n]

/-- Change of coefficients commutes with `ι_n` of one diagram. -/
theorem mapCoeff_iotaDiagram (n : ℕ) {k : ℕ}
    (D : JacobiDiagram (Skeleton.circles k) Empty) :
    mapCoeff f (iotaDiagram R n D) = iotaDiagram S n D := by
  rw [iotaDiagram, iotaDiagram, mapCoeff_ofLegged, mapCoeff_pairCls, mapCoeff_cls, circleForests,
    circleForests, mapCoeff_familyCls]
  simp only [mapCoeff_forest, map_neg, map_mul, map_ofNat, map_natCast]

variable {n k : ℕ}

/-- `ι_n` sends a rational combination of chord diagrams to a rational combination of graphs. -/
theorem iotaChord_mem_range {d : ℕ} {x : FramedChordSpace ℂ (Skeleton.circles k) d}
    (hx : x ∈ Submodule.span ℚ (Set.range (FramedChordSpace.ofDiagram ℂ))) :
    iotaChord ℂ n k d x ∈ (TrivalentSpace.mapRingHom (algebraMap ℚ ℂ)).range := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    exact ⟨iotaDiagram ℚ n w.toJacobiDiagram,
      (mapCoeff_iotaDiagram _ n _).trans (iotaChord_ofDiagram w).symm⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul q a _ ha =>
    obtain ⟨z, hz⟩ := ha
    refine ⟨q • z, ?_⟩
    rw [mapRingHom_apply] at hz
    rw [← algebraMap_smul ℂ q a, mapRingHom_apply, map_smulₛₗ, hz, map_smul]

/-- The class `[ι_n J]` of a rational series comes from the rational truncated algebra. -/
theorem iotaSeries_mem_range {J : ∀ d, FramedChordSpace ℂ (Skeleton.circles k) d}
    (hJ : ∀ d, J d ∈ Submodule.span ℚ (Set.range (FramedChordSpace.ofDiagram ℂ))) :
    iotaSeries n J ∈ (TruncatedTrivalentAlgebra.mapRingHom (algebraMap ℚ ℂ) n).range := by
  obtain ⟨z, hz⟩ := sum_mem (S := (TrivalentSpace.mapRingHom (algebraMap ℚ ℂ)).range)
    (t := Finset.range (n + n * k + 1)) fun d _ => iotaChord_mem_range (n := n) (hJ d)
  exact ⟨Ideal.Quotient.mk _ z, congrArg (Ideal.Quotient.mk _) hz⟩

end Canon.FiniteType.LMO

end
