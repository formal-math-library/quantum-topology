import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.Lemmas.MainEquivalence.Nilpotency.Residue
import Canon.Lemmas.MainEquivalence.Uniformisation.CovectorValues
import Canon.Lemmas.MainEquivalence.Uniformisation.FirstOrderPoint

/-!
# Loops that are trivial to first order

A tangent vector `v` of a group with values in Laurent series gives the loop `1 + ε v` over the dual
numbers.  It is trivial at `ε = 0`, and the tangent vectors with values in power series give all
arcs that are trivial there.

## Main definitions and results

* `ClassicalLanglands.tangentLoop`, `ClassicalLanglands.tangentArc`: the loop and the arc `1 + ε v`.
* `ClassicalLanglands.exists_tangentArc_eq`: all arcs that are trivial at `ε = 0`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LaurentSeries
open scoped PowerSeries LaurentSeries

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {A B : CommAlgCat.{u} k}

theorem C_eps_mul_C_eps : (HahnSeries.C DualNumber.eps : (DualNumber A)⸨X⸩) *
    HahnSeries.C DualNumber.eps = 0 := by
  rw [← map_mul, DualNumber.eps_mul_eps, map_zero]

/-- The loop `1 + ε v`. -/
def tangentLoop (v : tangentSpace k H A⸨X⸩) : LoopGroup k H (dualNumbers A) :=
  firstOrderPoint (mapCoeffAlgHom (toDualNumbers A).hom) C_eps_mul_C_eps v

theorem mapCoeffAlgHom_C (f : A ⟶ B) (a : A) :
    mapCoeffAlgHom f.hom (HahnSeries.C a) = HahnSeries.C (f.hom a) :=
  HahnSeries.map_C a f.hom.toRingHom

/-- The loop is trivial at `ε = 0`. -/
theorem map_tangentLoop (v : tangentSpace k H A⸨X⸩) :
    pointsMap k H (mapCoeffAlgHom (ofDualNumbers A).hom) (tangentLoop v) = 1 :=
  (pointsMap_firstOrderPoint _ _ v _).trans (firstOrderPoint_eq_one _ _ _
    ((mapCoeffAlgHom_C (ofDualNumbers A) DualNumber.eps).trans
      ((congrArg HahnSeries.C (TrivSqZeroExt.fst_inr A 1)).trans (map_zero _))))

theorem tangentLoop_add (v w : tangentSpace k H A⸨X⸩) :
    tangentLoop (v + w) = tangentLoop v * tangentLoop w :=
  firstOrderPoint_add _ _ v w

theorem tangentLoop_tangentAdjoint (g : LoopGroup k H A) (v : tangentSpace k H A⸨X⸩) :
    tangentLoop (tangentAdjoint g v) = pointsMap k H (mapCoeffAlgHom (toDualNumbers A).hom) g *
      tangentLoop v * (pointsMap k H (mapCoeffAlgHom (toDualNumbers A).hom) g)⁻¹ :=
  firstOrderPoint_tangentAdjoint _ _ v g

/-- The scaling `ε ↦ c ε`. -/
def scaleDual (c : A) : dualNumbers A ⟶ dualNumbers A :=
  extensionMap A (c • LinearMap.id)

/-- Scaling `ε` scales the tangent vector. -/
theorem map_scaleDual_tangentLoop (c : A) (v : tangentSpace k H A⸨X⸩) :
    pointsMap k H (mapCoeffAlgHom (scaleDual c).hom) (tangentLoop v) =
      tangentLoop ((HahnSeries.C c : A⸨X⸩) • v) := by
  refine (pointsMap_firstOrderPoint _ _ v _).trans
    ((firstOrderPoint_congr _ _ v ?_ ?_ _).trans (firstOrderPoint_smul _ _ v _).symm)
  · refine AlgHom.ext fun f => HahnSeries.ext (funext fun n => ?_)
    exact TrivSqZeroExt.map_inl (c • LinearMap.id) (f.coeff n)
  · rw [mapCoeffAlgHom_C, mapCoeffAlgHom_C, ← map_mul]
    refine congrArg HahnSeries.C (TrivSqZeroExt.ext ?_ ?_)
    · exact (TrivSqZeroExt.fst_map _ _).trans (by simp)
    · exact (TrivSqZeroExt.snd_map _ _).trans (by simp)

section Arc

theorem C_eps_mul_C_eps' : (PowerSeries.C DualNumber.eps : (DualNumber A)⟦X⟧) *
    PowerSeries.C DualNumber.eps = 0 := by
  rw [← map_mul, DualNumber.eps_mul_eps, map_zero]

/-- The arc `1 + ε v`. -/
def tangentArc (v : tangentSpace k H A⟦X⟧) : ArcGroup k H (dualNumbers A) :=
  firstOrderPoint (PowerSeries.mapAlgHom (toDualNumbers A).hom) C_eps_mul_C_eps' v

/-- The loops of tangent vectors with values in power series are arcs. -/
theorem tangentLoop_integral (v : tangentSpace k H A⟦X⟧) :
    tangentLoop (integral v) = ArcGroup.toLoopGroup k H (dualNumbers A) (tangentArc v) := by
  refine (firstOrderPoint_tangentBaseChange _ _ _ v).trans
    ((firstOrderPoint_congr _ _ v ?_ ?_ _).trans (pointsMap_firstOrderPoint _ _ v _).symm)
  · exact ofPowerSeriesAlgHom_mapAlgHom k (toDualNumbers A)
  · exact (HahnSeries.ofPowerSeries_C _).symm

/-- **All arcs that are trivial at `ε = 0`** come from tangent vectors. -/
theorem exists_tangentArc_eq {a : ArcGroup k H (dualNumbers A)}
    (h : pointsMap k H (PowerSeries.mapAlgHom (ofDualNumbers A).hom) a = 1) :
    ∃ v, tangentArc v = a := by
  refine exists_firstOrderPoint_eq (fun r hr => PowerSeries.ext fun n => ?_) fun x =>
    ⟨PowerSeries.mk fun n => ((PowerSeries.coeff n (a.toAlgHom x) : DualNumber A).snd),
      PowerSeries.ext fun n => ?_⟩
  · have h1 := congrArg (fun z => ((PowerSeries.coeff n z : DualNumber A)).snd) hr
    simpa [PowerSeries.coeff_mul_C, PowerSeries.mapAlgHom_apply] using h1
  · have h1 := congrArg (fun g => PowerSeries.coeff n (g.toAlgHom x)) h
    rw [Points.toAlgHom_one_apply, PowerSeries.algebraMap_apply, PowerSeries.coeff_C] at h1
    rw [map_add, PowerSeries.algebraMap_apply, PowerSeries.coeff_C, PowerSeries.coeff_mul_C]
    have h2 : (PowerSeries.coeff n (a.toAlgHom x) : DualNumber A).fst =
        if n = 0 then algebraMap k A (Coalgebra.counit x) else 0 := h1
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [h2]
      split_ifs <;> simp [PowerSeries.mapAlgHom_apply, TrivSqZeroExt.algebraMap_eq_inl']
    · split_ifs <;> simp [PowerSeries.mapAlgHom_apply, TrivSqZeroExt.algebraMap_eq_inl']

end Arc

end ClassicalLanglands

end
