import Canon.Lemmas.MainEquivalence.Uniformisation.TangentLoop

/-!
# Changes of the coordinate to first order

A derivation `D` and an element `c` with square zero give the map `f ↦ f + c D f`.  For `d/dt` on
series over the dual numbers this is the change of the coordinate `t ↦ t + ε c`.

## Main definitions and results

* `HopfAlgebra.flowAlong`: the map `f ↦ f + c D f`.
* `SatakeTheory.MainEquivalence.dualShift`, `SatakeTheory.MainEquivalence.discShift`: the change of the
  coordinate on Laurent series and on the disc.
* `SatakeTheory.MainEquivalence.pointsMap_dualShift`: loops after the change of the coordinate.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LaurentSeries
open scoped LaurentSeries PowerSeries

namespace HopfAlgebra

variable {k R S : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The map `f ↦ f + c D f` for a derivation `D` and an element `c` with square zero. -/
def flowAlong (D : Derivation k R R) {c : R} (hc : c * c = 0) : R →ₐ[k] R :=
  (DualNumber.lift ⟨(AlgHom.id k R, c), hc, fun _ => Commute.all _ _⟩).comp (flowAlgHom D)

theorem flowAlong_apply (D : Derivation k R R) {c : R} (hc : c * c = 0) (f : R) :
    flowAlong D hc f = f + c * D f :=
  (DualNumber.lift_apply_apply _ _).trans (congrArg₂ (· + ·) (fst_flowAlgHom D f)
    ((congrArg (· * c) (snd_flowAlgHom D f)).trans (mul_comm _ _)))

/-- A point after the map `f ↦ f + c D f`. -/
theorem pointsMap_flowAlong {H : Type*} [CommRing H] [HopfAlgebra k H] {φ : R →ₐ[k] S}
    {D : Derivation k R R} {D' : Derivation k S S} (h : ∀ f, D' (φ f) = φ (D f)) {c : S}
    (hc : c * c = 0) (g : Points k H R) : pointsMap k H (flowAlong D' hc) (pointsMap k H φ g) =
      firstOrderPoint φ hc (velocity D g) * pointsMap k H φ g := by
  have h₁ : (flowAlong D' hc).comp φ = (DualNumber.lift ⟨(φ, c), hc, fun _ => .all _ _⟩).comp
      (flowAlgHom D) := AlgHom.ext fun f => by
    refine (flowAlong_apply D' hc (φ f)).trans ?_
    refine Eq.trans ?_ (DualNumber.lift_apply_apply _ (flowAlgHom D f)).symm
    rw [fst_flowAlgHom, snd_flowAlgHom, h, mul_comm]
  have h₂ : (DualNumber.lift ⟨(φ, c), hc, fun _ => .all _ _⟩).comp (inlAlgHom k R) = φ :=
    AlgHom.ext fun f => by simp [DualNumber.lift_apply_apply]
  rw [pointsMap_pointsMap, h₁, firstOrderPoint, tangentPoint_velocity, map_mul, map_inv,
    pointsMap_pointsMap, pointsMap_pointsMap, h₂, inv_mul_cancel_right]

end HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {K : CommAlgCat.{u} k} (c : K)

theorem C_inr_mul_self : (HahnSeries.C (TrivSqZeroExt.inr c) : (DualNumber K)⸨X⸩) *
    HahnSeries.C (TrivSqZeroExt.inr c) = 0 := by
  rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]

theorem C_inr_mul_self' : (PowerSeries.C (TrivSqZeroExt.inr c) : (DualNumber K)⟦X⟧) *
    PowerSeries.C (TrivSqZeroExt.inr c) = 0 := by
  rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]

/-- The change of the coordinate `t ↦ t + ε c` on Laurent series. -/
def dualShift : (DualNumber K)⸨X⸩ →ₐ[k] (DualNumber K)⸨X⸩ :=
  flowAlong (LaurentSeries.derivationT k (DualNumber K)) (C_inr_mul_self c)

/-- The change of the coordinate `t ↦ t + ε c` on the disc. -/
def discShift : discOver k (dualNumbers K) ⟶ discOver k (dualNumbers K) :=
  algHomEquivSpec (flowAlong (PowerSeries.derivationT k (DualNumber K)) (C_inr_mul_self' c))

theorem derivative_C (a : DualNumber K) :
    derivative (DualNumber K) (HahnSeries.C a : (DualNumber K)⸨X⸩) = 0 := by
  have h := derivative_algebraMap (DualNumber K) (R := DualNumber K) a
  rwa [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C] at h

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The loops `1 + ε v` do not change. -/
theorem pointsMap_dualShift_tangentLoop (v : tangentSpace k H K⸨X⸩) :
    pointsMap k H (dualShift c) (tangentLoop v) = tangentLoop v := by
  have h : (HahnSeries.C (TrivSqZeroExt.inr c) : (DualNumber K)⸨X⸩) *
      HahnSeries.C DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps, TrivSqZeroExt.inr_mul_inr, map_zero]
  refine eq_firstOrderPoint (f := mapCoeffAlgHom (toDualNumbers K).hom) (he := C_eps_mul_C_eps)
    fun x => (congrArg (dualShift c) (toAlgHom_firstOrderPoint _ C_eps_mul_C_eps v x)).trans ?_
  refine (flowAlong_apply _ _ _).trans (add_eq_left.2 ?_)
  rw [derivationT_apply, map_add, derivative_algebraMap, zero_add]
  refine (congrArg (_ * ·) (derivative_mul _ _)).trans ?_
  rw [derivative_C, mul_zero, zero_add, ← mul_assoc, h, zero_mul]

/-- **Loops near a point that moves to first order.** -/
theorem pointsMap_dualShift (g : LoopGroup k H K) (w : tangentSpace k H K⸨X⸩) :
    pointsMap k H (dualShift c) (pointsMap k H (mapCoeffAlgHom (toDualNumbers K).hom) g *
      tangentLoop (w - (HahnSeries.C c : K⸨X⸩) •
        tangentAdjoint g⁻¹ (velocity (derivationT k K) g))) =
      pointsMap k H (mapCoeffAlgHom (toDualNumbers K).hom) g * tangentLoop w := by
  have h₁ : pointsMap k H (dualShift c) (pointsMap k H (mapCoeffAlgHom (toDualNumbers K).hom) g) =
      tangentLoop ((HahnSeries.C c : K⸨X⸩) • velocity (derivationT k K) g) *
        pointsMap k H (mapCoeffAlgHom (toDualNumbers K).hom) g := by
    refine (pointsMap_flowAlong (D := derivationT k K) (fun f => HahnSeries.ext
      (funext fun n => ?_)) (C_inr_mul_self c) g).trans (congrArg (· * _)
        ((firstOrderPoint_congr _ _ _ rfl ?_ _).trans (firstOrderPoint_smul _ _ _ _).symm))
    · rw [derivationT_apply, derivationT_apply, coeff_mapCoeffAlgHom, derivative_apply,
        derivative_apply, hasseDeriv_coeff, hasseDeriv_coeff, map_zsmul]
      rfl
    · rw [mapCoeffAlgHom_C, ← map_mul]
      exact congrArg HahnSeries.C (TrivSqZeroExt.ext (by simp) (by simp))
  have h₂ := tangentLoop_tangentAdjoint g⁻¹
    ((HahnSeries.C c : K⸨X⸩) • velocity (derivationT k K) g)
  rw [map_inv, inv_inv, map_smul] at h₂
  have h₃ (u : tangentSpace k H K⸨X⸩) : tangentLoop w = tangentLoop u * tangentLoop (w - u) :=
    (congrArg tangentLoop (add_sub_cancel u w)).symm.trans (tangentLoop_add u (w - u))
  rw [map_mul, h₁, pointsMap_dualShift_tangentLoop,
    h₃ ((HahnSeries.C c : K⸨X⸩) • tangentAdjoint g⁻¹ (velocity (derivationT k K) g)), h₂]
  group

end SatakeTheory.MainEquivalence

end
