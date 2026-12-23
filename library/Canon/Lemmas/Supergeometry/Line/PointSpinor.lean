import Canon.Lemmas.Supergeometry.Line.CoreSpinor
import Canon.Lemmas.Supergeometry.Line.Interval
import Canon.Lemmas.Supergeometry.OddCoefficient

/-!
# Spinors on a point

The core of the super Euclidean line over the point is a point, and the spinors on it are the
multiples of the odd coordinate.

## Main definitions

* `Supermanifold.pointObject`: the point `t = 0` of the line with positive side `t > 0`.
* `Supermanifold.pointSpinor`: the spinors on its core, the multiples of the odd coordinate.
* `Supermanifold.pointGreenForm`: the square of the coefficient.
-/

open TopologicalSpace Set Topology

noncomputable section

namespace Supermanifold

/-- The point `t = 0` of the super Euclidean line over the point, with positive side `t > 0`. -/
def pointObject : LineObject (superDomain 0 0 ⊤) :=
  line 0 ⊤

theorem isPoint_superDomain : (superDomain 0 0 ⊤).IsPoint :=
  ⟨rfl, rfl, ⟨⟨⟨⟨0, trivial⟩⟩, fun _ => Subtype.ext (WithLp.ofLp_injective 2
    (funext fun i : Fin 0 => i.elim0))⟩⟩⟩

instance : Unique pointObject.core.space where
  default := (⟨0, trivial⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
  uniq _ := Subtype.ext (WithLp.ofLp_injective 2 (funext fun i : Fin 0 => i.elim0))

/-- The odd coordinate of the line restricts to that of the core. -/
theorem pullback_odd_pointObject {c : LineChart pointObject.total} (hc : c ∈ pointObject.atlas) :
    pointObject.incl.pullback c.domain c.coords.odd =
      oddCoordinate (W := ⊤) (V := Opens.comap pointObject.incl.toContinuousMap c.domain)
        (0 : Fin 1) := by
  obtain rfl := hc
  exact (restrict_onGlobal pointObject.incl (U := ⊤) (oddCoordinate (0 : Fin 1))).symm.trans
    (congrArg _ (zeroIncl_odd (W := ⊤) (mem_overOpens 0) 0))

/-- The multiples of the odd coordinate on the core. -/
def pointMultiple : ℝ →ₗ[ℝ] pointObject.core.oddFunctions ⊤ :=
  LinearMap.toSpanSingleton ℝ _
    ⟨oddCoordinate (W := ⊤) (V := ⊤) (0 : Fin 1),
      parity_oddCoordinate (W := ⊤) (V := ⊤) (0 : Fin 1)⟩

/-- The coefficient of a multiple of the odd coordinate. -/
theorem isMultipleAt_pointMultiple_iff {r r' : ℝ} {c : LineChart pointObject.total}
    (hc : c ∈ pointObject.atlas) {y : pointObject.core.space} (hy : pointObject.incl y ∈ c.domain) :
    IsMultipleAt (pointMultiple r).1 (pointObject.incl.pullback c.domain c.coords.odd) y r' ↔
      r' = r := by
  rw [pullback_odd_pointObject hc]
  constructor
  · rintro ⟨W, hW, hW', hyW, e⟩
    have := congrArg (fun a => ExteriorAlgebra.ιInv (R := ℝ) (M := Fin 1 → ℝ) a 0)
      (congrFun (congrArg Subtype.val e) ⟨y.1, y, hyW, rfl⟩)
    change ExteriorAlgebra.ιInv (R := ℝ) (M := Fin 1 → ℝ) (r • ExteriorAlgebra.ι ℝ _) 0 =
      ExteriorAlgebra.ιInv (R := ℝ) (M := Fin 1 → ℝ) (r' • ExteriorAlgebra.ι ℝ _) 0 at this
    rw [map_smul, map_smul, ExteriorAlgebra.ι_leftInverse] at this
    simpa using this.symm
  · rintro rfl
    exact ⟨_, le_top, le_rfl, hy, rfl⟩

/-- The spinors on the core are the multiples of the odd coordinate. -/
def pointSpinor : ℝ ≃ₗ[ℝ] pointObject.core.oddFunctions ⊤ :=
  .ofBijective pointMultiple <| by
    obtain ⟨c, hc, hy⟩ := pointObject.exists_chart (pointObject.incl default)
    refine ⟨fun r s h => ?_, fun a => ?_⟩
    · exact (isMultipleAt_pointMultiple_iff hc hy).1
        (h ▸ (isMultipleAt_pointMultiple_iff hc hy).2 rfl)
    · obtain ⟨r, ⟨W, hW, hW', hyW, e⟩, -⟩ :=
        pointObject.existsUnique_isMultipleAt isPoint_superDomain hc hy a
      obtain rfl : W = ⊤ := top_unique fun y _ => Subsingleton.elim default y ▸ hyW
      refine ⟨r, Subtype.ext ?_⟩
      rw [pullback_odd_pointObject hc] at e
      exact ((pointObject.core.restrict_refl _ _).symm.trans e).symm

/-- The coefficient of a spinor on the core. -/
theorem isMultipleAt_pointSpinor_iff {r r' : ℝ} {c : LineChart pointObject.total}
    (hc : c ∈ pointObject.atlas) {y : pointObject.core.space} (hy : pointObject.incl y ∈ c.domain) :
    IsMultipleAt (pointSpinor r).1 (pointObject.incl.pullback c.domain c.coords.odd) y r' ↔
      r' = r :=
  isMultipleAt_pointMultiple_iff hc hy

/-- The square of the coefficient of a spinor on the core. -/
def pointGreenForm : QuadraticForm ℝ (pointObject.core.oddFunctions ⊤) :=
  (QuadraticMap.sq (R := ℝ)).comp pointSpinor.symm.toLinearMap

@[simp]
theorem pointGreenForm_pointSpinor (r : ℝ) : pointGreenForm (pointSpinor r) = r ^ 2 :=
  (congrArg (fun s => s * s) (pointSpinor.symm_apply_apply r)).trans (sq r).symm

/-- The time of a point of the line. -/
theorem evalAt_time_pointObject {c : LineChart pointObject.total} (hc : c ∈ pointObject.atlas)
    (z : c.domain) : pointObject.total.evalAt z c.coords.time =
      lineTime (W := (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))) z.1 := by
  obtain rfl := hc
  exact evalAt_evenCoordinate z _

end Supermanifold

end
