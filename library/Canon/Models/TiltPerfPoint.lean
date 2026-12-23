import Canon.Models.TiltPerfCurve
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.LaurentSeries

namespace Canon.Models.TiltPerfPoint

open FarguesFontaine

/-- The discrete uniformity on `𝔽₂`. -/
@[instance_reducible]
def uniformZModTwo : UniformSpace (ZMod 2) := ⊥

attribute [local instance] uniformZModTwo

/-- The discrete uniformity on `𝔽₂[X]`. -/
@[instance_reducible]
def uniformPoly : UniformSpace (Polynomial (ZMod 2)) := ⊥

attribute [local instance] uniformPoly

/-- `𝔽₂[X]` is discrete for `uniformPoly`. -/
theorem discreteTopology_poly : DiscreteTopology (Polynomial (ZMod 2)) := ⟨rfl⟩

attribute [local instance] discreteTopology_poly

open scoped PowerSeries.WithPiTopology

/-- Coefficients `𝔽₂[X] → 𝔽₂⟦s⟧`, `X ↦ s`. -/
noncomputable def coeffMap : Polynomial (ZMod 2) →+* PowerSeries (ZMod 2) :=
  Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X

/-- The substitution `𝔽₂[X]⟦t⟧ → 𝔽₂⟦s⟧`, `X ↦ s`, `t ↦ s`. -/
noncomputable def diag : PowerSeries (Polynomial (ZMod 2)) →+* PowerSeries (ZMod 2) :=
  PowerSeries.eval₂Hom (φ := coeffMap) continuous_of_discreteTopology PowerSeries.HasEval.X

/-- `diag t = s`. -/
theorem diag_X : diag PowerSeries.X = PowerSeries.X := by
  rw [diag, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

/-- `diag X = s`. -/
theorem diag_C_X : diag (PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))) = PowerSeries.X := by
  rw [diag, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C, coeffMap, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X]

/-- `diag` carries `(t, X)ⁿ` into `(s)ⁿ`. -/
theorem diag_mem_pow {c : PowerSeries (Polynomial (ZMod 2))} {n : ℕ}
    (hc : c ∈ Ideal.span {PowerSeries.X, PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))} ^ n) :
    diag c ∈ (PowerSeries.idealX (ZMod 2)).asIdeal ^ n := by
  have h : (Ideal.span {PowerSeries.X, PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))}).map
      diag ≤ (PowerSeries.idealX (ZMod 2)).asIdeal := by
    rw [Ideal.map_span, Set.image_pair, diag_X, diag_C_X, Ideal.span_le]
    rintro _ (rfl | rfl) <;> exact Ideal.subset_span rfl
  have hn := Ideal.pow_right_mono h n
  rw [← Ideal.map_pow] at hn
  exact hn (Ideal.mem_map_of_mem _ hc)

/-- The valuation `f ↦ |f(s, s)|_s` on `𝔽₂[X]⟦t⟧`. -/
@[instance_reducible]
noncomputable def diagVal : ValuativeRel (PowerSeries (Polynomial (ZMod 2))) :=
  (ValuativeRel.ofValuation (PowerSeries.idealX (ZMod 2)).intValuation).comap diag

/-- The point `f ↦ |f(s, s)|_s` of `D`. -/
noncomputable def diagPoint :
    SpaLocus (Ideal.span {PowerSeries.X, PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))})
      (PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))) :=
  ⟨diagVal, fun b => by
    let := (Ideal.span {PowerSeries.X,
      PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))}).adicTopology
    set v := (PowerSeries.idealX (ZMod 2)).intValuation
    change IsOpen {a | ¬ v (diag b) ≤ v (diag a)}
    rw [isOpen_iff_mem_nhds]
    intro a ha
    simp only [not_le, Set.mem_ofPred_eq] at ha
    have hb : v (diag b) ≠ 0 := ne_zero_of_lt ha
    obtain ⟨n, hn⟩ : ∃ n : ℕ, WithZero.exp (-(n : ℤ)) < v (diag b) := by
      refine ⟨(1 - WithZero.log (v (diag b))).toNat, ?_⟩
      conv_rhs => rw [← WithZero.exp_log hb]
      rw [WithZero.exp_lt_exp]
      omega
    refine (Ideal.hasBasis_nhds_adic _ a).mem_iff.2 ⟨n, trivial, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have hc' := ((PowerSeries.idealX (ZMod 2)).intValuation_le_pow_iff_mem _ n).2
      (diag_mem_pow hc)
    simp only [not_le, Set.mem_ofPred_eq, map_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha (lt_of_le_of_lt hc' hn)),
  fun a => by
    change (PowerSeries.idealX (ZMod 2)).intValuation (diag a) ≤
      (PowerSeries.idealX (ZMod 2)).intValuation (diag 1)
    rw [map_one, Valuation.map_one]
    exact (PowerSeries.idealX (ZMod 2)).intValuation_le_one _,
  by
    change ¬ (PowerSeries.idealX (ZMod 2)).intValuation (diag _) ≤
      (PowerSeries.idealX (ZMod 2)).intValuation (diag 0)
    rw [map_zero, Valuation.map_zero, diag_C_X, le_zero_iff]
    exact (PowerSeries.idealX (ZMod 2)).intValuation_ne_zero _ PowerSeries.X_ne_zero⟩

/-- At `diagPoint`, `|t| ≠ 0`. -/
theorem diagPoint_not_vle_X_zero : ¬ diagPoint.1.vle PowerSeries.X 0 := by
  change ¬ (PowerSeries.idealX (ZMod 2)).intValuation (diag _) ≤
    (PowerSeries.idealX (ZMod 2)).intValuation (diag 0)
  rw [map_zero, Valuation.map_zero, diag_X, le_zero_iff]
  exact (PowerSeries.idealX (ZMod 2)).intValuation_ne_zero _ PowerSeries.X_ne_zero

/-- `diagPoint` lies on the punctured disc: `|tX| ≠ 0`. -/
theorem diagPoint_not_vle_mul_zero :
    ¬ diagPoint.1.vle (PowerSeries.X * PowerSeries.C (Polynomial.X : Polynomial (ZMod 2))) 0 := by
  change ¬ (PowerSeries.idealX (ZMod 2)).intValuation (diag _) ≤
    (PowerSeries.idealX (ZMod 2)).intValuation (diag 0)
  rw [map_zero, Valuation.map_zero, map_mul, diag_X, diag_C_X, le_zero_iff]
  exact (PowerSeries.idealX (ZMod 2)).intValuation_ne_zero _
    (mul_ne_zero PowerSeries.X_ne_zero PowerSeries.X_ne_zero)

end Canon.Models.TiltPerfPoint
