import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic

/-!
# A turn of the three-sphere that exchanges the poles
-/

noncomputable section

namespace Port

open SphereThree

/-- The half turn of the plane of the first and last coordinates; it exchanges the poles. -/
def poleTurn : SphereThree ≃ₜ SphereThree where
  toFun q := mk' !₂[-q.1 0, q.1 1, q.1 2, -q.1 3] (by simp [sq_sum_eq_one q])
  invFun q := mk' !₂[-q.1 0, q.1 1, q.1 2, -q.1 3] (by simp [sq_sum_eq_one q])
  left_inv q := by ext i; fin_cases i <;> simp [mk']
  right_inv q := by ext i; fin_cases i <;> simp [mk']
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop

end Port

end
