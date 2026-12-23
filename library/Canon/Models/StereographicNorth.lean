import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Defs

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 : ℝ)

namespace StereographicNorth

/-- The coordinates of a point of `S²` have squares summing to `1`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
theorem sq_add_sq_add_sq (x : S2) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h := x.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- The point `(a, b, c)` of `S²`, for `a² + b² + c² = 1`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
def mkPt (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : S2 :=
  ⟨!₂[a, b, c], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simpa [Real.norm_eq_abs, sq_abs] using h⟩

/-- The north pole `(0, 0, 1)` of `S²`, the point `∞` of the model plane view.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
def north : S2 := mkPt 0 0 1 (by norm_num)

/-- A point of `S²` off the north pole has third coordinate below `1`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
theorem two_lt_one (x : ({north}ᶜ : Set S2)) : x.1.1 2 < 1 := by
  have hs := sq_add_sq_add_sq x.1
  rcases lt_or_ge (x.1.1 2) 1 with h | h
  · exact h
  · exfalso
    have h2 : x.1.1 2 = 1 := le_antisymm (by nlinarith [sq_nonneg (x.1.1 0), sq_nonneg (x.1.1 1)]) h
    have h0 : x.1.1 0 = 0 := by nlinarith [sq_nonneg (x.1.1 0), sq_nonneg (x.1.1 1)]
    have h1 : x.1.1 1 = 0 := by nlinarith [sq_nonneg (x.1.1 0), sq_nonneg (x.1.1 1)]
    apply x.2
    show x.1 = north
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [north, mkPt, h0, h1, h2]

/-- The stereographic projection from the north pole, `(x₀, x₁, x₂) ↦ (x₀ + i x₁) / (1 - x₂)`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
noncomputable def toPlane (x : ({north}ᶜ : Set S2)) : ℂ :=
  ⟨x.1.1 0 / (1 - x.1.1 2), x.1.1 1 / (1 - x.1.1 2)⟩

/-- The inverse stereographic projection, `w ↦ (2 Re w, 2 Im w, |w|² - 1) / (|w|² + 1)`.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
noncomputable def fromPlane (w : ℂ) : ({north}ᶜ : Set S2) :=
  ⟨mkPt (2 * w.re / (Complex.normSq w + 1)) (2 * w.im / (Complex.normSq w + 1))
      ((Complex.normSq w - 1) / (Complex.normSq w + 1)) (by
        have hn : 0 < Complex.normSq w + 1 := by linarith [Complex.normSq_nonneg w]
        rw [Complex.normSq_apply] at hn ⊢
        field_simp
        ring), by
    intro h
    have h2 := congrArg (fun x : S2 => x.1 2) h
    simp only [north, mkPt] at h2
    have hn : 0 < Complex.normSq w + 1 := by linarith [Complex.normSq_nonneg w]
    simp at h2
    field_simp at h2
    linarith⟩

/-- The model plane view `S² \ {north} ≃ₜ ℂ`: the stereographic projection from the north pole.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
noncomputable def northView : ({north}ᶜ : Set S2) ≃ₜ ℂ where
  toFun := toPlane
  invFun := fromPlane
  left_inv x := by
    have hs := sq_add_sq_add_sq x.1
    have hd : 0 < 1 - x.1.1 2 := sub_pos.2 (two_lt_one x)
    have hn : Complex.normSq (toPlane x) = (1 + x.1.1 2) / (1 - x.1.1 2) := by
      rw [Complex.normSq_apply]
      simp only [toPlane]
      field_simp
      nlinarith
    apply Subtype.ext
    apply Subtype.ext
    ext i
    fin_cases i
    · simp only [fromPlane, mkPt, hn]
      simp [toPlane]
      field_simp
      ring
    · simp only [fromPlane, mkPt, hn]
      simp [toPlane]
      field_simp
      ring
    · simp only [fromPlane, mkPt, hn]
      simp
      field_simp
      ring
  right_inv w := by
    have hn : 0 < Complex.normSq w + 1 := by linarith [Complex.normSq_nonneg w]
    apply Complex.ext
    · simp [toPlane, fromPlane, mkPt]
      field_simp
      ring
    · simp [toPlane, fromPlane, mkPt]
      field_simp
      ring
  continuous_toFun := by
    have hd : ∀ x : ({north}ᶜ : Set S2), 1 - x.1.1 2 ≠ 0 := fun x => (sub_pos.2 (two_lt_one x)).ne'
    show Continuous fun x : ({north}ᶜ : Set S2) =>
      (⟨x.1.1 0 / (1 - x.1.1 2), x.1.1 1 / (1 - x.1.1 2)⟩ : ℂ)
    refine Complex.equivRealProdCLM.symm.continuous.comp (f := fun x : ({north}ᶜ : Set S2) =>
      (x.1.1 0 / (1 - x.1.1 2), x.1.1 1 / (1 - x.1.1 2))) ?_
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.div (by fun_prop) (by fun_prop) hd
    · exact Continuous.div (by fun_prop) (by fun_prop) hd
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hn : ∀ w : ℂ, Complex.normSq w + 1 ≠ 0 := fun w => by linarith [Complex.normSq_nonneg w]
    refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Continuous.div (by fun_prop) (by fun_prop) hn
    · exact Continuous.div (by fun_prop) (by fun_prop) hn
    · exact Continuous.div (by fun_prop) (by fun_prop) hn

/-- `|view x|² = (1 + x₂) / (1 - x₂)`: the squared modulus of the projection of a point of `S²`
off the north pole.
See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4.2 (pdf p. 41).
-/
theorem normSq_northView (x : ({north}ᶜ : Set S2)) :
    Complex.normSq (northView x) = (1 + x.1.1 2) / (1 - x.1.1 2) := by
  have hs := sq_add_sq_add_sq x.1
  have hd : 0 < 1 - x.1.1 2 := sub_pos.2 (two_lt_one x)
  show Complex.normSq (toPlane x) = _
  rw [Complex.normSq_apply]
  simp only [toPlane]
  field_simp
  nlinarith

end StereographicNorth
