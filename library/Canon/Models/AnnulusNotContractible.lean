import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms

open Real

noncomputable section

namespace LipsAnnulus

/-- A simply connected, locally path-connected space has no map `f` to the circle and closed loop
`γ` (of period `2π`) along which `f` reads `Circle.exp`. -/
theorem false_of_winding {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, Circle)) (γ : C(ℝ, X))
    (hγ : γ (2 * π) = γ 0) (hf : ∀ t, f (γ t) = Circle.exp t) : False := by
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (γ 0) 0
    (by rw [hf 0])
  have hexp : ∀ t, Circle.exp (θ (γ t)) = Circle.exp t := fun t => by
    rw [← hf t]
    exact congrFun hθ (γ t)
  have hint : ∀ t, ∃ n : ℤ, θ (γ t) - t = n * (2 * π) := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hexp t)
    exact ⟨m, by rw [hm]; ring⟩
  set h : ℝ → ℝ := fun t => θ (γ t) - t with hh
  have hcont : Continuous h := (θ.continuous.comp γ.continuous).sub continuous_id
  have h2π : h (2 * π) = h 0 - 2 * π := by
    simp only [hh, hγ]
    ring
  have hmem : h 0 - π ∈ Set.Icc (h (2 * π)) (h 0) := by
    rw [h2π]
    constructor <;> linarith [pi_pos]
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' (by linarith [pi_pos]) hcont.continuousOn hmem
  obtain ⟨n₀, hn₀⟩ := hint 0
  obtain ⟨n₁, hn₁⟩ := hint c
  have key : ((2 * n₁ : ℤ) : ℝ) * π = ((2 * n₀ - 1 : ℤ) : ℝ) * π := by
    have e1 : h c = n₁ * (2 * π) := hn₁
    have e0 : h 0 = n₀ * (2 * π) := hn₀
    push_cast
    linarith
  have key' : (2 * n₁ : ℤ) = 2 * n₀ - 1 := by
    exact_mod_cast mul_right_cancel₀ pi_ne_zero key
  omega

/-- The plane point `(y₀, y₁)` read as the complex number `y₀ + y₁ i`. -/
def toComplex (y : Fin 2 → ℝ) : ℂ := (y 0 : ℂ) + (y 1 : ℂ) * Complex.I

/-- `toComplex` is continuous. -/
theorem continuous_toComplex : Continuous toComplex := by
  unfold toComplex
  fun_prop

/-- `toComplex y` vanishes only at the origin. -/
theorem toComplex_ne_zero {y : Fin 2 → ℝ} (hy : y ≠ 0) : toComplex y ≠ 0 := by
  intro h
  apply hy
  have h0 : y 0 = 0 := by
    have := congrArg Complex.re h
    simpa [toComplex] using this
  have h1 : y 1 = 0 := by
    have := congrArg Complex.im h
    simpa [toComplex] using this
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- The angular map `y ↦ (y - q) / ‖y - q‖` to the circle, on a set `W` that misses `q`. -/
def angleAt (W : Set (Fin 2 → ℝ)) (q : Fin 2 → ℝ) (hq : q ∉ W) : C(W, Circle) where
  toFun y := ⟨toComplex (y.1 - q) / (‖toComplex (y.1 - q)‖ : ℂ), by
    have hne : toComplex (y.1 - q) ≠ 0 :=
      toComplex_ne_zero fun h => hq (sub_eq_zero.1 h ▸ y.2)
    have hn : ‖toComplex (y.1 - q) / (‖toComplex (y.1 - q)‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hne)]
    exact mem_sphere_zero_iff_norm.2 hn⟩
  continuous_toFun := by
    have hc : Continuous fun y : W => toComplex (y.1 - q) :=
      continuous_toComplex.comp (continuous_subtype_val.sub continuous_const)
    refine Continuous.subtype_mk ?_ _
    refine Continuous.div hc (Complex.continuous_ofReal.comp (continuous_norm.comp hc)) ?_
    intro y
    have hne : toComplex (y.1 - q) ≠ 0 :=
      toComplex_ne_zero fun h => hq (sub_eq_zero.1 h ▸ y.2)
    exact_mod_cast norm_ne_zero_iff.mpr hne

/-- The round loop of radius `R` about `q`, `t ↦ (q₀ + R cos t, q₁ + R sin t)`. -/
def circleAt (q : Fin 2 → ℝ) (R t : ℝ) : Fin 2 → ℝ := ![q 0 + R * cos t, q 1 + R * sin t]

/-- The round loop is continuous. -/
theorem continuous_circleAt (q : Fin 2 → ℝ) (R : ℝ) : Continuous (circleAt q R) := by
  unfold circleAt
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop

/-- An open set of the plane that misses `q` and holds a round circle about `q` is not
contractible. -/
theorem not_contractible_of_circle {W : Set (Fin 2 → ℝ)} (hW : IsOpen W) {q : Fin 2 → ℝ}
    (hq : q ∉ W) {R : ℝ} (hR : 0 < R) (hloop : ∀ t, circleAt q R t ∈ W) :
    ¬ ContractibleSpace W := by
  intro hc
  have : LocallyPathConnectedSpace W := hW.locallyPathConnectedSpace
  let γ : C(ℝ, W) := ⟨fun t => ⟨circleAt q R t, hloop t⟩, (continuous_circleAt q R).subtype_mk _⟩
  refine false_of_winding (angleAt W q hq) γ ?_ ?_
  · apply Subtype.ext
    simp [γ, circleAt]
  · intro t
    apply Circle.ext
    have hz : toComplex (circleAt q R t - q) = R * Complex.exp (t * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [toComplex, circleAt, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      ring
    have hn : ‖toComplex (circleAt q R t - q)‖ = R := by
      rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR, mul_one]
    show toComplex (circleAt q R t - q) / (‖toComplex (circleAt q R t - q)‖ : ℂ) =
      Complex.exp (t * Complex.I)
    rw [hn, hz]
    have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp

/-- A contractible open set of the plane that holds every point with `y₀² + y₁² > 2` holds every
point with `y₀² + y₁² < 4`. -/
theorem mem_of_contractible {W : Set (Fin 2 → ℝ)} (hW : IsOpen W) (hc : ContractibleSpace W)
    (hout : ∀ y : Fin 2 → ℝ, 2 < y 0 ^ 2 + y 1 ^ 2 → y ∈ W) (q : Fin 2 → ℝ)
    (hq : q 0 ^ 2 + q 1 ^ 2 < 4) : q ∈ W := by
  by_contra hqW
  refine not_contractible_of_circle hW hqW (R := 10) (by norm_num) (fun t => hout _ ?_) hc
  simp only [circleAt, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcs := sin_sq_add_cos_sq t
  have hd : (q 0 * cos t + q 1 * sin t) ^ 2 ≤ q 0 ^ 2 + q 1 ^ 2 := by
    nlinarith [sq_nonneg (q 0 * sin t - q 1 * cos t)]
  have hd' : -2 < q 0 * cos t + q 1 * sin t := by nlinarith
  nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]

/-- The closed lips region `{y | y₀² ≤ (1 - y₁²)³}`, bounded by the two fold arcs
`y₀ = ±(1 - y₁²)^{3/2}` that meet at the cusps `(0, ±1)`. -/
def lipsRegion : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 ≤ (1 - y 1 ^ 2) ^ 3}

/-- The closed lips region is closed. -/
theorem isClosed_lipsRegion : IsClosed lipsRegion :=
  isClosed_le (by fun_prop) (by fun_prop)

/-- A point of the closed lips region has `y₁² ≤ 1` and `y₀² ≤ 1`. -/
theorem lipsRegion_bound {y : Fin 2 → ℝ} (hy : y ∈ lipsRegion) :
    y 1 ^ 2 ≤ 1 ∧ y 0 ^ 2 ≤ 1 := by
  simp only [lipsRegion, Set.mem_ofPred_eq] at hy
  have h1 : y 1 ^ 2 ≤ 1 := by
    by_contra h
    have : (1 - y 1 ^ 2) ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith [lt_of_not_ge h])
    nlinarith [sq_nonneg (y 0)]
  refine ⟨h1, ?_⟩
  have ha : 0 ≤ 1 - y 1 ^ 2 := by linarith
  have hb : 1 - y 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y 1)]
  have : (1 - y 1 ^ 2) ^ 3 ≤ 1 := pow_le_one₀ ha hb
  linarith

/-- The complement of the closed lips region is not contractible. -/
theorem not_contractible_compl_lipsRegion :
    ¬ ContractibleSpace (lipsRegionᶜ : Set (Fin 2 → ℝ)) := by
  intro hc
  have h0 : (0 : Fin 2 → ℝ) ∈ lipsRegion := by simp [lipsRegion]
  refine (mem_of_contractible isClosed_lipsRegion.isOpen_compl hc ?_ 0 (by simp)) h0
  intro y hy hyK
  obtain ⟨h1, h0⟩ := lipsRegion_bound hyK
  linarith

/-- The set of points with `y₀² + y₁² > 2` is preconnected: it is the image of
`(√2, ∞) × ℝ` under polar coordinates. -/
theorem isPreconnected_outside : IsPreconnected {y : Fin 2 → ℝ | 2 < y 0 ^ 2 + y 1 ^ 2} := by
  have h : {y : Fin 2 → ℝ | 2 < y 0 ^ 2 + y 1 ^ 2} =
      (fun p : ℝ × ℝ => ![p.1 * cos p.2, p.1 * sin p.2]) '' (Set.Ioi (√2) ×ˢ Set.univ) := by
    ext y
    constructor
    · intro hy
      have hyc : ‖toComplex y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
        rw [Complex.sq_norm, toComplex, Complex.normSq_add_mul_I]
      refine ⟨(‖toComplex y‖, Complex.arg (toComplex y)), ⟨?_, Set.mem_univ _⟩, ?_⟩
      · show √2 < ‖toComplex y‖
        have hpos : 0 < ‖toComplex y‖ := by
          rcases (norm_nonneg (toComplex y)).lt_or_eq with h | h
          · exact h
          · exfalso
            rw [← h] at hyc
            have : (0 : ℝ) ^ 2 = y 0 ^ 2 + y 1 ^ 2 := hyc
            simp only [Set.mem_ofPred_eq] at hy
            linarith
        rw [Real.sqrt_lt' hpos, hyc]
        exact hy
      · funext i
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]
          rw [Complex.norm_mul_cos_arg]
          simp [toComplex]
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [Complex.norm_mul_sin_arg]
          simp [toComplex]
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      simp only [Set.mem_Ioi] at hr
      simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hr2 : 2 < r ^ 2 := by
        have h2 := (Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg 2) hr)).1 hr
        exact h2
      nlinarith [sin_sq_add_cos_sq θ]
  rw [h]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop

end LipsAnnulus

end
