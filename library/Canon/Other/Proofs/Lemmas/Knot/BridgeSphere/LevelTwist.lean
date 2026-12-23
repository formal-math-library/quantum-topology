import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Twists along a closed level on the sphere

A connected compact regular level of a function on the unit sphere is a closed orbit of the turn
of the gradient about the radial line. Along it the sphere can be twisted, by an isotopy that
keeps the function, so that a given closed proper part of the level misses another one.

## Main definitions

* `Canon.levelTurn f x`: the differential of `f` at `x` turned about `x`.

## Main results

* `Canon.exists_levelTwist`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The differential of `f` at `x` turned about `x`. -/
def levelTurn (f : E → ℝ) (x : E) : E :=
  !₂[x 1 * fderiv ℝ f x (EuclideanSpace.single 2 1) -
      x 2 * fderiv ℝ f x (EuclideanSpace.single 1 1),
    x 2 * fderiv ℝ f x (EuclideanSpace.single 0 1) -
      x 0 * fderiv ℝ f x (EuclideanSpace.single 2 1),
    x 0 * fderiv ℝ f x (EuclideanSpace.single 1 1) -
      x 1 * fderiv ℝ f x (EuclideanSpace.single 0 1)]

variable {f : E → ℝ}

private lemma fderiv_eq_sum (f : E → ℝ) (x v : E) :
    fderiv ℝ f x v = v 0 * fderiv ℝ f x (EuclideanSpace.single 0 1) +
      v 1 * fderiv ℝ f x (EuclideanSpace.single 1 1) +
      v 2 * fderiv ℝ f x (EuclideanSpace.single 2 1) := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp [map_add, map_smul]

/-- The turned differential is orthogonal to the point. -/
lemma inner_levelTurn (f : E → ℝ) (x : E) : ⟪x, levelTurn f x⟫ = 0 := by
  simp [levelTurn, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The turned differential is tangent to the levels. -/
lemma fderiv_levelTurn (f : E → ℝ) (x : E) : fderiv ℝ f x (levelTurn f x) = 0 := by
  rw [fderiv_eq_sum]
  simp [levelTurn]
  ring

/-- The turned differential vanishes only where the function is critical on the sphere. -/
lemma levelTurn_ne_zero {x v : E} (hx : ‖x‖ = 1) (hv : ⟪x, v⟫ = 0)
    (hne : fderiv ℝ f x v ≠ 0) : levelTurn f x ≠ 0 := by
  intro h
  have h0 := congrArg (fun w : E => w 0) h
  have h1 := congrArg (fun w : E => w 1) h
  have h2 := congrArg (fun w : E => w 2) h
  simp [levelTurn] at h0 h1 h2
  have hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq x
    simpa [Fin.sum_univ_three, hx] using this.symm
  simp [PiLp.inner_apply, Fin.sum_univ_three] at hv
  refine hne ?_
  rw [fderiv_eq_sum]
  set a := fderiv ℝ f x (EuclideanSpace.single 0 1)
  set b := fderiv ℝ f x (EuclideanSpace.single 1 1)
  set c := fderiv ℝ f x (EuclideanSpace.single 2 1)
  linear_combination (x 1 * v 2 - x 2 * v 1) * h0 + (x 2 * v 0 - x 0 * v 2) * h1 +
    (x 0 * v 1 - x 1 * v 0) * h2 + (x 0 * a + x 1 * b + x 2 * c) * hv -
    (v 0 * a + v 1 * b + v 2 * c) * hn

/-- The turned differential of a smooth function is smooth. -/
lemma contDiff_levelTurn (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (levelTurn f) := by
  have hd : ∀ i : Fin 3, ContDiff ℝ ∞ fun x => fderiv ℝ f x (EuclideanSpace.single i 1) :=
    fun i => (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : E => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [levelTurn] using ((hp 1).mul (hd 2)).sub ((hp 2).mul (hd 1))
  · simpa [levelTurn] using ((hp 2).mul (hd 0)).sub ((hp 0).mul (hd 2))
  · simpa [levelTurn] using ((hp 0).mul (hd 1)).sub ((hp 1).mul (hd 0))

/-- A multiple of the turn has a flow on the unit sphere, which keeps the function, and its value
at any time is taken on a shell by an isotopy keeping the norm, the identity outside a larger
ball and on every sphere a value of the flow. -/
theorem exists_turnFlow (hf : ContDiff ℝ ∞ f) {μ : E → ℝ} (hμ : ContDiff ℝ ∞ μ) :
    ∃ (Φ : ℝ → E → E) (W : E → E) (K : NNReal), LipschitzWith K W ∧
      (∀ x, ‖x‖ = 1 → W x = μ x • levelTurn f x) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ x t, HasDerivAt (fun t => Φ t x) (W (Φ t x)) t) ∧
      (∀ t x, ‖x‖ = 1 → ‖Φ t x‖ = 1 ∧ f (Φ t x) = f x) ∧
      ∀ (T : ℝ) {l m₁ m₂ : ℝ}, 0 < l → m₁ < m₂ → ∃ R : AmbientIsotopy,
        (∀ t y, ‖R.toFun t y‖ = ‖y‖) ∧ (∀ t y, m₂ ≤ ‖y‖ → R.toFun t y = y) ∧
        ∀ r x, 0 < r → ‖x‖ = 1 → (∃ u, R.toFun 1 (r • x) = r • Φ u x) ∧
          (r ∈ Icc l m₁ → R.toFun 1 (r • x) = r • Φ T x) := by
  let χ : ContDiffBump (0 : E) := ⟨2, 3, two_pos, by norm_num⟩
  let W : E → E := fun x => (χ x * μ x) • levelTurn f x
  have hW : ContDiff ℝ ∞ W := (χ.contDiff.mul hμ).smul (contDiff_levelTurn hf)
  have hWc : HasCompactSupport W := χ.hasCompactSupport.mul_right.smul_right
  obtain ⟨K, hK⟩ := (hW.of_le (by simp) : ContDiff ℝ 1 W).lipschitzWith_of_hasCompactSupport hWc
    one_ne_zero
  obtain ⟨B, hB⟩ := hWc.exists_bound_of_continuous hW.continuous
  choose γ hγ0 hγ using fun x => exists_integralCurve (L := ⟨max B 0, le_max_right _ _⟩) hK
    (fun y => (hB y).trans (le_max_left _ _)) x
  have hWp : ∀ y, ⟪y, W y⟫ = 0 := fun y => by simp [W, inner_smul_right, inner_levelTurn]
  have hWf : ∀ y, fderiv ℝ f y (W y) = 0 := fun y => by simp [W, fderiv_levelTurn]
  have hW1 : ∀ x, ‖x‖ = 1 → W x = μ x • levelTurn f x := fun x hx => by
    simp [W, χ.one_of_mem_closedBall (show x ∈ Metric.closedBall (0 : E) χ.rIn by simp [χ, hx])]
  refine ⟨fun t x => γ x t, W, K, hK, hW1, hγ0, hγ, fun t x hx => ⟨?_, ?_⟩,
    fun T l m₁ m₂ hl hm => ?_⟩
  · have := is_const_of_deriv_eq_zero (f := fun u => ‖γ x u‖ ^ 2)
      (fun u => (hγ x u).norm_sq.differentiableAt)
      (fun u => by rw [(hγ x u).norm_sq.deriv, hWp, mul_zero]) t 0
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa [hγ0, hx] using this)
  · have hd : ∀ u, HasDerivAt (fun u => f (γ x u)) 0 u := fun u => by
      simpa [hWf, Function.comp_def] using
        (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u (hγ x u)
    simpa [hγ0] using is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
      (fun u => (hd u).deriv) t 0
  · let κ : ContDiffBump (0 : ℝ) := ⟨|T| + 2, |T| + 3, by positivity, by linarith⟩
    let w : E × ℝ → E := fun p => κ p.2 • W p.1
    have hw : ContDiff ℝ ∞ w := (κ.contDiff.comp contDiff_snd).smul (hW.comp contDiff_fst)
    have hwc : HasCompactSupport w := HasCompactSupport.intro
      (hWc.isCompact.prod κ.hasCompactSupport.isCompact) fun p hp => by
        simp only [mem_prod, not_and_or] at hp
        rcases hp with h | h <;> simp [w, image_eq_zero_of_notMem_tsupport h]
    let θ : ℝ → ℝ := fun r => T * (Real.smoothTransition ((r - l / 2) / (l / 2)) *
      Real.smoothTransition ((m₂ - r) / (m₂ - m₁)))
    have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul
      ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop)))
    obtain ⟨R, hRn, hRfix, hR⟩ := exists_sphereFlow hw hwc
      (fun p => by simp [w, inner_smul_right, hWp]) hθ (a := 0) (half_pos hl) fun r hr => by
        simp [θ, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith : r - l / 2 ≤ 0) (half_pos hl).le)]
    refine ⟨R, hRn, fun t y hy => hRfix t y ?_, fun r x hr hx => ?_⟩
    · simp [θ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : m₂ - ‖y‖ ≤ 0) (sub_pos.2 hm).le)]
    have hn : ‖r • x‖ = r := by simp [norm_smul, hx, abs_of_pos hr]
    obtain ⟨g, hg, -, hg0, hg1⟩ := hR (r • x) (by
      rw [← norm_ne_zero_iff, hn]; exact hr.ne')
    rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hg0
    rw [hn] at hg1
    have he : EqOn g (γ x) (Ioo (-|T| - 1) (|T| + 1)) :=
      ODE_solution_unique_of_mem_Ioo (v := fun _ => W) (s := fun _ => univ) (t₀ := 0)
        (fun _ _ => hK.lipschitzOnWith) ⟨by linarith [abs_nonneg T], by positivity⟩
        (fun u hu => ⟨by
          have hk : κ u = 1 := κ.one_of_mem_closedBall (by
            rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
            constructor <;> simp only [κ] <;> linarith [hu.1, hu.2])
          simpa [w, hk] using hg u, mem_univ _⟩)
        (fun u _ => ⟨hγ x u, mem_univ _⟩) (by rw [hg0, hγ0])
    have hθI : ∀ z, θ z ∈ Ioo (-|T| - 1) (|T| + 1) := fun z => by
      have h0 := mul_nonneg (Real.smoothTransition.nonneg ((z - l / 2) / (l / 2)))
        (Real.smoothTransition.nonneg ((m₂ - z) / (m₂ - m₁)))
      have h1 := mul_le_one₀ (Real.smoothTransition.le_one ((z - l / 2) / (l / 2)))
        (Real.smoothTransition.nonneg ((m₂ - z) / (m₂ - m₁)))
        (Real.smoothTransition.le_one ((m₂ - z) / (m₂ - m₁)))
      have h2 : |θ z| ≤ |T| := by
        simp only [θ, abs_mul T]
        exact mul_le_of_le_one_right (abs_nonneg T) (by rwa [abs_of_nonneg h0])
      constructor <;> linarith [(abs_le.1 h2).1, (abs_le.1 h2).2]
    refine ⟨⟨θ r, by rw [hg1, he (hθI r)]⟩, fun hr' => ?_⟩
    rw [hg1, he (hθI r)]
    congr 2
    simp [θ, Real.smoothTransition.one_of_one_le
      ((one_le_div (half_pos hl)).2 (by linarith [hr'.1] : l / 2 ≤ r - l / 2)),
      Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 hm)).2 (by linarith [hr'.2] : m₂ - m₁ ≤ m₂ - r))]

variable {e : Set E}

/-- An integral curve of a field tangent to the levels that starts on an isolated part of a level
stays on it. -/
private lemma mem_of_orbit (he : IsCompact e)
    (hopen : ∀ x ∈ e, ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → f z = f x → z ∈ e) {γ : ℝ → E}
    (hγ : Continuous γ) (hn : ∀ t, ‖γ t‖ = 1) (hf : ∀ t, f (γ t) = f (γ 0)) (h0 : γ 0 ∈ e)
    (t : ℝ) : γ t ∈ e := by
  have : {t | γ t ∈ e} = univ := by
    refine (IsClopen.eq_univ ⟨he.isClosed.preimage hγ, isOpen_iff_eventually.2 fun s hs => ?_⟩
      ⟨0, h0⟩)
    filter_upwards [hγ.continuousAt.eventually (hopen _ hs)] with u hu
    exact hu (hn u) (by rw [hf, hf s])
  exact eq_univ_iff_forall.1 this t

/-- A connected compact regular part of a level is one closed orbit of the turn; on it, in the
parameter, the flow of the turn is a translation and it is periodic. -/
private lemma exists_periodic_orbit (hf : ContDiff ℝ ∞ f) (he : IsCompact e)
    (hec : IsPreconnected e) (he1 : ∀ x ∈ e, ‖x‖ = 1)
    (hlev : ∀ x ∈ e, ∀ z ∈ e, f x = f z)
    (hreg : ∀ x ∈ e, ∃ v, ⟪x, v⟫ = 0 ∧ fderiv ℝ f x v ≠ 0)
    (hopen : ∀ x ∈ e, ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → f z = f x → z ∈ e)
    {Φ : ℝ → E → E} {W : E → E} {K : NNReal} (hK : LipschitzWith K W)
    (hW : ∀ x, ‖x‖ = 1 → W x = levelTurn f x) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x t, HasDerivAt (fun t => Φ t x) (W (Φ t x)) t)
    (hΦn : ∀ t x, ‖x‖ = 1 → ‖Φ t x‖ = 1 ∧ f (Φ t x) = f x) {p : E} (hp : p ∈ e) :
    ∃ P > 0, Periodic (fun t => Φ t p) P ∧ (∀ t, Φ t p ∈ e) ∧
      (∀ z ∈ e, ∃ t ∈ Ico 0 P, z = Φ t p) ∧ ∀ t ∈ Ioo 0 P, Φ t p ≠ p := by
  have hcont : ∀ x, Continuous fun t => Φ t x := fun x =>
    continuous_iff_continuousAt.2 fun t => (hΦ x t).continuousAt
  have hmem : ∀ x ∈ e, ∀ t, Φ t x ∈ e := fun x hx t =>
    mem_of_orbit he hopen (hcont x) (fun u => (hΦn u x (he1 x hx)).1)
      (fun u => by rw [(hΦn u x (he1 x hx)).2, hΦ0]) (by rwa [hΦ0]) t
  -- near each point the level is a short piece of its orbit
  have hloc : ∀ y ∈ e, ∀ ε > 0, ∃ N ∈ 𝓝 y, (∀ z ∈ N, z ∈ e → ∃ u, |u| < ε ∧ z = Φ u y) ∧
      ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 → Φ u y ≠ y := by
    intro y hy ε hε
    set V := levelTurn f y with hVdef
    obtain ⟨v, hv, hne⟩ := hreg y hy
    have hy1 := he1 y hy
    have hV : V ≠ 0 := levelTurn_ne_zero hy1 hv hne
    let G : E → ℝ × ℝ × ℝ := fun z => (‖z‖ ^ 2, f z, ⟪V, z⟫)
    have hG : ContDiff ℝ ∞ G := (contDiff_norm_sq ℝ).prodMk
      (hf.prodMk (innerSL ℝ V).contDiff)
    have hd : HasFDerivAt G ((2 • innerSL ℝ y).prod ((fderiv ℝ f y).prod (innerSL ℝ V))) y :=
      ((hasFDerivAt_id y).norm_sq.congr_fderiv (by ext; simp)).prodMk
        ((hf.differentiable (by simp) y).hasFDerivAt.prodMk (innerSL ℝ V).hasFDerivAt)
    have hinj : Injective ((2 • innerSL ℝ y).prod ((fderiv ℝ f y).prod (innerSL ℝ V))) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      simp [Prod.ext_iff] at hu
      obtain ⟨h1, h2, h3⟩ := hu
      by_contra hu0
      -- `u` and `V` are orthogonal to `y` and killed by the differential
      rw [fderiv_eq_sum] at h2
      simp [PiLp.inner_apply, Fin.sum_univ_three] at h1
      simp [V, levelTurn, PiLp.inner_apply, Fin.sum_univ_three] at h3
      rw [fderiv_eq_sum] at hne
      simp [PiLp.inner_apply, Fin.sum_univ_three] at hv
      have hn : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq y
        simpa [Fin.sum_univ_three, hy1] using this.symm
      set a := fderiv ℝ f y (EuclideanSpace.single 0 1)
      set b := fderiv ℝ f y (EuclideanSpace.single 1 1)
      set c := fderiv ℝ f y (EuclideanSpace.single 2 1)
      have h1' : u 0 * y 0 + u 1 * y 1 + u 2 * y 2 = 0 := by linarith
      have hV2 : 0 < ‖V‖ ^ 2 := by positivity
      simp [V, levelTurn, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hV2
      refine hu0 ?_
      ext i
      refine (mul_eq_zero.1 (?_ : ((y 1 * c - y 2 * b) ^ 2 + (y 2 * a - y 0 * c) ^ 2 +
        (y 0 * b - y 1 * a) ^ 2) * u i = 0)).resolve_left hV2.ne'
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination (y 1 * c - y 2 * b) * h3 +
          ((y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * a - y 0 * (a * y 0 + b * y 1 + c * y 2)) * h2 +
          (y 0 * (a ^ 2 + b ^ 2 + c ^ 2) - a * (a * y 0 + b * y 1 + c * y 2)) * h1'
      · linear_combination (y 2 * a - y 0 * c) * h3 +
          ((y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * b - y 1 * (a * y 0 + b * y 1 + c * y 2)) * h2 +
          (y 1 * (a ^ 2 + b ^ 2 + c ^ 2) - b * (a * y 0 + b * y 1 + c * y 2)) * h1'
      · linear_combination (y 0 * b - y 1 * a) * h3 +
          ((y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * c - y 2 * (a * y 0 + b * y 1 + c * y 2)) * h2 +
          (y 2 * (a ^ 2 + b ^ 2 + c ^ 2) - c * (a * y 0 + b * y 1 + c * y 2)) * h1'
    let L := (LinearEquiv.ofInjectiveOfFinrankEq _ hinj (by simp) :
      E ≃ₗ[ℝ] ℝ × ℝ × ℝ).toContinuousLinearEquiv
    have hd' : HasStrictFDerivAt G (L : E →L[ℝ] ℝ × ℝ × ℝ) y :=
      hG.contDiffAt.hasStrictFDerivAt' (hd.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl))
        (by simp)
    set O := hd'.toOpenPartialHomeomorph G
    have hO : O.source ∈ 𝓝 y :=
      O.open_source.mem_nhds hd'.mem_toOpenPartialHomeomorph_source
    let ℓ : ℝ → ℝ := fun u => ⟪V, Φ u y⟫
    have hℓ : ∀ u, HasDerivAt ℓ ⟪V, levelTurn f (Φ u y)⟫ u := fun u => by
      simpa [hW _ (hΦn u y hy1).1, ℓ, Function.comp_def] using
        (innerSL ℝ V).hasFDerivAt.comp_hasDerivAt u (hΦ y u)
    have hpos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < ⟪V, levelTurn f (Φ u y)⟫ ∧ Φ u y ∈ O.source := by
      refine (((innerSL ℝ V).continuous.comp ((contDiff_levelTurn hf).continuous.comp
        (hcont y))).continuousAt.eventually (lt_mem_nhds ?_)).and
          ((hcont y).continuousAt.eventually_mem (by rwa [hΦ0]))
      simp only [comp_apply, hΦ0, innerSL_apply_apply, ← hVdef, real_inner_self_eq_norm_sq]
      positivity
    obtain ⟨δ, hδ, hI⟩ := Metric.eventually_nhds_iff_ball.1 hpos
    set d := min (δ / 2) (ε / 2) with hddef
    have hd0 : 0 < d := lt_min (half_pos hδ) (half_pos hε)
    have hIcc : ∀ u ∈ Icc (-d) d, 0 < ⟪V, levelTurn f (Φ u y)⟫ ∧ Φ u y ∈ O.source :=
      fun u hu => hI u (by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hu.1, hu.2, min_le_left (δ / 2) (ε / 2)])
    have hℓc : Continuous ℓ := continuous_iff_continuousAt.2 fun u => (hℓ u).continuousAt
    have hmono : StrictMonoOn ℓ (Icc (-d) d) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hℓc.continuousOn
        (fun u _ => (hℓ u).hasDerivWithinAt) fun u hu => (hIcc u (interior_subset hu)).1
    refine ⟨O.source ∩ {z | ⟪V, z⟫ ∈ Ioo (ℓ (-d)) (ℓ d)}, inter_mem hO
      ((innerSL ℝ V).continuous.continuousAt.preimage_mem_nhds ?_), fun z hz hze => ?_, ?_⟩
    · have h0 : ⟪V, y⟫ = ℓ 0 := by simp [ℓ, hΦ0]
      rw [innerSL_apply_apply, h0]
      exact Ioo_mem_nhds
        (hmono (left_mem_Icc.2 (by linarith)) ⟨by linarith, hd0.le⟩ (by linarith))
        (hmono ⟨by linarith, hd0.le⟩ (right_mem_Icc.2 (by linarith)) hd0)
    · obtain ⟨u, hu, huz⟩ := intermediate_value_Icc (show -d ≤ d by linarith) hℓc.continuousOn
        (Ioo_subset_Icc_self hz.2)
      refine ⟨u, by rw [abs_lt]; constructor <;>
        linarith [hu.1, hu.2, min_le_right (δ / 2) (ε / 2)], ?_⟩
      refine O.injOn hz.1 (hIcc u hu).2 ?_
      show G z = G (Φ u y)
      simp only [G, (hΦn u y hy1).1, (hΦn u y hy1).2, he1 z hze, hlev z hze y hy]
      exact congrArg _ (congrArg _ huz.symm)
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd0] with u hu hu0 h
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hu
      exact hu0 (hmono.injOn ⟨hu.1.le, hu.2.le⟩ ⟨by linarith, hd0.le⟩ (by simp [ℓ, h, hΦ0]))
  have hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x) := flow_add hK hΦ0 hΦ
  set O := range fun t => Φ t p with hOdef
  -- the orbit is everything
  have hO : e ⊆ O := by
    by_contra hsub
    obtain ⟨z, hze, hz⟩ := not_subset.1 hsub
    have hw : ∀ x ∈ e, ∀ᶠ w in 𝓝 x, w ∈ e → (w ∈ O ↔ x ∈ O) := fun x hx => by
      obtain ⟨N, hN, hNx, -⟩ := hloc x hx 1 one_pos
      filter_upwards [hN] with w hw hwe
      obtain ⟨u, -, rfl⟩ := hNx w hw hwe
      exact ⟨fun ⟨t, ht⟩ => ⟨-u + t, by
          show Φ _ p = x
          rw [hadd, show Φ t p = _ from ht, ← hadd, neg_add_cancel, hΦ0]⟩,
        fun ⟨t, ht⟩ => ⟨u + t, by
          show Φ _ p = _
          rw [hadd, show Φ t p = _ from ht]⟩⟩
    choose! N hN hN' using fun x hx => eventually_nhds_iff.1 (hw x hx) |>.imp
      fun N h => (⟨⟨h.2.1, h.2.2⟩, h.1⟩ : (IsOpen N ∧ x ∈ N) ∧ _)
    obtain ⟨w, hwe, hw1, hw2⟩ := hec (⋃ x ∈ e ∩ O, N x) (⋃ x ∈ e \ O, N x)
      (isOpen_biUnion fun x hx => (hN x hx.1).1) (isOpen_biUnion fun x hx => (hN x hx.1).1)
      (fun x hx => by
        by_cases h : x ∈ O
        · exact Or.inl (mem_biUnion (show x ∈ e ∩ O from ⟨hx, h⟩) (hN x hx).2)
        · exact Or.inr (mem_biUnion (show x ∈ e \ O from ⟨hx, h⟩) (hN x hx).2))
      ⟨p, hp, mem_biUnion (show p ∈ e ∩ O from ⟨hp, 0, hΦ0 p⟩) (hN p hp).2⟩
      ⟨z, hze, mem_biUnion (show z ∈ e \ O from ⟨hze, hz⟩) (hN z hze).2⟩
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 hw1
    obtain ⟨x', hx', hwx'⟩ := mem_iUnion₂.1 hw2
    exact hx'.2 ((hN' x' hx'.1 w hwx' hwe).1 ((hN' x hx.1 w hwx hwe).2 hx.2))
  -- it closes up
  obtain ⟨c, hc, hcp⟩ : ∃ c > 0, Φ c p = p := by
    obtain ⟨y, hy, ψ, hψ, hlim⟩ := he.tendsto_subseq (x := fun n : ℕ => Φ n p) fun n => hmem p hp n
    obtain ⟨t, rfl⟩ := hO hy
    obtain ⟨N, hN, hNy, -⟩ := hloc _ hy 1 one_pos
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually_mem hN)
    obtain ⟨m, hm, hmt⟩ : ∃ m, n₀ ≤ m ∧ t + 1 < ψ m :=
      ⟨n₀ + ⌈|t|⌉₊ + 2, by omega, by
        have h1 : ((n₀ + ⌈|t|⌉₊ + 2 : ℕ) : ℝ) ≤ (ψ (n₀ + ⌈|t|⌉₊ + 2) : ℝ) :=
          Nat.cast_le.2 hψ.le_apply
        push_cast at h1
        linarith [le_abs_self t, Nat.le_ceil |t|, (Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]⟩
    obtain ⟨u, hu, hun⟩ := hNy _ (hn₀ m hm) (hmem p hp _)
    refine ⟨ψ m - (u + t), by linarith [(abs_lt.1 hu).2], ?_⟩
    have hun' : Φ (ψ m) p = Φ u (Φ t p) := hun
    rw [sub_eq_add_neg, add_comm, hadd, hun', ← hadd u t p, ← hadd, neg_add_cancel, hΦ0]
  obtain ⟨-, -, -, hnear⟩ := hloc p hp 1 one_pos
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  have hSc : IsCompact (Icc η (max c η) ∩ {t | Φ t p = p}) :=
    isCompact_Icc.inter_right (isClosed_eq (hcont p) continuous_const)
  have hge : ∀ t > 0, Φ t p = p → η ≤ t := fun t ht h => not_lt.1 fun hlt =>
    hη' t (by rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht]) ht.ne' h
  obtain ⟨P, ⟨hPI, hPp⟩, hPmin⟩ := hSc.exists_isLeast
    ⟨c, ⟨hge c hc hcp, le_max_left _ _⟩, hcp⟩
  have hP0 : 0 < P := hη.trans_le hPI.1
  have hper : Periodic (fun t => Φ t p) P := fun t => by
    show Φ (t + P) p = Φ t p
    rw [hadd, show Φ P p = p from hPp]
  refine ⟨P, hP0, hper, hmem p hp, fun z hz => ?_, fun t ht h => ?_⟩
  · obtain ⟨t, rfl⟩ := hO hz
    exact hper.exists_mem_Ico₀ hP0 t
  · exact (hPmin ⟨⟨hge t ht.1 h, ht.2.le.trans hPI.2⟩, h⟩).not_gt ht.2

/-- A twist along a connected compact regular part of a level, isolated in it: an isotopy keeping
the norm, the identity from the radius `m₂` on, keeps the function and the part, and on the
radii `[l, m₁]` it carries the closed set `K'` of the part off the closed set `K`, neither of
which is the whole part. -/
theorem exists_levelTwist (hf : ContDiff ℝ ∞ f) (he : IsCompact e) (hec : IsPreconnected e)
    (he1 : ∀ x ∈ e, ‖x‖ = 1) (hlev : ∀ x ∈ e, ∀ z ∈ e, f x = f z)
    (hreg : ∀ x ∈ e, ∃ v, ⟪x, v⟫ = 0 ∧ fderiv ℝ f x v ≠ 0)
    (hopen : ∀ x ∈ e, ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → f z = f x → z ∈ e)
    {K K' : Set E} (hK : IsClosed K) (hK' : IsClosed K') (hp : (e \ K').Nonempty)
    (hq : (e \ K).Nonempty) {l m₁ m₂ : ℝ} (hl : 0 < l) (hm : m₁ < m₂) :
    ∃ R : AmbientIsotopy, (∀ t y, ‖R.toFun t y‖ = ‖y‖) ∧
      (∀ t y, m₂ ≤ ‖y‖ → R.toFun t y = y) ∧
      (∀ (r : ℝ) x, 0 < r → ‖x‖ = 1 → f (r⁻¹ • R.toFun 1 (r • x)) = f x ∧
        (x ∈ e → r⁻¹ • R.toFun 1 (r • x) ∈ e)) ∧
      ∃ h : E → E, (∀ r ∈ Icc l m₁, ∀ x, ‖x‖ = 1 → r⁻¹ • R.toFun 1 (r • x) = h x) ∧
        ∀ x ∈ e, x ∈ K' → h x ∉ K := by
  obtain ⟨p, hpe, hpK⟩ := hp
  obtain ⟨q, hqe, hqK⟩ := hq
  obtain ⟨Φ, W, L, hL, hW, hΦ0, hΦ, hΦn, hΦR⟩ := exists_turnFlow hf
    (contDiff_const (c := (1 : ℝ)))
  simp only [one_smul] at hW
  obtain ⟨P, hP, hper, hmem, hcov, hfree⟩ := exists_periodic_orbit hf he hec he1 hlev hreg hopen
    hL hW hΦ0 hΦ hΦn hpe
  obtain ⟨t₀, -, rfl⟩ := hcov q hqe
  have hμs : ContDiff ℝ ∞ fun x : E => ‖x - p‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  obtain ⟨Ψ, W', L', hL', hW', hΨ0, hΨ, hΨn, hΨR⟩ := exists_turnFlow hf hμs
  set γ : ℝ → E := fun t => Φ t p with hγdef
  have hγ : ∀ t, HasDerivAt γ (levelTurn f (γ t)) t := fun t => by
    simpa [γ, hW _ (hΦn t p (he1 p hpe)).1] using hΦ p t
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  -- near `p` the twisted points are off `K`
  obtain ⟨ε, hε, hεq, hεp⟩ : ∃ ε > 0, (∀ a, |a| < ε → Φ t₀ (γ a) ∉ K) ∧
      ∀ a, |a| < ε → γ a ∉ K' := by
    have h1 : ∀ᶠ a in 𝓝 (0 : ℝ), Φ t₀ (γ a) ∉ K ∧ γ a ∉ K' := by
      refine Filter.Eventually.and ?_ (hγc.continuousAt.eventually
        (hK'.isOpen_compl.mem_nhds (by simpa [γ, hΦ0] using hpK)))
      have hc : Continuous fun a => Φ t₀ (γ a) := by
        simp only [γ, ← flow_add hL hΦ0 hΦ t₀]
        exact hγc.comp (continuous_const.add continuous_id)
      exact hc.continuousAt.eventually (hK.isOpen_compl.mem_nhds (by simpa [γ, hΦ0] using hqK))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨ε, hε, fun a ha => (h a (by simpa using ha)).1, fun a ha => (h a (by simpa using ha)).2⟩
  -- the speed in the parameter
  set sp : ℝ → ℝ := fun a => ‖γ a - p‖ ^ 2
  have hsp : ∀ a, sp (a + P) = sp a := fun a => by simp [sp, γ, hper a]
  have hspc : Continuous sp := (hγc.sub continuous_const).norm.pow 2
  obtain ⟨c, hc, hcle⟩ : ∃ c > 0, ∀ a ∈ Icc (min ε P / 2) (P - min ε P / 2), c ≤ sp a := by
    have hm0 : 0 < min ε P := lt_min hε hP
    obtain ⟨a₀, ha₀, hmin⟩ := (isCompact_Icc (a := min ε P / 2) (b := P - min ε P / 2)
      ).exists_isMinOn (nonempty_Icc.2 (by linarith [min_le_right ε P])) hspc.continuousOn
    refine ⟨sp a₀, pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hfree a₀ ⟨?_, ?_⟩))) 2,
      fun a ha => hmin ha⟩ <;> linarith [ha₀.1, ha₀.2]
  set T := P / c + 1
  have hT : 0 < T := by positivity
  have hpush : ∀ x ∈ e, x ∈ K' → ∃ a, |a| < ε ∧ Ψ T x = γ a := by
    intro x hxe hxK
    obtain ⟨a₀, ha₀, rfl⟩ := hcov x hxe
    have ha₀' : ε ≤ a₀ ∧ a₀ ≤ P - ε := by
      constructor
      · refine not_lt.1 fun h => hεp a₀ ?_ hxK
        rwa [abs_of_nonneg ha₀.1]
      · refine not_lt.1 fun h => hεp (a₀ - P) ?_ (by
          rw [show γ (a₀ - P) = γ a₀ from hper.sub_eq a₀]; exact hxK)
        rw [abs_of_neg (by linarith [ha₀.2])]
        linarith
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_bound_of_continuousOn
      hspc.continuousOn
    have hspB : ∀ a, ‖sp a‖ ≤ max B 0 := fun a => by
      obtain ⟨b, hb, he'⟩ := (show Periodic sp P from hsp).exists_mem_Ico₀ hP a
      rw [he']
      exact (hB b (Ico_subset_Icc_self hb)).trans (le_max_left _ _)
    have hspd : ∀ a, HasDerivAt sp (2 * ⟪γ a - p, levelTurn f (γ a)⟫) a := fun a =>
      ((hγ a).sub_const p).norm_sq
    obtain ⟨S, hS⟩ : ∃ S, LipschitzWith S sp := by
      obtain ⟨B', hB'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_bound_of_continuousOn
        (f := fun a => 2 * ⟪γ a - p, levelTurn f (γ a)⟫)
        (continuous_const.mul ((hγc.sub continuous_const).inner
          ((contDiff_levelTurn hf).continuous.comp hγc))).continuousOn
      refine ⟨Real.toNNReal B', lipschitzWith_of_nnnorm_deriv_le
        (fun a => (hspd a).differentiableAt) fun a => ?_⟩
      obtain ⟨b, hb, he'⟩ := hper.exists_mem_Ico₀ hP a
      rw [← NNReal.coe_le_coe, coe_nnnorm, (hspd a).deriv,
        show γ a = γ b from he']
      exact (hB' b (Ico_subset_Icc_self hb)).trans (Real.le_coe_toNNReal _)
    obtain ⟨α, hα0, hα⟩ := exists_integralCurve (L := ⟨max B 0, le_max_right _ _⟩) hS hspB a₀
    have hαc : Continuous α := continuous_iff_continuousAt.2 fun t => (hα t).continuousAt
    have hfl : (fun t => Ψ t (γ a₀)) = fun t => γ (α t) :=
      integralCurve_unique hL' (fun t => hΨ _ t) (fun t => by
        rw [hW' _ (hΦn (α t) p (he1 p hpe)).1]
        simpa [γ, Function.comp_def] using (hγ (α t)).scomp t (hα t))
        (t₀ := 0) (by simp [hΨ0, hα0])
    have hαmono : Monotone α := monotone_of_hasDerivAt_nonneg hα fun t => sq_nonneg _
    have hαP : α T < P := by
      refine not_le.1 fun h => ?_
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT.le hαc.continuousOn
        (show P ∈ Icc (α 0) (α T) from ⟨by rw [hα0]; linarith [ha₀'.2], h⟩)
      have he' := integralCurve_unique hS hα (δ := fun _ => P) (fun u => by
        simpa [sp, γ, hper.eq, hΦ0] using hasDerivAt_const u P) (t₀ := t) ht
      have := congrFun he' 0
      rw [hα0] at this
      linarith [ha₀'.2]
    refine ⟨α T - P, ?_, (congrFun hfl T).trans (hper.sub_eq (α T)).symm⟩
    rw [abs_of_neg (by linarith)]
    by_contra hn
    have hle : ∀ t ∈ Icc 0 T, c ≤ sp (α t) := fun t ht => hcle _
      ⟨by linarith [hαmono ht.1, hα0, ha₀'.1, min_le_left ε P],
        by linarith [hαmono ht.2, min_le_left ε P, lt_min hε hP, not_lt.1 hn]⟩
    have := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 T) hαc.continuousOn
      (fun t _ => (hα t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hα t).deriv]; exact hle t (interior_subset ht))
      0 (left_mem_Icc.2 hT.le) T (right_mem_Icc.2 hT.le) hT.le
    rw [hα0, sub_zero] at this
    have hcT : c * T = P + c := by simp only [T]; field_simp
    linarith [ha₀'.1]
  obtain ⟨R₁, hR₁n, hR₁f, hR₁⟩ := hΦR t₀ hl hm
  obtain ⟨R₂, hR₂n, hR₂f, hR₂⟩ := hΨR T hl hm
  have hcomp : ∀ y, (R₂.trans R₁).toFun 1 y = R₁.toFun 1 (R₂.toFun 1 y) := fun _ => rfl
  refine ⟨R₂.trans R₁, fun t y => ?_, fun t y hy => ?_, fun r x hr hx => ?_,
    fun x => Φ t₀ (Ψ T x), fun r hr x hx => ?_, fun x hx hxK => ?_⟩
  · show ‖R₁.toFun t (R₂.toFun t y)‖ = _
    rw [hR₁n, hR₂n]
  · show R₁.toFun t (R₂.toFun t y) = y
    rw [hR₂f t y hy, hR₁f t y hy]
  · obtain ⟨⟨u, hu⟩, -⟩ := hR₂ r x hr hx
    obtain ⟨⟨u', hu'⟩, -⟩ := hR₁ r (Ψ u x) hr (hΨn u x hx).1
    rw [hcomp, hu, hu', smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    refine ⟨by rw [(hΦn u' _ (hΨn u x hx).1).2, (hΨn u x hx).2], fun hxe => ?_⟩
    have hmemΨ : Ψ u x ∈ e := mem_of_orbit he hopen
      (continuous_iff_continuousAt.2 fun t => (hΨ x t).continuousAt)
      (fun t => (hΨn t x hx).1) (fun t => by rw [(hΨn t x hx).2, hΨ0]) (by rwa [hΨ0]) u
    obtain ⟨t, -, ht⟩ := hcov _ hmemΨ
    rw [ht, ← flow_add hL hΦ0 hΦ]
    exact hmem _
  · have hr0 : 0 < r := hl.trans_le hr.1
    rw [hcomp, (hR₂ r x hr0 hx).2 hr, (hR₁ r _ hr0 (hΨn T x hx).1).2 hr, smul_smul,
      inv_mul_cancel₀ hr0.ne', one_smul]
  · obtain ⟨a, ha, hax⟩ := hpush x hx hxK
    show Φ t₀ (Ψ T x) ∉ K
    rw [hax]
    exact hεq a ha

end Canon
