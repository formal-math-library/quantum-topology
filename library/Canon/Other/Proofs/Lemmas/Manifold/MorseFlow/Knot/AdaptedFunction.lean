import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.AxisChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A Morse function with prescribed values on a knot

On a smoothly embedded circle `K` of a closed three-manifold some Morse function is
`1/2 - Re z / 4`; it has a minimum at `K 1` and a maximum at `K (-1)`, with Morse charts in which
the circle is the first axis, and no other critical point on the circle.

## Main results

* `exists_isMorseFunction_adapted`: this function.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

open MorseDynamics

/-- The change of the first coordinate from `a` to `sin (a / 2) / √2`. -/
def sineChart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  toFun y := (sin (y 0 / 2) / √2) • EuclideanSpace.single 0 1 + perp y
  invFun v := (2 * arcsin (√2 * v 0)) • EuclideanSpace.single 0 1 + perp v
  source := {y | y 0 ∈ Ioo (-π) π}
  target := {v | √2 * v 0 ∈ Ioo (-1 : ℝ) 1}
  map_source' y hy := by
    have h : √2 * (sin (y 0 / 2) / √2) = sin (y 0 / 2) := by field_simp
    show √2 * ((sin (y 0 / 2) / √2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + perp y :
      EuclideanSpace ℝ (Fin 3)) 0 ∈ Ioo (-1 : ℝ) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, perp_apply_zero, PiLp.single_apply,
      if_true, smul_eq_mul, mul_one, add_zero, h]
    constructor
    · rw [show (-1 : ℝ) = sin (-(π / 2)) by rw [sin_neg, sin_pi_div_two]]
      exact strictMonoOn_sin ⟨le_rfl, by linarith [pi_pos]⟩
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith [hy.1])
    · rw [← sin_pi_div_two]
      exact strictMonoOn_sin ⟨by linarith [hy.1], by linarith [hy.2]⟩
        ⟨by linarith [pi_pos], le_rfl⟩ (by linarith [hy.2])
  map_target' v hv := by
    have h1 := arcsin_mem_Icc (√2 * v 0)
    have h2 : arcsin (√2 * v 0) < π / 2 := arcsin_lt_pi_div_two.2 hv.2
    have h3 : -(π / 2) < arcsin (√2 * v 0) := neg_pi_div_two_lt_arcsin.2 hv.1
    show ((2 * arcsin (√2 * v 0)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + perp v :
      EuclideanSpace ℝ (Fin 3)) 0 ∈ Ioo (-π) π
    simp only [PiLp.add_apply, PiLp.smul_apply, perp_apply_zero, PiLp.single_apply,
      if_true, smul_eq_mul, mul_one, add_zero]
    constructor <;> linarith
  left_inv' y hy := by
    have h : √2 * (sin (y 0 / 2) / √2) = sin (y 0 / 2) := by field_simp
    have ha : arcsin (sin (y 0 / 2)) = y 0 / 2 :=
      arcsin_sin (by linarith [hy.1]) (by linarith [hy.2])
    ext l
    fin_cases l <;> simp [perp, h, ha]
    ring
  right_inv' v hv := by
    have h : sin (2 * arcsin (√2 * v 0) / 2) / √2 = v 0 := by
      rw [mul_div_cancel_left₀ _ two_ne_zero, sin_arcsin hv.1.le hv.2.le]
      field_simp
    rw [mul_div_cancel_left₀ _ two_ne_zero] at h
    ext l
    fin_cases l <;> simp [perp, h]
  open_source := isOpen_Ioo.preimage (by fun_prop)
  open_target := isOpen_Ioo.preimage (by fun_prop)
  continuousOn_toFun := by unfold perp; fun_prop
  continuousOn_invFun := by unfold perp; fun_prop

/-- The change of coordinates keeps the others. -/
theorem perp_sineChart (y : EuclideanSpace ℝ (Fin 3)) : perp (sineChart y) = perp y := by
  ext l
  fin_cases l <;> simp [sineChart, perp]

/-- It is smooth in both directions. -/
theorem sineChart_mem_maximalAtlas :
    sineChart ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) := by
  refine sineChart.mem_maximalAtlas_of_contMDiffOn ?_ fun v hv => ?_
  · exact (show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) =>
      (sin (y 0 / 2) / √2) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + perp y by
        unfold perp; fun_prop).contMDiff.contMDiffOn
  · refine ContDiffAt.contMDiffAt ?_ |>.contMDiffWithinAt
    show ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) =>
      (2 * arcsin (√2 * v 0)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + perp v) v
    have h : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => arcsin (√2 * v 0)) v :=
      (contDiffAt_arcsin (n := ∞) hv.1.ne' hv.2.ne).comp
        (f := fun v : EuclideanSpace ℝ (Fin 3) => √2 * v 0) v
        (by fun_prop)
    refine ((contDiffAt_const.mul h).smul contDiffAt_const).add ?_
    unfold perp
    fun_prop

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {f : N → ℝ} {p x : N} {i : ℕ}
  {φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}

/-- In a Morse chart only the centre is critical. -/
theorem IsMorseChart.eq_of_isCriticalPoint (h : IsMorseChart f p i φ) (hx : x ∈ φ.source)
    (hc : IsCriticalPoint (𝓡 n) f x) : x = p := by
  by_contra hne
  obtain ⟨V, -, hV⟩ := exists_chartField h.1
    (v := fun y => WithLp.toLp 2 fun l => morseSign i l * y l) (by fun_prop)
  have := h.fderiv_comp_symm_pos hx hne
  rw [← (hV x hx).2 f hc.1, show differential (𝓡 n) 𝓘(ℝ, ℝ) f x = 0 from hc.2] at this
  exact lt_irrefl (0 : ℝ) this

/-- Near a point which is not critical for a smooth function none is. -/
theorem eventually_not_isCriticalPoint_nhds (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (h : ¬ IsCriticalPoint (𝓡 n) f x) : ∀ᶠ y in 𝓝 x, ¬ IsCriticalPoint (𝓡 n) f y :=
  ((continuous_const.prodMk continuous_id).tendsto x).eventually
    (eventually_not_isCriticalPoint (F := fun _ : ℝ => f) (hf.comp contMDiff_snd)
      BoundarylessManifold.isInteriorPoint (p := 0) h)

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}

/-- The derivative of the height along a parametrised knot. -/
theorem differential_height_exp (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K)
    {g : M.carrier → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hgK : ∀ z, g (K z) = 1 / 2 - (z : ℂ).re / 4) (θ : ℝ) :
    differential (𝓡 3) 𝓘(ℝ, ℝ) g (K (Circle.exp θ))
      (differential (𝓡 1) (𝓡 3) K (Circle.exp θ)
        (differential 𝓘(ℝ) (𝓡 1) Circle.exp θ (1 : ℝ))) = sin θ / 4 := by
  have hexp : MDifferentiableAt 𝓘(ℝ) (𝓡 1) Circle.exp θ :=
    contMDiff_circleExp.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h1 : HasDerivAt (fun s => g (K (Circle.exp s))) (sin θ / 4) θ := by
    refine (((hasDerivAt_cos θ).div_const 4).const_sub (1 / 2)).congr_of_eventuallyEq
      (.of_forall fun s => ?_) |>.congr_deriv (by ring)
    rw [hgK, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have h2 := (hg.mdifferentiableAt (by simp) (x := K (Circle.exp θ))).hasMFDerivAt.comp θ
    ((hK.isImmersion.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp θ hexp.hasMFDerivAt)
  exact (DFunLike.congr_fun (hasMFDerivAt_unique h2 h1.hasFDerivAt.hasMFDerivAt) (1 : ℝ)).trans
    (one_smul ℝ _)

/-- At the ends of a diameter of a knot the height along it is quadratic in some axis chart. -/
theorem exists_endChart (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) {q : Circle}
    (hq : (q : ℂ).im = 0) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier, K q ∈ ψ.source ∧ ψ (K q) = 0 ∧
      (∀ x ∈ ψ.source, x ∈ range K ↔ perp (ψ x) = 0) ∧
      ∀ z, K z ∈ ψ.source → 1 / 2 - (z : ℂ).re / 4 =
        1 / 2 - (q : ℂ).re / 4 + (q : ℂ).re * ∑ l, ψ (K z) l ^ 2 := by
  obtain ⟨φ, hφ⟩ := exists_isAxisChart hK q
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ sineChart.source := by
    simpa [sineChart] using pi_pos
  refine ⟨φ.trans sineChart, ?_, ⟨hφ.mem_source, ?_⟩, ?_, fun x hx => ?_, fun z hz => ?_⟩
  · refine (φ.trans sineChart).mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact ((contMDiffOn_of_mem_maximalAtlas sineChart_mem_maximalAtlas).comp
        ((contMDiffOn_of_mem_maximalAtlas hφ.mem_atlas).mono inter_subset_left) fun x hx => hx.2)
    · exact ((contMDiffOn_symm_of_mem_maximalAtlas hφ.mem_atlas).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas sineChart_mem_maximalAtlas).mono inter_subset_left)
        fun x hx => hx.2)
  · show φ (K q) ∈ sineChart.source
    rw [hφ.map_center]
    exact h0
  · show sineChart (φ (K q)) = 0
    rw [hφ.map_center]
    ext l
    fin_cases l <;> simp [sineChart, perp]
  · show _ ↔ perp (sineChart (φ x)) = 0
    rw [perp_sineChart]
    exact hφ.mem_range_iff x hx.1
  · set a := angleChart q z 0
    have hzq : z = q * Circle.exp a := ((angleChart q).left_inv (hφ.mem_angle z hz.1)).symm
    have hre : (z : ℂ).re = (q : ℂ).re * cos a := by
      rw [hzq, Circle.coe_mul, Circle.coe_exp, Complex.mul_re, hq, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    have hval : (φ.trans sineChart) (K z) = EuclideanSpace.single 0 (sin (a / 2) / √2) := by
      show sineChart (φ (K z)) = _
      rw [hφ.apply_curve z hz.1]
      ext l
      fin_cases l <;> simp [sineChart, perp, a]
    rw [hval, hre, Fin.sum_univ_three]
    simp only [PiLp.single_apply, if_true, Fin.reduceEq, if_false]
    rw [div_pow, sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sin_sq_eq_half_sub,
      mul_div_cancel₀ a two_ne_zero]
    ring

/-- The height `1/2 - Re z / 4` on a knot extends to a Morse function with Morse charts at all
critical points, of which those on the knot are the two ends, with charts in which the knot is
the first axis. -/
theorem exists_isMorseFunction_adapted (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) :
    ∃ (f : M.carrier → ℝ) (ψ₀ ψ₁ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))),
      IsMorseFunction (𝓡 3) f ∧ IsMorseChart f (K 1) 0 ψ₀ ∧ IsMorseChart f (K (-1)) 3 ψ₁ ∧
      (∀ x ∈ ψ₀.source, x ∈ range K ↔ perp (ψ₀ x) = 0) ∧
      (∀ x ∈ ψ₁.source, x ∈ range K ↔ perp (ψ₁ x) = 0) ∧
      (∀ z, f (K z) = 1 / 2 - (z : ℂ).re / 4) ∧
      (∀ z, IsCriticalPoint (𝓡 3) f (K z) → z = 1 ∨ z = -1) ∧
      ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ i φ, IsMorseChart (n := 3) f p i φ := by
  classical
  obtain ⟨φ₀, ha₀, hs₀, hc₀, hax₀, hv₀⟩ := exists_endChart hK (q := 1) (by simp)
  obtain ⟨φ₁, ha₁, hs₁, hc₁, hax₁, hv₁⟩ := exists_endChart hK (q := -1) (by simp)
  simp only [Circle.coe_one, Complex.one_re] at hv₀
  simp only [Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re] at hv₁
  have hne : K 1 ≠ K (-1) := fun e => by
    have := congrArg (fun z : Circle => (z : ℂ).re) (hK.isEmbedding.injective e)
    norm_num at this
  obtain ⟨U₀, U₁, hU₀, hU₁, hKU₀, hKU₁, hdU⟩ := t2_separation hne
  set g₀ : M.carrier → ℝ := fun x => 1 / 4 + ∑ l, φ₀ x l ^ 2
  set g₁ : M.carrier → ℝ := fun x => 3 / 4 - ∑ l, φ₁ x l ^ 2
  have hg₀ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g₀ φ₀.source :=
    (show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => 1 / 4 + ∑ l, y l ^ 2 by
      fun_prop).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas ha₀)
  have hg₁ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g₁ φ₁.source :=
    (show ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => 3 / 4 - ∑ l, y l ^ 2 by
      fun_prop).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas ha₁)
  set W₀ := (φ₀.source ∩ g₀ ⁻¹' Ioo 0 1) ∩ U₀
  set W₁ := (φ₁.source ∩ g₁ ⁻¹' Ioo 0 1) ∩ U₁
  have hW₀ : IsOpen W₀ :=
    (hg₀.continuousOn.isOpen_inter_preimage φ₀.open_source isOpen_Ioo).inter hU₀
  have hW₁ : IsOpen W₁ :=
    (hg₁.continuousOn.isOpen_inter_preimage φ₁.open_source isOpen_Ioo).inter hU₁
  have hKW₀ : K 1 ∈ W₀ := ⟨⟨hs₀, by simp [g₀, hc₀]; norm_num⟩, hKU₀⟩
  have hKW₁ : K (-1) ∈ W₁ := ⟨⟨hs₁, by simp [g₁, hc₁]; norm_num⟩, hKU₁⟩
  obtain ⟨C₀, hC₀, hpC₀, hC₀W⟩ := exists_compact_subset hW₀ hKW₀
  obtain ⟨C₁, hC₁, hpC₁, hC₁W⟩ := exists_compact_subset hW₁ hKW₁
  have hd : Disjoint W₀ W₁ := hdU.mono inter_subset_right inter_subset_right
  set t : M.carrier → Set ℝ := fun x => {v | v ∈ Ioo (0 : ℝ) 1 ∧
    (∀ z, K z = x → v = 1 / 2 - (z : ℂ).re / 4) ∧ (x ∈ C₀ → v = g₀ x) ∧ (x ∈ C₁ → v = g₁ x)}
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab => by
    have key : ∀ c : ℝ, u = c → v = c → a • u + b • v = c := fun c e e' => by
      rw [e, e', ← add_smul, hab, one_smul]
    exact ⟨convex_Ioo (0 : ℝ) 1 hu.1 hv.1 ha hb hab,
      fun z hz => key _ (hu.2.1 z hz) (hv.2.1 z hz),
      fun h => key _ (hu.2.2.1 h) (hv.2.2.1 h), fun h => key _ (hu.2.2.2 h) (hv.2.2.2 h)⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 3) ht
    fun x₀ => by
    by_cases h₀ : x₀ ∈ C₀
    · refine ⟨W₀, hW₀.mem_nhds (hC₀W h₀), g₀, hg₀.mono fun y hy => hy.1.1, fun y hy =>
        ⟨hy.1.2, fun z hz => ?_, fun _ => rfl, fun h => (hd.le_bot ⟨hy, hC₁W h⟩).elim⟩⟩
      subst hz
      rw [hv₀ z hy.1.1]
      ring
    by_cases h₁ : x₀ ∈ C₁
    · refine ⟨W₁, hW₁.mem_nhds (hC₁W h₁), g₁, hg₁.mono fun y hy => hy.1.1, fun y hy =>
        ⟨hy.1.2, fun z hz => ?_, fun h => (hd.le_bot ⟨hC₀W h, hy⟩).elim, fun _ => rfl⟩⟩
      subst hz
      rw [hv₁ z hy.1.1]
      ring
    have hO : IsOpen (C₀ ∪ C₁)ᶜ := (hC₀.union hC₁).isClosed.isOpen_compl
    by_cases hx : x₀ ∈ range K
    · obtain ⟨q, rfl⟩ := hx
      obtain ⟨φ, hφ⟩ := exists_isAxisChart hK q
      refine ⟨φ.source ∩ (C₀ ∪ C₁)ᶜ, (φ.open_source.inter hO).mem_nhds
        ⟨hφ.mem_source, by simp [h₀, h₁]⟩,
        fun y => 1 / 2 - ((q * Circle.exp (φ y 0) : Circle) : ℂ).re / 4, ?_, fun y hy =>
        ⟨?_, fun z hz => ?_, fun h => absurd (Or.inl h) hy.2, fun h => absurd (Or.inr h) hy.2⟩⟩
      · refine ((show ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
          1 / 2 - ((q : ℂ) * Complex.exp (v 0 * Complex.I)).re / 4 by
          exact contDiff_const.sub ((Complex.reCLM.contDiff.comp
            (contDiff_const.mul (Complex.contDiff_exp.comp
              ((Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞
                fun v : EuclideanSpace ℝ (Fin 3) =>
                  v 0)).mul contDiff_const)))).div_const 4)).contMDiff.comp_contMDiffOn
          ((contMDiffOn_of_mem_maximalAtlas hφ.mem_atlas).mono inter_subset_left)).congr
          fun y _ => by simp [Circle.coe_exp]
      · have := Complex.abs_re_le_norm ((q * Circle.exp (φ y 0) : Circle) : ℂ)
        rw [Circle.norm_coe, abs_le] at this
        constructor <;> linarith
      · subst hz
        show 1 / 2 - ((q * Circle.exp (φ (K z) 0) : Circle) : ℂ).re / 4 = _
        rw [hφ.apply_curve z hy.1, PiLp.single_apply, if_pos rfl]
        have hz : q * Circle.exp (angleChart q z 0) = z :=
          (angleChart q).left_inv (hφ.mem_angle z hy.1)
        rw [hz]
    · exact ⟨(range K)ᶜ ∩ (C₀ ∪ C₁)ᶜ, (((isCompact_range
        hK.isEmbedding.continuous).isClosed.isOpen_compl).inter hO).mem_nhds
        ⟨hx, by simp [h₀, h₁]⟩, fun _ => 1 / 2, contMDiffOn_const, fun y hy =>
        ⟨by norm_num, fun z hz => absurd ⟨z, hz⟩ hy.1, fun h => absurd (Or.inl h) hy.2,
          fun h => absurd (Or.inr h) hy.2⟩⟩
  have hgK : ∀ z, g (K z) = 1 / 2 - (z : ℂ).re / 4 := fun z => (hg (K z)).2.1 z rfl
  have hMC₀ : IsMorseChart g (K 1) 0 (φ₀.restr (interior C₀)) := by
    refine ⟨restr_mem_maximalAtlas' ha₀ isOpen_interior, by simp [hs₀, hpC₀], hc₀, fun x hx => ?_⟩
    rw [φ₀.restr_source' _ isOpen_interior] at hx
    rw [(hg x).2.2.1 (interior_subset hx.2), hgK]
    simp [g₀, morseSign]
    norm_num
  have hMC₁ : IsMorseChart g (K (-1)) 3 (φ₁.restr (interior C₁)) := by
    refine ⟨restr_mem_maximalAtlas' ha₁ isOpen_interior, by simp [hs₁, hpC₁], hc₁, fun x hx => ?_⟩
    rw [φ₁.restr_source' _ isOpen_interior] at hx
    rw [(hg x).2.2.2 (interior_subset hx.2), hgK]
    simp [g₁, morseSign, Fin.sum_univ_three]
    ring
  have hcK : ∀ z, IsCriticalPoint (𝓡 3) g (K z) → z = 1 ∨ z = -1 := by
    intro z hz
    set θ := Complex.arg z
    have hθ : Circle.exp θ = z := Circle.exp_arg z
    have hsin : sin θ = 0 := by
      have := differential_height_exp hK g.contMDiff hgK θ
      rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) g (K (Circle.exp θ)) = 0 from hθ.symm ▸ hz.2] at this
      have h4 : (0 : ℝ) = sin θ / 4 := this
      linarith
    have him : (z : ℂ).im = 0 := by
      rw [← hθ, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hsin]
    exact circle_eq_one_or_eq_neg_one_of_im_eq_zero him
  obtain ⟨D₀, hD₀, hpD₀, hD₀C⟩ := exists_compact_subset isOpen_interior hpC₀
  obtain ⟨D₁, hD₁, hpD₁, hD₁C⟩ := exists_compact_subset isOpen_interior hpC₁
  set C := range K ∪ D₀ ∪ D₁
  have hCc : IsClosed C :=
    (((isCompact_range hK.isEmbedding.continuous).union hD₀).union hD₁).isClosed
  have hnear : ∀ x ∈ C, ∀ᶠ y in 𝓝 x,
      IsCriticalPoint (𝓡 3) g y → IsNondegenerateCriticalPoint (𝓡 3) g y := by
    have hchart : ∀ {x p i} {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))},
        IsMorseChart g p i φ → x ∈ φ.source → ∀ᶠ y in 𝓝 x,
          IsCriticalPoint (𝓡 3) g y → IsNondegenerateCriticalPoint (𝓡 3) g y := by
      intro x p i φ hφ hx
      filter_upwards [φ.open_source.mem_nhds hx] with y hy hc
      rw [hφ.eq_of_isCriticalPoint hy hc]
      exact hφ.isNondegenerateCriticalPoint (g.contMDiff.contMDiffAt.of_le
        (WithTop.coe_le_coe.2 le_top))
    have h₀ : ∀ x ∈ D₀, x ∈ (φ₀.restr (interior C₀)).source := fun x hx => by
      rw [φ₀.restr_source' _ isOpen_interior]
      exact ⟨(hC₀W (interior_subset (hD₀C hx))).1.1, hD₀C hx⟩
    have h₁ : ∀ x ∈ D₁, x ∈ (φ₁.restr (interior C₁)).source := fun x hx => by
      rw [φ₁.restr_source' _ isOpen_interior]
      exact ⟨(hC₁W (interior_subset (hD₁C hx))).1.1, hD₁C hx⟩
    rintro x ((⟨z, rfl⟩ | hx) | hx)
    · by_cases hz : IsCriticalPoint (𝓡 3) g (K z)
      · rcases hcK z hz with rfl | rfl
        exacts [hchart hMC₀ (h₀ _ (interior_subset hpD₀)),
          hchart hMC₁ (h₁ _ (interior_subset hpD₁))]
      · exact (eventually_not_isCriticalPoint_nhds g.contMDiff hz).mono fun y hy h => absurd h hy
    · exact hchart hMC₀ (h₀ x hx)
    · exact hchart hMC₁ (h₁ x hx)
  obtain ⟨f₁, hf₁, -, hf₁g⟩ := exists_isMorseFunction_eq_near g.contMDiff hCc
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) hnear fun x _ => (hg x).1
  obtain ⟨f, hf, hfC, -, hiff, hcharts⟩ := exists_isMorseFunction_forall_isMorseChart hf₁ hCc
  have hend : ∀ {p D i} {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))},
      IsMorseChart g p i φ → p ∈ interior D → D ⊆ C →
        IsMorseChart f p i (φ.restr (interior D)) := fun hφ hp hD =>
    hφ.restr isOpen_interior hp fun x hx =>
      (hfC (hD (interior_subset hx))).trans (hf₁g x (hD (interior_subset hx))).eq_of_nhds
  have hf₀ := hend hMC₀ hpD₀ (subset_union_right.trans subset_union_left)
  have hf₁' := hend hMC₁ hpD₁ subset_union_right
  have hcrit : ∀ z, IsCriticalPoint (𝓡 3) f (K z) → z = 1 ∨ z = -1 := fun z hz =>
    hcK z ((isCriticalPoint_iff_of_eventuallyEq (hf₁g _ (.inl (.inl ⟨z, rfl⟩)))).1
      ((hiff _).1 hz))
  refine ⟨f, _, _, hf, hf₀, hf₁', fun x hx => ?_, fun x hx => ?_, fun z => ?_, hcrit,
    fun p hp => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_interior, φ₀.restr_source' _ isOpen_interior]
      at hx
    exact hax₀ x hx.1.1
  · rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_interior, φ₁.restr_source' _ isOpen_interior]
      at hx
    exact hax₁ x hx.1.1
  · rw [hfC (.inl (.inl ⟨z, rfl⟩)), (hf₁g _ (.inl (.inl ⟨z, rfl⟩))).eq_of_nhds, hgK]
  · by_cases hpC : p ∈ C
    · rcases hpC with (⟨z, rfl⟩ | hp') | hp'
      · rcases hcrit z hp with rfl | rfl
        exacts [⟨_, _, hf₀⟩, ⟨_, _, hf₁'⟩]
      all_goals
        have hg' : IsCriticalPoint (𝓡 3) g p :=
          (isCriticalPoint_iff_of_eventuallyEq (hf₁g _ (by simp [C, hp']))).1 ((hiff _).1 hp)
      · obtain rfl : p = K 1 := hMC₀.eq_of_isCriticalPoint (by
          rw [φ₀.restr_source' _ isOpen_interior]
          exact ⟨(hC₀W (interior_subset (hD₀C hp'))).1.1, hD₀C hp'⟩) hg'
        exact ⟨_, _, hf₀⟩
      · obtain rfl : p = K (-1) := hMC₁.eq_of_isCriticalPoint (by
          rw [φ₁.restr_source' _ isOpen_interior]
          exact ⟨(hC₁W (interior_subset (hD₁C hp'))).1.1, hD₁C hp'⟩) hg'
        exact ⟨_, _, hf₁'⟩
    · exact hcharts p ((hiff p).1 hp) hpC

end Canon

end
