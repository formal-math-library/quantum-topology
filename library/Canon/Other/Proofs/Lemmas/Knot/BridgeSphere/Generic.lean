import Canon.Other.Proofs.Lemmas.Analysis.PeaksStability
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SphereCritical
import Canon.Other.Proofs.Lemmas.Manifold.GenericHeight

/-!
# Generic positions

A translation after a position adds to the height a linear function of the placed point. So for
almost every small translation the height is Morse on the sphere, its critical values and the
heights of the punctures are distinct, and neither the maxima on the knot nor the critical points
on the sphere become more numerous.

## Main definitions

* `Canon.BridgeSphere.shifted`: a position followed by a translation.

## Main statements

* `Canon.BridgeSphere.exists_isPosition`: a sphere sum has a position with as many maxima as its
  bridge number.
* `Canon.BridgeSphere.exists_isPosition_of_pre`: a position up to perturbation gives a position.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function MeasureTheory Canon.GenericHeight

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A position followed by the translation by half of `b`. -/
def shifted (φ : AmbientIsotopy) (b : E) : AmbientIsotopy :=
  φ.trans (CapMoves.translate ((1 / 2 : ℝ) • b))

variable {M : Knot} {φ : AmbientIsotopy}

lemma toFun_shifted (φ : AmbientIsotopy) (b x : E) :
    (shifted φ b).toFun 1 x = φ.toFun 1 x + (1 / 2 : ℝ) • b :=
  CapMoves.translate_apply _ _

/-- A translation adds to the height a linear function of the placed point and a constant. -/
lemma radialHeight_shifted (φ : AmbientIsotopy) (b x : E) :
    radialHeight (shifted φ b) x =
      height (radialHeight φ) (φ.toFun 1) b x + ‖(1 / 2 : ℝ) • b‖ ^ 2 := by
  simp only [radialHeight, toFun_shifted, height, norm_add_sq_real, real_inner_smul_right,
    real_inner_comm b]
  ring

lemma radialHeight_shifted_zero (φ : AmbientIsotopy) :
    radialHeight (shifted φ 0) = radialHeight φ :=
  funext fun x => by simp [radialHeight, toFun_shifted]

lemma injective_fderiv_toFun (φ : AmbientIsotopy) (x : E) :
    Injective (fderiv ℝ (φ.toFun 1) x) := by
  have h := fderiv_comp x ((φ.smooth_inv_at 1).differentiable (by simp) _)
    ((φ.smooth_at 1).differentiable (by simp) x)
  rw [show φ.invFun 1 ∘ φ.toFun 1 = id from funext (φ.left_inv 1), fderiv_id] at h
  exact fun v w e => by
    have hv := DFunLike.congr_fun h v
    have hw := DFunLike.congr_fun h w
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hv hw
    rw [hv, hw, e]

/-- The differential of the height of a shifted position. -/
lemma fderiv_radialHeight_shifted (φ : AmbientIsotopy) (b x v : E) :
    fderiv ℝ (radialHeight (shifted φ b)) x v =
      fderiv ℝ (radialHeight φ) x v + ⟪b, fderiv ℝ (φ.toFun 1) x v⟫ := by
  have h := (hasFDerivAt_height ((contDiff_radialHeight φ).differentiable (by simp) x)
    ((φ.smooth_at 1).differentiable (by simp) x) b).add_const (‖(1 / 2 : ℝ) • b‖ ^ 2)
  rw [funext (radialHeight_shifted φ b), h.fderiv]
  simp [diff, pairing_apply]

/-! ### On the sphere -/

/-- The placed point in a chart of the sphere. -/
def chartPlace (φ : AmbientIsotopy) (s : Bool) (y : ℝ × ℝ) : E := φ.toFun 1 (sphereChart s y)

lemma contDiff_chartPlace (φ : AmbientIsotopy) (s : Bool) : ContDiff ℝ ∞ (chartPlace φ s) :=
  (φ.smooth_at 1).comp (contDiff_sphereChart s)

lemma injective_fderiv_chartPlace (φ : AmbientIsotopy) (s : Bool) (y : ℝ × ℝ) :
    Injective (fderiv ℝ (chartPlace φ s) y) := by
  rw [show chartPlace φ s = φ.toFun 1 ∘ sphereChart s from rfl,
    fderiv_comp y ((φ.smooth_at 1).differentiable (by simp) _)
      ((contDiff_sphereChart s).differentiable (by simp) y)]
  exact (injective_fderiv_toFun φ _).comp (injective_fderiv_sphereChart s y)

/-- The differential of the height of a shifted position in a chart. -/
lemma fderiv_shifted_chart (φ : AmbientIsotopy) (b : E) (s : Bool) :
    fderiv ℝ (radialHeight (shifted φ b) ∘ sphereChart s) =
      diff (radialHeight φ ∘ sphereChart s) (chartPlace φ s) b := funext fun y => by
  have e : radialHeight (shifted φ b) ∘ sphereChart s = fun z =>
      height (radialHeight φ ∘ sphereChart s) (chartPlace φ s) b z + ‖(1 / 2 : ℝ) • b‖ ^ 2 :=
    funext fun z => radialHeight_shifted φ b _
  rw [e]
  exact ((hasFDerivAt_height
    (((contDiff_radialHeight φ).comp (contDiff_sphereChart s)).differentiable (by simp) y)
    ((contDiff_chartPlace φ s).differentiable (by simp) y) b).add_const _).fderiv

/-- Near an old critical point there is at most one new one. -/
lemma exists_isOpen_subsingleton_critical (hS : IsSphereMorse (radialHeight φ)) {x : E}
    (hx : x ∈ sphereCritical (radialHeight φ)) :
    ∃ N : Set E, IsOpen N ∧ x ∈ N ∧
      ∀ᶠ b in 𝓝 0, (sphereCritical (radialHeight (shifted φ b)) ∩ N).Subsingleton := by
  obtain ⟨s, y₀, hy₀, rfl⟩ := mem_iUnion.1 hx
  have hU : ContDiffOn ℝ 2 (radialHeight φ ∘ sphereChart s) univ :=
    (((contDiff_radialHeight φ).comp (contDiff_sphereChart s)).of_le (by norm_cast)).contDiffOn
  have hW : ContDiffOn ℝ 2 (chartPlace φ s) univ :=
    ((contDiff_chartPlace φ s).of_le (by norm_cast)).contDiffOn
  have hd : diff (radialHeight φ ∘ sphereChart s) (chartPlace φ s) 0 =
      fderiv ℝ (radialHeight φ ∘ sphereChart s) := by
    rw [← fderiv_shifted_chart, radialHeight_shifted_zero]
  obtain ⟨Ω, V, p, hΩ, hyΩ, hV, h0V, -, -, huniq⟩ :=
    exists_branch isOpen_univ hU hW (mem_univ y₀) (injective_fderiv_chartPlace φ s y₀)
      (by rw [hd]; exact hy₀) (by
        rw [hd]
        refine (injective_iff_map_eq_zero _).2 fun u hu => hS s y₀ hy₀ u fun v => ?_
        rw [hu]
        rfl)
  set A : Set E := {z | 1 + (if s then -1 else 1) * z 2 ≠ 0}
  have hAo : IsOpen A := isOpen_ne_fun (by fun_prop) continuous_const
  have hc : ContinuousOn (sphereChartInv s) A := by
    have hk : ∀ k, Continuous fun z : E => z k := fun k => by fun_prop
    exact (((continuous_const.add (continuous_const.mul (hk 2))).continuousOn.inv₀
      fun _ hz => hz).mul (hk 0).continuousOn).prodMk
      (((continuous_const.add (continuous_const.mul (hk 2))).continuousOn.inv₀
        fun _ hz => hz).mul (hk 1).continuousOn)
  refine ⟨A ∩ sphereChartInv s ⁻¹' Ω, hc.isOpen_inter_preimage hAo hΩ, ⟨?_, ?_⟩, ?_⟩
  · show 1 + (if s then -1 else 1) * sphereChart s y₀ 2 ≠ 0
    rw [sphereChart_den]
    positivity
  · rwa [mem_preimage, sphereChartInv_sphereChart]
  filter_upwards [hV.mem_nhds h0V] with b hb
  have hval : ∀ z ∈ sphereCritical (radialHeight (shifted φ b)) ∩ (A ∩ sphereChartInv s ⁻¹' Ω),
      sphereChart s (p b) = z := by
    rintro z ⟨hz, hzA, hzΩ⟩
    have hzn := norm_of_mem_sphereCritical hz
    rw [huniq b hb _ hzΩ ?_, sphereChart_sphereChartInv s hzn hzA]
    rw [← fderiv_shifted_chart,
      fderiv_comp_sphereChart_eq_zero_iff_mem
        ((contDiff_radialHeight _).differentiable (by simp)),
      sphereChart_sphereChartInv s hzn hzA]
    exact hz
  exact fun z hz z' hz' => (hval z hz).symm.trans (hval z' hz')

/-- New critical points are near old ones. -/
lemma eventually_critical_subset (φ : AmbientIsotopy) {W : Set E} (hW : IsOpen W)
    (hsub : sphereCritical (radialHeight φ) ⊆ W) :
    ∀ᶠ b in 𝓝 0, sphereCritical (radialHeight (shifted φ b)) ⊆ W := by
  have hg := fun b => (contDiff_radialHeight (shifted φ b)).differentiable (by simp)
  have h : ∀ᶠ b in 𝓝 0, ∀ x ∈ Metric.sphere (0 : E) 1,
      x ∈ sphereCritical (radialHeight (shifted φ b)) → x ∈ W := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun x hx => ?_
    by_cases hc : x ∈ sphereCritical (radialHeight φ)
    · exact (continuous_snd.continuousAt.eventually_mem (hW.mem_nhds (hsub hc))).mono
        fun _ h _ => h
    obtain ⟨v, hxv, hv⟩ : ∃ v, ⟪x, v⟫ = 0 ∧ fderiv ℝ (radialHeight φ) x v ≠ 0 := by
      by_contra! hcon
      exact hc ((mem_sphereCritical_iff ((contDiff_radialHeight φ).differentiable (by simp))).2
        ⟨mem_sphere_zero_iff_norm.1 hx, hcon⟩)
    have hz : Continuous fun z : E × E => v - ⟪z.2, v⟫ • z.2 := by fun_prop
    have hh : Continuous fun z : E × E =>
        fderiv ℝ (radialHeight φ) z.2 (v - ⟪z.2, v⟫ • z.2) +
          ⟪z.1, fderiv ℝ (φ.toFun 1) z.2 (v - ⟪z.2, v⟫ • z.2)⟫ :=
      ((((contDiff_radialHeight φ).continuous_fderiv (by simp)).comp continuous_snd).clm_apply
        hz).add (continuous_fst.inner
          ((((φ.smooth_at 1).continuous_fderiv (by simp)).comp continuous_snd).clm_apply hz))
    refine (hh.continuousAt.eventually_ne (y := (0 : ℝ)) (x := ((0 : E), x))
      (by simpa [hxv] using hv)).mono fun z hne hzc => absurd ?_ hne
    obtain ⟨hn, hall⟩ := (mem_sphereCritical_iff (hg z.1)).1 hzc
    rw [← fderiv_radialHeight_shifted]
    refine hall _ ?_
    simp [inner_sub_right, real_inner_smul_right, hn]
  filter_upwards [h] with b hb x hx
  exact hb x (mem_sphere_zero_iff_norm.2 (norm_of_mem_sphereCritical hx)) hx

/-- After a small shift there are no more critical points on the sphere. -/
theorem eventually_ncard_sphereCritical_le (hS : IsSphereMorse (radialHeight φ)) :
    ∀ᶠ b in 𝓝 0, (sphereCritical (radialHeight (shifted φ b))).ncard ≤
      (sphereCritical (radialHeight φ)).ncard := by
  have hfin := hS.finite_sphereCritical (contDiff_radialHeight φ)
  choose N hN hxN hsub using fun x : sphereCritical (radialHeight φ) =>
    exists_isOpen_subsingleton_critical hS x.2
  have := hfin.to_subtype
  filter_upwards [eventually_critical_subset φ (isOpen_iUnion hN)
      fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxN _⟩, eventually_all.2 hsub] with b hb hbs
  choose T hT using fun x : sphereCritical (radialHeight (shifted φ b)) => mem_iUnion.1 (hb x.2)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective T fun x x' e =>
    Subtype.ext (hbs (T x') ⟨x.2, e ▸ hT x⟩ ⟨x'.2, hT x'⟩)

/-! ### Along the knot -/

/-- The derivative of the height of a shifted position along the knot. -/
lemma hasDerivAt_shifted_curve (φ : AmbientIsotopy) (M : Knot) (b : E) (t : ℝ) :
    HasDerivAt (fun u => radialHeight (shifted φ b) (M.curve u))
      (deriv (fun u => radialHeight φ (M.curve u)) t +
        ⟪b, deriv (fun u => φ.toFun 1 (M.curve u)) t⟫) t := by
  have hf : ContDiff ℝ ∞ fun u => radialHeight φ (M.curve u) :=
    (contDiff_radialHeight φ).comp M.contDiff_curve
  have hγ : ContDiff ℝ ∞ fun u => φ.toFun 1 (M.curve u) := (φ.smooth_at 1).comp M.contDiff_curve
  have h := ((hf.differentiable (by simp) t).hasDerivAt.fun_add
    ((innerSL ℝ b).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt)).add_const (‖(1 / 2 : ℝ) • b‖ ^ 2)
  exact h.congr_of_eventuallyEq
    (Eventually.of_forall fun u => radialHeight_shifted φ b (M.curve u))

/-- After a small shift the knot is still Morse with no more maxima. -/
lemma eventually_maxima_le (hK : (M.move φ).IsRadialMorse) :
    ∀ᶠ b in 𝓝 0, HasSimpleCriticalPoints (fun t => radialHeight (shifted φ b) (M.curve t)) ∧
      maxima (shifted φ b) M ≤ maxima φ M := by
  have hf : ContDiff ℝ ∞ fun u => radialHeight φ (M.curve u) :=
    (contDiff_radialHeight φ).comp M.contDiff_curve
  have hγ : ContDiff ℝ ∞ fun u => φ.toFun 1 (M.curve u) := (φ.smooth_at 1).comp M.contDiff_curve
  obtain ⟨-, hf1⟩ := contDiff_infty_iff_deriv.1 hf
  obtain ⟨-, hγ1⟩ := contDiff_infty_iff_deriv.1 hγ
  obtain ⟨hf1d, hf2⟩ := contDiff_infty_iff_deriv.1 hf1
  obtain ⟨hγ1d, hγ2⟩ := contDiff_infty_iff_deriv.1 hγ1
  have e1 : ∀ b, deriv (fun u => radialHeight (shifted φ b) (M.curve u)) = fun t =>
      deriv (fun u => radialHeight φ (M.curve u)) t +
        innerSL ℝ b (deriv (fun u => φ.toFun 1 (M.curve u)) t) :=
    fun b => funext fun t => (hasDerivAt_shifted_curve φ M b t).deriv
  have e2 : ∀ b t, deriv (deriv fun u => radialHeight (shifted φ b) (M.curve u)) t =
      deriv (deriv fun u => radialHeight φ (M.curve u)) t +
        ⟪b, deriv (deriv fun u => φ.toFun 1 (M.curve u)) t⟫ := fun b t => by
    rw [e1]
    exact ((hf1d t).hasDerivAt.fun_add ((innerSL ℝ b).hasFDerivAt.comp_hasDerivAt t
      (hγ1d t).hasDerivAt)).deriv
  have h := HasSimpleCriticalPoints.eventually_simple_and_ncard_peaks_le
    (F := fun b t => radialHeight (shifted φ b) (M.curve t)) (b₀ := (0 : E))
    (fun b => (contDiff_radialHeight _).comp M.contDiff_curve)
    (fun b t => congrArg (radialHeight (shifted φ b)) (M.periodic_curve t))
    (by
      simp only [e1, innerSL_apply_apply]
      exact (hf1.continuous.comp continuous_snd).add
        (continuous_fst.inner (hγ1.continuous.comp continuous_snd)))
    (by
      simp only [e2]
      exact (hf2.continuous.comp continuous_snd).add
        (continuous_fst.inner (hγ2.continuous.comp continuous_snd)))
    (by simpa only [radialHeight_shifted_zero, radialHeight_curve] using hK.simple)
  simpa only [maxima, radialHeight_shifted_zero] using h

/-! ### The values to avoid -/

/-- An affine hyperplane is a null set. -/
lemma null_hyperplane {a : ℝ} {w : E} (hw : w ≠ 0) : volume {b : E | a + ⟪b, w⟫ = 0} = 0 := by
  rcases eq_empty_or_nonempty {b : E | a + ⟪b, w⟫ = 0} with h | ⟨b₀, hb₀⟩
  · rw [h, measure_empty]
  refine measure_mono_null (t := (fun b => b + -b₀) ⁻¹' ((innerSL ℝ w).toLinearMap.ker : Set E))
    (fun b hb => ?_) ?_
  · simp only [mem_ofPred_eq] at hb hb₀
    simp only [mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply, inner_add_right, inner_neg_right, real_inner_comm b, real_inner_comm b₀]
    linarith
  · rw [measure_preimage_add_right]
    refine Measure.addHaar_submodule _ _ fun h => hw ?_
    have hw' : w ∈ (innerSL ℝ w).toLinearMap.ker := h ▸ Submodule.mem_top
    simpa using hw'

/-- The punctures of a sphere sum are countably many parameters. -/
lemma IsSphereSum.countable_punctures {M₁ M₂ : Knot} (h : IsSphereSum M₁ M₂ M) :
    {t | ‖M.curve t‖ = 1}.Countable := by
  obtain ⟨P, hP, hb, hM⟩ := h
  have hfin : {s ∈ Ico (0 : ℝ) 1 | P.curve s 0 = 0}.Finite :=
    finite_of_ncard_ne_zero (by rw [(Knot.isPlaneSum_iff.1 hP).1]; norm_num)
  refine (countable_iUnion fun k : ℤ => (hfin.image fun s : ℝ => s + k).countable).mono
    fun t ht => ?_
  simp only [mem_ofPred_eq, norm_eq_one_iff hb hM] at ht
  refine mem_iUnion.2 ⟨⌊t⌋, Int.fract t, ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩,
    Int.fract_add_floor t⟩
  have e : P.curve (Int.fract t) = P.curve t := by
    have := P.periodic_curve.int_mul ⌊t⌋ (Int.fract t)
    rw [mul_one, Int.fract_add_floor] at this
    exact this.symm
  rw [e, ht]

/-- The shifts after which some condition on positions fails. -/
def badShifts (M : Knot) (φ : AmbientIsotopy) : Set E :=
  {b | ¬ ((∀ x, ‖x‖ = 1 → (shifted φ b).toFun 1 x ≠ 0) ∧
    (∀ t, (shifted φ b).toFun 1 (M.curve t) ≠ 0) ∧
    IsSphereMorse (radialHeight (shifted φ b)) ∧
    InjOn (radialHeight (shifted φ b)) (sphereCritical (radialHeight (shifted φ b))) ∧
    (∀ t, ‖M.curve t‖ = 1 → deriv (fun u => radialHeight (shifted φ b) (M.curve u)) t ≠ 0) ∧
    (∀ t, ‖M.curve t‖ = 1 → ∀ x ∈ sphereCritical (radialHeight (shifted φ b)),
      radialHeight (shifted φ b) x ≠ radialHeight (shifted φ b) (M.curve t)) ∧
    InjOn (radialHeight (shifted φ b)) {x ∈ range M.curve | ‖x‖ = 1})}

/-- With countably many punctures almost every shift is good. -/
theorem null_badShifts (hpun : {t | ‖M.curve t‖ = 1}.Countable) (φ : AmbientIsotopy) :
    volume (badShifts M φ) = 0 := by
  have hU : ∀ s, ContDiffOn ℝ 2 (radialHeight φ ∘ sphereChart s) univ := fun s =>
    (((contDiff_radialHeight φ).comp (contDiff_sphereChart s)).of_le (by norm_cast)).contDiffOn
  have hW : ∀ s, ContDiffOn ℝ 2 (chartPlace φ s) univ := fun s =>
    ((contDiff_chartPlace φ s).of_le (by norm_cast)).contDiffOn
  have hi : ∀ s, ∀ y ∈ (univ : Set (ℝ × ℝ)), Injective (fderiv ℝ (chartPlace φ s) y) :=
    fun s y _ => injective_fderiv_chartPlace φ s y
  set γ : ℝ → E := fun u => φ.toFun 1 (M.curve u)
  have hγ : ∀ t, deriv γ t ≠ 0 := fun t => by
    rw [show deriv γ t = fderiv ℝ (φ.toFun 1) (M.curve t) (deriv M.curve t) from
      fderiv_comp_deriv t ((φ.smooth_at 1).differentiable (by simp) _)
        (M.contDiff_curve.differentiable (by simp) t)]
    exact fun h => M.deriv_curve_ne_zero t
      ((injective_iff_map_eq_zero _).1 (injective_fderiv_toFun φ _) _ h)
  set Deg : Set E := ⋃ s : Bool, {b | ∃ y ∈ (univ : Set (ℝ × ℝ)),
    diff (radialHeight φ ∘ sphereChart s) (chartPlace φ s) b y = 0 ∧
      ¬ Injective (fderiv ℝ (diff (radialHeight φ ∘ sphereChart s) (chartPlace φ s) b) y)}
  set Zero : Set E :=
    (⋃ s : Bool, (fun y => (-2 : ℝ) • chartPlace φ s y) '' univ) ∪
      (fun t => (-2 : ℝ) • γ t) '' univ
  set Crit : Set E := ⋃ s : Bool, ⋃ s' : Bool, {b | ∃ y ∈ (univ : Set (ℝ × ℝ)),
    ∃ y' ∈ (univ : Set (ℝ × ℝ)), chartPlace φ s y ≠ chartPlace φ s' y' ∧
    diff (radialHeight φ ∘ sphereChart s) (chartPlace φ s) b y = 0 ∧
    Injective (fderiv ℝ (diff (radialHeight φ ∘ sphereChart s) (chartPlace φ s) b) y) ∧
    diff (radialHeight φ ∘ sphereChart s') (chartPlace φ s') b y' = 0 ∧
    Injective (fderiv ℝ (diff (radialHeight φ ∘ sphereChart s') (chartPlace φ s') b) y') ∧
    height (radialHeight φ ∘ sphereChart s) (chartPlace φ s) b y =
      height (radialHeight φ ∘ sphereChart s') (chartPlace φ s') b y'}
  set Tan : Set E := ⋃ t ∈ {t | ‖M.curve t‖ = 1},
    {b | deriv (fun u => radialHeight φ (M.curve u)) t + ⟪b, deriv γ t⟫ = 0}
  set Reg : Set E := ⋃ t ∈ {t | ‖M.curve t‖ = 1}, ⋃ s : Bool,
    {b | fderiv ℝ (radialHeight φ ∘ sphereChart s) (sphereChartInv s (M.curve t)) (1, 0) +
      ⟪b, fderiv ℝ (chartPlace φ s) (sphereChartInv s (M.curve t)) (1, 0)⟫ = 0} ∪
    {b | ∃ y ∈ (univ : Set (ℝ × ℝ)), ∃ y' ∈ (univ : Set (Fin 0 → ℝ)),
      chartPlace φ s y ≠ (fun _ : Fin 0 → ℝ => γ t) y' ∧
      diff (radialHeight φ ∘ sphereChart s) (chartPlace φ s) b y = 0 ∧
      Injective (fderiv ℝ (diff (radialHeight φ ∘ sphereChart s) (chartPlace φ s) b) y) ∧
      diff (fun _ => radialHeight φ (M.curve t)) (fun _ : Fin 0 → ℝ => γ t) b y' = 0 ∧
      Injective (fderiv ℝ (diff (fun _ => radialHeight φ (M.curve t))
        (fun _ : Fin 0 → ℝ => γ t) b) y') ∧
      height (radialHeight φ ∘ sphereChart s) (chartPlace φ s) b y =
        height (fun _ => radialHeight φ (M.curve t)) (fun _ : Fin 0 → ℝ => γ t) b y'}
  set Pun : Set E := ⋃ t ∈ {t | ‖M.curve t‖ = 1}, ⋃ t' ∈ {t | ‖M.curve t‖ = 1},
    {b | γ t - γ t' ≠ 0 ∧
      (radialHeight φ (M.curve t) - radialHeight φ (M.curve t')) + ⟪b, γ t - γ t'⟫ = 0}
  refine measure_mono_null (t := Deg ∪ Zero ∪ Crit ∪ Tan ∪ Reg ∪ Pun) (fun b hb => ?_) ?_
  · by_contra hn
    simp only [mem_union, not_or] at hn
    obtain ⟨⟨⟨⟨⟨hDeg, hZero⟩, hCrit⟩, hTan⟩, hReg⟩, hPun⟩ := hn
    refine hb ⟨fun x hx h0 => hZero ?_, fun t h0 => hZero (.inr ⟨t, mem_univ _, ?_⟩),
      fun s y hy u hu => ?_, fun x hx x' hx' e => ?_, fun t ht h0 => ?_, fun t ht x hx e => ?_,
      fun x hx x' hx' e => ?_⟩
    · obtain ⟨s, hs⟩ := exists_sphereChart_den_pos x
      refine .inl (mem_iUnion.2 ⟨s, sphereChartInv s x, mem_univ _, ?_⟩)
      rw [toFun_shifted, ← eq_neg_iff_add_eq_zero] at h0
      simp only [chartPlace, sphereChart_sphereChartInv s hx hs.ne', h0]
      module
    · rw [toFun_shifted, ← eq_neg_iff_add_eq_zero] at h0
      simp only [γ, h0]
      module
    · rw [fderiv_shifted_chart] at hy hu
      by_contra hu0
      refine hDeg (mem_iUnion.2 ⟨s, y, mem_univ _, hy, fun hinj => hu0 (hinj ?_)⟩)
      rw [map_zero]
      exact ContinuousLinearMap.ext hu
    · obtain ⟨s, y, hy, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨s', y', hy', rfl⟩ := mem_iUnion.1 hx'
      simp only [mem_ofPred_eq, fderiv_shifted_chart] at hy hy'
      by_contra hne
      refine hCrit (mem_iUnion₂.2 ⟨s, s', y, mem_univ _, y', mem_univ _,
        fun h => hne (φ.injective_at 1 h), hy, ?_, hy', ?_, ?_⟩)
      · by_contra hinj
        exact hDeg (mem_iUnion.2 ⟨s, y, mem_univ _, hy, hinj⟩)
      · by_contra hinj
        exact hDeg (mem_iUnion.2 ⟨s', y', mem_univ _, hy', hinj⟩)
      · rw [radialHeight_shifted, radialHeight_shifted] at e
        exact add_right_cancel e
    · rw [(hasDerivAt_shifted_curve φ M b t).deriv] at h0
      exact hTan (mem_iUnion₂.2 ⟨t, ht, h0⟩)
    · obtain ⟨s, y, hy, rfl⟩ := mem_iUnion.1 hx
      simp only [mem_ofPred_eq, fderiv_shifted_chart] at hy
      refine hReg (mem_iUnion₂.2 ⟨t, ht, mem_iUnion.2 ⟨s, ?_⟩⟩)
      by_cases hyt : sphereChart s y = M.curve t
      · left
        rw [← hyt, sphereChartInv_sphereChart]
        simpa [diff, pairing_apply] using DFunLike.congr_fun hy ((1 : ℝ), (0 : ℝ))
      · right
        refine ⟨y, mem_univ _, 0, mem_univ _, fun h => hyt (φ.injective_at 1 h), hy, ?_,
          Subsingleton.elim _ _, injective_of_subsingleton _, ?_⟩
        · by_contra hinj
          exact hDeg (mem_iUnion.2 ⟨s, y, mem_univ _, hy, hinj⟩)
        · rw [radialHeight_shifted, radialHeight_shifted] at e
          exact add_right_cancel e
    · obtain ⟨⟨t, rfl⟩, ht⟩ := hx
      obtain ⟨⟨t', rfl⟩, ht'⟩ := hx'
      by_contra hne
      refine hPun (mem_iUnion₂.2 ⟨t, ht, mem_iUnion₂.2 ⟨t', ht', ?_, ?_⟩⟩)
      · exact sub_ne_zero.2 fun h => hne (φ.injective_at 1 h)
      · rw [radialHeight_shifted, radialHeight_shifted] at e
        simp only [height] at e
        simp only [γ, inner_sub_right]
        linarith
  · simp only [measure_union_null_iff]
    refine ⟨⟨⟨⟨⟨measure_iUnion_null fun s => null_degenerate volume isOpen_univ (hU s) (hW s)
        (hi s), measure_union_null (measure_iUnion_null fun s => ?_) ?_⟩,
      measure_iUnion_null fun s => measure_iUnion_null fun s' =>
        null_equal_values volume isOpen_univ (hU s) (hW s) (hi s) isOpen_univ (hU s') (hW s')
          (hi s')⟩, ?_⟩, ?_⟩, ?_⟩
    · exact Skein.null_image_of_finrank_lt volume (by simp) _
        fun y _ => ((contDiff_chartPlace φ s).differentiable (by simp) y).const_smul (-2 : ℝ)
    · exact Skein.null_image_of_finrank_lt volume (by simp) _ fun t _ =>
        ((((φ.smooth_at 1).comp M.contDiff_curve).differentiable (by simp)) t).const_smul (-2 : ℝ)
    · exact (measure_biUnion_null_iff hpun).2 fun t _ => null_hyperplane (hγ t)
    · refine (measure_biUnion_null_iff hpun).2 fun t _ => measure_iUnion_null fun s =>
        measure_union_null (null_hyperplane fun h => ?_) ?_
      · simpa using (injective_iff_map_eq_zero _).1 (injective_fderiv_chartPlace φ s _) _ h
      · exact null_equal_values volume isOpen_univ (hU s) (hW s) (hi s)
          (F' := Fin 0 → ℝ) (U' := fun _ => radialHeight φ (M.curve t)) (W' := fun _ => γ t)
          isOpen_univ contDiffOn_const contDiffOn_const fun _ _ => injective_of_subsingleton _
    · refine (measure_biUnion_null_iff hpun).2 fun t _ =>
        (measure_biUnion_null_iff hpun).2 fun t' _ => ?_
      by_cases hne : γ t - γ t' = 0
      · simp [hne]
      · exact measure_mono_null (fun b hb => hb.2) (null_hyperplane hne)

/-- A Morse knot in space has, after a small translation, a position, with any property that
holds for all small translations. -/
lemma exists_shifted_isPosition (hpun : {t | ‖M.curve t‖ = 1}.Countable)
    (hK : (M.move φ).IsRadialMorse) {Q : E → Prop} (hQ : ∀ᶠ b in 𝓝 0, Q b) :
    ∃ b, Q b ∧ IsPosition M (shifted φ b) ∧ maxima (shifted φ b) M ≤ maxima φ M := by
  obtain ⟨U, hUsub, hU, h0⟩ := _root_.mem_nhds_iff.1 (hQ.and (eventually_maxima_le hK))
  obtain ⟨b, hbU, hb⟩ := Skein.exists_mem_notMem_of_null volume hU ⟨0, h0⟩ (null_badShifts hpun φ)
  obtain ⟨hQb, hsimp, hle⟩ := hUsub hbU
  obtain ⟨hne, hneK, hmorse, hinj, hder, hreg, hpp⟩ := not_not.1 hb
  refine ⟨b, hQb, ⟨⟨⟨fun t => by rw [Knot.move_curve_apply]; exact hneK t, ?_⟩, hne, hmorse,
    hder⟩, hinj, hreg, hpp⟩, hle⟩
  rw [← radialHeight_curve]
  exact hsimp

/-- A position up to perturbation gives a position with no more critical points on the sphere and
no more maxima. -/
theorem exists_isPosition_of_pre {M₁ M₂ : Knot} (hM : IsSphereSum M₁ M₂ M)
    (h : IsPrePosition M φ) :
    ∃ φ', IsPosition M φ' ∧
      (sphereCritical (radialHeight φ')).ncard ≤ (sphereCritical (radialHeight φ)).ncard ∧
      maxima φ' M ≤ maxima φ M := by
  obtain ⟨b, hQ, hb, hle⟩ := exists_shifted_isPosition hM.countable_punctures h.knot
    (eventually_ncard_sphereCritical_le h.morse)
  exact ⟨_, hb, hQ, hle⟩

/-- A sphere sum has a position with as many maxima as its bridge number. -/
theorem exists_isPosition {M₁ M₂ : Knot} (hM : IsSphereSum M₁ M₂ M) :
    ∃ φ, IsPosition M φ ∧ maxima φ M ≤ M.bridgeNumber := by
  obtain ⟨L, hiso, hL, hn⟩ := M.exists_isRadialMorse_ncard_peaks_eq
  obtain ⟨e, ψ, h, H⟩ := hiso
  obtain ⟨i⟩ : Nonempty (Fin M.1.numComponents) := ⟨⟨0, by rw [M.2]; exact one_pos⟩⟩
  have hc : ∀ t, ψ.toFun 1 (M.curve t) = L.curve ((h i).toFun t) := fun t => by
    have := H i t
    rwa [Knot.curve_apply, Knot.curve_apply] at this
  have hf : (fun t => radialHeight ψ (M.curve t)) =
      (fun t => ‖L.curve t‖ ^ 2) ∘ (h i).toOrderIso :=
    funext fun t => by simp only [radialHeight, hc]; rfl
  have hK : (M.move ψ).IsRadialMorse := by
    refine ⟨fun t => by rw [Knot.move_curve_apply, hc]; exact hL.ne_zero _, ?_⟩
    rw [← radialHeight_curve, hf]
    exact hL.simple.comp (L.contDiff_curve.norm_sq ℝ) (h i).smooth (h i).deriv_pos
  obtain ⟨b, -, hb, hle⟩ := exists_shifted_isPosition hM.countable_punctures hK
    (Q := fun _ => True) (Eventually.of_forall fun _ => trivial)
  refine ⟨_, hb, hle.trans_eq (Eq.trans ?_ hn)⟩
  rw [maxima, hf]
  exact ncard_peaks_comp (fun t => by simp [L.periodic_curve t]) _ (h i).map_add_one

end Canon.BridgeSphere

end
