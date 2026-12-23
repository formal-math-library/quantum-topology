import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open Set unitInterval Real Topology

namespace ThetaDrawing

/-- `Circle.exp : ℝ → S¹` is a covering map. -/
theorem isCoveringMap_circleExp : IsCoveringMap Circle.exp := by
  have := (AddCircle.isCoveringMap_coe (2 * π)).homeomorph_comp AddCircle.homeomorphCircle'
  convert this using 1
  funext x
  exact (AddCircle.homeomorphCircle'_apply_mk x).symm

/-- A continuous function `I → ℝ` with values in `2πℤ` is constant. -/
theorem eq_of_forall_mem_zmul {f : I → ℝ} (hf : Continuous f)
    (h : ∀ t, ∃ m : ℤ, f t = m * (2 * π)) : f 0 = f 1 := by
  have key : ∀ a b : I, ∀ m₀ m₁ : ℤ, f a = m₀ * (2 * π) → f b = m₁ * (2 * π) → ¬m₀ < m₁ := by
    intro a b m₀ m₁ ha hb hlt
    have hπ := pi_pos
    have hm : (m₀ : ℝ) + 1 ≤ m₁ := by exact_mod_cast hlt
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hf
      (show ((m₀ : ℝ) + 1 / 2) * (2 * π) ∈ Icc (f a) (f b) from
        ⟨by rw [ha]; nlinarith, by rw [hb]; nlinarith⟩)
    obtain ⟨m, hm'⟩ := h t
    have h2 : ((m₀ : ℝ) + 1 / 2) = m :=
      mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) (ht.symm.trans hm')
    have h3 : (2 * m₀ + 1 : ℤ) = 2 * m := by
      have : (2 * m₀ + 1 : ℝ) = 2 * m := by linarith
      exact_mod_cast this
    omega
  obtain ⟨m₀, h₀⟩ := h 0
  obtain ⟨m₁, h₁⟩ := h 1
  rcases lt_trichotomy m₀ m₁ with hlt | rfl | hlt
  · exact (key 0 1 m₀ m₁ h₀ h₁ hlt).elim
  · rw [h₀, h₁]
  · exact (key 1 0 m₁ m₀ h₁ h₀ hlt).elim

/-- Two points of the circle which scale the same nonzero `z` to itself are equal. -/
theorem circle_eq_of_mul_norm {a b : Circle} {z : ℂ} (hz : z ≠ 0) (ha : (a : ℂ) * ‖z‖ = z)
    (hb : (b : ℂ) * ‖z‖ = z) : a = b :=
  Circle.ext (mul_right_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hz) (ha.trans hb.symm))

/-- Lifts along `Circle.exp` of the same point differ by a multiple of `2π`. -/
theorem exists_sub_eq_zmul {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    ∃ m : ℤ, a - b = m * (2 * π) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact ⟨m, by rw [hm]; ring⟩

/-- The direction `z / ‖z‖` of a nowhere-zero continuous map to `ℂ`. -/
def normC {Y : Type*} [TopologicalSpace Y] (F : C(Y, ℂ)) (hF : ∀ y, F y ≠ 0) : C(Y, Circle) where
  toFun y := ⟨F y / ‖F y‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hF y))])⟩
  continuous_toFun := continuous_induced_rng.2 <|
    F.continuous.div (Complex.continuous_ofReal.comp F.continuous.norm) fun y => by
      exact_mod_cast norm_ne_zero_iff.2 (hF y)

theorem normC_mul {Y : Type*} [TopologicalSpace Y] (F : C(Y, ℂ)) (hF : ∀ y, F y ≠ 0) (y : Y) :
    (normC F hF y : ℂ) * ‖F y‖ = F y :=
  div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (hF y))

/-- The angle `2πt + π/4`. -/
def circAngle (t : ℝ) : ℝ := 2 * π * t + π / 4

/-- The circle of radius `1/4` around the centre of `I × I`, starting at angle `π/4`. -/
def circPt (t : I) : I × I :=
  (⟨1 / 2 + cos (circAngle t) / 4, by
      constructor <;> linarith [neg_one_le_cos (circAngle t), cos_le_one (circAngle t)]⟩,
    ⟨1 / 2 + sin (circAngle t) / 4, by
      constructor <;> linarith [neg_one_le_sin (circAngle t), sin_le_one (circAngle t)]⟩)

/-- The centre of `I × I`. -/
def sqCenter : I × I := (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩)

theorem continuous_circPt : Continuous circPt := by
  unfold circPt circAngle
  fun_prop

theorem circPt_ne_center (t : I) : circPt t ≠ sqCenter := by
  intro h
  have h1 := congrArg (fun p : I × I => (p.1 : ℝ)) h
  have h2 := congrArg (fun p : I × I => (p.2 : ℝ)) h
  simp only [circPt, sqCenter] at h1 h2
  have hc : cos (circAngle t) = 0 := by linarith
  have hs : sin (circAngle t) = 0 := by linarith
  have := sin_sq_add_cos_sq (circAngle t)
  rw [hc, hs] at this
  norm_num at this

theorem circPt_one : circPt 1 = circPt 0 := by
  have h : circAngle ((1 : I) : ℝ) = circAngle ((0 : I) : ℝ) + 2 * π := by
    simp only [circAngle, Icc.coe_one, Icc.coe_zero]; ring
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [circPt, h, cos_add_two_pi]
  · simp only [circPt, h, sin_add_two_pi]

theorem circPt_symm (t : I) : circPt (σ t) = (circPt t).swap := by
  have h : circAngle ((σ t : I) : ℝ) = (π / 2 - circAngle t) + 2 * π := by
    simp only [circAngle, coe_symm_eq]; ring
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [circPt, Prod.swap, h, cos_add_two_pi, cos_pi_div_two_sub]
  · simp only [circPt, Prod.swap, h, sin_add_two_pi, sin_pi_div_two_sub]

/-- The direction `F(c_t) - F(c)` of `F : I × I → ℂ` along the small circle around the centre. -/
def windDir (F : I × I → ℂ) (t : I) : ℂ := F (circPt t) - F sqCenter

/-- `F` winds positively: its direction along the small circle has an increasing lift. -/
def WindsPos (F : I × I → ℂ) : Prop :=
  ∃ G : C(I, ℝ), (∀ t, (Circle.exp (G t) : ℂ) * ‖windDir F t‖ = windDir F t) ∧ G 0 < G 1

theorem windDir_ne_zero {F : I × I → ℂ} (hF : Function.Injective F) (t : I) : windDir F t ≠ 0 :=
  sub_ne_zero.2 fun h => circPt_ne_center t (hF h)

/-- Positive winding is preserved along isotopies through injective maps. -/
theorem windsPos_isotopy (H : C(I × (I × I), ℂ)) (hH : ∀ t, Function.Injective (H.curry t))
    (h0 : WindsPos (H.curry 0)) : WindsPos (H.curry 1) := by
  obtain ⟨G, hG, hlt⟩ := h0
  let F : C(I × I, ℂ) :=
    ⟨fun x => H (x.1, circPt x.2) - H (x.1, sqCenter),
      (H.continuous.comp (continuous_fst.prodMk (continuous_circPt.comp continuous_snd))).sub
        (H.continuous.comp (continuous_fst.prodMk continuous_const))⟩
  have hF : ∀ x, F x ≠ 0 := fun x => windDir_ne_zero (F := H.curry x.1) (hH x.1) x.2
  let K := normC F hF
  have H_0 : ∀ a, K (0, a) = Circle.exp (G a) := fun a =>
    circle_eq_of_mul_norm (hF (0, a)) (normC_mul F hF (0, a)) (hG a)
  let L := isCoveringMap_circleExp.liftHomotopy K G H_0
  have hL : ∀ x, Circle.exp (L x) = K x := fun x =>
    congr_fun (isCoveringMap_circleExp.liftHomotopy_lifts K G H_0) x
  have hF1 : ∀ s : I, F (s, 1) = F (s, 0) := fun s => by
    show H (s, circPt 1) - _ = H (s, circPt 0) - _
    rw [circPt_one]
  have hK : ∀ s : I, K (s, 1) = K (s, 0) := fun s => Circle.ext (by
    show F (s, 1) / (‖F (s, 1)‖ : ℂ) = F (s, 0) / ‖F (s, 0)‖
    rw [hF1])
  let d : I → ℝ := fun s => L (s, 1) - L (s, 0)
  have hd : d 0 = d 1 := eq_of_forall_mem_zmul
    ((L.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (L.continuous.comp (continuous_id.prodMk continuous_const)))
    fun s => exists_sub_eq_zmul (by rw [hL, hL, hK])
  have hd0 : d 0 = G 1 - G 0 := by
    simp only [d, L, isCoveringMap_circleExp.liftHomotopy_zero]
  refine ⟨L.comp ⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩,
    fun t => ?_, ?_⟩
  · show (Circle.exp (L (1, t)) : ℂ) * _ = _
    rw [hL]
    exact normC_mul F hF (1, t)
  · change L (1, 0) < L (1, 1)
    have : L (1, 1) - L (1, 0) = G 1 - G 0 := hd.symm.trans hd0
    linarith

/-- The mirror of an injective positively winding map does not wind positively. -/
theorem not_windsPos_swap {F : I × I → ℂ} (hF : Function.Injective F) (h : WindsPos F) :
    ¬WindsPos (F ∘ Prod.swap) := by
  rintro ⟨G', hG', hlt'⟩
  obtain ⟨G, hG, hlt⟩ := h
  have hdir : ∀ t, windDir (F ∘ Prod.swap) t = windDir F (σ t) := fun t => by
    simp only [windDir, Function.comp_apply, circPt_symm]
    rfl
  have hm : ∀ t, ∃ m : ℤ, G' t - G (σ t) = m * (2 * π) := fun t =>
    exists_sub_eq_zmul (circle_eq_of_mul_norm (windDir_ne_zero hF (σ t))
      (by rw [← hdir]; exact hG' t) (hG (σ t)))
  have := eq_of_forall_mem_zmul (f := fun t => G' t - G (σ t))
    (G'.continuous.sub (G.continuous.comp continuous_symm)) hm
  simp only [symm_zero, symm_one] at this
  linarith

/-- The square `I × I` inside `ℂ`. -/
def toC (p : I × I) : ℂ := (p.1 : ℝ) + (p.2 : ℝ) * Complex.I

/-- An orientation-preserving similarity `p ↦ w (p₁ + p₂ i)` winds positively. -/
theorem windsPos_affine (w : ℂ) (hw : w ≠ 0) : WindsPos fun p => w * toC p := by
  have hd : ∀ t : I, windDir (fun p => w * toC p) t =
      w * ((1 / 4 : ℝ) * (Circle.exp (circAngle t) : ℂ)) := fun t => by
    apply Complex.ext <;>
      simp [windDir, toC, circPt, sqCenter, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re] <;> ring
  have hw' : (Circle.exp (Complex.arg w) : ℂ) * ‖w‖ = w := by
    rw [Circle.coe_exp, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I w
  refine ⟨⟨fun t => circAngle t + Complex.arg w, by unfold circAngle; fun_prop⟩,
    fun t => ?_, ?_⟩
  · show (Circle.exp (circAngle t + Complex.arg w) : ℂ) * _ = _
    have hn : ‖w * (((1 / 4 : ℝ) : ℂ) * (Circle.exp (circAngle t) : ℂ))‖ = ‖w‖ * (1 / 4) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Circle.norm_coe]; norm_num
    rw [hd, hn, Circle.exp_add, Circle.coe_mul]
    calc _ = ((Circle.exp (Complex.arg w) : ℂ) * ‖w‖) *
          (((1 / 4 : ℝ) : ℂ) * (Circle.exp (circAngle t) : ℂ)) := by push_cast; ring
      _ = _ := by rw [hw']
  · show circAngle ((0 : I) : ℝ) + _ < circAngle ((1 : I) : ℝ) + _
    simp only [circAngle, Icc.coe_zero, Icc.coe_one]
    linarith [pi_pos]

theorem mix_lt {τ a b u v : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hab : a < b) (huv : u < v) :
    τ * a + (1 - τ) * u < τ * b + (1 - τ) * v := by
  rcases h0.lt_or_eq with h | rfl
  · nlinarith [mul_lt_mul_of_pos_left hab h, mul_le_mul_of_nonneg_left huv.le (sub_nonneg.2 h1)]
  · linarith

/-- A map whose real part increases in the first coordinate (at a fixed second one) and whose
imaginary part increases in the second (whatever the first), up to the sign `ε`, winds
positively: it is isotopic through injective maps to `p ↦ ε (p₁ + p₂ i)`. -/
theorem windsPos_of_mono (F : I × I → ℂ) (hF : Continuous F) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hre : ∀ s s' t : I, (s : ℝ) < s' → ε * (F (s, t)).re < ε * (F (s', t)).re)
    (him : ∀ s s' t t' : I, (t : ℝ) < t' → ε * (F (s, t)).im < ε * (F (s', t')).im) :
    WindsPos F := by
  have hε0 : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  let H : C(I × (I × I), ℂ) := ⟨fun q => (q.1 : ℝ) * F q.2 + (1 - (q.1 : ℝ)) * (ε * toC q.2),
    by unfold toC; fun_prop⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hre' : ∀ (τ : I) (p : I × I), ε * (H (τ, p)).re =
      τ * (ε * (F p).re) + (1 - τ) * (p.1 : ℝ) := fun τ p => by
    simp only [H, ContinuousMap.coe_mk, toC, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    linear_combination (1 - (τ : ℝ)) * (p.1 : ℝ) * hεε
  have him' : ∀ (τ : I) (p : I × I), ε * (H (τ, p)).im =
      τ * (ε * (F p).im) + (1 - τ) * (p.2 : ℝ) := fun τ p => by
    simp only [H, ContinuousMap.coe_mk, toC, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    linear_combination (1 - (τ : ℝ)) * (p.2 : ℝ) * hεε
  have hinj : ∀ τ, Function.Injective (H.curry τ) := by
    rintro τ ⟨s, t⟩ ⟨s', t'⟩ h
    have h1 := congrArg (fun z => ε * z.re) h
    have h2 := congrArg (fun z => ε * z.im) h
    simp only [ContinuousMap.curry_apply] at h1 h2
    rw [hre', hre'] at h1
    rw [him', him'] at h2
    have ht : t = t' := by
      by_contra hne
      rcases lt_or_gt_of_ne (Subtype.coe_injective.ne hne) with hl | hl
      · linarith [mix_lt τ.2.1 τ.2.2 (him s s' t t' hl) hl]
      · linarith [mix_lt τ.2.1 τ.2.2 (him s' s t' t hl) hl]
    subst ht
    have hs : s = s' := by
      by_contra hne
      rcases lt_or_gt_of_ne (Subtype.coe_injective.ne hne) with hl | hl
      · linarith [mix_lt τ.2.1 τ.2.2 (hre s s' t hl) hl]
      · linarith [mix_lt τ.2.1 τ.2.2 (hre s' s t hl) hl]
    rw [hs]
  have h0 : ⇑(H.curry 0) = fun p => (ε : ℂ) * toC p := funext fun p => by
    simp [H]
  have h1 : ⇑(H.curry 1) = F := funext fun p => by
    simp [H]
  have := windsPos_isotopy H hinj (h0 ▸ windsPos_affine _ hε0)
  rwa [h1] at this

/-- The real part of the outer edges: `-1`, then across the square, then `1`. -/
def bRe (x : ℝ) : ℝ := max (-1) (min 1 (6 * x - 3))

/-- The height of the upper edge: up the side of the square, along the top, down. -/
def bIm (x : ℝ) : ℝ := min 1 (min (3 * x) (3 - 3 * x))

theorem bRe_of_le {x : ℝ} (h : x ≤ 1 / 3) : bRe x = -1 := by
  unfold bRe; rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem bRe_of_ge {x : ℝ} (h : 2 / 3 ≤ x) : bRe x = 1 := by
  unfold bRe; rw [min_eq_left (by linarith), max_eq_right (by linarith)]

theorem bRe_mid {x : ℝ} (h1 : 1 / 3 ≤ x) (h2 : x ≤ 2 / 3) : bRe x = 6 * x - 3 := by
  unfold bRe; rw [min_eq_right (by linarith), max_eq_right (by linarith)]

theorem bIm_of_le {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 3) : bIm x = 3 * x := by
  unfold bIm; rw [min_eq_left (show 3 * x ≤ 3 - 3 * x by linarith), min_eq_right (by linarith)]

theorem bIm_of_ge {x : ℝ} (h : 2 / 3 ≤ x) (h1 : x ≤ 1) : bIm x = 3 - 3 * x := by
  unfold bIm; rw [min_eq_right (show 3 - 3 * x ≤ 3 * x by linarith), min_eq_right (by linarith)]

theorem bIm_mid {x : ℝ} (h1 : 1 / 3 ≤ x) (h2 : x ≤ 2 / 3) : bIm x = 1 := by
  unfold bIm; exact min_eq_left (le_min (by linarith) (by linarith))

/-- The three regions of `[0, 1]`. -/
theorem regions (x : ℝ) : x ≤ 1 / 3 ∨ (1 / 3 ≤ x ∧ x ≤ 2 / 3) ∨ 2 / 3 ≤ x := by
  rcases le_total x (1 / 3) with h | h
  · exact Or.inl h
  · rcases le_total x (2 / 3) with h' | h'
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inr h')

/-- On the boundary of the square: `|bRe x| = 1` or `bIm x = 1`, both in `[-1, 1]`, `[0, 1]`. -/
theorem b_facts {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |bRe x| ≤ 1 ∧ 0 ≤ bIm x ∧ bIm x ≤ 1 ∧
    (|bRe x| = 1 ∨ bIm x = 1) := by
  rcases regions x with h | ⟨h, h'⟩ | h
  · rw [bRe_of_le h, bIm_of_le h0 h]; norm_num; constructor <;> linarith
  · rw [bRe_mid h h', bIm_mid h h']
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by norm_num, le_rfl, Or.inr rfl⟩
  · rw [bRe_of_ge h, bIm_of_ge h h1]; norm_num; constructor <;> linarith

theorem bIm_eq_zero {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : bIm x = 0) : x = 0 ∨ x = 1 := by
  rcases regions x with h' | ⟨h', h''⟩ | h'
  · rw [bIm_of_le h0 h'] at h; left; linarith
  · rw [bIm_mid h' h''] at h; norm_num at h
  · rw [bIm_of_ge h' h1] at h; right; linarith

theorem bRe_zero : bRe 0 = -1 := bRe_of_le (by norm_num)

theorem bRe_one : bRe 1 = 1 := bRe_of_ge (by norm_num)

theorem bIm_zero : bIm 0 = 0 := by rw [bIm_of_le le_rfl (by norm_num)]; norm_num

theorem bIm_one : bIm 1 = 0 := by rw [bIm_of_ge (by norm_num) le_rfl]; norm_num

/-- The boundary of the square is traced injectively. -/
theorem b_inj {x x' : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h0' : 0 ≤ x') (h1' : x' ≤ 1)
    (hre : bRe x = bRe x') (him : bIm x = bIm x') : x = x' := by
  rcases regions x with h | ⟨h, h₂⟩ | h <;> rcases regions x' with h' | ⟨h', h₂'⟩ | h' <;>
  simp only [bRe_of_le, bRe_of_ge, bRe_mid, bIm_of_le, bIm_of_ge, bIm_mid, *] at hre him <;>
  linarith

/-- The three edges from `-1` to `1`: the top of the square, its bottom, the segment. -/
def beta (k : Fin 3) (x : ℝ) : ℂ :=
  ![(bRe x : ℂ) + bIm x * Complex.I, (bRe x : ℂ) - bIm x * Complex.I, ((2 * x - 1 : ℝ) : ℂ)] k

theorem beta_zero_re (x : ℝ) : (beta 0 x).re = bRe x := by simp [beta]
theorem beta_zero_im (x : ℝ) : (beta 0 x).im = bIm x := by simp [beta]
theorem beta_one_re (x : ℝ) : (beta 1 x).re = bRe x := by simp [beta]
theorem beta_one_im (x : ℝ) : (beta 1 x).im = -bIm x := by simp [beta]
theorem beta_two_re (x : ℝ) : (beta 2 x).re = 2 * x - 1 := by simp [beta]
theorem beta_two_im (x : ℝ) : (beta 2 x).im = 0 := by simp [beta]

/-- Two edges meet only at their common ends, and each is traced injectively. -/
theorem beta_eq {k k' : Fin 3} {x x' : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h0' : 0 ≤ x')
    (h1' : x' ≤ 1) (h : beta k x = beta k' x') : x = x' ∧ (k = k' ∨ x = 0 ∨ x = 1) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  obtain ⟨-, hi, -⟩ := b_facts h0 h1
  obtain ⟨-, hi', -⟩ := b_facts h0' h1'
  have ends : ∀ {u v : ℝ}, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → bIm u = 0 → bIm v = 0 →
      bRe u = bRe v → u = v ∧ (u = 0 ∨ u = 1) := fun hu0 hu1 hv0 hv1 hu hv he => by
    rcases bIm_eq_zero hu0 hu1 hu with rfl | rfl <;>
    rcases bIm_eq_zero hv0 hv1 hv with rfl | rfl <;>
    first | exact ⟨rfl, Or.inl rfl⟩ | exact ⟨rfl, Or.inr rfl⟩ |
      (rw [bRe_zero, bRe_one] at he; norm_num at he) |
      (rw [bRe_one, bRe_zero] at he; norm_num at he)
  fin_cases k <;> fin_cases k' <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, beta_zero_re, beta_zero_im, beta_one_re,
    beta_one_im, beta_two_re, beta_two_im] at hre him
  · exact ⟨b_inj h0 h1 h0' h1' hre him, Or.inl rfl⟩
  · obtain ⟨e, he⟩ := ends h0 h1 h0' h1' (by linarith) (by linarith) hre; exact ⟨e, Or.inr he⟩
  · rcases bIm_eq_zero h0 h1 him with rfl | rfl
    · rw [bRe_zero] at hre; exact ⟨by linarith, Or.inr (Or.inl rfl)⟩
    · rw [bRe_one] at hre; exact ⟨by linarith, Or.inr (Or.inr rfl)⟩
  · obtain ⟨e, he⟩ := ends h0 h1 h0' h1' (by linarith) (by linarith) hre; exact ⟨e, Or.inr he⟩
  · exact ⟨b_inj h0 h1 h0' h1' hre (by linarith), Or.inl rfl⟩
  · rcases bIm_eq_zero h0 h1 (by linarith) with rfl | rfl
    · rw [bRe_zero] at hre; exact ⟨by linarith, Or.inr (Or.inl rfl)⟩
    · rw [bRe_one] at hre; exact ⟨by linarith, Or.inr (Or.inr rfl)⟩
  · rcases bIm_eq_zero h0' h1' him.symm with rfl | rfl
    · rw [bRe_zero] at hre; exact ⟨by linarith, Or.inr (Or.inl (by linarith))⟩
    · rw [bRe_one] at hre; exact ⟨by linarith, Or.inr (Or.inr (by linarith))⟩
  · rcases bIm_eq_zero h0' h1' (by linarith) with rfl | rfl
    · rw [bRe_zero] at hre; exact ⟨by linarith, Or.inr (Or.inl (by linarith))⟩
    · rw [bRe_one] at hre; exact ⟨by linarith, Or.inr (Or.inr (by linarith))⟩
  · exact ⟨by linarith, Or.inl rfl⟩

/-- The edge of each half-edge: `{0, 3}` the top, `{1, 4}` the bottom, `{2, 5}` the segment. -/
def edgeOf : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]

/-- The half-edges `3, 4, 5` run from `1` to `-1`. -/
def rev (h : Fin 6) (x : ℝ) : ℝ := if (h : ℕ) < 3 then x else 1 - x

/-- The graph side `y = 0` of the strip of `h`. -/
def bnd (h : Fin 6) (x : ℝ) : ℂ := beta (edgeOf h) (rev h x)

/-- The face of each half-edge: `0` outside the square, `1` its lower half, `2` its upper half. -/
def face : Fin 6 → Fin 3 := ![0, 1, 2, 2, 0, 1]

/-- The imaginary part of the centre of each face, `0`, `-1/2`, `1/2`. -/
def cIm : Fin 3 → ℝ := ![0, -1 / 2, 1 / 2]

/-- The bottom of the rectangle bounding each face. -/
def lo : Fin 3 → ℝ := ![-1, -1, 0]

/-- The top of the rectangle bounding each face. -/
def hi : Fin 3 → ℝ := ![1, 0, 1]

/-- The scaling of a face at depth `y`: outwards for the outer face, inwards for the others. -/
def scale (F : Fin 3) (y : ℝ) : ℝ := ![1 + y, 1 - y, 1 - y] F

/-- The point at depth `y` over the boundary point `b` of the face `F`. -/
def pt (F : Fin 3) (y : ℝ) (b : ℂ) : ℂ :=
  ((scale F y * b.re : ℝ) : ℂ) + ((cIm F + scale F y * (b.im - cIm F) : ℝ) : ℂ) * Complex.I

theorem pt_re (F : Fin 3) (y : ℝ) (b : ℂ) : (pt F y b).re = scale F y * b.re := by simp [pt]

theorem pt_im (F : Fin 3) (y : ℝ) (b : ℂ) :
    (pt F y b).im = cIm F + scale F y * (b.im - cIm F) := by simp [pt]

/-- The strip map of `h`. -/
def gmap (h : Fin 6) (x y : ℝ) : ℂ := pt (face h) y (bnd h x)

theorem scale_zero (F : Fin 3) : scale F 0 = 1 := by
  fin_cases F <;> simp [scale]

theorem scale_pos (F : Fin 3) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : 0 < scale F y := by
  fin_cases F <;> simp [scale] <;> linarith

theorem pt_zero (F : Fin 3) (b : ℂ) : pt F 0 b = b := by
  apply Complex.ext <;> simp [pt_re, pt_im, scale_zero]

/-- `b` lies on the boundary of the rectangle `[-1, 1] × [lo F, hi F]` of the face `F`. -/
def OnBox (F : Fin 3) (b : ℂ) : Prop :=
  -1 ≤ b.re ∧ b.re ≤ 1 ∧ lo F ≤ b.im ∧ b.im ≤ hi F ∧
    (b.re = -1 ∨ b.re = 1 ∨ b.im = lo F ∨ b.im = hi F)

theorem rev_mem {h : Fin 6} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ rev h x ∧ rev h x ≤ 1 := by
  unfold rev; split_ifs <;> constructor <;> linarith

theorem onBox_bnd (h : Fin 6) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : OnBox (face h) (bnd h x) := by
  obtain ⟨r0, r1⟩ := rev_mem (h := h) h0 h1
  obtain ⟨ha, hi0, hi1, hor⟩ := b_facts r0 r1
  obtain ⟨ha0, ha1⟩ := abs_le.1 ha
  have hab : bRe (rev h x) = -1 ∨ bRe (rev h x) = 1 ∨ bIm (rev h x) = 1 := by
    rcases hor with hor | hor
    · rcases abs_eq (zero_le_one) |>.1 hor with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inl e
    · exact Or.inr (Or.inr hor)
  unfold bnd
  generalize rev h x = r at *
  fin_cases h <;>
  simp only [OnBox, face, edgeOf, lo, hi, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, Matrix.cons_val, beta_zero_re, beta_zero_im, beta_one_re, beta_one_im,
    beta_two_re, beta_two_im] <;>
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  · rcases hab with e | e | e <;> simp [e]
  · rcases hab with e | e | e <;> simp [e]
  · rcases le_total r (1 / 2) with e | e <;> simp
  · rcases hab with e | e | e <;> simp [e]
  · rcases hab with e | e | e <;> simp [e]
  · simp

theorem scale_le {l l' L U a a' d d' : ℝ} (hLU : L < U) (hl' : 0 < l') (ha0 : -1 ≤ a')
    (ha1 : a' ≤ 1) (hd0 : L ≤ d') (hd1 : d' ≤ U)
    (hb : a = -1 ∨ a = 1 ∨ d = L ∨ d = U) (hre : l * a = l' * a')
    (him : l * (d - (L + U) / 2) = l' * (d' - (L + U) / 2)) : l ≤ l' := by
  have k1 := mul_le_mul_of_nonneg_left (show (L + U) / 2 - d' ≤ (U - L) / 2 by linarith) hl'.le
  have k2 := mul_le_mul_of_nonneg_left (show d' - (L + U) / 2 ≤ (U - L) / 2 by linarith) hl'.le
  rcases hb with h | h | h | h <;> subst h <;> nlinarith

theorem cIm_eq (F : Fin 3) : cIm F = (lo F + hi F) / 2 ∧ lo F < hi F := by
  fin_cases F <;> simp [lo, hi, cIm] <;> norm_num

/-- Over one face, the depth and the boundary point are determined by the image. -/
theorem same_face {F : Fin 3} {l l' : ℝ} {b b' : ℂ} (hl : 0 < l) (hl' : 0 < l')
    (hb : OnBox F b) (hb' : OnBox F b') (hre : l * b.re = l' * b'.re)
    (him : l * (b.im - cIm F) = l' * (b'.im - cIm F)) : l = l' ∧ b = b' := by
  obtain ⟨ec, hLU⟩ := cIm_eq F
  rw [ec] at him
  obtain ⟨a0, a1, d0, d1, hor⟩ := hb
  obtain ⟨a0', a1', d0', d1', hor'⟩ := hb'
  have h1 := scale_le hLU hl' a0' a1' d0' d1' hor hre him
  have h2 := scale_le hLU hl a0 a1 d0 d1 hor' hre.symm him.symm
  have hll : l = l' := le_antisymm h1 h2
  subst hll
  refine ⟨rfl, Complex.ext (mul_left_cancel₀ hl.ne' hre) ?_⟩
  have := mul_left_cancel₀ hl.ne' him
  linarith

theorem outer_inner {y y' a d a' d' c : ℝ} (hc : c = 1 / 2 ∨ c = -1 / 2) (hy0 : 0 ≤ y)
    (hy0' : 0 ≤ y') (hy1' : y' < 1) (hor : a = -1 ∨ a = 1 ∨ d = -1 ∨ d = 1) (a0' : -1 ≤ a')
    (a1' : a' ≤ 1) (d0' : c - 1 / 2 ≤ d') (d1' : d' ≤ c + 1 / 2)
    (hre : (1 + y) * a = (1 - y') * a') (him : (1 + y) * d = c + (1 - y') * (d' - c)) :
    y = 0 ∧ y' = 0 := by
  have hp : 0 ≤ 1 - y' := by linarith
  have k1 := mul_nonneg hp (show 0 ≤ a' + 1 by linarith)
  have k2 := mul_nonneg hp (show 0 ≤ 1 - a' by linarith)
  have k3 := mul_nonneg hp (show 0 ≤ d' - c + 1 / 2 by linarith)
  have k4 := mul_nonneg hp (show 0 ≤ c + 1 / 2 - d' by linarith)
  rcases hc with rfl | rfl <;> rcases hor with rfl | rfl | rfl | rfl <;>
    constructor <;> nlinarith

theorem upper_lower {y y' d d' : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (hy0' : 0 ≤ y') (hy1' : y' < 1)
    (d0 : 0 ≤ d) (d1' : d' ≤ 0)
    (him : 1 / 2 + (1 - y) * (d - 1 / 2) = -1 / 2 + (1 - y') * (d' + 1 / 2)) :
    y = 0 ∧ y' = 0 := by
  have k1 := mul_nonneg (show 0 ≤ 1 - y by linarith) d0
  have k2 := mul_nonpos_iff.2 (Or.inl ⟨show 0 ≤ 1 - y' by linarith, d1'⟩)
  constructor <;> nlinarith

/-- The images of two strips over different faces meet only on the graph. -/
theorem pt_eq {F F' : Fin 3} {y y' : ℝ} {b b' : ℂ} (hy0 : 0 ≤ y) (hy1 : y < 1) (hy0' : 0 ≤ y')
    (hy1' : y' < 1) (hb : OnBox F b) (hb' : OnBox F' b') (h : pt F y b = pt F' y' b') :
    y = y' ∧ b = b' ∧ (F = F' ∨ y = 0) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [pt_re, pt_re] at hre
  rw [pt_im, pt_im] at him
  by_cases hF : F = F'
  · subst hF
    obtain ⟨e, rfl⟩ := same_face (scale_pos F hy0 hy1) (scale_pos F hy0' hy1') hb hb' hre
      (by linarith)
    refine ⟨?_, rfl, Or.inl rfl⟩
    fin_cases F <;> simp [scale] at e <;> linarith
  · obtain ⟨a0, a1, d0, d1, hor⟩ := hb
    obtain ⟨a0', a1', d0', d1', hor'⟩ := hb'
    have key : y = 0 ∧ y' = 0 := by
      fin_cases F <;> fin_cases F' <;> simp only [scale, cIm, lo, hi, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] at *
      · exact (hF trivial).elim
      · exact outer_inner (y := y) (y' := y') (a := b.re) (d := b.im) (a' := b'.re) (d' := b'.im)
          (Or.inr rfl) hy0 hy0' hy1' hor a0' a1' (by linarith) (by linarith)
          (by linear_combination hre) (by linear_combination him)
      · exact outer_inner (y := y) (y' := y') (a := b.re) (d := b.im) (a' := b'.re) (d' := b'.im)
          (Or.inl rfl) hy0 hy0' hy1' hor a0' a1' (by linarith) (by linarith)
          (by linear_combination hre) (by linear_combination him)
      · exact (outer_inner (y := y') (y' := y) (a := b'.re) (d := b'.im) (a' := b.re) (d' := b.im)
          (Or.inr rfl) hy0' hy0 hy1 hor' a0 a1 (by linarith) (by linarith)
          (by linear_combination -hre) (by linear_combination -him)).symm
      · exact (hF trivial).elim
      · exact (upper_lower hy0' hy1' hy0 hy1 d0' d1 (by linear_combination -him)).symm
      · exact (outer_inner (y := y') (y' := y) (a := b'.re) (d := b'.im) (a' := b.re) (d' := b.im)
          (Or.inl rfl) hy0' hy0 hy1 hor' a0 a1 (by linarith) (by linarith)
          (by linear_combination -hre) (by linear_combination -him)).symm
      · exact upper_lower hy0 hy1 hy0' hy1' d0 d1' (by linear_combination him)
      · exact (hF trivial).elim
    obtain ⟨rfl, rfl⟩ := key
    refine ⟨rfl, ?_, Or.inr rfl⟩
    rwa [pt_zero, pt_zero] at h

/-- A map of the kind in `windsPos_of_mono` is injective. -/
theorem mono_injective (F : I × I → ℂ) (ε : ℝ)
    (hre : ∀ s s' t : I, (s : ℝ) < s' → ε * (F (s, t)).re < ε * (F (s', t)).re)
    (him : ∀ s s' t t' : I, (t : ℝ) < t' → ε * (F (s, t)).im < ε * (F (s', t')).im) :
    Function.Injective F := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  have ht : t = t' := by
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.coe_injective.ne hne) with hl | hl
    · have := him s s' t t' hl; rw [h] at this; exact lt_irrefl _ this
    · have := him s' s t' t hl; rw [h] at this; exact lt_irrefl _ this
  subst ht
  have hs : s = s' := by
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.coe_injective.ne hne) with hl | hl
    · have := hre s s' t hl; rw [h] at this; exact lt_irrefl _ this
    · have := hre s' s t hl; rw [h] at this; exact lt_irrefl _ this
  rw [hs]

end ThetaDrawing
