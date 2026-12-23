/-
Pushing the exterior of a tangle away from some of its tubes.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The margin push and the lens

The exterior of a tangle is pushed, radially in the margins of the tubes on one face, onto what
lies outside a swelling of those tubes of height `sin (π t) / 2` at the parameter `t`.  The
swellings of two tubes joined along their sides, the one parameter running against the other,
form a solid torus: the circle times the unit disc, in which `x + y i` has the parameter
`arccos x / π` and the height `|y| / 2`.

## Main definitions and results

* `StatementNotions.Tubes.marginHeight`, `StatementNotions.Tubes.pushParam`,
  `StatementNotions.Tubes.lensParam`.
* `StatementNotions.Tubes.exists_marginPush`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

open FiniteTypeFoundations FiniteTypeFoundations.BottomTopTangle

namespace StatementNotions.Tubes

/-- The height of the swelling of a tube at a parameter. -/
def marginHeight (t : I) : ℝ :=
  Real.sin (Real.pi * t) / 2

theorem marginHeight_nonneg (t : I) : 0 ≤ marginHeight t :=
  div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
    (mul_le_of_le_one_right Real.pi_pos.le t.2.2)) zero_le_two

theorem marginHeight_le (t : I) : marginHeight t ≤ 1 / 2 := by
  unfold marginHeight
  linarith [Real.sin_le_one (Real.pi * t)]

theorem continuous_marginHeight : Continuous marginHeight := by
  unfold marginHeight; fun_prop

theorem marginHeight_eq_zero_iff {t : I} : marginHeight t = 0 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => hc.1 (Subtype.ext e.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => hc.2 (Subtype.ext e)
    have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
      (mul_lt_of_lt_one_right Real.pi_pos h1)
    unfold marginHeight at h
    linarith
  · rintro (rfl | rfl) <;> simp [marginHeight]

theorem pushFactor_bounds (p : TubeDomain) :
    1 ≤ 1 + marginHeight p.1 * (2 / max ‖(p.2 : ℂ)‖ 1 - 1) ∧
      ‖(p.2 : ℂ)‖ * (1 + marginHeight p.1 * (2 / max ‖(p.2 : ℂ)‖ 1 - 1)) ≤ 2 := by
  have hr := mem_closedBall_zero_iff.1 p.2.2
  have hb := marginHeight_nonneg p.1
  have hb' := marginHeight_le p.1
  set r := ‖(p.2 : ℂ)‖
  have hr0 : 0 ≤ r := norm_nonneg _
  rcases le_total r 1 with h | h
  · rw [max_eq_right h]
    constructor <;> nlinarith
  · rw [max_eq_left h]
    have e : r * (2 / r) = 2 := mul_div_cancel₀ _ (by linarith)
    have h1 : 1 ≤ 2 / r := (one_le_div (by linarith)).2 hr
    exact ⟨by nlinarith, by nlinarith⟩

/-- The radial push of a point of a tube: outside the unit disc the radius `r` becomes
`r + β (2 - r)` for the height `β` at the parameter. -/
def pushParam (p : TubeDomain) : TubeDomain :=
  (p.1, ⟨(1 + marginHeight p.1 * (2 / max ‖(p.2 : ℂ)‖ 1 - 1)) • (p.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg
      (by linarith [(pushFactor_bounds p).1]), mul_comm]
    exact (pushFactor_bounds p).2⟩)

theorem continuous_pushParam : Continuous pushParam := by
  have hw : Continuous fun p : TubeDomain => (p.2 : ℂ) := continuous_subtype_val.comp continuous_snd
  have hc : Continuous fun p : TubeDomain =>
      1 + marginHeight p.1 * (2 / max ‖(p.2 : ℂ)‖ 1 - 1) :=
    continuous_const.add ((continuous_marginHeight.comp continuous_fst).mul
      ((continuous_const.div (hw.norm.max continuous_const) fun p =>
        (zero_lt_one.trans_le (le_max_right _ _)).ne').sub continuous_const))
  exact continuous_fst.prodMk ((hc.smul hw).subtype_mk _)

theorem norm_pushParam {p : TubeDomain} (hp : 1 ≤ ‖(p.2 : ℂ)‖) :
    ‖((pushParam p).2 : ℂ)‖ = ‖(p.2 : ℂ)‖ + marginHeight p.1 * (2 - ‖(p.2 : ℂ)‖) := by
  show ‖(1 + marginHeight p.1 * (2 / max ‖(p.2 : ℂ)‖ 1 - 1)) • (p.2 : ℂ)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by linarith [(pushFactor_bounds p).1]), max_eq_left hp]
  field_simp

theorem one_le_norm_pushParam {p : TubeDomain} (hp : 1 ≤ ‖(p.2 : ℂ)‖) :
    1 + marginHeight p.1 ≤ ‖((pushParam p).2 : ℂ)‖ := by
  rw [norm_pushParam hp]
  nlinarith [marginHeight_le p.1, marginHeight_nonneg p.1]

theorem pushParam_injOn : InjOn pushParam {p | 1 ≤ ‖(p.2 : ℂ)‖} := by
  rintro ⟨t, w⟩ hp ⟨s, v⟩ hq e
  obtain rfl : t = s := congrArg Prod.fst e
  have hn := congrArg (fun r : TubeDomain => ‖(r.2 : ℂ)‖) e
  simp only [norm_pushParam hp, norm_pushParam hq] at hn
  have hwv : ‖(w : ℂ)‖ = ‖(v : ℂ)‖ := by nlinarith [marginHeight_le t]
  have e2 := congrArg (fun r : TubeDomain => (r.2 : ℂ)) e
  simp only [pushParam, hwv] at e2
  have hc : 0 < 1 + marginHeight t * (2 / max ‖(v : ℂ)‖ 1 - 1) := by
    linarith [(pushFactor_bounds (t, v)).1]
  exact Prod.ext rfl (Subtype.ext (smul_right_injective ℂ hc.ne' e2))

/-- The push moves nothing at the ends and on the outer circles. -/
theorem pushParam_eq_self {p : TubeDomain}
    (hp : p.1 = 0 ∨ p.1 = 1 ∨ ‖(p.2 : ℂ)‖ = 2) : pushParam p = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show (1 + marginHeight p.1 * (2 / max ‖(p.2 : ℂ)‖ 1 - 1)) • (p.2 : ℂ) = p.2
  rcases hp with h | h | h
  · rw [marginHeight_eq_zero_iff.2 (Or.inl h), zero_mul, add_zero, one_smul]
  · rw [marginHeight_eq_zero_iff.2 (Or.inr h), zero_mul, add_zero, one_smul]
  · rw [h, max_eq_left one_le_two, div_self two_ne_zero, sub_self, mul_zero, add_zero, one_smul]

/-- A point at least at the height of the swelling is pushed to. -/
theorem exists_pushParam_eq {p : TubeDomain} (hp : 1 + marginHeight p.1 ≤ ‖(p.2 : ℂ)‖) :
    ∃ q : TubeDomain, 1 ≤ ‖(q.2 : ℂ)‖ ∧ pushParam q = p := by
  have hb := marginHeight_nonneg p.1
  have hb' := marginHeight_le p.1
  have hs := mem_closedBall_zero_iff.1 p.2.2
  set s := ‖(p.2 : ℂ)‖ with hsd
  set b := marginHeight p.1 with hbd
  let r := (s - 2 * b) / (1 - b)
  have hr : 1 ≤ r := (one_le_div (by linarith)).2 (by linarith)
  have hr2 : r ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have e : r * (1 - b) = s - 2 * b := div_mul_cancel₀ _ (by linarith)
  have hn : ‖(r / s) • (p.2 : ℂ)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
      ← hsd, div_mul_cancel₀ _ (by linarith)]
  refine ⟨(p.1, ⟨(r / s) • (p.2 : ℂ), mem_closedBall_zero_iff.2 (hn.trans_le hr2)⟩),
    hr.trans hn.ge, Prod.ext rfl (Subtype.ext ?_)⟩
  show (1 + b * (2 / max ‖(r / s) • (p.2 : ℂ)‖ 1 - 1)) • ((r / s) • (p.2 : ℂ)) = p.2
  rw [hn, max_eq_left hr, smul_smul]
  have : (1 + b * (2 / r - 1)) * (r / s) = 1 := by
    have h0 : r ≠ 0 := by linarith
    have h1 : s ≠ 0 := by linarith
    field_simp
    linarith
  rw [this, one_smul]

/-- The parameter of the tube over a point of the disc of a lens. -/
def lensTime (z : closedBall (0 : ℂ) 1) : I :=
  ⟨Real.arccos (z : ℂ).re / Real.pi, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩

theorem continuous_lensTime : Continuous lensTime :=
  Continuous.subtype_mk ((Real.continuous_arccos.comp
    (Complex.continuous_re.comp continuous_subtype_val)).div_const _) _

theorem abs_im_le_marginHeight (z : closedBall (0 : ℂ) 1) :
    |(z : ℂ).im| / 2 ≤ marginHeight (lensTime z) ∧
      (‖(z : ℂ)‖ < 1 → |(z : ℂ).im| / 2 < marginHeight (lensTime z)) := by
  have hz := mem_closedBall_zero_iff.1 z.2
  have e : marginHeight (lensTime z) = √(1 - (z : ℂ).re ^ 2) / 2 := by
    unfold marginHeight lensTime
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arccos]
  have hn : ‖(z : ℂ)‖ ^ 2 = (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e]
  constructor
  · have : |(z : ℂ).im| ≤ √(1 - (z : ℂ).re ^ 2) := Real.abs_le_sqrt (by
      nlinarith [norm_nonneg (z : ℂ)])
    linarith
  · intro h
    have : |(z : ℂ).im| < √(1 - (z : ℂ).re ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [norm_nonneg (z : ℂ)])
    linarith

/-- The point of a lens over a point of the unit disc at an angle. -/
def lensParam (z : closedBall (0 : ℂ) 1) (ζ : Circle) : TubeDomain :=
  (lensTime z, ⟨(1 + |(z : ℂ).im| / 2) • (ζ : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith [(abs_im_le_marginHeight z).1, marginHeight_le (lensTime z)]⟩)

theorem continuous_lensParam :
    Continuous fun p : Circle × closedBall (0 : ℂ) 1 => lensParam p.2 p.1 :=
  (continuous_lensTime.comp continuous_snd).prodMk (Continuous.subtype_mk (Continuous.smul
    (continuous_const.add ((Complex.continuous_im.comp
      (continuous_subtype_val.comp continuous_snd)).abs.div_const _))
    (continuous_subtype_val.comp continuous_fst)) _)

theorem norm_lensParam (z : closedBall (0 : ℂ) 1) (ζ : Circle) :
    ‖((lensParam z ζ).2 : ℂ)‖ = 1 + |(z : ℂ).im| / 2 := by
  show ‖(1 + |(z : ℂ).im| / 2) • (ζ : ℂ)‖ = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by positivity)]

/-- Points of a lens on one side of the middle line are determined by their parameters. -/
theorem lensParam_eq {z z' : closedBall (0 : ℂ) 1} {ζ ζ' : Circle}
    (h : lensParam z ζ = lensParam z' ζ') :
    (z : ℂ).re = (z' : ℂ).re ∧ |(z : ℂ).im| = |(z' : ℂ).im| ∧ ζ = ζ' := by
  have ht : Real.arccos (z : ℂ).re / Real.pi = Real.arccos (z' : ℂ).re / Real.pi :=
    congrArg (fun p : TubeDomain => (p.1 : ℝ)) h
  have hn := congrArg (fun p : TubeDomain => ‖(p.2 : ℂ)‖) h
  simp only [norm_lensParam] at hn
  have hi : |(z : ℂ).im| = |(z' : ℂ).im| := by linarith
  have hb : ∀ u : closedBall (0 : ℂ) 1, (u : ℂ).re ∈ Icc (-1 : ℝ) 1 := fun u =>
    abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 u.2))
  refine ⟨(Real.arccos_inj (hb z).1 (hb z).2 (hb z').1 (hb z').2).1
    ((div_left_inj' Real.pi_ne_zero).1 ht), hi, ?_⟩
  · have e2 := congrArg (fun p : TubeDomain => (p.2 : ℂ)) h
    simp only [lensParam, hi] at e2
    have hc : (1 + |(z' : ℂ).im| / 2 : ℝ) ≠ 0 := by positivity
    exact Circle.ext (smul_right_injective ℂ hc e2)

/-- A point not above the swelling is in the lens, on the middle line or on either side. -/
theorem exists_lensParam_eq {p : TubeDomain} (h1 : 1 ≤ ‖(p.2 : ℂ)‖)
    (h2 : ‖(p.2 : ℂ)‖ ≤ 1 + marginHeight p.1) (upper : Bool) :
    ∃ (z : closedBall (0 : ℂ) 1) (ζ : Circle), lensParam z ζ = p ∧
      (if upper then 0 ≤ (z : ℂ).im else (z : ℂ).im ≤ 0) := by
  set r := ‖(p.2 : ℂ)‖ with hrd
  let u : ℝ := if upper then 2 * (r - 1) else -(2 * (r - 1))
  let z : ℂ := ⟨Real.cos (Real.pi * p.1), u⟩
  have hu : |u| = 2 * (r - 1) := by
    simp only [u]; split_ifs <;> simp [abs_of_nonneg, show (0 : ℝ) ≤ r - 1 by linarith]
  have hz : ‖z‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    have hu2 : u * u = (2 * (r - 1)) ^ 2 := by rw [← hu, sq_abs, sq]
    have hle : 2 * (r - 1) ≤ Real.sin (Real.pi * p.1) := by
      unfold marginHeight at h2; linarith
    show Real.cos (Real.pi * p.1) * Real.cos (Real.pi * p.1) + u * u ≤ 1
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * p.1)]
  have hζ : ‖(r⁻¹ : ℝ) • (p.2 : ℂ)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← hrd, inv_mul_cancel₀ (by linarith)]
  refine ⟨⟨z, mem_closedBall_zero_iff.2 hz⟩,
    ⟨(r⁻¹ : ℝ) • (p.2 : ℂ), by simpa [Submonoid.unitSphere] using hζ⟩,
    Prod.ext (Subtype.ext ?_) (Subtype.ext ?_), ?_⟩
  · show Real.arccos (Real.cos (Real.pi * p.1)) / Real.pi = p.1
    rw [Real.arccos_cos (mul_nonneg Real.pi_pos.le p.1.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le p.1.2.2), mul_div_cancel_left₀ _ Real.pi_ne_zero]
  · show (1 + |u| / 2) • ((r⁻¹ : ℝ) • (p.2 : ℂ)) = p.2
    rw [hu, smul_smul, show (1 + 2 * (r - 1) / 2) * r⁻¹ = 1 by
      rw [show 1 + 2 * (r - 1) / 2 = r by ring]; exact mul_inv_cancel₀ (by linarith), one_smul]
  · show if upper then 0 ≤ u else u ≤ 0
    cases upper <;> simp [u] <;> linarith

/-- On the rim of the disc a lens point is a pushed side point. -/
theorem lensParam_exp {φ : ℝ} (ζ : Circle) (hφ : φ ∈ Icc 0 Real.pi) {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ).re = Real.cos φ ∧ |(z : ℂ).im| = Real.sin φ) (h : φ / Real.pi ∈ Icc (0 : ℝ) 1) :
    lensParam z ζ = pushParam (BottomTopTangle.sideParam ⟨φ / Real.pi, h⟩ ζ) := by
  have ht : lensTime z = ⟨φ / Real.pi, h⟩ := Subtype.ext (by
    show Real.arccos (z : ℂ).re / Real.pi = _
    rw [hz.1, Real.arccos_cos hφ.1 hφ.2])
  refine Prod.ext ht (Subtype.ext ?_)
  show (1 + |(z : ℂ).im| / 2) • (ζ : ℂ) =
    (1 + marginHeight ⟨φ / Real.pi, h⟩ * (2 / max ‖(ζ : ℂ)‖ 1 - 1)) • (ζ : ℂ)
  rw [hz.2, Circle.norm_coe, max_self, div_one, marginHeight]
  congr 1
  rw [show Real.pi * ((⟨φ / Real.pi, h⟩ : I) : ℝ) = φ from mul_div_cancel₀ _ Real.pi_ne_zero]
  ring

variable {g f : ℕ}

/-- **The margin push.** An injective self-map of the exterior pushes radially in the margins of
the tubes on the face `top` and moves nothing else. -/
theorem exists_marginPush (T : BottomTopTangle g f) (top : Bool) :
    ∃ Ψ : C(T.exterior, T.exterior), Function.Injective Ψ ∧
      (∀ a, ArcIndex.isTop a = top → ∀ p (hp : T.tube a p ∈ T.exterior),
        (Ψ ⟨_, hp⟩ : T.carrier) = T.tube a (pushParam p)) ∧
      ∀ x : T.exterior, (∀ a, ArcIndex.isTop a = top → ∀ p : TubeDomain,
        ‖(p.2 : ℂ)‖ < 2 → (x : T.carrier) ≠ T.tube a p) → Ψ x = x := by
  classical
  let A := {a : ArcIndex g f // ArcIndex.isTop a = top}
  let D : Set TubeDomain := {p | 1 ≤ ‖(p.2 : ℂ)‖}
  have hD : IsClosed D :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  let b : A × D → T.exterior := fun q => ⟨T.tube q.1.1 q.2.1, T.tube_mem_exterior _ _ q.2.2⟩
  have hb : Continuous b := Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun a =>
    (T.tube a.1).continuous.comp continuous_subtype_val) _
  have hbi : Function.Injective b := fun q q' e => by
    have e' := T.isEmbedding_tube.injective (a₁ := (q.1.1, q.2.1)) (a₂ := (q'.1.1, q'.2.1))
      (congrArg Subtype.val e :)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
  have hmem : ∀ q : A × D, T.tube q.1.1 (pushParam q.2.1) ∈ T.exterior := fun q =>
    T.tube_mem_exterior _ _ (le_trans (le_add_of_nonneg_right (marginHeight_nonneg _))
      (one_le_norm_pushParam q.2.2))
  let u : A × D → T.exterior := fun q => ⟨_, hmem q⟩
  have hu : Continuous u := Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun a =>
    (T.tube a.1).continuous.comp (continuous_pushParam.comp continuous_subtype_val)) _
  let Z : Set T.exterior := {x | ∀ a : A, (x : T.carrier) ∉ range (T.tube a.1 ∘ margin)}
  have hZ : IsClosed Z := by
    show IsClosed {x : T.exterior | ∀ a : A, _}
    rw [ofPred_forall]
    exact isClosed_iInter fun a =>
      ((T.isOpenMap_margin a.1).isOpen_range.preimage continuous_subtype_val).isClosed_compl
  have hcov : range b ∪ Z = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ Z
    · exact Or.inr hx
    · simp only [Z, mem_ofPred_eq, not_forall, not_not] at hx
      obtain ⟨a, q, hq⟩ := hx
      refine Or.inl ⟨(a, ⟨margin q, (T.tube_mem_exterior_iff a.1 (margin q)).1 ?_⟩), Subtype.ext hq⟩
      show (T.tube a.1 ∘ margin) q ∈ T.exterior
      rw [hq]
      exact x.2
  have hrim : ∀ q : A × D, b q ∈ Z → ‖(q.2.1.2 : ℂ)‖ = 2 := fun q hq => by
    refine le_antisymm (mem_closedBall_zero_iff.1 q.2.1.2.2) (not_lt.1 fun hlt => hq q.1 ?_)
    exact ⟨(q.2.1.1, ⟨(q.2.1.2 : ℂ), mem_ball_zero_iff.2 hlt⟩), rfl⟩
  obtain ⟨Ψ, hΨb, hΨZ⟩ := exists_map_of_cover hb hbi hZ hcov hu (v := id) continuousOn_id
    fun q hq => Subtype.ext (congrArg (T.tube q.1.1)
      (pushParam_eq_self (Or.inr (Or.inr (hrim q hq)))))
  have hpair : ∀ q : A × D, ∀ y ∈ Z, u q = y → b q = y := fun q y hy e => by
    have hn : ‖((pushParam q.2.1).2 : ℂ)‖ = 2 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 (pushParam q.2.1).2.2) (not_lt.1 fun hlt => ?_)
      exact hy q.1 ⟨(q.2.1.1, ⟨_, mem_ball_zero_iff.2 hlt⟩), (congrArg Subtype.val e :)⟩
    rw [norm_pushParam q.2.2] at hn
    have h2 : ‖(q.2.1.2 : ℂ)‖ = 2 := by
      nlinarith [marginHeight_le q.2.1.1, marginHeight_nonneg q.2.1.1,
        mem_closedBall_zero_iff.1 q.2.1.2.2]
    rw [← e]
    exact Subtype.ext (congrArg (T.tube q.1.1) (pushParam_eq_self (Or.inr (Or.inr h2))).symm)
  refine ⟨Ψ, fun x y e => ?_, fun a ha p hp => ?_, fun x hx => ?_⟩
  · rcases hcov.symm.subset (mem_univ x) with ⟨q, rfl⟩ | hx <;>
      rcases hcov.symm.subset (mem_univ y) with ⟨q', rfl⟩ | hy
    · rw [hΨb, hΨb] at e
      have e' := T.isEmbedding_tube.injective (a₁ := (q.1.1, pushParam q.2.1))
        (a₂ := (q'.1.1, pushParam q'.2.1)) (congrArg Subtype.val e :)
      obtain ⟨e1, e2⟩ := Prod.mk.inj e'
      exact congrArg b (Prod.ext (Subtype.ext e1) (Subtype.ext (pushParam_injOn q.2.2 q'.2.2 e2)))
    · rw [hΨb, hΨZ y hy] at e
      exact hpair q y hy e
    · rw [hΨZ x hx, hΨb] at e
      exact (hpair q' x hx e.symm).symm
    · rwa [hΨZ x hx, hΨZ y hy] at e
  · exact congrArg Subtype.val (hΨb (⟨a, ha⟩, ⟨p, (T.tube_mem_exterior_iff a p).1 hp⟩))
  · exact hΨZ x fun a ⟨q, hq⟩ => hx a.1 a.2 (margin q) (mem_ball_zero_iff.1 q.2.2) hq.symm

end StatementNotions.Tubes

end
