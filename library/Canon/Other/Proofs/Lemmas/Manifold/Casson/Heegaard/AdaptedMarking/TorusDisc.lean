import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.TorusGenerators

/-!
# Round discs about the puncture of the torus

In the angle coordinate `z ↦ (exp (i re z), exp (i im z))` the puncture is the closed unit disc
and the outer torus is the outside of the open disc of radius `5 / 4`. The ring of radii between
`9 / 8` and `5 / 4` is a punctured plane turned inside out.

## Main definitions

* `Canon.CassonHeegaard.torusAngle`, `Canon.CassonHeegaard.ringChart`
-/

noncomputable section

open Set Function Metric Topology
open scoped ComplexConjugate

namespace Canon.CassonHeegaard

/-- The angle coordinate of the torus. -/
def torusAngle (z : ℂ) : Circle × Circle := (Circle.exp z.re, Circle.exp z.im)

/-- The angle coordinate is continuous. -/
@[fun_prop]
theorem continuous_torusAngle : Continuous torusAngle := by
  unfold torusAngle; fun_prop

/-- The angle coordinate is open. -/
theorem isOpenMap_torusAngle : IsOpenMap torusAngle :=
  (isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp
    Complex.equivRealProdCLM.toHomeomorph.isOpenMap

/-- Angles in a disc of radius below a half turn are read back. -/
theorem injOn_torusAngle : InjOn torusAngle (closedBall 0 (3 / 2)) := by
  have key : ∀ a b : ℝ, |a| ≤ 3 / 2 → |b| ≤ 3 / 2 → Circle.exp a = Circle.exp b → a = b := by
    intro a b ha hb e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    have hπ := Real.pi_gt_three
    have h1 := abs_le.1 ha
    have h2 := abs_le.1 hb
    have h3 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by constructor <;> nlinarith
    have : -1 < m ∧ m < 1 := by exact_mod_cast h3
    obtain rfl : m = 0 := by omega
    simpa using hm
  intro z hz w hw e
  rw [mem_closedBall_zero_iff] at hz hw
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  exact Complex.ext
    (key _ _ ((Complex.abs_re_le_norm z).trans hz) ((Complex.abs_re_le_norm w).trans hw) e1)
    (key _ _ ((Complex.abs_im_le_norm z).trans hz) ((Complex.abs_im_le_norm w).trans hw) e2)

/-- Membership in a disc of the torus is read off the angle. -/
theorem torusAngle_mem_image_iff {z : ℂ} (hz : ‖z‖ ≤ 3 / 2) {s : Set ℂ}
    (hs : s ⊆ closedBall 0 (3 / 2)) : torusAngle z ∈ torusAngle '' s ↔ z ∈ s :=
  ⟨fun ⟨_, hw, e⟩ => injOn_torusAngle (hs hw) (mem_closedBall_zero_iff.2 hz) e ▸ hw,
    mem_image_of_mem _⟩

/-- The puncture is the closed unit disc. -/
theorem puncture_eq : puncture = torusAngle '' closedBall 0 1 := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v.1, v.2⟩, by
      rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq]
      exact Real.sqrt_le_one.2 hv, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z.re, z.im), ?_, rfl⟩
    rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq] at hz
    exact Real.sqrt_le_one.1 hz

/-- The outer torus is the outside of the open disc of radius `5 / 4`. -/
theorem outerTorus_eq : outerTorus = (torusAngle '' ball 0 (5 / 4))ᶜ := by
  ext p
  constructor
  · rintro h ⟨z, hz, e⟩
    refine h (z.re, z.im) ?_ e
    rw [mem_ball_zero_iff] at hz
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  · intro h v hv e
    refine h ⟨⟨v.1, v.2⟩, ?_, e⟩
    rw [mem_ball_zero_iff, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by norm_num)]
    norm_num at hv ⊢
    linarith

/-- A closed disc about the puncture is closed in the torus. -/
theorem isClosed_image_closedBall (r : ℝ) : IsClosed (torusAngle '' closedBall 0 r) :=
  ((isCompact_closedBall _ _).image continuous_torusAngle).isClosed

/-- The outside of an open disc about the puncture is compact. -/
theorem isCompact_compl_image_ball (r : ℝ) : IsCompact (torusAngle '' ball 0 r)ᶜ :=
  (isOpenMap_torusAngle _ isOpen_ball).isClosed_compl.isCompact

/-- The outside of an open disc of radius above one misses the puncture. -/
theorem compl_image_ball_subset {r : ℝ} (hr : 1 < r) :
    (torusAngle '' ball 0 r)ᶜ ⊆ punctureᶜ :=
  compl_subset_compl.2 (puncture_eq ▸ image_mono (closedBall_subset_ball hr))

/-- The reflection is conjugation in angles. -/
theorem reflectTorus_torusAngle (z : ℂ) : reflectTorus (torusAngle z) = torusAngle (conj z) := by
  simp [reflectTorus, torusAngle, Circle.exp_neg]

/-- The reflection is an involution. -/
theorem involutive_reflectTorus : Involutive reflectTorus := fun p => by simp [reflectTorus]

/-- The reflection keeps each round disc. -/
theorem reflectTorus_mem_image_iff {s : Set ℂ} (hs : ∀ z ∈ s, conj z ∈ s) {p : Circle × Circle} :
    reflectTorus p ∈ torusAngle '' s ↔ p ∈ torusAngle '' s := by
  constructor <;> rintro ⟨z, hz, e⟩ <;> refine ⟨conj z, hs z hz, ?_⟩ <;>
    rw [← reflectTorus_torusAngle, e]
  exact involutive_reflectTorus p

/-- The radius in the ring of a point of the plane. -/
def ringRadius (t : ℝ) : ℝ := 9 / 8 + 1 / (8 * (1 + t))

/-- The ring radius falls from `5 / 4` towards `9 / 8`. -/
theorem ringRadius_mem {t : ℝ} (ht : 0 < t) : ringRadius t ∈ Ioo (9 / 8 : ℝ) (5 / 4) := by
  have h : 1 / (8 * (1 + t)) < 1 / 8 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  constructor <;> rw [ringRadius]
  · linarith [show 0 < 1 / (8 * (1 + t)) by positivity]
  · linarith

/-- The inverse of the ring radius. -/
def ringHeight (ρ : ℝ) : ℝ := 1 / (8 * (ρ - 9 / 8)) - 1

/-- The height of a radius of the ring is positive. -/
theorem ringHeight_pos {ρ : ℝ} (h : ρ ∈ Ioo (9 / 8 : ℝ) (5 / 4)) : 0 < ringHeight ρ :=
  sub_pos.2 ((one_lt_div (by linarith [h.1])).2 (by linarith [h.2]))

/-- The punctured plane onto the ring, direction kept, the origin at radius `5 / 4`. -/
def ringChart : OpenPartialHomeomorph ℂ ℂ where
  toFun z := ((ringRadius ‖z‖ / ‖z‖ : ℝ) : ℂ) * z
  invFun w := ((ringHeight ‖w‖ / ‖w‖ : ℝ) : ℂ) * w
  source := {0}ᶜ
  target := {w | ‖w‖ ∈ Ioo (9 / 8 : ℝ) (5 / 4)}
  map_source' z hz := by
    have h : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hr := ringRadius_mem h
    rw [mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (by linarith [hr.1]) h), div_mul_cancel₀ _ h.ne']
    exact hr
  map_target' w hw := by
    have h : 0 < ‖w‖ := by linarith [hw.1]
    exact mul_ne_zero (by exact_mod_cast (div_pos (ringHeight_pos hw) h).ne') (norm_pos_iff.1 h)
  left_inv' z hz := by
    have h : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hr := ringRadius_mem h
    have hn : ‖((ringRadius ‖z‖ / ‖z‖ : ℝ) : ℂ) * z‖ = ringRadius ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (by linarith [hr.1]) h), div_mul_cancel₀ _ h.ne']
    rw [hn, ← mul_assoc, ← Complex.ofReal_mul]
    have : ringHeight (ringRadius ‖z‖) = ‖z‖ := by
      rw [ringHeight, ringRadius]; field_simp; ring
    rw [this, show ‖z‖ / ringRadius ‖z‖ * (ringRadius ‖z‖ / ‖z‖) = 1 by
      rw [div_mul_div_cancel₀ (by linarith [hr.1]), div_self h.ne'], Complex.ofReal_one, one_mul]
  right_inv' w hw := by
    have h : 0 < ‖w‖ := by linarith [hw.1]
    have ht := ringHeight_pos hw
    have hn : ‖((ringHeight ‖w‖ / ‖w‖ : ℝ) : ℂ) * w‖ = ringHeight ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos ht h),
        div_mul_cancel₀ _ h.ne']
    rw [hn, ← mul_assoc, ← Complex.ofReal_mul]
    have h9 : (‖w‖ * 8 - 9) ≠ 0 := by linarith [hw.1]
    have : ringRadius (ringHeight ‖w‖) = ‖w‖ := by
      rw [ringHeight, ringRadius]
      field_simp
      ring_nf
      rw [inv_inv]; ring
    rw [this, show ‖w‖ / ringHeight ‖w‖ * (ringHeight ‖w‖ / ‖w‖) = 1 by
      rw [div_mul_div_cancel₀ ht.ne', div_self h.ne'], Complex.ofReal_one, one_mul]
  open_source := isOpen_compl_singleton
  open_target := isOpen_Ioo.preimage continuous_norm
  continuousOn_toFun := by
    refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_id
    have : ∀ z ∈ ({0}ᶜ : Set ℂ), ‖z‖ ≠ 0 := fun z hz => norm_ne_zero_iff.2 hz
    refine ((continuousOn_const.add (continuousOn_const.div ?_ fun z _ => ?_)).div
      continuous_norm.continuousOn this)
    · fun_prop
    · positivity
  continuousOn_invFun := by
    refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_id
    refine (((continuousOn_const.div ?_ fun w hw => ?_).sub continuousOn_const).div
      continuous_norm.continuousOn fun w hw => by linarith [hw.1])
    · fun_prop
    · have := hw.1; linarith

/-- The radius of a point of the ring chart. -/
theorem norm_ringChart {z : ℂ} (hz : z ≠ 0) : ‖ringChart z‖ = ringRadius ‖z‖ := by
  have h : 0 < ‖z‖ := norm_pos_iff.2 hz
  show ‖((ringRadius ‖z‖ / ‖z‖ : ℝ) : ℂ) * z‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (by linarith [(ringRadius_mem h).1]) h), div_mul_cancel₀ _ h.ne']

/-- The ring chart commutes with conjugation. -/
theorem ringChart_conj (z : ℂ) : ringChart (conj z) = conj (ringChart z) := by
  show ((ringRadius ‖conj z‖ / ‖conj z‖ : ℝ) : ℂ) * conj z =
    conj (((ringRadius ‖z‖ / ‖z‖ : ℝ) : ℂ) * z)
  rw [Complex.norm_conj, map_mul, Complex.conj_ofReal]

end Canon.CassonHeegaard

end
