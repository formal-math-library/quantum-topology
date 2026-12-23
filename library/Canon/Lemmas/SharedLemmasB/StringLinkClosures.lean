import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Tangle.Tube.ExtendedString
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Singular string links and their closures

Curves that run down through a box like the strings of a string link, and are vertical near their
ends, are closed up outside the box, each in a vertical plane of its own.  The closed curves form a
singular link with `k` double points exactly when the curves in the box form a singular string link
with `k` double points.

## Main definitions

* `SharedLemmasB.StringLinkClosures.closed`: the closed curves.

## Main results

* `SharedLemmasB.StringLinkClosures.exists_singularLink_iff`: they form a singular link exactly when
  the curves in the box form a singular string link.
* `SharedLemmasB.StringLinkClosures.exists_singularLink`: the closure of a singular string link.
-/

open Filter Knot Real Set
open scoped ContDiff Manifold Topology

namespace SharedLemmasB.StringLinkClosures

variable {n k : ℕ} {p : Fin n → ℝ} {σ : Fin n → ℝ → ℝ × ℝ × ℝ} {i : Fin n} {a c h t : ℝ}

/-- The number `c` up to `1 / 2`, and `1` from `3 / 4` on. -/
noncomputable def stop (c : ℝ) : ℝ := c + smoothTransition (4 * c - 2) * (1 - c)

/-- Numbers up to `1 / 2` are not changed. -/
theorem stop_of_le (hc : c ≤ 1 / 2) : stop c = c := by
  rw [stop, smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

/-- Numbers from `3 / 4` on become one. -/
theorem stop_of_ge (hc : 3 / 4 ≤ c) : stop c = 1 := by
  rw [stop, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Numbers up to one do not decrease. -/
theorem le_stop (hc : c ≤ 1) : c ≤ stop c :=
  le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.2 hc))

/-- A closed curve in the plane over `a` that runs down the vertical line where the sine is at most
`1 / 2` in absolute value and the cosine is positive. -/
noncomputable def loop (a h t : ℝ) : ℝ × ℝ × ℝ := (a, stop (cos t) - 1, h * (1 / 2 - sin t))

/-- The angles at which the closed curves are in the box. -/
def window : Set ℝ := {t | 0 < cos t ∧ |sin t| < 1 / 2}

open Classical in
/-- The curves `σ` in the box of height `h`, closed up outside the box. -/
noncomputable def closed (p : Fin n → ℝ) (h : ℝ) (σ : Fin n → ℝ → ℝ × ℝ × ℝ) (i : Fin n) (t : ℝ) :
    ℝ × ℝ × ℝ :=
  if t ∈ window then σ i (sin t + 1 / 2) else loop (p i) h t

/-- In the box the closed curves are the given ones. -/
theorem closed_of_mem (ht : t ∈ window) : closed p h σ i t = σ i (sin t + 1 / 2) :=
  if_pos ht

/-- Outside the box they run in planes. -/
theorem closed_of_not_mem (ht : t ∉ window) : closed p h σ i t = loop (p i) h t :=
  if_neg ht

/-- The closed curves are periodic. -/
theorem periodic_closed (i : Fin n) : Function.Periodic (closed p h σ i) (2 * π) := fun t => by
  simp [closed, loop, window]

/-- An angle in the window belongs to an inner point of the unit interval. -/
theorem sin_add_half_mem (ht : t ∈ window) : sin t + 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
  have := abs_lt.1 ht.2
  constructor <;> linarith

/-- Where the sine is small the cosine is large. -/
theorem cos_ge (h0 : 0 < cos t) (h1 : |sin t| ≤ 1 / 2) : 3 / 4 ≤ cos t := by
  have h2 := sin_sq_add_cos_sq t
  have h3 : sin t ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 h1).1]) (abs_le.1 h1).2
  nlinarith

/-- The closed curve in a plane is smooth. -/
theorem contDiff_loop (a h : ℝ) : ContDiff ℝ ∞ (loop a h) := by
  have hc : ContDiff ℝ ∞ fun t => stop (cos t) :=
    contDiff_cos.add ((smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_cos).sub contDiff_const)).mul (contDiff_const.sub contDiff_cos))
  exact contDiff_const.prodMk ((hc.sub contDiff_const).prodMk
    (contDiff_const.mul (contDiff_const.sub contDiff_sin)))

/-- The closed curve in a plane is regular. -/
theorem deriv_loop_ne_zero (hh : 0 < h) (t : ℝ) : deriv (loop a h) t ≠ 0 := by
  intro h0
  have h1 : HasDerivAt (loop a h) 0 t :=
    h0 ▸ ((contDiff_loop a h).differentiable (by simp) t).hasDerivAt
  have h2 : cos t = 0 := by
    have h3 := (HasFDerivAt.hasDerivAt h1.snd.snd).unique
      (((hasDerivAt_sin t).const_sub (1 / 2)).const_mul h)
    simpa [hh.ne'] using h3.symm
  have h3 : HasDerivAt (fun t => stop (cos t) - 1) (-sin t) t := by
    refine ((hasDerivAt_cos t).sub_const 1).congr_of_eventuallyEq ?_
    filter_upwards [continuous_cos.continuousAt.eventually_lt_const
      (show cos t < 1 / 2 by rw [h2]; norm_num)] with s hs
    rw [stop_of_le hs.le]
  have h4 : sin t = 0 := by simpa using ((HasFDerivAt.hasDerivAt h1.snd.fst).unique h3).symm
  simpa [h2, h4] using sin_sq_add_cos_sq t

/-- The curves `σ` are vertical near their ends. -/
def IsVertical (p : Fin n → ℝ) (h : ℝ) (σ : Fin n → ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ ε > 0, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, s < ε ∨ 1 - ε < s → σ i s = (p i, 0, h * (1 - s))

/-- The window is open. -/
theorem isOpen_window : IsOpen window :=
  (isOpen_lt continuous_const continuous_cos).inter (isOpen_lt continuous_sin.abs continuous_const)

/-- Near an angle outside the window the closed curves run in planes. -/
theorem closed_eventuallyEq (hv : IsVertical p h σ) (ht : t ∉ window) :
    closed p h σ i =ᶠ[𝓝 t] loop (p i) h := by
  obtain ⟨ε, hε, hv⟩ := hv
  have h1 : ∀ᶠ s in 𝓝 t, s ∈ window → 1 / 2 - ε < |sin s| := by
    by_cases h0 : 1 / 2 ≤ |sin t|
    · filter_upwards [continuous_sin.abs.continuousAt.eventually_const_lt
        (show 1 / 2 - ε < |sin t| by linarith)] with s hs _ using hs
    · have h2 : cos t ≤ 0 := not_lt.1 fun hc => ht ⟨hc, not_le.1 h0⟩
      have h3 : cos t < 0 := h2.lt_of_ne fun hc => by
        nlinarith [sin_sq_add_cos_sq t, sq_abs (sin t), abs_nonneg (sin t), not_le.1 h0]
      filter_upwards [continuous_cos.continuousAt.eventually_lt_const h3] with s hs hs'
      exact absurd hs'.1 hs.not_gt
  filter_upwards [h1] with s hs
  by_cases hw : s ∈ window
  · rw [closed_of_mem hw, hv i _ (Ioo_subset_Icc_self (sin_add_half_mem hw)), loop,
      stop_of_ge (cos_ge hw.1 hw.2.le), sub_self, show 1 - (sin s + 1 / 2) = 1 / 2 - sin s by ring]
    rcases lt_abs.1 (hs hw) with h2 | h2
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  · exact closed_of_not_mem hw

/-- The closed curves are smooth. -/
theorem contDiff_closed (hσ : ContDiff ℝ ∞ (σ i)) (hv : IsVertical p h σ) :
    ContDiff ℝ ∞ (closed p h σ i) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ window
  · exact (hσ.comp (contDiff_sin.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_window.mem_nhds ht) fun s hs => closed_of_mem hs)
  · exact (contDiff_loop _ _).contDiffAt.congr_of_eventuallyEq (closed_eventuallyEq hv ht)

/-- The velocity of the closed curves in the box. -/
theorem deriv_closed (hσ : ContDiff ℝ ∞ (σ i)) (ht : t ∈ window) :
    deriv (closed p h σ i) t = cos t • deriv (σ i) (sin t + 1 / 2) := by
  have h1 : HasDerivAt (fun t => σ i (sin t + 1 / 2)) (cos t • deriv (σ i) (sin t + 1 / 2)) t :=
    HasDerivAt.scomp t (hσ.differentiable (by simp) _).hasDerivAt ((hasDerivAt_sin t).add_const _)
  exact (h1.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_window.mem_nhds ht) fun s hs => closed_of_mem hs)).deriv

/-- The closed curves are regular. -/
theorem deriv_closed_ne_zero (hσ : TangleB.Tube.IsStrands p h σ) (hv : IsVertical p h σ)
    (i : Fin n) (t : ℝ) : deriv (closed p h σ i) t ≠ 0 := by
  by_cases ht : t ∈ window
  · rw [deriv_closed (hσ.contDiff i) ht]
    exact smul_ne_zero ht.1.ne'
      (hσ.deriv_ne_zero i _ (Ioo_subset_Icc_self (sin_add_half_mem ht)))
  · rw [(closed_eventuallyEq hv ht).deriv_eq]
    exact deriv_loop_ne_zero hσ.height_pos t

/-- Outside the window the closed curves are not in the open box. -/
theorem loop_notMem_openBox (hh : 0 < h) (ht : t ∉ window) : loop a h t ∉ TangleB.openBox 1 h := by
  rintro ⟨-, -, h1, -, h2, h3⟩
  simp only [loop] at h1 h2 h3
  have h4 : |sin t| < 1 / 2 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  have h5 : ¬0 < cos t := fun hc => ht ⟨hc, h4⟩
  rw [stop_of_le (by linarith)] at h1
  linarith

/-- Parameters with the same cosine and sine are the same point of the circles. -/
theorem sameParam_of_cos_sin {q r : Fin n × ℝ} (h1 : q.1 = r.1) (hc : cos q.2 = cos r.2)
    (hs : sin q.2 = sin r.2) : SameParam q r := by
  obtain ⟨m, hm⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.1 (Angle.cos_sin_inj hc hs)
  exact ⟨h1, m, by rw [hm]; ring⟩

/-- The curves in different planes are disjoint and simple. -/
theorem sameParam_of_loop_eq (hp : Function.Injective p) (hh : 0 < h) {q r : Fin n × ℝ}
    (e : loop (p q.1) h q.2 = loop (p r.1) h r.2) : SameParam q r := by
  simp only [loop, Prod.mk.injEq, mul_right_inj' hh.ne', sub_right_inj, sub_left_inj] at e
  obtain ⟨e1, e2, e3⟩ := e
  have h1 := sin_sq_add_cos_sq q.2
  have h2 := sin_sq_add_cos_sq r.2
  rw [e3] at h1
  refine sameParam_of_cos_sin (hp e1) ?_ e3
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show cos q.2 ^ 2 = cos r.2 ^ 2 by linarith) with h3 | h3
  · exact h3
  · rcases lt_trichotomy (cos r.2) 0 with h4 | h4 | h4
    · rw [stop_of_le (c := cos r.2) (by linarith)] at e2
      linarith [le_stop (cos_le_one q.2)]
    · rw [h3, h4, neg_zero]
    · rw [stop_of_le (c := cos q.2) (by linarith)] at e2
      linarith [le_stop (cos_le_one r.2)]

/-- The point of the strings that belongs to a point of the closed curves. -/
noncomputable def cut (q : Fin n × ℝ) : Fin n × ℝ := (q.1, sin q.2 + 1 / 2)

/-- In the window the points of the closed curves are those of the strings. -/
theorem sameParam_iff {q r : Fin n × ℝ} (hq : 0 < cos q.2) (hr : 0 < cos r.2) :
    SameParam q r ↔ cut q = cut r := by
  simp only [cut, Prod.mk.injEq, add_left_inj]
  refine ⟨fun ⟨h1, m, hm⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => sameParam_of_cos_sin h1 ?_ h2⟩
  · rw [show q.2 = r.2 + m * (2 * π) by linarith, sin_add_int_mul_two_pi]
  · have h3 := sin_sq_add_cos_sq q.2
    have h4 := sin_sq_add_cos_sq r.2
    rw [h2] at h3
    exact (sq_eq_sq₀ hq.le hr.le).1 (by linarith)

/-- A point of the circles that is a given one in the window. -/
theorem sameParam_iff_mem {q r : Fin n × ℝ} (hr : r.2 ∈ window) :
    SameParam q r ↔ q.2 ∈ window ∧ cut q = cut r := by
  refine ⟨fun hqr => ?_, fun hq => (sameParam_iff hq.1.1 hr.1).2 hq.2⟩
  obtain ⟨h1, m, hm⟩ := hqr
  have h2 : q.2 = r.2 + m * (2 * π) := by linarith
  have h3 : q.2 ∈ window := by
    rwa [h2, window, mem_ofPred_eq, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact ⟨h3, (sameParam_iff h3.1 hr.1).1 ⟨h1, m, hm⟩⟩

/-- Two points of the closed curves agree exactly when they are the same point of the circles or
belong to points of the strings that agree. -/
theorem closed_eq_iff (hp : Function.Injective p) (hσ : TangleB.Tube.IsStrands p h σ)
    (q r : Fin n × ℝ) : closed p h σ q.1 q.2 = closed p h σ r.1 r.2 ↔ SameParam q r ∨
      q.2 ∈ window ∧ r.2 ∈ window ∧ σ (cut q).1 (cut q).2 = σ (cut r).1 (cut r).2 := by
  have key {q r : Fin n × ℝ} (hq : q.2 ∈ window) (hr : r.2 ∉ window) :
      closed p h σ q.1 q.2 ≠ closed p h σ r.1 r.2 := fun e => by
    refine loop_notMem_openBox (a := p r.1) hσ.height_pos hr ?_
    rw [← closed_of_not_mem hr, ← e, closed_of_mem hq]
    exact hσ.mem_openBox _ _ (sin_add_half_mem hq)
  by_cases hq : q.2 ∈ window
  · by_cases hr : r.2 ∈ window
    · rw [closed_of_mem hq, closed_of_mem hr]
      refine ⟨fun e => .inr ⟨hq, hr, e⟩, fun e => e.elim (fun e => ?_) fun e => e.2.2⟩
      exact congrArg (fun x : Fin n × ℝ => σ x.1 x.2) ((sameParam_iff hq.1 hr.1).1 e)
    · refine iff_of_false (key hq hr) ?_
      rintro (e | e)
      · exact hr ((sameParam_iff_mem hq).1 e.symm).1
      · exact hr e.2.1
  · by_cases hr : r.2 ∈ window
    · refine iff_of_false (key hr hq).symm ?_
      rintro (e | e)
      · exact hq ((sameParam_iff_mem hr).1 e).1
      · exact hq e.1
    · rw [closed_of_not_mem hq, closed_of_not_mem hr]
      refine ⟨fun e => .inl (sameParam_of_loop_eq hp hσ.height_pos e), ?_⟩
      rintro (⟨h1, m, hm⟩ | e)
      · rw [h1, show q.2 = r.2 + m * (2 * π) by linarith, loop, cos_add_int_mul_two_pi,
          sin_add_int_mul_two_pi, loop]
      · exact absurd e.1 hq

/-- The point of the circles that belongs to a point of the strings. -/
noncomputable def lift (q : Fin n × ℝ) : Fin n × ℝ := (q.1, arcsin (q.2 - 1 / 2))

/-- The cosine is positive there. -/
theorem cos_lift_pos {q : Fin n × ℝ} (hq : q.2 ∈ Icc (0 : ℝ) 1) : 0 < cos (lift q).2 := by
  refine cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arcsin.2 ?_, arcsin_lt_pi_div_two.2 ?_⟩
  · linarith [hq.1]
  · linarith [hq.2]

/-- It belongs to the given point. -/
theorem cut_lift {q : Fin n × ℝ} (hq : q.2 ∈ Icc (0 : ℝ) 1) : cut (lift q) = q := by
  refine Prod.ext rfl ?_
  simp only [cut, lift]
  rw [sin_arcsin (by linarith [hq.1]) (by linarith [hq.2])]
  ring

/-- The closed curves run through the points of the strings. -/
theorem closed_lift (hσ : TangleB.Tube.IsStrands p h σ) {q : Fin n × ℝ} (hq : q.2 ∈ Icc (0 : ℝ) 1) :
    closed p h σ (lift q).1 (lift q).2 = σ q.1 q.2 := by
  have hs : sin (lift q).2 = q.2 - 1 / 2 :=
    sin_arcsin (by linarith [hq.1]) (by linarith [hq.2])
  by_cases hw : (lift q).2 ∈ window
  · rw [closed_of_mem hw]
    exact congrArg (fun x : Fin n × ℝ => σ x.1 x.2) (cut_lift hq)
  · have h0 : |sin (lift q).2| ≤ 1 / 2 := by
      rw [hs, abs_le]
      constructor <;> linarith [hq.1, hq.2]
    have h1 : q.2 = 0 ∨ q.2 = 1 := by
      have h2 : |sin (lift q).2| = 1 / 2 :=
        h0.antisymm (not_lt.1 fun h2 => hw ⟨cos_lift_pos hq, h2⟩)
      rcases eq_or_eq_neg_of_abs_eq h2 with h3 | h3
      · exact .inr (by linarith)
      · exact .inl (by linarith)
    rw [closed_of_not_mem hw, loop, stop_of_ge (cos_ge (cos_lift_pos hq) h0), hs, sub_self]
    rcases h1 with h1 | h1 <;> rw [h1]
    · rw [hσ.zero]
      norm_num [lift]
    · rw [hσ.one]
      norm_num [lift]

/-- Double points of the closed curves are those of the strings. -/
theorem isMarking_iff (hp : Function.Injective p) (hσ : TangleB.Tube.IsStrands p h σ)
    {br : Fin k → Bool → Fin n × ℝ} (hbr : ∀ j b, (br j b).2 ∈ window) :
    IsMarking 𝓘(ℝ, ℝ × ℝ × ℝ) (closed p h σ) br ↔
      (∀ q r : Fin n × ℝ, q.2 ∈ Icc (0 : ℝ) 1 → r.2 ∈ Icc (0 : ℝ) 1 → (σ q.1 q.2 = σ r.1 r.2 ↔
        q = r ∨ ∃ j b, q = cut (br j b) ∧ r = cut (br j !b))) ∧
      (∀ j b j' b', cut (br j b) = cut (br j' b') → j = j' ∧ b = b') ∧
      ∀ j, LinearIndependent ℝ ![deriv (σ (cut (br j true)).1) (cut (br j true)).2,
        deriv (σ (cut (br j false)).1) (cut (br j false)).2] := by
  refine and_congr ⟨fun H q r hq hr => ?_, fun H q r => ?_⟩ (and_congr ?_ ?_)
  · rw [← closed_lift hσ hq, ← closed_lift hσ hr, H,
      sameParam_iff (cos_lift_pos hq) (cos_lift_pos hr), cut_lift hq, cut_lift hr]
    simp only [sameParam_iff (cos_lift_pos hq) (hbr _ _).1,
      sameParam_iff (cos_lift_pos hr) (hbr _ _).1, cut_lift hq, cut_lift hr]
  · rw [closed_eq_iff hp hσ]
    refine ⟨?_, ?_⟩
    · rintro (e | ⟨hq, hr, e⟩)
      · exact .inl e
      · rcases (H _ _ (Ioo_subset_Icc_self (sin_add_half_mem hq))
          (Ioo_subset_Icc_self (sin_add_half_mem hr))).1 e with e | ⟨j, b, e1, e2⟩
        · exact .inl ((sameParam_iff hq.1 hr.1).2 e)
        · exact .inr ⟨j, b, (sameParam_iff hq.1 (hbr _ _).1).2 e1,
            (sameParam_iff hr.1 (hbr _ _).1).2 e2⟩
    · rintro (e | ⟨j, b, e1, e2⟩)
      · exact .inl e
      · obtain ⟨hq, e1⟩ := (sameParam_iff_mem (hbr _ _)).1 e1
        obtain ⟨hr, e2⟩ := (sameParam_iff_mem (hbr _ _)).1 e2
        exact .inr ⟨hq, hr, (H _ _ (Ioo_subset_Icc_self (sin_add_half_mem hq))
          (Ioo_subset_Icc_self (sin_add_half_mem hr))).2 (.inr ⟨j, b, e1, e2⟩)⟩
  · simp only [sameParam_iff (hbr _ _).1 (hbr _ _).1]
  · refine forall_congr' fun j => ?_
    rw [velocity_eq_deriv, velocity_eq_deriv, deriv_closed (hσ.contDiff _) (hbr _ _),
      deriv_closed (hσ.contDiff _) (hbr _ _),
      LinearIndependent.pair_smul_smul_iff (hbr _ _).1.ne'.isUnit (hbr _ _).1.ne'.isUnit]
    exact Iff.rfl

/-- **Singular string links by their closures.**  Curves that run down through a box and are
vertical near their ends form a singular string link with `k` double points exactly when the closed
curves form a singular link with `k` double points. -/
theorem exists_singularLink_iff (hp : Function.Injective p) (hσ : TangleB.Tube.IsStrands p h σ)
    (hv : IsVertical p h σ) :
    (∃ K : SingularLink 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) n k, K.toFun = closed p h σ) ↔
      ∃ T : TangleB.SingularStringLink p k, T.height = h ∧ T.strand = σ := by
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨br, hbr⟩ := K.exists_marking
    rw [hK] at hbr
    have hw : ∀ j b, (br j b).2 ∈ window := by
      intro j b
      have h1 := (hbr.1 (br j b) (br j !b)).2 (.inr ⟨j, b, .refl _, .refl _⟩)
      rcases (closed_eq_iff hp hσ _ _).1 h1 with h2 | h2
      · exact absurd (hbr.2.1 _ _ _ _ h2).2 (by simp)
      · exact h2.1
    obtain ⟨h1, h2, h3⟩ := (isMarking_iff hp hσ hw).1 hbr
    exact ⟨{
      height := h
      strand := σ
      branch := fun j b => cut (br j b)
      height_pos := hσ.height_pos
      strand_zero := hσ.zero
      strand_one := hσ.one
      point_mem := hσ.point_mem
      strand_contDiff := hσ.contDiff
      strand_deriv_ne_zero := hσ.deriv_ne_zero
      strand_mem_openBox := hσ.mem_openBox
      branch_mem := fun j b => sin_add_half_mem (hw j b)
      strand_eq_iff := h1
      branch_injective := h2
      transversal := h3 }, rfl, rfl⟩
  · rintro ⟨T, rfl, rfl⟩
    have hI : ∀ j b, (T.branch j b).2 ∈ Icc (0 : ℝ) 1 := fun j b =>
      Ioo_subset_Icc_self (T.branch_mem j b)
    have hw : ∀ j b, (lift (T.branch j b)).2 ∈ window := fun j b => by
      refine ⟨cos_lift_pos (hI j b), ?_⟩
      have h1 := T.branch_mem j b
      rw [lift, sin_arcsin (by linarith [h1.1]) (by linarith [h1.2]), abs_lt]
      constructor <;> linarith [h1.1, h1.2]
    exact ⟨{
      toFun := closed p T.height T.strand
      contMDiff := fun i => (contDiff_closed (hσ.contDiff i) hv).contMDiff
      mfderiv_ne_zero := fun i t =>
        Link.mfderiv_ne_zero_of_deriv_ne_zero (deriv_closed_ne_zero hσ hv i t)
      isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint
      exists_marking := ⟨fun j b => lift (T.branch j b), (isMarking_iff hp hσ hw).2 (by
        simp only [cut_lift (hI _ _)]
        exact ⟨T.strand_eq_iff, T.branch_injective, T.transversal⟩)⟩ }, rfl⟩

/-- **The closure of a singular string link.**  A singular string link whose strings are vertical
near their ends is closed up to a singular link with the same number of double points. -/
theorem exists_singularLink (T : TangleB.SingularStringLink p k)
    (hv : IsVertical p T.height T.strand) :
    ∃ K : SingularLink 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) n k, K.toFun = closed p T.height T.strand := by
  refine (exists_singularLink_iff (fun i j e => ?_) (.of_singularStringLink T) hv).2 ⟨T, rfl, rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rcases (T.strand_eq_iff (i, 0) (j, 0) h0 h0).1 (by rw [T.strand_zero, T.strand_zero, e])
    with h1 | ⟨l, b, h1, -⟩
  · exact congrArg Prod.fst h1
  · exact absurd (h1 ▸ T.branch_mem l b).1 (lt_irrefl _)

end SharedLemmasB.StringLinkClosures
