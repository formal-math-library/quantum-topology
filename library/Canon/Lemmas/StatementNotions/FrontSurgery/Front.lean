/-
The front boundary of a relative 2-handlebody, in pieces.
-/
import Canon.Lemmas.StatementNotions.FrontSurgery.Attached
import Canon.Lemmas.StatementNotions.FrontSurgery.Pieces

/-!
# The front boundary in pieces

The front boundary of the 2-handlebody of a framed tangle is made of the cube off the tubes, of the
free sides of the handles of the circles, which are solid tori, and of a plugged ring times a circle
for each arc: the free side of its handle, what is left of the handle of `M_{s,t}` round it, and the
margin of its tube.

## Main results

* `StatementNotions.FrontSurgery.isPieced_front`: the pieces.
* `StatementNotions.FrontSurgery.range_front`: they cover the front boundary.
-/

open Set Topology FiniteTypeFoundations Metric StatementNotions.RelativeHandlebody
open scoped unitInterval Real

noncomputable section

namespace StatementNotions.FrontSurgery

variable {s t k : ℕ} {S : FramedTangleB (t + s) k} {K : ArcIndex t s → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}
  {τ : (ArcIndex t s ⊕ Fin k) × Circle × closedBall (0 : ℂ) 1 → baseHandlebody s t}

/-- A point of the circle as a point of the disc. -/
def discPoint (z : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩

theorem continuous_discPoint : Continuous discPoint :=
  continuous_subtype_val.subtype_mk _

theorem discPoint_injective : Function.Injective discPoint := fun _ _ e =>
  Circle.ext (congrArg (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) e)

/-- The point of a handle. -/
def handle (τ : (ArcIndex t s ⊕ Fin k) × Circle × closedBall (0 : ℂ) 1 → baseHandlebody s t)
    (i : ArcIndex t s ⊕ Fin k) (z w : closedBall (0 : ℂ) 1) : RelativeHandlebody τ :=
  GluedSpace.inr _ _ (i, z, w)

namespace Attaches

theorem seam_injective (h : Attaches K J τ) (hT : AreTubesOf S K J) :
    Function.Injective fun p => ((τ p, 1) : baseHandlebody s t × I) := fun _ _ e =>
  h.injective hT (congrArg Prod.fst e)

end Attaches

theorem handleSeam_injective : Function.Injective
    fun p : (ArcIndex t s ⊕ Fin k) × Circle × closedBall (0 : ℂ) 1 =>
      ((p.1, ⟨p.2.1, mem_closedBall_zero_iff.2 p.2.1.norm_coe.le⟩, p.2.2) :
        (ArcIndex t s ⊕ Fin k) × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) := by
  rintro ⟨i, z, w⟩ ⟨i', z', w'⟩ e
  simp only [Prod.mk.injEq, Subtype.mk.injEq, Circle.coe_inj] at e
  rw [e.1, e.2.1, e.2.2]

namespace Attaches

variable (h : Attaches K J τ) (hT : AreTubesOf S K J)
include h hT

theorem front_injective : Function.Injective (front τ) := fun _ _ e =>
  congrArg Prod.fst (GluedSpace.inl_injective (h.seam_injective hT) handleSeam_injective e)

theorem handle_inj {i i' : ArcIndex t s ⊕ Fin k} {z z' w w' : closedBall (0 : ℂ) 1}
    (e : handle τ i z w = handle τ i' z' w') : i = i' ∧ z = z' ∧ w = w' := by
  simpa using GluedSpace.inr_injective (h.seam_injective hT) handleSeam_injective e

theorem front_eq_handle_iff {q : baseHandlebody s t} {i : ArcIndex t s ⊕ Fin k}
    {z w : closedBall (0 : ℂ) 1} : front τ q = handle τ i z w ↔
      ∃ c, discPoint c = z ∧ τ (i, c, w) = q := by
  refine (GluedSpace.inl_eq_inr_iff (h.seam_injective hT) handleSeam_injective).trans ⟨?_, ?_⟩
  · rintro ⟨⟨i', c, w'⟩, e, e'⟩
    simp only [Prod.mk.injEq] at e e'
    obtain ⟨rfl, rfl, rfl⟩ := e'
    exact ⟨c, rfl, e.1.symm⟩
  · rintro ⟨c, rfl, rfl⟩
    exact ⟨(i, c, w), rfl, rfl⟩

/-- The handlebody is Hausdorff. -/
theorem t2Space : T2Space (RelativeHandlebody τ) := by
  refine GluedSpace.t2Space ?_ ?_
  · exact (((h.continuous hT).prodMk continuous_const).isClosedEmbedding (h.seam_injective hT))
  · refine Continuous.isClosedEmbedding ?_ handleSeam_injective
    fun_prop

end Attaches

theorem norm_half_mul (z : ℂ) (b : Circle) : ‖((‖z‖ / 2 : ℝ) : ℂ) * b‖ = ‖z‖ / 2 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem ring_mem_domain (z : pluggedRing) (b : Circle) (hz : 1 ≤ ‖(z : ℂ)‖) :
    ((z : ℂ), ((‖(z : ℂ)‖ / 2 : ℝ) : ℂ) * b) ∈ closedTubeDomain := by
  refine ⟨hz, ?_, z.2.2.imp_right fun h => ?_⟩ <;> rw [norm_half_mul]
  · linarith [z.2.1]
  · linarith

/-- The plugged ring times a circle round an arc: the disc is the free side of the handle, and the
rest lies in the closed tube. -/
def frontRing (τ : (ArcIndex t s ⊕ Fin k) × Circle × closedBall (0 : ℂ) 1 → baseHandlebody s t)
    (hT : AreTubesOf S K J) (x : ArcIndex t s × pluggedRing × Circle) : RelativeHandlebody τ :=
  if h : ‖(x.2.1 : ℂ)‖ ≤ 1 then
    handle τ (.inl x.1) ⟨x.2.1, mem_closedBall_zero_iff.2 h⟩ (discPoint x.2.2)
  else front τ ⟨closedTube K x.1 x.2.1 (((‖(x.2.1 : ℂ)‖ / 2 : ℝ) : ℂ) * x.2.2),
    closedTube_mem hT x.1 (ring_mem_domain x.2.1 x.2.2 (not_le.1 h).le)⟩

variable (h : Attaches K J τ) (hT : AreTubesOf S K J)

theorem frontRing_of_le {a : ArcIndex t s} {z : pluggedRing} {b : Circle} (hz : ‖(z : ℂ)‖ ≤ 1) :
    frontRing τ hT (a, z, b) =
      handle τ (.inl a) ⟨z, mem_closedBall_zero_iff.2 hz⟩ (discPoint b) :=
  dif_pos hz

include h in
theorem frontRing_of_ge {a : ArcIndex t s} {z : pluggedRing} {b : Circle} (hz : 1 ≤ ‖(z : ℂ)‖) :
    frontRing τ hT (a, z, b) =
      front τ ⟨closedTube K a z (((‖(z : ℂ)‖ / 2 : ℝ) : ℂ) * b),
        closedTube_mem hT a (ring_mem_domain z b hz)⟩ := by
  rcases hz.eq_or_lt with h1 | h1
  · rw [frontRing_of_le hT h1.ge, eq_comm, h.front_eq_handle_iff hT]
    refine ⟨⟨z, by simpa [Submonoid.unitSphere] using h1.symm⟩, rfl, Subtype.ext ?_⟩
    refine (h.arc a _ _).trans ?_
    show closedTube K a z ((b : ℂ) / 2) = closedTube K a z (((‖(z : ℂ)‖ / 2 : ℝ) : ℂ) * b)
    rw [← h1]
    push_cast
    ring_nf
  · exact dif_neg (not_le.2 h1)

/-- A point off the wide tubes lies on no closed tube below the full width. -/
theorem offTubes_ne_closedTube (q : offTubes K J) {a : ArcIndex t s} {z w : ℂ}
    (hz : (z, w) ∈ closedTubeDomain) (hw : ‖w‖ < 2) :
    ((q : cubeExterior J) : Space) ≠ closedTube K a z w := fun e => by
  have hoff := q.2 a (⟨halfTurns z, halfTurns_mem z⟩, ⟨w, mem_closedBall_zero_iff.2 hw.le⟩) hw
  by_cases h0 : 0 ≤ z.im
  · exact hoff (e.trans (closedTube_of_im_nonneg a h0 w))
  · rw [closedTube, if_neg h0] at e
    exact h0 ((halfTurns_end_iff (ne_zero_of_one_le hz.1)).1 (eq_end_of_overArc_mem
      (halfTurns_mem z) (hz.2.2.resolve_left h0) (e ▸ q.1.2.1))).ge

include h in
theorem continuous_frontRing : Continuous (frontRing τ hT) := by
  refine continuous_prod_of_discrete_left.2 fun a => ?_
  have hn : Continuous fun p : pluggedRing × Circle => ‖(p.1 : ℂ)‖ := by fun_prop
  rw [← continuousOn_univ]
  have h1 : ContinuousOn (fun p : pluggedRing × Circle => frontRing τ hT (a, p))
      {p | ‖(p.1 : ℂ)‖ ≤ 1} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun p : {p : pluggedRing × Circle | ‖(p.1 : ℂ)‖ ≤ 1} =>
        ((⟨(p : pluggedRing × Circle).1, mem_closedBall_zero_iff.2 p.2⟩,
          discPoint (p : pluggedRing × Circle).2) : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :=
      (Continuous.subtype_mk (by fun_prop) _).prodMk (continuous_discPoint.comp (by fun_prop))
    exact (GluedSpace.continuous_inr.comp (continuous_const.prodMk this)).congr fun p =>
      (frontRing_of_le hT p.2).symm
  have h2 : ContinuousOn (fun p : pluggedRing × Circle => frontRing τ hT (a, p))
      {p | 1 ≤ ‖(p.1 : ℂ)‖} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun p : {p : pluggedRing × Circle | 1 ≤ ‖(p.1 : ℂ)‖} =>
        closedTube K a (p : pluggedRing × Circle).1
          (((‖((p : pluggedRing × Circle).1 : ℂ)‖ / 2 : ℝ) : ℂ) * (p : pluggedRing × Circle).2) :=
      (continuousOn_closedTube hT a).comp_continuous
        (f := fun p : {p : pluggedRing × Circle | 1 ≤ ‖(p.1 : ℂ)‖} =>
          ((((p : pluggedRing × Circle).1 : pluggedRing) : ℂ),
            ((‖((p : pluggedRing × Circle).1 : ℂ)‖ / 2 : ℝ) : ℂ) * (p : pluggedRing × Circle).2))
        (by fun_prop) fun p => ring_mem_domain _ _ p.2
    exact (GluedSpace.continuous_inl.comp ((this.subtype_mk _).prodMk continuous_const)).congr
      fun p => (frontRing_of_ge h hT p.2).symm
  exact (h1.union_of_isClosed h2 (isClosed_le hn continuous_const)
    (isClosed_le continuous_const hn)).mono fun p _ => le_total ‖(p.1 : ℂ)‖ 1

include h in
theorem frontRing_injective : Function.Injective (frontRing τ hT) := by
  have hmix : ∀ {a a' : ArcIndex t s} {z z' : pluggedRing} {b b' : Circle}, ‖(z : ℂ)‖ ≤ 1 →
      1 < ‖(z' : ℂ)‖ → frontRing τ hT (a', z', b') ≠ frontRing τ hT (a, z, b) := by
    intro a a' z z' b b' hz hz' e
    rw [frontRing_of_le hT hz, frontRing_of_ge h hT hz'.le, h.front_eq_handle_iff hT] at e
    obtain ⟨c, -, e⟩ := e
    have e' := (closedTube_inj hT (circle_mem_domain c b.norm_coe.le) (ring_mem_domain z' b' hz'.le)
      ((h.arc a c (discPoint b)).symm.trans (congrArg Subtype.val e))).2.1
    have hn := congrArg norm e'
    rw [norm_half_mul, norm_div, Circle.norm_coe, Complex.norm_ofNat] at hn
    linarith
  rintro ⟨a, z, b⟩ ⟨a', z', b'⟩ e
  rcases le_or_gt ‖(z : ℂ)‖ 1 with hz | hz <;> rcases le_or_gt ‖(z' : ℂ)‖ 1 with hz' | hz'
  · rw [frontRing_of_le hT hz, frontRing_of_le hT hz'] at e
    obtain ⟨ha, hzz, hb⟩ := h.handle_inj hT e
    have hz := congrArg Subtype.val hzz
    exact Prod.ext (Sum.inl_injective ha) (Prod.ext (Subtype.ext hz) (discPoint_injective hb))
  · exact absurd e.symm (hmix hz hz')
  · exact absurd e (hmix hz' hz)
  · rw [frontRing_of_ge h hT hz.le, frontRing_of_ge h hT hz'.le] at e
    obtain ⟨rfl, hw, hzz⟩ := closedTube_inj hT (ring_mem_domain z b hz.le)
      (ring_mem_domain z' b' hz'.le) (congrArg Subtype.val (h.front_injective hT e))
    have hn := congrArg norm hw
    rw [norm_half_mul, norm_half_mul] at hn
    obtain rfl : z = z' := Subtype.ext (hzz (by linarith))
    rw [Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith)) hw)]

/-- **The front boundary is made of the pieces.** -/
theorem isPieced_front (h : Attaches K J τ) (hT : AreTubesOf S K J) :
    IsPieced (fun q : offTubes K J => front τ ⟨(q : cubeExterior J),
        mem_baseHandlebody_iff.2 (Or.inl q.1.2.1)⟩) (frontRing τ hT)
      fun y => handle τ (.inr y.1) y.2.2 (discPoint y.2.1) where
  continuous_base := GluedSpace.continuous_inl.comp
    ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const)
  base_injective := fun q q' e => by
    have e' := congrArg Subtype.val (h.front_injective hT e)
    exact Subtype.ext (Subtype.ext e')
  continuous_ring := continuous_frontRing h hT
  ring_injective := frontRing_injective h hT
  continuous_torus := continuous_prod_of_discrete_left.2 fun j => by
    have hc : Continuous fun p : Circle × closedBall (0 : ℂ) 1 =>
        ((.inr j, p.2, discPoint p.1) : (ArcIndex t s ⊕ Fin k) × _ × _) :=
      continuous_const.prodMk (continuous_snd.prodMk (continuous_discPoint.comp continuous_fst))
    exact GluedSpace.continuous_inr.comp hc
  torus_injective := by
    rintro ⟨j, b, w⟩ ⟨j', b', w'⟩ e
    obtain ⟨hj, hw, hb⟩ := h.handle_inj hT e
    exact Prod.ext (Sum.inr_injective hj) (Prod.ext (discPoint_injective hb) hw)
  base_eq_ring_iff := fun q a z b => by
    rcases le_or_gt ‖(z : ℂ)‖ 1 with hz | hz
    · rw [frontRing_of_le hT hz, h.front_eq_handle_iff hT]
      refine iff_of_false (fun ⟨c, _, e⟩ => ?_) fun ⟨h4, _⟩ => by linarith
      exact offTubes_ne_closedTube q (circle_mem_domain c b.norm_coe.le)
        ((norm_half_le b.norm_coe.le).trans_lt (by norm_num))
        ((congrArg Subtype.val e).symm.trans (h.arc a c (discPoint b)))
    · rw [frontRing_of_ge h hT hz.le, (h.front_injective hT).eq_iff, Subtype.mk.injEq]
      constructor
      · intro e
        have h2 := not_lt.1 fun hlt => offTubes_ne_closedTube q (ring_mem_domain z b hz.le) hlt e
        rw [norm_half_mul] at h2
        have h4 : ‖(z : ℂ)‖ = 4 := le_antisymm z.2.1 (by linarith)
        rw [closedTube_of_im_nonneg a (z.2.2.resolve_right (by rw [h4]; norm_num)), h4] at e
        refine ⟨h4, e.trans ?_⟩
        norm_num
      · rintro ⟨h4, e⟩
        rw [closedTube_of_im_nonneg a (z.2.2.resolve_right (by rw [h4]; norm_num)), h4, e]
        norm_num
  base_eq_torus_iff := fun q j p => by
    refine (h.front_eq_handle_iff hT).trans ⟨fun ⟨c, hc, e⟩ => ?_, fun ⟨x, θ, e, hp⟩ => ?_⟩
    · obtain ⟨x, rfl⟩ := exists_eq_exp c
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
      refine ⟨x, θ, (congrArg Subtype.val e).symm.trans ((h.circle j x _).trans ?_),
        Prod.ext hθ.symm hc.symm⟩
      rw [hθ]
      rfl
    · subst hp
      exact ⟨Circle.exp (2 * π * x), rfl, Subtype.ext ((h.circle j x _).trans e.symm)⟩
  ring_ne_torus := fun ⟨a, z, b⟩ ⟨j, c, w⟩ e => by
    rcases le_or_gt ‖(z : ℂ)‖ 1 with hz | hz
    · rw [frontRing_of_le hT hz] at e
      exact absurd (h.handle_inj hT e).1 Sum.inl_ne_inr
    · rw [frontRing_of_ge h hT hz.le, h.front_eq_handle_iff hT] at e
      obtain ⟨y, -, e⟩ := e
      obtain ⟨x, rfl⟩ := exists_eq_exp y
      exact closedTube_ne hT (ring_mem_domain z b hz.le) (c.norm_coe.trans_le one_le_two)
        ((congrArg Subtype.val e).symm.trans (h.circle j x _))

/-- A closed tube depends on the direction of its parameter only. -/
theorem closedTube_real_mul (a : ArcIndex t s) {r : ℝ} (hr : 0 < r) (z w : ℂ) :
    closedTube K a (r * z) w = closedTube K a z w := by
  have hh : halfTurns (r * z) = halfTurns z := by
    rw [halfTurns, Complex.re_ofReal_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_div_mul_left _ _ hr.ne', halfTurns]
  rw [closedTube, closedTube, hh, Complex.im_ofReal_mul]
  exact if_congr (mul_nonneg_iff_of_pos_left hr) rfl rfl

include h in
/-- A point of a closed tube that no handle covers lies in the ring. -/
theorem exists_frontRing_eq {a : ArcIndex t s} (y : Circle) {w : ℂ}
    (hw : ((y : ℂ), w) ∈ closedTubeDomain) {q : baseHandlebody s t}
    (hq : (q : Space) = closedTube K a y w) (hfree : ∀ i c b, τ (i, c, b) = q → ‖(b : ℂ)‖ = 1) :
    ∃ x, frontRing τ hT x = front τ q := by
  rcases lt_or_ge ‖w‖ (1 / 2) with hlt | hge
  · have h2 : ‖2 * w‖ < 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
    refine absurd (hfree (.inl a) y ⟨2 * w, mem_closedBall_zero_iff.2 h2.le⟩ (Subtype.ext ?_)) h2.ne
    rw [h.arc, hq, mul_div_cancel_left₀ _ two_ne_zero]
  · have hr : (0 : ℝ) < 2 * ‖w‖ := by linarith
    have hn : ‖((2 * ‖w‖ : ℝ) : ℂ) * y‖ = 2 * ‖w‖ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine ⟨(a, ⟨((2 * ‖w‖ : ℝ) : ℂ) * y, ?_, ?_⟩, Circle.exp w.arg), ?_⟩
    · rw [hn]
      linarith [hw.2.1]
    · rw [hn, Complex.im_ofReal_mul]
      exact hw.2.2.imp (mul_nonneg hr.le) fun h => by linarith
    · rw [frontRing_of_ge h hT (by rw [hn]; linarith)]
      refine congrArg (front τ) (Subtype.ext ?_)
      rw [hq]
      show closedTube K a (((2 * ‖w‖ : ℝ) : ℂ) * y)
        (((‖((2 * ‖w‖ : ℝ) : ℂ) * (y : ℂ)‖ / 2 : ℝ) : ℂ) * Circle.exp w.arg) = _
      rw [hn, mul_div_cancel_left₀ _ two_ne_zero, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I,
        closedTube_real_mul a hr]

/-- The pieces cover the front boundary. -/
theorem range_front (h : Attaches K J τ) (hT : AreTubesOf S K J) :
    range (fun q : offTubes K J => front τ ⟨(q : cubeExterior J),
        mem_baseHandlebody_iff.2 (Or.inl q.1.2.1)⟩) ∪ (range (frontRing τ hT) ∪
      range fun y : Fin k × Circle × closedBall (0 : ℂ) 1 =>
        handle τ (.inr y.1) y.2.2 (discPoint y.2.1)) = frontBoundary τ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ (⟨q, rfl⟩ | ⟨⟨a, z, b⟩, rfl⟩ | ⟨⟨j, b, w⟩, rfl⟩)
    · refine Or.inl ⟨_, fun i c b e => ?_, rfl⟩
      have hb := mem_closedBall_zero_iff.1 b.2
      rcases i with a | j
      · exact absurd ((congrArg Subtype.val e).symm.trans (h.arc a c b))
          (offTubes_ne_closedTube q (circle_mem_domain c hb)
            ((norm_half_le hb).trans_lt (by norm_num)))
      · obtain ⟨x, rfl⟩ := exists_eq_exp c
        refine le_antisymm hb (not_lt.1 fun hlt => q.1.2.2 (mem_iUnion.2 ⟨j, (x, b), hlt, ?_⟩))
        exact (h.circle j x b).symm.trans (congrArg Subtype.val e)
    · rcases le_or_gt ‖(z : ℂ)‖ 1 with hz | hz
      · rw [frontRing_of_le hT hz]
        exact Or.inr ⟨_, b.norm_coe, rfl⟩
      · rw [frontRing_of_ge h hT hz.le]
        refine Or.inl ⟨_, fun i c w e => ?_, rfl⟩
        have hw := mem_closedBall_zero_iff.1 w.2
        rcases i with a' | j
        · have e' := congrArg norm (closedTube_inj hT (circle_mem_domain c hw)
            (ring_mem_domain z b hz.le) ((h.arc a' c w).symm.trans (congrArg Subtype.val e))).2.1
          rw [norm_half_mul, norm_div, Complex.norm_ofNat] at e'
          linarith
        · obtain ⟨x, rfl⟩ := exists_eq_exp c
          exact absurd ((congrArg Subtype.val e).symm.trans (h.circle j x w))
            (closedTube_ne hT (ring_mem_domain z b hz.le) (hw.trans one_le_two))
    · exact Or.inr ⟨_, b.norm_coe, rfl⟩
  · rintro _ (⟨q, hq, rfl⟩ | ⟨⟨a | j, z, w⟩, hw, rfl⟩)
    · rcases mem_baseHandlebody_iff.1 q.2 with hc | ⟨a, u, hu, w, hw, e⟩
      · by_cases hJ : (q : Space) ∈ cubeExterior J
        · by_cases hK : (⟨q, hJ⟩ : cubeExterior J) ∈ offTubes K J
          · exact Or.inl ⟨⟨⟨q, hJ⟩, hK⟩, rfl⟩
          · simp only [offTubes, mem_ofPred_eq, not_forall, not_not] at hK
            obtain ⟨a, p, hp, e⟩ := hK
            have him : 0 ≤ (Circle.exp (π * p.1) : ℂ).im := by
              rw [im_exp]
              exact Real.sin_nonneg_of_nonneg_of_le_pi (pi_mul_mem p.1.2).1 (pi_mul_mem p.1.2).2
            have ht := halfTurns_mul_exp one_pos p.1.2
            rw [Complex.ofReal_one, one_mul] at ht
            exact Or.inr (Or.inl (exists_frontRing_eq h hT (Circle.exp (π * p.1))
              ⟨(Circle.norm_coe _).ge, hp.le, Or.inl him⟩
              (by rw [closedTube_of_im_nonneg a him, ht]; exact e) hq))
        · have hJ' : (q : Space) ∈ ⋃ j, J j '' {p | ‖p.2‖ < 1} := by
            by_contra hn
            exact hJ ⟨hc, hn⟩
          obtain ⟨j, ⟨x, w⟩, hw, e⟩ := mem_iUnion.1 hJ'
          replace hw : ‖w‖ < 1 := hw
          exact absurd (hq (.inr j) (Circle.exp (2 * π * x)) ⟨w, mem_closedBall_zero_iff.2 hw.le⟩
            (Subtype.ext ((h.circle j x _).trans e))) hw.ne
      · have him : (Circle.exp (-(π * u)) : ℂ).im ≤ 0 := by
          rw [im_exp, Real.sin_neg, neg_nonpos]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (pi_mul_mem hu).1 (pi_mul_mem hu).2
        have ht := halfTurns_mul_exp_neg one_pos hu
        rw [Complex.ofReal_one, one_mul] at ht
        have h1 := (Circle.norm_coe (Circle.exp (-(π * u)))).ge
        exact Or.inr (Or.inl (exists_frontRing_eq h hT (Circle.exp (-(π * u)))
          ⟨h1, hw.trans one_le_two, Or.inr hw⟩
          (by rw [closedTube_of_im_nonpos hT a h1 him (hw.trans one_le_two), ht]; exact e.symm) hq))
    · have hz := mem_closedBall_zero_iff.1 z.2
      have hm : (z : ℂ) ∈ pluggedRing := ⟨hz.trans (by norm_num), Or.inr (hz.trans one_le_two)⟩
      exact Or.inr (Or.inl ⟨(a, ⟨z, hm⟩, ⟨w, by simpa [Submonoid.unitSphere] using hw⟩),
        frontRing_of_le hT (z := ⟨z, hm⟩) hz⟩)
    · exact Or.inr (Or.inr ⟨(j, ⟨w, by simpa [Submonoid.unitSphere] using hw⟩, z), rfl⟩)

end StatementNotions.FrontSurgery

end
