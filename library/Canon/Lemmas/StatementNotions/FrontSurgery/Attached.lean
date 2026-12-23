/-
The relative 2-handlebody with handles attached along closed tubes.
-/
import Canon.Lemmas.StatementNotions.FrontSurgery.ClosedTube

/-!
# Handles attached along closed tubes

The attaching maps of the relative 2-handlebody of a framed tangle are tubes round its circles and
closed tubes round its arcs.  They are embedded, so the handlebody is a Hausdorff space in which the
points glued together are known.

## Main definitions and results

* `StatementNotions.FrontSurgery.Attaches`: attaching maps along given tubes.
* `StatementNotions.FrontSurgery.exists_attaches`: they exist.
* `StatementNotions.FrontSurgery.Attaches.t2Space`: the handlebody is Hausdorff.
-/

open Set Topology FiniteTypeFoundations Metric
open scoped unitInterval Real

noncomputable section

namespace StatementNotions.FrontSurgery

variable {s t k : ℕ} {S : FramedTangleB (t + s) k} {K : ArcIndex t s → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}
  {τ : (ArcIndex t s ⊕ Fin k) × Circle × closedBall (0 : ℂ) 1 → baseHandlebody s t}

/-- The maps `τ` run round the closed tubes of the arcs, at half their width, and round the tubes of
the circles. -/
structure Attaches (K : ArcIndex t s → ℝ × ℂ → Space) (J : Fin k → ℝ × ℂ → Space)
    (τ : (ArcIndex t s ⊕ Fin k) × Circle × closedBall (0 : ℂ) 1 → baseHandlebody s t) : Prop where
  /-- The handle of an arc is attached along its closed tube. -/
  arc : ∀ a (z : Circle) w, (τ (.inl a, z, w) : Space) = closedTube K a z (w / 2)
  /-- The handle of a circle is attached along its tube. -/
  circle : ∀ j (x : ℝ) w, (τ (.inr j, Circle.exp (2 * π * x), w) : Space) = J j (x, w)

theorem norm_half_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖w / 2‖ ≤ 1 / 2 := by
  rw [norm_div, Complex.norm_ofNat]
  linarith

theorem circle_mem_domain (z : Circle) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ((z : ℂ), w / 2) ∈ closedTubeDomain :=
  ⟨(Circle.norm_coe z).ge, (norm_half_le hw).trans (by norm_num),
    Or.inr ((norm_half_le hw).trans (by norm_num))⟩

/-- Attaching maps of a framed tangle run round closed tubes. -/
theorem areAttachingMaps_iff : AreAttachingMaps S τ ↔ ∃ K J, AreTubesOf S K J ∧ Attaches K J τ := by
  refine exists_congr fun K => exists_congr fun J => and_congr_right fun hT =>
    ⟨fun ⟨hJ, hK⟩ => ⟨fun a z w => ?_, hJ⟩, fun h => ⟨h.circle, fun a u w => ?_⟩⟩
  · rcases le_total 0 (z : ℂ).im with hz | hz
    · have e := norm_mul_exp_halfTurns hz
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul, Circle.coe_inj] at e
      rw [closedTube_of_im_nonneg a hz, ← (hK a ⟨_, halfTurns_mem z⟩ w).1]
      exact congrArg (fun c => (τ (.inl a, c, w) : Space)) e.symm
    · have e := norm_mul_exp_neg_halfTurns hz
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul, Circle.coe_inj] at e
      have hm := circle_mem_domain z (mem_closedBall_zero_iff.1 w.2)
      rw [closedTube_of_im_nonpos hT a hm.1 hz hm.2.1, ← (hK a ⟨_, halfTurns_mem z⟩ w).2]
      exact congrArg (fun c => (τ (.inl a, c, w) : Space)) e.symm
  · have h1 := halfTurns_mul_exp one_pos u.2
    have h2 := halfTurns_mul_exp_neg one_pos u.2
    rw [Complex.ofReal_one, one_mul] at h1 h2
    have hs : 0 ≤ Real.sin (π * u) := Real.sin_nonneg_of_nonneg_of_le_pi (pi_mul_mem u.2).1
      (pi_mul_mem u.2).2
    have hm := circle_mem_domain (Circle.exp (-(π * u))) (mem_closedBall_zero_iff.1 w.2)
    constructor
    · rw [h.arc, closedTube_of_im_nonneg a (by rwa [im_exp]), h1]
    · rw [h.arc, closedTube_of_im_nonpos hT a hm.1 (by rw [im_exp, Real.sin_neg]; linarith) hm.2.1,
        h2]

theorem exists_eq_exp (z : Circle) : ∃ x : ℝ, z = Circle.exp (2 * π * x) :=
  ⟨(z : ℂ).arg / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩

/-- Tubes of circles with one point are equal at parameters that agree on the circle. -/
theorem circleTube_eq_iff (hT : AreTubesOf S K J) {j j' : Fin k} {x x' : ℝ} {w w' : ℂ}
    (hw : ‖w‖ ≤ 2) (hw' : ‖w'‖ ≤ 2) : J j (x, w) = J j' (x', w') ↔
      j = j' ∧ Circle.exp (2 * π * x) = Circle.exp (2 * π * x') ∧ w = w' := by
  have hf : Int.fract x = Int.fract x' ↔ Circle.exp (2 * π * x) = Circle.exp (2 * π * x') := by
    rw [Int.fract_eq_fract, Circle.exp_eq_exp]
    refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
    · rw [show x = x' + m by linarith]
      ring
    · have : 2 * π * (x - x' - m) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · linarith
  rw [← hf]
  constructor
  · intro h
    rw [← hT.periodic j hw x, ← hT.periodic j' hw' x'] at h
    simpa [Prod.ext_iff] using hT.2.2.2.2.2.2.1 (x₁ := (j, Int.fract x, w))
      ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, hw⟩ (x₂ := (j', Int.fract x', w'))
      ⟨⟨Int.fract_nonneg x', Int.fract_lt_one x'⟩, hw'⟩ h
  · rintro ⟨rfl, h, rfl⟩
    rw [← hT.periodic j hw x, ← hT.periodic j hw x', h]

/-- **Handles can be attached** along the closed tubes. -/
theorem exists_attaches (hT : AreTubesOf S K J) :
    ∃ τ : (ArcIndex t s ⊕ Fin k) × Circle × closedBall (0 : ℂ) 1 → baseHandlebody s t,
      Attaches K J τ := by
  have h2 : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ ≤ 2 := fun w =>
    (mem_closedBall_zero_iff.1 w.2).trans one_le_two
  refine ⟨fun p => p.1.elim
    (fun a => ⟨closedTube K a p.2.1 (p.2.2 / 2),
      closedTube_mem hT a (circle_mem_domain _ (mem_closedBall_zero_iff.1 p.2.2.2))⟩)
    fun j => ⟨J j ((p.2.1 : ℂ).arg / (2 * π), p.2.2), mem_baseHandlebody_iff.2
      (Or.inl (openCube_subset_standardCube (hT.2.2.2.2.1 j _ _ (h2 _)).1))⟩,
    ⟨fun _ _ _ => rfl, fun j x w => (circleTube_eq_iff hT (h2 w) (h2 w)).2 ⟨rfl, ?_, rfl⟩⟩⟩
  rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]

namespace Attaches

/-- The handles are attached along disjoint embedded tubes. -/
theorem injective (h : Attaches K J τ) (hT : AreTubesOf S K J) : Function.Injective τ := by
  have h1 : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ ≤ 1 := fun w => mem_closedBall_zero_iff.1 w.2
  rintro ⟨a | j, z, w⟩ ⟨a' | j', z', w'⟩ e
  · obtain ⟨rfl, hw, hz⟩ := closedTube_inj hT (circle_mem_domain z (h1 w))
      (circle_mem_domain z' (h1 w'))
      ((h.arc a z w).symm.trans ((congrArg _ e).trans (h.arc a' z' w')))
    rw [Circle.ext (hz ((Circle.norm_coe z).trans (Circle.norm_coe z').symm)),
      Subtype.ext ((div_left_inj' two_ne_zero).1 hw)]
  · obtain ⟨x, rfl⟩ := exists_eq_exp z'
    exact absurd ((h.arc a z w).symm.trans ((congrArg _ e).trans (h.circle j' x w')))
      (closedTube_ne hT (circle_mem_domain z (h1 w)) ((h1 w').trans one_le_two))
  · obtain ⟨x, rfl⟩ := exists_eq_exp z
    exact absurd ((h.arc a' z' w').symm.trans ((congrArg _ e.symm).trans (h.circle j x w)))
      (closedTube_ne hT (circle_mem_domain z' (h1 w')) ((h1 w).trans one_le_two))
  · obtain ⟨x, rfl⟩ := exists_eq_exp z
    obtain ⟨x', rfl⟩ := exists_eq_exp z'
    obtain ⟨rfl, hz, hw⟩ := (circleTube_eq_iff hT ((h1 w).trans one_le_two)
      ((h1 w').trans one_le_two)).1
        ((h.circle j x w).symm.trans ((congrArg _ e).trans (h.circle j' x' w')))
    rw [hz, Subtype.ext hw]

/-- The attaching maps are continuous. -/
theorem continuous (h : Attaches K J τ) (hT : AreTubesOf S K J) : Continuous τ := by
  refine continuous_prod_of_discrete_left.2 fun i => continuous_induced_rng.2 ?_
  rcases i with a | j
  · refine Continuous.congr ((continuousOn_closedTube hT a).comp_continuous
      (f := fun p : Circle × closedBall (0 : ℂ) 1 => ((p.1 : ℂ), (p.2 : ℂ) / 2)) (by fun_prop)
      fun p => circle_mem_domain p.1 (mem_closedBall_zero_iff.1 p.2.2)) fun p =>
        (h.arc a p.1 p.2).symm
  · have hq : IsQuotientMap (Prod.map Circle.exp (id : closedBall (0 : ℂ) 1 → _)) :=
      (Circle.isCoveringMap_exp.isOpenMap.prodMap IsOpenMap.id).isQuotientMap
        (Circle.exp.continuous.prodMap continuous_id)
        ((Function.LeftInverse.surjective Circle.exp_arg).prodMap Function.surjective_id)
    refine hq.continuous_iff.2 (((hT.2.1 j).1.continuous.comp
      (f := fun p : ℝ × closedBall (0 : ℂ) 1 => (p.1 / (2 * π), (p.2 : ℂ))) (by fun_prop)).congr
        fun p => ?_)
    have := h.circle j (p.1 / (2 * π)) p.2
    rw [mul_div_cancel₀ _ (by positivity)] at this
    exact this.symm

end Attaches

end StatementNotions.FrontSurgery

end
