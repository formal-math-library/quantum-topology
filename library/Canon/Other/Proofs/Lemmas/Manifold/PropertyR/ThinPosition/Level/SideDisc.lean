import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.PlanarLevel
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.Plane.OutermostArc

/-!
# Discs cut off by a level arc

A side disc of a plane domain is a disc whose open upper half circle runs inside and whose lower
half circle runs on the frontier. At a regular level a side disc whose upper half is in the level
holds an outermost one, which lies to one side of the level along the frontier: a low disc or, for
the negated function, a high one. A robust low disc has its upper half above the level and its
lower half dips below it once. It holds a low disc.

## Main definitions

* `Canon.IsSideDisc`, `Canon.IsLowDisc`, `Canon.IsRobustLowDisc`.

## Main results

* `Canon.IsRegularLevel.exists_low_or_high`: a trivial arc gives a low disc or a high one.
* `Canon.IsRobustLowDisc.exists_isLowDisc`: a robust low disc holds a low disc.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace Canon

/-- The upper half of the rim of a disc, from the image of `1` to that of `-1`. -/
def upperRim (P : ℂ → ℂ) (r : ℝ) : ℂ := P (Circle.exp (π * r))

/-- The lower half of the rim of a disc, from the image of `-1` back to that of `1`. -/
def lowerRim (P : ℂ → ℂ) (r : ℝ) : ℂ := P (Circle.exp (π * (1 + r)))

/-- A closed disc in the plane domain `Ω` whose open upper half circle runs inside and whose
closed lower half circle runs on the frontier. -/
structure IsSideDisc (Ω : Set ℂ) (P : ℂ → ℂ) : Prop where
  continuousOn : ContinuousOn P (closedBall 0 1)
  injOn : InjOn P (closedBall 0 1)
  mapsTo : MapsTo P (ball 0 1) (interior Ω)
  upper : ∀ r ∈ Ioo (0 : ℝ) 1, upperRim P r ∈ interior Ω
  lower : ∀ r ∈ Icc (0 : ℝ) 1, lowerRim P r ∈ frontier Ω

/-- A side disc whose upper half is in the level and whose open lower half is below it. -/
structure IsLowDisc (Ω : Set ℂ) (G : ℂ → ℝ) (P : ℂ → ℂ) : Prop extends IsSideDisc Ω P where
  upper_eq : ∀ r ∈ Icc (0 : ℝ) 1, G (upperRim P r) = 0
  lower_neg : ∀ r ∈ Ioo (0 : ℝ) 1, G (lowerRim P r) < 0

/-- A side disc whose upper half is above the level and whose lower half dips below it once, with
monotone crossings. -/
structure IsRobustLowDisc (Ω : Set ℂ) (G : ℂ → ℝ) (P : ℂ → ℂ) : Prop extends IsSideDisc Ω P where
  upper_pos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < G (upperRim P r)
  dip : ∃ a a' b' b : ℝ, 0 < a ∧ a < a' ∧ a' ≤ b' ∧ b' < b ∧ b < 1 ∧
    StrictAntiOn (fun r => G (lowerRim P r)) (Icc a a') ∧
    StrictMonoOn (fun r => G (lowerRim P r)) (Icc b' b) ∧
    (∀ r ∈ Icc 0 a, 0 < G (lowerRim P r)) ∧ (∀ r ∈ Icc b 1, 0 < G (lowerRim P r)) ∧
    ∀ r ∈ Icc a' b', G (lowerRim P r) < 0

variable {Ω : Set ℂ} {G : ℂ → ℝ} {P : ℂ → ℂ}

theorem exp_mem_closedBall (x : ℝ) : (Circle.exp x : ℂ) ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (Circle.norm_coe _).le

/-- Angles in one turn with the same point are equal. -/
theorem eq_of_exp_pi_eq {x y : ℝ} (hxy : |x - y| < 2)
    (h : (Circle.exp (π * x) : ℂ) = Circle.exp (π * y)) : x = y :=
  mul_left_cancel₀ Real.pi_ne_zero <| eq_of_exp_eq_exp (by
    rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_lt_mul_of_pos_left hxy Real.pi_pos]) (Subtype.ext h)

namespace IsSideDisc

theorem isOpen_image_ball (hP : IsSideDisc Ω P) : IsOpen (P '' ball 0 1) :=
  isOpen_image_of_continuousOn_injOn isOpen_ball (hP.continuousOn.mono ball_subset_closedBall)
    (hP.injOn.mono ball_subset_closedBall)

theorem isClosed_image (hP : IsSideDisc Ω P) : IsClosed (P '' closedBall 0 1) :=
  ((isCompact_closedBall _ _).image_of_continuousOn hP.continuousOn).isClosed

/-- A point of the disc is inside or on one of the halves of the rim. -/
theorem mem_image_cases (P : ℂ → ℂ) {z : ℂ} (hz : z ∈ P '' closedBall 0 1) :
    z ∈ P '' ball 0 1 ∨ (∃ r ∈ Ioo (0 : ℝ) 1, z = upperRim P r) ∨
      ∃ r ∈ Icc (0 : ℝ) 1, z = lowerRim P r := by
  obtain ⟨w, hw, rfl⟩ := hz
  rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
  · exact .inl ⟨w, mem_ball_zero_iff.2 h, rfl⟩
  obtain ⟨x, hx, e⟩ := exists_exp_pi_mul_eq ⟨w, mem_sphere_zero_iff_norm.2 h⟩
  have e' : w = Circle.exp (π * x) := (congrArg Subtype.val e).symm
  rcases lt_or_ge x 1 with h₁ | h₁
  · rcases hx.1.lt_or_eq with h₀ | rfl
    · exact .inr (.inl ⟨x, ⟨h₀, h₁⟩, by rw [e', upperRim]⟩)
    · refine .inr (.inr ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩)
      rw [e', lowerRim, mul_zero, Circle.exp_zero, show π * (1 + 1) = 2 * π by ring,
        Circle.exp_two_pi]
  · exact .inr (.inr ⟨x - 1, ⟨by linarith, by linarith [hx.2]⟩,
      by rw [e', lowerRim, add_sub_cancel]⟩)

theorem injOn_lowerRim (hP : IsSideDisc Ω P) : InjOn (lowerRim P) (Icc 0 1) := fun r hr s hs h => by
  have := eq_of_exp_pi_eq (x := 1 + r) (y := 1 + s)
    (abs_lt.2 ⟨by linarith [hr.1, hs.2], by linarith [hr.2, hs.1]⟩)
    (hP.injOn (exp_mem_closedBall _) (exp_mem_closedBall _) h)
  linarith

theorem continuousOn_lowerRim (hP : IsSideDisc Ω P) : ContinuousOn (lowerRim P) (Icc 0 1) :=
  hP.continuousOn.comp (by fun_prop) fun _ _ => exp_mem_closedBall _

theorem continuousOn_upperRim (hP : IsSideDisc Ω P) : ContinuousOn (upperRim P) (Icc 0 1) :=
  hP.continuousOn.comp (by fun_prop) fun _ _ => exp_mem_closedBall _

/-- The disc lies inside and on the frontier. -/
theorem image_subset (hP : IsSideDisc Ω P) : P '' closedBall 0 1 ⊆ interior Ω ∪ frontier Ω :=
  fun z hz => by
  rcases mem_image_cases P hz with ⟨w, hw, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  exacts [.inl (hP.mapsTo hw), .inl (hP.upper s hs), .inr (hP.lower s hs)]

/-- The ends of the upper half are those of the lower half. -/
theorem upperRim_zero (P : ℂ → ℂ) : upperRim P 0 = lowerRim P 1 := by
  rw [upperRim, lowerRim, mul_zero, Circle.exp_zero, show π * (1 + 1) = 2 * π by ring,
    Circle.exp_two_pi]

theorem upperRim_one (P : ℂ → ℂ) : upperRim P 1 = lowerRim P 0 := by simp [upperRim, lowerRim]

/-- A connected set inside that avoids the upper half and meets the disc is in it. -/
theorem subset_image_ball (hP : IsSideDisc Ω P) {S : Set ℂ} (hS : IsPreconnected S)
    (hSi : S ⊆ interior Ω) (hup : ∀ r ∈ Ioo (0 : ℝ) 1, upperRim P r ∉ S)
    (hne : (S ∩ P '' ball 0 1).Nonempty) : S ⊆ P '' ball 0 1 := by
  refine hS.subset_left_of_subset_union hP.isOpen_image_ball hP.isClosed_image.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) (fun z hz => ?_) hne
  by_cases hzc : z ∈ P '' closedBall 0 1
  · rcases mem_image_cases P hzc with h | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    exacts [.inl h, absurd hz (hup r hr), absurd (hSi hz) (hP.lower r hr).2]
  · exact .inr hzc

/-- The domain near an inner point of the lower half is in the disc. -/
theorem exists_nhds_subset (hP : IsSideDisc Ω P) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {ψ : ℂ → ℂ}
    (hψ : IsOpenEmbedding ψ) (h0 : ψ 0 = lowerRim P r) (hΩ : ∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im) :
    ∃ δ > 0, ∀ w ∈ ball (0 : ℂ) δ, 0 < w.im → ψ w ∈ P '' ball 0 1 := by
  have hclosed : IsClosed (upperRim P '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn hP.continuousOn_upperRim).isClosed
  have hmem : ψ 0 ∉ upperRim P '' Icc 0 1 := by
    rintro ⟨s, hs, e⟩
    rw [h0] at e
    have := eq_of_exp_pi_eq (x := s) (y := 1 + r)
      (abs_lt.2 ⟨by linarith [hr.2, hs.1], by linarith [hr.1, hs.2]⟩)
      (hP.injOn (exp_mem_closedBall _) (exp_mem_closedBall _) e)
    linarith [hr.1, hs.2]
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
    (hψ.continuous.continuousAt.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hmem))
  set U : Set ℂ := ψ '' (ball 0 δ ∩ {w | 0 < w.im})
  have hU : U ⊆ interior Ω := by
    rintro _ ⟨w, ⟨-, hw⟩, rfl⟩
    exact (mem_interior_iff_of_chart hψ hΩ w).2 hw
  have hUup : ∀ s ∈ Ioo (0 : ℝ) 1, upperRim P s ∉ U := by
    rintro s hs ⟨w, ⟨hwb, -⟩, e⟩
    exact hsub hwb ⟨s, Ioo_subset_Icc_self hs, e.symm⟩
  refine ⟨δ, hδ, fun w hw hwi => hP.subset_image_ball
    ((((convex_ball 0 δ).inter (convex_halfSpace_im_gt 0)).isPreconnected).image ψ
      hψ.continuous.continuousOn) hU hUup ?_ ⟨w, ⟨hw, hwi⟩, rfl⟩⟩
  -- the disc comes arbitrarily near the point
  have hcl : ψ 0 ∈ closure (P '' ball 0 1) := by
    rw [h0]
    exact (hP.continuousOn.mono closure_ball_subset_closedBall).image_closure
      ⟨_, (closure_ball (0 : ℂ) one_ne_zero).ge (exp_mem_closedBall _), rfl⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, hp⟩ := mem_closure_iff_nhds.1 hcl _
    ((hψ.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem ψ (mem_ball_self hδ)))
  obtain ⟨z, hz, ez⟩ := hp
  exact ⟨ψ v, ⟨v, ⟨hv, (mem_interior_iff_of_chart hψ hΩ v).1 (ez ▸ hP.mapsTo hz)⟩, rfl⟩,
    ⟨z, hz, ez⟩⟩

/-- A side disc inside another one, cut off at the lower half. -/
theorem comp (hP : IsSideDisc Ω P) {Q : ℂ → ℂ} (hQc : ContinuousOn Q (closedBall 0 1))
    (hQi : InjOn Q (closedBall 0 1)) (hQm : MapsTo Q (ball 0 1) (ball 0 1))
    (hQu : ∀ r ∈ Ioo (0 : ℝ) 1, upperRim Q r ∈ ball (0 : ℂ) 1) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hQl : ∀ r ∈ Icc (0 : ℝ) 1, lowerRim Q r = Circle.exp (π * (1 + (y + r * (x - y))))) :
    IsSideDisc Ω (P ∘ Q) := by
  have hQmaps : MapsTo Q (closedBall 0 1) (closedBall 0 1) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact hQm.closure_of_continuousOn (hQc.mono (closure_ball (0 : ℂ) one_ne_zero).le)
  refine ⟨hP.continuousOn.comp hQc hQmaps, hP.injOn.comp hQi hQmaps, hP.mapsTo.comp hQm,
    fun r hr => hP.mapsTo (hQu r hr), fun r hr => ?_⟩
  show P (lowerRim Q r) ∈ frontier Ω
  rw [hQl r hr]
  refine hP.lower _ ⟨?_, ?_⟩
  · nlinarith [hr.1, hr.2, hx.1, hy.1]
  · nlinarith [hr.1, hr.2, hx.2, hy.2]

end IsSideDisc

/-- Two connected sets of inner zeros that reach the same zero on the frontier share a connected
set of inner zeros there. -/
theorem IsRegularLevel.exists_germ (h : IsRegularLevel Ω G) {x : ℂ} (hx : x ∈ frontier Ω)
    (hx0 : G x = 0) : ∃ S, IsPreconnected S ∧ S ⊆ {z | z ∈ interior Ω ∧ G z = 0} ∧
      ∀ T ⊆ {z | z ∈ interior Ω ∧ G z = 0}, x ∈ closure T → (S ∩ T).Nonempty := by
  obtain ⟨ψ, hψ, h0, hΩ, hz, -, -⟩ := h.exists_frontier_chart x hx hx0
  refine ⟨(fun t : ℝ => ψ (t * Complex.I)) '' Ioi 0,
    isPreconnected_Ioi.image _ (hψ.continuous.comp (by fun_prop)).continuousOn, ?_,
    fun T hT hxT => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨(mem_interior_iff_of_chart hψ hΩ _).2 (by simpa using ht),
      (hz _ (by simpa using (mem_Ioi.1 ht).le)).2 (by simp)⟩
  · obtain ⟨_, ⟨w, rfl⟩, hp⟩ :=
      mem_closure_iff_nhds.1 hxT _ (hψ.isOpen_range.mem_nhds ⟨0, h0⟩)
    obtain ⟨hi, hG⟩ := hT hp
    have him := (mem_interior_iff_of_chart hψ hΩ w).1 hi
    exact ⟨ψ w, ⟨w.im, him,
      congrArg ψ (Complex.ext (by simp [(hz w him.le).1 hG]) (by simp))⟩, hp⟩

/-- If the level arcs from the open lower half keep off the upper half, an outermost of them cuts
off a disc whose lower half is a piece of that of the first, free of zeros. -/
theorem IsRegularLevel.exists_cutOff (h : IsRegularLevel Ω G) (hP : IsSideDisc Ω P)
    (hzero : ∃ r ∈ Ioo (0 : ℝ) 1, G (lowerRim P r) = 0)
    (hoff : ∀ T, IsPreconnected T → T ⊆ {z | z ∈ interior Ω ∧ G z = 0} →
      ∀ x, (∃ r ∈ Ioo (0 : ℝ) 1, x = lowerRim P r ∧ G x = 0) → x ∈ closure T →
        (∀ r ∈ Ioo (0 : ℝ) 1, upperRim P r ∉ T) ∧
          upperRim P 0 ∉ closure T ∧ upperRim P 1 ∉ closure T) :
    ∃ (Q : ℂ → ℂ) (x y : ℝ), IsSideDisc Ω Q ∧ x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧ x < y ∧
      G (lowerRim P x) = 0 ∧ G (lowerRim P y) = 0 ∧
      (∀ s ∈ Ioo x y, G (lowerRim P s) ≠ 0) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, G (upperRim Q r) = 0) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, lowerRim Q r = lowerRim P (y + r * (x - y)) := by
  classical
  set Z : Set ℝ := {r | r ∈ Ioo (0 : ℝ) 1 ∧ G (lowerRim P r) = 0}
  have hsub : lowerRim P '' Z ⊆ {z | z ∈ frontier Ω ∧ G z = 0} := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨hP.lower r (Ioo_subset_Icc_self hr.1), hr.2⟩
  have hfin : Z.Finite := (h.finite_frontier_zero.subset hsub).of_finite_image
    (hP.injOn_lowerRim.mono fun r hr => Ioo_subset_Icc_self hr.1)
  let F : Finset ℝ := hfin.toFinset.image fun r => π * (1 + r)
  have hF : ∀ {t}, t ∈ F ↔ ∃ r ∈ Z, π * (1 + r) = t := by simp [F]
  set inv := Function.invFunOn P (closedBall 0 1)
  have hinv : ∀ w ∈ closedBall (0 : ℂ) 1, inv (P w) = w := fun w hw =>
    hP.injOn.leftInvOn_invFunOn hw
  -- the arc from each zero
  have harc : ∀ t ∈ F, ∃ (u : ℝ → ℂ) (t' : ℝ), t' ∈ F ∧ t' ≠ t ∧ IsDiscArc u ∧
      u 0 = Circle.exp t ∧ u 1 = Circle.exp t' ∧
      (P ∘ u) '' Ioo 0 1 ⊆ {z | z ∈ interior Ω ∧ G z = 0} ∧
      ∀ S, IsPreconnected S → S ⊆ {z | z ∈ interior Ω ∧ G z = 0} →
        (S ∩ (P ∘ u) '' Ioo 0 1).Nonempty → S ⊆ (P ∘ u) '' Ioo 0 1 := by
    intro t ht
    obtain ⟨r, ⟨hr, hr0⟩, rfl⟩ := hF.1 ht
    have hx := hP.lower r (Ioo_subset_Icc_self hr)
    obtain ⟨e, hec, hei, he0, he1, he1G, heZ, heS⟩ := h.exists_arc hx hr0
    set T := e '' Ioo 0 1
    have hT : IsPreconnected T := isPreconnected_Ioo.image _ (hec.mono Ioo_subset_Icc_self)
    have hcl : ∀ s ∈ Icc (0 : ℝ) 1, e s ∈ closure T := fun s hs =>
      ((hec.mono (closure_Ioo zero_ne_one).le).image_closure)
        ⟨s, (closure_Ioo zero_ne_one).ge hs, rfl⟩
    have h0T : lowerRim P r ∈ closure T := he0 ▸ hcl 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨hupT, hl, hr'⟩ := hoff T hT heZ _ ⟨r, hr, rfl, hr0⟩ h0T
    -- the arc starts into the disc, hence stays there
    have hTP : T ⊆ P '' ball 0 1 := by
      obtain ⟨ψ, hψ, h0, hΩ, -, -, -⟩ := h.exists_frontier_chart _ hx hr0
      obtain ⟨δ, hδ, hball⟩ := hP.exists_nhds_subset hr hψ h0 hΩ
      refine hP.subset_image_ball hT (fun z hz => (heZ hz).1) hupT ?_
      obtain ⟨_, ⟨w, hw, rfl⟩, hp⟩ := mem_closure_iff_nhds.1 h0T _
        ((hψ.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hδ, h0⟩)
      exact ⟨ψ w, hp, hball w hw ((mem_interior_iff_of_chart hψ hΩ w).1 (heZ hp).1)⟩
    have hclP : closure T ⊆ P '' closedBall 0 1 :=
      closure_minimal (hTP.trans (image_mono ball_subset_closedBall)) hP.isClosed_image
    obtain ⟨r', hr'I, hr'e⟩ : ∃ r' ∈ Ioo (0 : ℝ) 1, e 1 = lowerRim P r' := by
      rcases IsSideDisc.mem_image_cases P (hclP (hcl 1 (right_mem_Icc.2 zero_le_one))) with
        ⟨w, hw, hwe⟩ | ⟨s, hs, e'⟩ | ⟨s, hs, e'⟩
      · exact absurd (hwe ▸ hP.mapsTo hw) he1.2
      · exact absurd (e' ▸ hP.upper s hs) he1.2
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
        · exact absurd (IsSideDisc.upperRim_one P ▸ e' ▸ hcl 1 (right_mem_Icc.2 zero_le_one)) hr'
        · exact absurd (IsSideDisc.upperRim_zero P ▸ e' ▸ hcl 1 (right_mem_Icc.2 zero_le_one)) hl
        · exact ⟨s, hs, e'⟩
    have hne : r' ≠ r := fun e' => zero_ne_one <| hei (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) (by rw [he0, hr'e, e'])
    have hu : ∀ s ∈ Icc (0 : ℝ) 1, P (inv (e s)) = e s ∧ inv (e s) ∈ closedBall (0 : ℂ) 1 :=
      fun s hs => ⟨Function.invFunOn_eq (hclP (hcl s hs)), Function.invFunOn_mem (hclP (hcl s hs))⟩
    have himg : (P ∘ fun s => inv (e s)) '' Ioo 0 1 = T :=
      image_congr fun s hs => (hu s (Ioo_subset_Icc_self hs)).1
    refine ⟨fun s => inv (e s), π * (1 + r'), hF.2 ⟨r', ⟨hr'I, hr'e ▸ he1G⟩, rfl⟩,
      fun e' => hne (by nlinarith [Real.pi_pos, mul_left_cancel₀ Real.pi_ne_zero e']),
      ⟨?_, fun s hs s' hs' e' => hei hs hs' ?_, ?_, ?_, fun s hs => ?_⟩, ?_, ?_,
      himg ▸ heZ, himg ▸ heS⟩
    · exact (continuousOn_invFunOn_of_isCompact
        (isCompact_closedBall _ _) hP.continuousOn hP.injOn).comp hec
        fun s hs => hclP (hcl s hs)
    · rw [← (hu s hs).1, ← (hu s' hs').1]
      exact congrArg P e'
    · rw [he0, lowerRim, hinv _ (exp_mem_closedBall _), Circle.norm_coe]
    · rw [hr'e, lowerRim, hinv _ (exp_mem_closedBall _), Circle.norm_coe]
    · obtain ⟨w, hw, he⟩ := hTP ⟨s, hs, rfl⟩
      show inv (e s) ∈ ball (0 : ℂ) 1
      rwa [← he, hinv _ (ball_subset_closedBall hw)]
    · show inv (e 0) = _
      rw [he0, lowerRim, hinv _ (exp_mem_closedBall _)]
    · show inv (e 1) = _
      rw [hr'e, lowerRim, hinv _ (exp_mem_closedBall _)]
  choose! u σ hσF hσne hu hu0 hu1 huZ huS using harc
  obtain ⟨t, htF, x, y, Q, hxy, hlt, hfree, hQc, hQi, hQm, hQim, hQio, hQl⟩ :=
    exists_outermost_arc (a := π) (b := 2 * π) (by linarith [Real.pi_pos]) (F := F)
      (fun t ht => by
        obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hF.1 ht
        exact ⟨by nlinarith [hr.1, Real.pi_pos], by nlinarith [hr.2, Real.pi_pos]⟩)
      (by obtain ⟨r, hr, hr0⟩ := hzero; exact ⟨_, hF.2 ⟨r, ⟨hr, hr0⟩, rfl⟩⟩)
      (fun t ht => ⟨hσF t ht, hσne t ht⟩) hu hu0 hu1 (fun s hs t ht hst => by
        -- two arcs that meet are one
        obtain ⟨z, ⟨a, ha, rfl⟩, ⟨b, hb, hb'⟩⟩ := hst
        have hpre : ∀ t ∈ F, IsPreconnected ((P ∘ u t) '' Ioo 0 1) := fun t ht =>
          isPreconnected_Ioo.image _ (hP.continuousOn.comp
            ((hu t ht).continuousOn.mono Ioo_subset_Icc_self)
            fun c hc => ball_subset_closedBall ((hu t ht).mapsTo hc))
        have hsub := huS s hs _ (hpre t ht) (huZ t ht)
          ⟨P (u s a), ⟨b, hb, congrArg P hb'⟩, ⟨a, ha, rfl⟩⟩
        have hmem : P (u t 0) ∈ (P ∘ u s) '' Icc 0 1 := by
          refine closure_minimal (hsub.trans (image_mono Ioo_subset_Icc_self))
            (isCompact_Icc.image_of_continuousOn (hP.continuousOn.comp (hu s hs).continuousOn
              fun c hc => ?_)).isClosed ?_
          · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hc with rfl | rfl | hc
            exacts [mem_closedBall_zero_iff.2 (hu s hs).norm_zero.le,
              mem_closedBall_zero_iff.2 (hu s hs).norm_one.le,
              ball_subset_closedBall ((hu s hs).mapsTo hc)]
          · refine ContinuousOn.image_closure ?_ ⟨0, (closure_Ioo zero_ne_one).ge
              (left_mem_Icc.2 zero_le_one), rfl⟩
            rw [closure_Ioo zero_ne_one]
            refine hP.continuousOn.comp (hu t ht).continuousOn fun c hc => ?_
            rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hc with rfl | rfl | hc
            exacts [mem_closedBall_zero_iff.2 (hu t ht).norm_zero.le,
              mem_closedBall_zero_iff.2 (hu t ht).norm_one.le,
              ball_subset_closedBall ((hu t ht).mapsTo hc)]
        obtain ⟨c, hc, hce⟩ := hmem
        obtain ⟨rt, ⟨hrt, -⟩, rfl⟩ := hF.1 ht
        have hc' : c = 0 ∨ c = 1 := by
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hc with rfl | rfl | hc
          · exact .inl rfl
          · exact .inr rfl
          · refine absurd ((huZ s hs ⟨c, hc, rfl⟩).1) ?_
            rw [hce, hu0 _ ht]
            exact (hP.lower rt (Ioo_subset_Icc_self hrt)).2
        have key : ∀ t' ∈ F, P (Circle.exp t') = P (Circle.exp (π * (1 + rt))) →
            π * (1 + rt) = t' := by
          intro t' ht' e'
          obtain ⟨rs, ⟨hrs, -⟩, rfl⟩ := hF.1 ht'
          rw [hP.injOn_lowerRim (Ioo_subset_Icc_self hrs) (Ioo_subset_Icc_self hrt) e']
        rw [hu0 _ ht, Function.comp_apply] at hce
        rcases hc' with rfl | rfl
        · exact .inl (key s hs (by rwa [hu0 _ hs] at hce))
        · exact .inr (key _ (hσF s hs) (by rwa [hu1 _ hs] at hce)))
  obtain ⟨hxF, hyF⟩ : x ∈ F ∧ y ∈ F := by
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
    exacts [⟨htF, hσF t htF⟩, ⟨hσF t htF, htF⟩]
  obtain ⟨rx, ⟨hrx, hrx0⟩, rfl⟩ := hF.1 hxF
  obtain ⟨ry, ⟨hry, hry0⟩, rfl⟩ := hF.1 hyF
  have hlQ : ∀ r ∈ Icc (0 : ℝ) 1,
      lowerRim Q r = Circle.exp (π * (1 + (ry + r * (rx - ry)))) := fun r hr => by
    rw [lowerRim, hQl r hr]
    congr 2
    ring
  have hroot : ∀ r ∈ Icc (0 : ℝ) 1, G (upperRim (P ∘ Q) r) = 0 := by
    intro r hr
    obtain ⟨c, hc, hce⟩ := hQim r hr
    show G (P (Q _)) = 0
    rw [← hce]
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hc with rfl | rfl | hc
    · obtain ⟨s, ⟨-, hs0⟩, rfl⟩ := hF.1 htF
      rw [hu0 _ htF]; exact hs0
    · obtain ⟨s, ⟨-, hs0⟩, hs⟩ := hF.1 (hσF t htF)
      rw [hu1 _ htF, ← hs]; exact hs0
    · exact (huZ t htF ⟨c, hc, rfl⟩).2
  refine ⟨P ∘ Q, rx, ry, hP.comp hQc hQi hQm (fun r hr => ?_) (Ioo_subset_Icc_self hrx)
    (Ioo_subset_Icc_self hry) hlQ, hrx, hry, (by nlinarith [Real.pi_pos]), hrx0, hry0,
    fun s hs hs0 => ?_, hroot, fun r hr => congrArg P (hlQ r hr)⟩
  · obtain ⟨c, hc, hce⟩ := hQio r hr
    show Q _ ∈ _
    rw [← hce]
    exact (hu t htF).mapsTo hc
  · exact hfree _ (hF.2 ⟨s, ⟨⟨hrx.1.trans hs.1, hs.2.trans hry.2⟩, hs0⟩, rfl⟩)
      ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩

theorem IsSideDisc.lower_neg_or_pos (hP : IsSideDisc Ω P) (hG : ContinuousOn G Ω)
    (hc : IsClosed Ω) (h : ∀ r ∈ Ioo (0 : ℝ) 1, G (lowerRim P r) ≠ 0) :
    (∀ r ∈ Ioo (0 : ℝ) 1, G (lowerRim P r) < 0) ∨ ∀ r ∈ Ioo (0 : ℝ) 1, 0 < G (lowerRim P r) := by
  have hcont : ContinuousOn (fun r => G (lowerRim P r)) (Ioo 0 1) :=
    hG.comp (hP.continuousOn_lowerRim.mono Ioo_subset_Icc_self)
      fun r hr => hc.frontier_subset (hP.lower r (Ioo_subset_Icc_self hr))
  by_contra! hne
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hne
  obtain ⟨c, hc', e⟩ := isPreconnected_Ioo.intermediate_value hb ha hcont ⟨hb', ha'⟩
  exact h c hc' e

/-- The open upper half of a side disc whose start lies outside another one keeps out of the inside
of that one, if it keeps off its open upper half. -/
theorem IsSideDisc.upperRim_notMem_image_ball (hP : IsSideDisc Ω P) {Q : ℂ → ℂ}
    (hQ : IsSideDisc Ω Q) (hup : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      upperRim Q t ≠ upperRim P s) (h0 : upperRim P 0 ∉ Q '' closedBall 0 1) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : upperRim P s ∉ Q '' ball 0 1 := fun hsQ => by
  have hcont := hP.continuousOn_upperRim
  have hsub : upperRim P '' Ioo 0 1 ⊆ Q '' closedBall 0 1 :=
    (hQ.subset_image_ball (isPreconnected_Ioo.image _ (hcont.mono Ioo_subset_Icc_self))
      (image_subset_iff.2 hP.upper) (fun t ht ⟨x, hx, e⟩ => hup x hx t ht e.symm)
      ⟨_, mem_image_of_mem _ hs, hsQ⟩).trans (image_mono ball_subset_closedBall)
  exact h0 (closure_minimal hsub hQ.isClosed_image
    ((hcont.mono (closure_Ioo zero_ne_one).le).image_closure
      ⟨0, (closure_Ioo zero_ne_one).ge (left_mem_Icc.2 zero_le_one), rfl⟩))

/-- A low disc at a level and one of the negated function at a higher level are disjoint. -/
theorem IsLowDisc.disjoint_image {a b : ℝ} (hP : IsLowDisc Ω (fun z => G z - a) P) {Q : ℂ → ℂ}
    (hQ : IsLowDisc Ω (fun z => b - G z) Q) (hab : a < b) :
    Disjoint (P '' closedBall 0 1) (Q '' closedBall 0 1) := by
  have hPu : ∀ s ∈ Icc (0 : ℝ) 1, G (upperRim P s) = a := fun s hs =>
    sub_eq_zero.1 (hP.upper_eq s hs)
  have hQu : ∀ s ∈ Icc (0 : ℝ) 1, G (upperRim Q s) = b := fun s hs =>
    (sub_eq_zero.1 (hQ.upper_eq s hs)).symm
  -- on the frontier the first disc is below the second
  have hPf : ∀ s ∈ Icc (0 : ℝ) 1, G (lowerRim P s) ≤ a := fun s hs => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
    · exact (IsSideDisc.upperRim_one P ▸ hPu 1 (right_mem_Icc.2 zero_le_one)).le
    · exact (IsSideDisc.upperRim_zero P ▸ hPu 0 (left_mem_Icc.2 zero_le_one)).le
    · exact (sub_neg.1 (hP.lower_neg s h)).le
  have hQf : ∀ s ∈ Icc (0 : ℝ) 1, b ≤ G (lowerRim Q s) := fun s hs => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
    · exact (IsSideDisc.upperRim_one Q ▸ hQu 1 (right_mem_Icc.2 zero_le_one)).ge
    · exact (IsSideDisc.upperRim_zero Q ▸ hQu 0 (left_mem_Icc.2 zero_le_one)).ge
    · exact (sub_neg.1 (hQ.lower_neg s h)).le
  have hfront : ∀ s ∈ Icc (0 : ℝ) 1, lowerRim P s ∉ Q '' closedBall 0 1 := fun s hs h => by
    rcases IsSideDisc.mem_image_cases Q h with ⟨w, hw, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩
    · exact (hP.lower s hs).2 (e ▸ hQ.mapsTo hw)
    · exact (hP.lower s hs).2 (e ▸ hQ.upper t ht)
    · linarith [hPf s hs, hQf t ht, congrArg G e]
  have hfront' : ∀ s ∈ Icc (0 : ℝ) 1, lowerRim Q s ∉ P '' closedBall 0 1 := fun s hs h => by
    rcases IsSideDisc.mem_image_cases P h with ⟨w, hw, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩
    · exact (hQ.lower s hs).2 (e ▸ hP.mapsTo hw)
    · exact (hQ.lower s hs).2 (e ▸ hP.upper t ht)
    · linarith [hPf t ht, hQf s hs, congrArg G e]
  have hne : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, upperRim Q t ≠ upperRim P s :=
    fun s hs t ht e => hab.ne' ((hQu t (Ioo_subset_Icc_self ht)).symm.trans
      (e ▸ hPu s (Ioo_subset_Icc_self hs)))
  have hP0 : upperRim P 0 ∉ Q '' closedBall 0 1 :=
    IsSideDisc.upperRim_zero P ▸ hfront 1 (right_mem_Icc.2 zero_le_one)
  have hPQ := fun {s} => hP.upperRim_notMem_image_ball hQ.toIsSideDisc hne hP0 (s := s)
  have hQP := fun {s} => hQ.upperRim_notMem_image_ball hP.toIsSideDisc
    (fun s hs t ht => (hne t ht s hs).symm)
    (IsSideDisc.upperRim_zero Q ▸ hfront' 1 (right_mem_Icc.2 zero_le_one)) (s := s)
  -- an inside that met the other would lie in it, and so would the start of its rim
  have hball : Disjoint (P '' ball 0 1) (Q '' ball 0 1) := by
    refine disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hn => hP0 ?_)
    refine closure_minimal ((hQ.subset_image_ball ((convex_ball 0 1).isPreconnected.image _
      (hP.continuousOn.mono ball_subset_closedBall)) (image_subset_iff.2 hP.mapsTo)
      (fun t ht => hQP ht) hn).trans (image_mono ball_subset_closedBall)) hQ.isClosed_image ?_
    exact (hP.continuousOn.mono closure_ball_subset_closedBall).image_closure
      ⟨_, (closure_ball (0 : ℂ) one_ne_zero).ge (exp_mem_closedBall _), rfl⟩
  refine disjoint_left.2 fun z hzP hzQ => ?_
  rcases IsSideDisc.mem_image_cases P hzP with h | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · rcases IsSideDisc.mem_image_cases Q hzQ with h' | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    exacts [disjoint_left.1 hball h h', hQP ht h,
      hfront' t ht (image_mono ball_subset_closedBall h)]
  · rcases IsSideDisc.mem_image_cases Q hzQ with h' | ⟨t, ht, e⟩ | ⟨t, ht, e⟩
    exacts [hPQ hs h', hne s hs t ht e.symm, (hQ.lower t ht).2 (e ▸ hP.upper s hs)]
  · exact hfront s hs hzQ

/-- At a regular level a disc cut off by an arc of the level holds a low disc or a high one. -/
theorem IsRegularLevel.exists_low_or_high (h : IsRegularLevel Ω G) (hP : IsSideDisc Ω P)
    (hup : ∀ r ∈ Icc (0 : ℝ) 1, G (upperRim P r) = 0) :
    ∃ Q, IsLowDisc Ω G Q ∨ IsLowDisc Ω (fun z => -G z) Q := by
  suffices key : ∃ Q, IsSideDisc Ω Q ∧ (∀ r ∈ Icc (0 : ℝ) 1, G (upperRim Q r) = 0) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, G (lowerRim Q r) ≠ 0 by
    obtain ⟨Q, hQ, hQu, hQl⟩ := key
    exact ⟨Q, (hQ.lower_neg_or_pos h.continuousOn h.isClosed hQl).imp
      (fun hs => ⟨hQ, hQu, hs⟩)
      fun hs => ⟨hQ, fun r hr => by simp [hQu r hr], fun r hr => neg_lt_zero.2 (hs r hr)⟩⟩
  by_cases hzero : ∃ r ∈ Ioo (0 : ℝ) 1, G (lowerRim P r) = 0
  swap
  · exact ⟨P, hP, hup, fun r hr e => hzero ⟨r, hr, e⟩⟩
  -- the arc of the upper half
  set A := upperRim P '' Ioo 0 1
  have hA : IsPreconnected A :=
    isPreconnected_Ioo.image _ (hP.continuousOn_upperRim.mono Ioo_subset_Icc_self)
  have hAZ : A ⊆ {z | z ∈ interior Ω ∧ G z = 0} := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨hP.upper r hr, hup r (Ioo_subset_Icc_self hr)⟩
  have hAc : ∀ r ∈ Icc (0 : ℝ) 1, upperRim P r ∈ closure A := fun r hr =>
    ((hP.continuousOn_upperRim.mono (closure_Ioo zero_ne_one).le).image_closure)
      ⟨r, (closure_Ioo zero_ne_one).ge hr, rfl⟩
  obtain ⟨Q, x, y, hQ, hx, hy, hxy, -, -, hne, hQu, hQl⟩ :=
    h.exists_cutOff hP hzero fun T hT hTZ z ⟨r, hr, hz, hz0⟩ hzT => by
      subst hz
      obtain ⟨e, hec, -, he0, -, -, heZ, heS⟩ :=
        h.exists_arc (hP.lower r (Ioo_subset_Icc_self hr)) hz0
      have hcl : ∀ s ∈ Icc (0 : ℝ) 1, e s ∈ closure (e '' Ioo 0 1) := fun s hs =>
        ((hec.mono (closure_Ioo zero_ne_one).le).image_closure)
          ⟨s, (closure_Ioo zero_ne_one).ge hs, rfl⟩
      obtain ⟨S, hS, hSZ, hmeet⟩ := h.exists_germ (hP.lower r (Ioo_subset_Icc_self hr)) hz0
      have hSe := heS S hS hSZ (hmeet _ heZ (he0 ▸ hcl 0 (left_mem_Icc.2 zero_le_one)))
      have hTe : T ⊆ e '' Ioo 0 1 := by
        obtain ⟨p, hpS, hpT⟩ := hmeet T hTZ hzT
        exact heS T hT hTZ ⟨p, hpT, hSe hpS⟩
      have hAe : ¬A ⊆ e '' Ioo 0 1 := fun hsub => by
        have hclA : closure A ⊆ e '' Icc 0 1 := closure_minimal
          (hsub.trans (image_mono Ioo_subset_Icc_self))
          (isCompact_Icc.image_of_continuousOn hec).isClosed
        -- the two ends of the upper half would be ends of the arc, as its start is
        have hend : ∀ q ∈ Icc (0 : ℝ) 1, upperRim P q ∈ frontier Ω →
            upperRim P q ≠ lowerRim P r → upperRim P q = e 1 := by
          intro q hq hqf hqr
          obtain ⟨c, hc, hce⟩ := hclA (hAc q hq)
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hc with rfl | rfl | hc
          · exact absurd (hce.symm.trans he0) hqr
          · exact hce.symm
          · exact absurd (heZ ⟨c, hc, rfl⟩).1 (hce ▸ hqf.2)
        have h₀ := hend 0 (left_mem_Icc.2 zero_le_one)
          (IsSideDisc.upperRim_zero P ▸ hP.lower 1 (right_mem_Icc.2 zero_le_one))
          (IsSideDisc.upperRim_zero P ▸ fun e' => hr.2.ne'
            (hP.injOn_lowerRim (right_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hr) e'))
        have h₁ := hend 1 (right_mem_Icc.2 zero_le_one)
          (IsSideDisc.upperRim_one P ▸ hP.lower 0 (left_mem_Icc.2 zero_le_one))
          (IsSideDisc.upperRim_one P ▸ fun e' => hr.1.ne
            (hP.injOn_lowerRim (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hr) e'))
        have := h₀.trans h₁.symm
        rw [IsSideDisc.upperRim_zero, IsSideDisc.upperRim_one] at this
        exact one_ne_zero
          (hP.injOn_lowerRim (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) this)
      have hmeetA : ∀ q ∈ Icc (0 : ℝ) 1, upperRim P q ∈ frontier Ω →
          upperRim P q ∉ closure T := by
        intro q hq hqf hqT
        obtain ⟨S', hS', hS'Z, hmeet'⟩ := h.exists_germ hqf (hup q hq)
        obtain ⟨p, hp, hpT⟩ := hmeet' T hTZ hqT
        obtain ⟨p', hp', hpA⟩ := hmeet' A hAZ (hAc q hq)
        exact hAe (heS A hA hAZ ⟨p', hpA, heS S' hS' hS'Z ⟨p, hp, hTe hpT⟩ hp'⟩)
      refine ⟨fun s hs hsT => hAe (heS A hA hAZ ⟨_, ⟨s, hs, rfl⟩, hTe hsT⟩),
        hmeetA 0 (left_mem_Icc.2 zero_le_one) ?_, hmeetA 1 (right_mem_Icc.2 zero_le_one) ?_⟩
      · exact IsSideDisc.upperRim_zero P ▸ hP.lower 1 (right_mem_Icc.2 zero_le_one)
      · exact IsSideDisc.upperRim_one P ▸ hP.lower 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨Q, hQ, hQu, fun r hr => ?_⟩
  rw [hQl r (Ioo_subset_Icc_self hr)]
  exact hne _ ⟨by nlinarith [hr.2], by nlinarith [hr.1]⟩

/-- A robust low disc holds a low disc at a regular level. -/
theorem IsRobustLowDisc.exists_isLowDisc (hP : IsRobustLowDisc Ω G P)
    (h : IsRegularLevel Ω G) : ∃ Q, IsLowDisc Ω G Q := by
  obtain ⟨a, a', b', b, ha, haa, hab, hbb, hb, hanti, hmono, hleft, hright, hmid⟩ := hP.dip
  set g := fun r => G (lowerRim P r)
  have hg : ContinuousOn g (Icc 0 1) := h.continuousOn.comp hP.continuousOn_lowerRim
    fun r hr => h.isClosed.frontier_subset (hP.lower r hr)
  obtain ⟨x, hxI, hx⟩ := intermediate_value_Icc' haa.le
    (hg.mono (Icc_subset_Icc ha.le (by linarith)))
    ⟨(hmid a' ⟨le_rfl, hab⟩).le, (hleft a ⟨ha.le, le_rfl⟩).le⟩
  have hupper : ∀ T ⊆ {z | z ∈ interior Ω ∧ G z = 0}, ∀ r ∈ Icc (0 : ℝ) 1,
      upperRim P r ∉ closure T := by
    intro T hT r hr hcl
    have hG : ContinuousWithinAt G Ω (upperRim P r) :=
      h.continuousOn _ (h.isClosed.closure_subset (closure_mono (fun z hz =>
        interior_subset (hT hz).1) hcl))
    have : G (upperRim P r) ∈ closure ({0} : Set ℝ) :=
      (hG.mono fun z hz => interior_subset (hT hz).1).mem_closure hcl fun z hz => (hT hz).2
    rw [closure_singleton] at this
    exact (hP.upper_pos r hr).ne' this
  obtain ⟨Q, p, q, hQ, hp, hq, hpq, hp0, hq0, hne, hQu, hQl⟩ :=
    h.exists_cutOff hP.toIsSideDisc ⟨x, ⟨by linarith [hxI.1], by linarith [hxI.2]⟩, hx⟩
      fun T _ hT _ _ _ =>
        ⟨fun r hr hrT => hupper T hT r (Ioo_subset_Icc_self hr) (subset_closure hrT),
          hupper T hT 0 (left_mem_Icc.2 zero_le_one), hupper T hT 1 (right_mem_Icc.2 zero_le_one)⟩
  refine ⟨Q, hQ, hQu, ?_⟩
  -- the only zeros are one on each slope, and between them the function is negative
  have hzero : ∀ r ∈ Ioo (0 : ℝ) 1, g r = 0 → r ∈ Ioo a a' ∨ r ∈ Ioo b' b := by
    intro r hr hr0
    rcases le_or_gt r a with h₁ | h₁
    · exact absurd hr0 (hleft r ⟨hr.1.le, h₁⟩).ne'
    rcases lt_or_ge r a' with h₂ | h₂
    · exact .inl ⟨h₁, h₂⟩
    rcases le_or_gt r b' with h₃ | h₃
    · exact absurd hr0 (hmid r ⟨h₂, h₃⟩).ne
    rcases lt_or_ge r b with h₄ | h₄
    · exact .inr ⟨h₃, h₄⟩
    · exact absurd hr0 (hright r ⟨h₄, hr.2.le⟩).ne'
  have hpa : p ∈ Ioo a a' ∧ q ∈ Ioo b' b := by
    rcases hzero p hp hp0 with h₁ | h₁ <;> rcases hzero q hq hq0 with h₂ | h₂
    · exact absurd (hanti.injOn (Ioo_subset_Icc_self h₁) (Ioo_subset_Icc_self h₂)
        (hp0.trans hq0.symm)) hpq.ne
    · exact ⟨h₁, h₂⟩
    · linarith [h₁.1, h₂.2]
    · exact absurd (hmono.injOn (Ioo_subset_Icc_self h₁) (Ioo_subset_Icc_self h₂)
        (hp0.trans hq0.symm)) hpq.ne
  intro r hr
  rw [hQl r (Ioo_subset_Icc_self hr)]
  have hs : q + r * (p - q) ∈ Ioo p q := ⟨by nlinarith [hr.2], by nlinarith [hr.1]⟩
  rcases lt_or_ge (q + r * (p - q)) a' with h₁ | h₁
  · have := hanti (Ioo_subset_Icc_self hpa.1) ⟨by linarith [hpa.1.1, hs.1], h₁.le⟩ hs.1
    exact this.trans_eq hp0
  rcases le_or_gt (q + r * (p - q)) b' with h₂ | h₂
  · exact hmid _ ⟨h₁, h₂⟩
  · have := hmono ⟨h₂.le, by linarith [hpa.2.2, hs.2]⟩ (Ioo_subset_Icc_self hpa.2) hs.2
    exact this.trans_eq hq0

end Canon

end
