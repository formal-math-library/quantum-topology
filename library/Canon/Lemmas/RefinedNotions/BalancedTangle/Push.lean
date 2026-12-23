/-
Images of balanced tangles under level preserving maps.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.FixedEnds

/-!
# Images of balanced tangles under level preserving maps

A smooth map of the cylinder that keeps the heights, and is injective on a tangle and on the
horizontal vectors inside, moves the tangle to a tangle.  A smooth family of tangles with fixed ends
is followed by an ambient isotopy relative to the boundary.

## Main definitions and results

* `RefinedNotions.BalancedTangle.push`: the image of a tangle.
* `RefinedNotions.BalancedTangle.JoinedRel`: two tangles are joined by an ambient isotopy relative to
  the cylinder.
* `RefinedNotions.BalancedTangle.joinedRel_of_family`: families with fixed ends.
-/

open Set Metric Knot IsotopyExtension FurtherTheory.TangleClosure
open scoped ContDiff

noncomputable section

namespace RefinedNotions.BalancedTangle

variable {n c : ℕ}

/-- The map of space that keeps the heights and moves the levels by `φ`. -/
def lift (φ : ℂ × ℝ → ℂ) (p : ℂ × ℝ) : ℂ × ℝ := (φ p, p.2)

/-- The points of a tangle lie in the open cylinder or are ends. -/
theorem mem_openCylinder_or (T : BalancedTangle n c) {p : ℂ × ℝ} (hp : p ∈ T.carrier) :
    p ∈ openCylinder ∨ p ∈ endDiscs := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact Or.inr (T.arc_zero_mem i)
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact Or.inr (T.arc_one_mem i)
    exact Or.inl (T.arc_mem_openCylinder i t ⟨h0, h1⟩)
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact Or.inl (T.circle_mem_openCylinder j t)

/-- The arcs of a tangle consist of its points. -/
theorem arc_mem_carrier (T : BalancedTangle n c) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.arc i t ∈ T.carrier :=
  Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)

/-- The circles of a tangle consist of its points. -/
theorem circle_mem_carrier (T : BalancedTangle n c) (j : Fin c) (t : ℝ) :
    T.circle j t ∈ T.carrier :=
  Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)

/-- The map `φ` moves the levels of the tangle `T` so that the image is a tangle again. -/
structure Moves (T : BalancedTangle n c) (φ : ℂ × ℝ → ℂ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- It keeps the open disc. -/
  norm_lt : ∀ p ∈ T.carrier, ‖φ p‖ < 1
  /-- It is injective on the levels of the tangle. -/
  inj : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = q.2 → φ p = φ q → p = q
  /-- In the open cylinder no horizontal vector is lost. -/
  fderiv_ne : ∀ p ∈ openCylinder, ∀ v : ℂ, fderiv ℝ φ p (v, 0) = 0 → v = 0

namespace Moves

variable {T : BalancedTangle n c} {φ : ℂ × ℝ → ℂ}

/-- The map is injective on the points of the tangle. -/
theorem lift_inj (h : Moves T φ) {p q : ℂ × ℝ} (hp : p ∈ T.carrier) (hq : q ∈ T.carrier)
    (he : lift φ p = lift φ q) : p = q := by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  exact h.inj p hp q hq h2 h1

/-- The derivative of a moved curve. -/
theorem hasDerivAt_lift (h : Moves T φ) {a : ℝ → ℂ × ℝ} (ha : ContDiff ℝ ∞ a) (t : ℝ) :
    HasDerivAt (fun t => lift φ (a t)) (fderiv ℝ φ (a t) (deriv a t), (deriv a t).2) t := by
  have hd := (ha.differentiable (by simp) t).hasDerivAt
  exact ((h.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd).prodMk
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t hd)

/-- A moved curve is immersed where it is not at an end. -/
theorem deriv_lift_ne_zero (h : Moves T φ) {a : ℝ → ℂ × ℝ} (ha : ContDiff ℝ ∞ a) {t : ℝ}
    (ht : a t ∈ openCylinder ∨ (deriv a t).2 ≠ 0) (hne : deriv a t ≠ 0) :
    deriv (fun t => lift φ (a t)) t ≠ 0 := by
  rw [(h.hasDerivAt_lift ha t).deriv]
  intro h0
  have h2 : (deriv a t).2 = 0 := congrArg Prod.snd h0
  refine hne (Prod.ext (h.fderiv_ne _ (ht.resolve_right (not_not.2 h2)) _ ?_) h2)
  rw [show ((deriv a t).1, (0 : ℝ)) = deriv a t from Prod.ext rfl h2.symm]
  exact congrArg Prod.fst h0

/-- The image of a point of the open cylinder lies in it. -/
theorem lift_mem_openCylinder (h : Moves T φ) {p : ℂ × ℝ} (hp : p ∈ T.carrier)
    (hc : p ∈ openCylinder) : lift φ p ∈ openCylinder :=
  ⟨mem_ball_zero_iff.2 (h.norm_lt p hp), hc.2⟩

/-- The image of an end is an end. -/
theorem lift_mem_endDiscs (h : Moves T φ) {p : ℂ × ℝ} (hp : p ∈ T.carrier)
    (hc : p ∈ endDiscs) : lift φ p ∈ endDiscs :=
  ⟨mem_ball_zero_iff.2 (h.norm_lt p hp), hc.2⟩

end Moves

/-- The image of a tangle under a map that moves its levels. -/
def push (T : BalancedTangle n c) {φ : ℂ × ℝ → ℂ} (h : Moves T φ) : BalancedTangle n c where
  arc i t := lift φ (T.arc i t)
  circle j t := lift φ (T.circle j t)
  arc_contDiff i := (h.contDiff.comp (T.arc_contDiff i)).prodMk
    (contDiff_snd.comp (T.arc_contDiff i))
  circle_contDiff j := (h.contDiff.comp (T.circle_contDiff j)).prodMk
    (contDiff_snd.comp (T.circle_contDiff j))
  circle_periodic j t := congrArg (lift φ) (T.circle_periodic j t)
  arc_deriv_ne_zero i t ht := by
    refine h.deriv_lift_ne_zero (T.arc_contDiff i) ?_ (T.arc_deriv_ne_zero i t ht)
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact Or.inr (T.arc_zero_transverse i)
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact Or.inr (T.arc_one_transverse i)
    exact Or.inl (T.arc_mem_openCylinder i t ⟨h0, h1⟩)
  circle_deriv_ne_zero j t := h.deriv_lift_ne_zero (T.circle_contDiff j)
    (Or.inl (T.circle_mem_openCylinder j t)) (T.circle_deriv_ne_zero j t)
  arc_injective i i' t ht t' ht' he := T.arc_injective i i' t ht t' ht'
    (h.lift_inj (arc_mem_carrier T i ht) (arc_mem_carrier T i' ht') he)
  circle_injective j j' t ht t' ht' he := T.circle_injective j j' t ht t' ht'
    (h.lift_inj (circle_mem_carrier T j t) (circle_mem_carrier T j' t') he)
  arc_ne_circle i j t ht t' he := T.arc_ne_circle i j t ht t'
    (h.lift_inj (arc_mem_carrier T i ht) (circle_mem_carrier T j t') he)
  arc_mem_openCylinder i t ht := h.lift_mem_openCylinder
    (arc_mem_carrier T i (Ioo_subset_Icc_self ht)) (T.arc_mem_openCylinder i t ht)
  circle_mem_openCylinder j t := h.lift_mem_openCylinder (circle_mem_carrier T j t)
    (T.circle_mem_openCylinder j t)
  arc_zero_mem i := h.lift_mem_endDiscs (arc_mem_carrier T i (left_mem_Icc.2 zero_le_one))
    (T.arc_zero_mem i)
  arc_one_mem i := h.lift_mem_endDiscs (arc_mem_carrier T i (right_mem_Icc.2 zero_le_one))
    (T.arc_one_mem i)
  arc_zero_transverse i := by
    rw [(h.hasDerivAt_lift (T.arc_contDiff i) 0).deriv]
    exact T.arc_zero_transverse i
  arc_one_transverse i := by
    rw [(h.hasDerivAt_lift (T.arc_contDiff i) 1).deriv]
    exact T.arc_one_transverse i
  balanced := T.balanced

/-- The points of the image. -/
theorem carrier_push (T : BalancedTangle n c) {φ : ℂ × ℝ → ℂ} (h : Moves T φ) :
    (push T h).carrier = lift φ '' T.carrier := by
  simp only [BalancedTangle.carrier, push, image_union, image_iUnion, image_image, ← range_comp]
  rfl

/-- Two tangles are joined by an ambient isotopy relative to the cylinder. -/
def JoinedRel (T T' : BalancedTangle n c) : Prop :=
  ∃ H : ℝ → ℂ × ℝ → ℂ × ℝ, IsAmbientIsotopyRel cylinder H ∧ H 1 '' T.carrier = T'.carrier

/-- Tangles with the same points are joined. -/
theorem joinedRel_of_carrier_eq {T T' : BalancedTangle n c} (h : T.carrier = T'.carrier) :
    JoinedRel T T' :=
  ⟨_, IsAmbientIsotopyRel.refl _, (image_id' _).trans h⟩

/-- The relation is symmetric. -/
theorem JoinedRel.symm {T T' : BalancedTangle n c} (h : JoinedRel T T') : JoinedRel T' T := by
  obtain ⟨H, hH, e⟩ := h
  obtain ⟨H', hH', hr⟩ := hH.exists_reverse
  refine ⟨H', hH', ?_⟩
  rw [← e, image_image]
  exact (image_congr fun x _ => hr x).trans (image_id' _)

/-- The relation is transitive. -/
theorem JoinedRel.trans {T T' T'' : BalancedTangle n c} (h : JoinedRel T T')
    (h' : JoinedRel T' T'') : JoinedRel T T'' := by
  obtain ⟨H, hH, e⟩ := h
  obtain ⟨H', hH', e'⟩ := h'
  exact ⟨_, hH.comp hH', by rw [← e', ← e, image_image]⟩

/-- **A smooth family of tangles with fixed ends is followed by an ambient isotopy.** -/
theorem joinedRel_of_family (F : ℝ → BalancedTangle n c)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2)
    (hF' : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2)
    (h : ∀ u v i, ∀ t, t = 0 ∨ t = 1 → (F u).arc i t = (F v).arc i t) :
    JoinedRel (F 0) (F 1) := by
  obtain ⟨H, hH, hc⟩ := exists_isotopy_of_levelled F (Λ := fun _ x => x) (Λ' := fun _ x => x)
    (fun i => by rcases i with i | j; exacts [hF i, hF' j]) contDiff_snd (fun _ => contDiff_id)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Iff.rfl) fun i t ht s s' => h s s' i t ht
  refine ⟨H, hH, ?_⟩
  rw [carrier_eq_iUnion_curve, carrier_eq_iUnion_curve, image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [image_image]
  exact image_congr fun t ht => hc i t ht

end RefinedNotions.BalancedTangle
