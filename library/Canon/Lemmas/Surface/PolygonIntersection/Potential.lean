/-
The number of a loop that separates two points of the polygon, and the potential of the loop.
-/
import Canon.Lemmas.Surface.PolygonIntersection.CutAngle
import Canon.Lemmas.Surface.PolygonIntersection.Descend
import Mathlib.Topology.UrysohnsLemma

/-!
# The potential of a loop on the glued polygon

For a loop `γ` and two points `a`, `b` of the disc off it, `cut γ a b` is the number of turns along
`γ` of the damped angle of the segment from `a` to `b`: it counts `γ` across the segment.  It is
additive, locally constant, and for two glued points of the circle it is minus the symplectic
product of the jumps of the tents with the windings of `γ`.  So `cut γ · b`, corrected by this
product, is a continuous function on the surface off the loop: the potential of `γ`.
-/

open Set Topology Complex Real Metric
open Canon.Skein (Disc polygonCode)

noncomputable section

namespace Surface.PolygonIntersection

variable {g : ℕ}

/-- The points of the disc over a loop. -/
def over (γ : C(Circle, Space g)) : Set ℂ :=
  (fun z : Disc => (z : ℂ)) '' ((Quotient.mk _ : Disc → Space g) ⁻¹' range γ)

variable {γ : C(Circle, Space g)}

theorem isCompact_over (γ : C(Circle, Space g)) : IsCompact (over γ) :=
  ((isProperMap_mk g).isCompact_preimage (isCompact_range γ.continuous)).image continuous_subtype_val

theorem mem_over (z : Disc) : (z : ℂ) ∈ over γ ↔ Quotient.mk _ z ∈ range γ :=
  ⟨fun ⟨_, hw, e⟩ => Subtype.ext e ▸ hw, fun h => ⟨z, h, rfl⟩⟩

theorem lift_mem_over (t : Circle) : lift (γ t) ∈ over γ :=
  ⟨Quotient.out (γ t), ⟨t, (Quotient.out_eq _).symm⟩, rfl⟩

/-- A damping for the segment from `a` to `b` beside the loop. -/
structure Damps (γ : C(Circle, Space g)) (χ : ℂ → ℝ) (a b : ℂ) : Prop where
  left : a ∉ over γ
  right : b ∉ over γ
  segment : ∀ z ∈ over γ, z ∈ segment ℝ a b → χ z = 1
  circle : ∀ z ∈ over γ, ‖z‖ = 1 → χ z = 0

/-- The circle-valued function of the damped angle. -/
def cutPhase (a b : ℂ) (c : ℝ) (z : ℂ) : Circle := Circle.exp (c * arg (ratio a b z))

theorem continuous_cutPhase_lift {P : Type*} [TopologicalSpace P] {a b : P → ℂ} {χ : P → ℂ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hχ : Continuous fun q : P × ℂ => χ q.1 q.2)
    (h : ∀ p, Damps γ (χ p) (a p) (b p)) :
    Continuous fun q : P × Circle => cutPhase (a q.1) (b q.1) (χ q.1 (lift (γ q.2))) (lift (γ q.2)) := by
  refine continuous_comp_lift (g := g) γ.continuous (range γ) (fun t => mem_range_self t)
    (G := fun q : P × ℂ => cutPhase (a q.1) (b q.1) (χ q.1 q.2) q.2) ?_ ?_
  · have hz : Continuous fun q : {q : P × Disc // Quotient.mk _ q.2 ∈ range γ} => (q.1.2 : ℂ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hp : Continuous fun q : {q : P × Disc // Quotient.mk _ q.2 ∈ range γ} => q.1.1 :=
      continuous_fst.comp continuous_subtype_val
    exact continuous_exp_mul_arg (ha.comp hp) (hb.comp hp) hz (hχ.comp (hp.prodMk hz))
      (fun q (e : (q.1.2 : ℂ) = a q.1.1) => (h q.1.1).left (e ▸ (mem_over q.1.2).2 q.2))
      (fun q (e : (q.1.2 : ℂ) = b q.1.1) => (h q.1.1).right (e ▸ (mem_over q.1.2).2 q.2))
      fun q hq => (h _).segment _ ((mem_over q.1.2).2 q.2) hq
  · intro p z z' hzS hzz
    obtain rfl | ⟨hn, hn', -⟩ := glued_of_mk_eq hzz
    · rfl
    · simp only [cutPhase]
      rw [(h p).circle _ ((mem_over z).2 hzS) hn, (h p).circle _ ((mem_over z').2 (hzz ▸ hzS)) hn']
      simp

theorem continuous_cutLoop {χ : ℂ → ℝ} {a b : ℂ} (hχ : Continuous χ) (h : Damps γ χ a b) :
    Continuous fun t : Circle => cutPhase a b (χ (lift (γ t))) (lift (γ t)) :=
  (continuous_cutPhase_lift (P := Unit) (χ := fun _ => χ) continuous_const continuous_const
    (hχ.comp continuous_snd) fun _ => h).comp (Continuous.prodMk_right ())

/-- The loop of the damped angle along `γ`. -/
def cutLoop {χ : ℂ → ℝ} {a b : ℂ} (hχ : Continuous χ) (h : Damps γ χ a b) : C(Circle, Circle) :=
  ⟨_, continuous_cutLoop hχ h⟩

open Classical in
/-- The number of the loop `γ` across the segment from `a` to `b`. -/
def cut (γ : C(Circle, Space g)) (a b : ℂ) : ℤ :=
  if h : ∃ χ, Continuous χ ∧ Damps γ χ a b then
    Circle.degree (cutLoop h.choose_spec.1 h.choose_spec.2) else 0

theorem degree_cutLoop_congr {χ χ' : ℂ → ℝ} {a b : ℂ} (hχ : Continuous χ) (hχ' : Continuous χ')
    (h : Damps γ χ a b) (h' : Damps γ χ' a b) :
    Circle.degree (cutLoop hχ h) = Circle.degree (cutLoop hχ' h') := by
  let c : unitInterval → ℂ → ℝ := fun t z => (1 - t) * χ z + t * χ' z
  have hc : Continuous fun q : unitInterval × ℂ => c q.1 q.2 := by fun_prop
  have hd : ∀ t, Damps γ (c t) a b := fun t =>
    ⟨h.left, h.right, fun z hz hs => by simp [c, h.segment z hz hs, h'.segment z hz hs],
      fun z hz hn => by simp [c, h.circle z hz hn, h'.circle z hz hn]⟩
  refine Circle.degree_eq_of_homotopic ⟨⟨⟨_, continuous_cutPhase_lift (a := fun _ => a)
    (b := fun _ => b) (χ := c) continuous_const continuous_const hc hd⟩, ?_, ?_⟩⟩
  · intro θ; simp [c, cutLoop]
  · intro θ; simp [c, cutLoop]

theorem cut_eq {χ : ℂ → ℝ} {a b : ℂ} (hχ : Continuous χ) (h : Damps γ χ a b) :
    cut γ a b = Circle.degree (cutLoop hχ h) := by
  have he : ∃ χ, Continuous χ ∧ Damps γ χ a b := ⟨χ, hχ, h⟩
  rw [cut, dif_pos he]
  exact degree_cutLoop_congr _ _ _ _

/-- A damping for all segments that lie in a compact set which meets the circle off the loop. -/
theorem exists_damping {S : Set ℂ} (hS : IsCompact S)
    (hoff : ∀ z ∈ S, z ∈ over γ → ‖z‖ ≠ 1) :
    ∃ χ : ℂ → ℝ, Continuous χ ∧ ∀ a b, a ∉ over γ → b ∉ over γ → segment ℝ a b ⊆ S →
      Damps γ χ a b ∧ ∀ z ∈ S, z ∈ over γ → χ z = 1 := by
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    ((isCompact_over γ).isClosed.inter (isClosed_eq continuous_norm continuous_const) :
      IsClosed (over γ ∩ {z | ‖z‖ = 1}))
    (hS.isClosed.inter (isCompact_over γ).isClosed)
    (Set.disjoint_left.2 fun z h h' => hoff z h'.1 h.1 h.2)
  exact ⟨f, f.continuous, fun a b ha hb hab =>
    ⟨⟨ha, hb, fun z hz hs => hf1 ⟨hab hs, hz⟩, fun z hz hn => hf0 ⟨hz, hn⟩⟩,
      fun z hz hz' => hf1 ⟨hz, hz'⟩⟩⟩

/-- Nearby segments count the same. -/
theorem exists_cut_eq {a b : ℂ} (ha : a ∉ over γ) (hb : b ∉ over γ) :
    ∃ ε > 0, ∀ a' b', ‖a' - a‖ < ε → ‖b' - b‖ < ε → ‖a'‖ ≤ 1 → ‖b'‖ ≤ 1 → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      a' ∉ over γ ∧ b' ∉ over γ ∧ cut γ a' b' = cut γ a b := by
  obtain ⟨ε, hε, hε'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isCompact_over γ).isClosed.isOpen_compl.mem_nhds ha)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isCompact_over γ).isClosed.isOpen_compl.mem_nhds hb)
  let A := closedBall a ε ∩ closedBall (0 : ℂ) 1
  let B := closedBall b δ ∩ closedBall (0 : ℂ) 1
  let S := (fun q : unitInterval × ℂ × ℂ => (1 - (q.1 : ℝ)) • q.2.1 + (q.1 : ℝ) • q.2.2) ''
    (univ ×ˢ A ×ˢ B)
  have hSc : IsCompact S :=
    (isCompact_univ.prod (((isCompact_closedBall _ _).inter_right isClosed_closedBall).prod
      ((isCompact_closedBall _ _).inter_right isClosed_closedBall))).image (by fun_prop)
  have hoff : ∀ z ∈ S, z ∈ over γ → ‖z‖ ≠ 1 := by
    rintro _ ⟨⟨t, x, y⟩, ⟨-, hx, hy⟩, rfl⟩ hz h1
    have hseg : (1 - (t : ℝ)) • x + (t : ℝ) • y ∈ segment ℝ x y :=
      ⟨_, _, sub_nonneg.2 t.2.2, t.2.1, sub_add_cancel 1 _, rfl⟩
    rcases mem_or_mem_of_mem_segment_of_norm_eq_one (mem_closedBall_zero_iff.1 hx.2)
      (mem_closedBall_zero_iff.1 hy.2) hseg h1 with e | e
    · exact hε' hx.1 (e ▸ hz)
    · exact hδ' hy.1 (e ▸ hz)
  obtain ⟨χ, hχ, hall⟩ := exists_damping hSc hoff
  refine ⟨min ε δ, lt_min hε hδ, fun a' b' ha' hb' hna' hnb' hna hnb => ?_⟩
  have hA : ∀ t : unitInterval, (1 - (t : ℝ)) • a' + (t : ℝ) • a ∈ A := fun t =>
    ((convex_closedBall a ε).inter (convex_closedBall 0 1))
      ⟨mem_closedBall_iff_norm.2 (ha'.le.trans (min_le_left _ _)), mem_closedBall_zero_iff.2 hna'⟩
      ⟨mem_closedBall_self hε.le, mem_closedBall_zero_iff.2 hna⟩
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)
  have hB : ∀ t : unitInterval, (1 - (t : ℝ)) • b' + (t : ℝ) • b ∈ B := fun t =>
    ((convex_closedBall b δ).inter (convex_closedBall 0 1))
      ⟨mem_closedBall_iff_norm.2 (hb'.le.trans (min_le_right _ _)), mem_closedBall_zero_iff.2 hnb'⟩
      ⟨mem_closedBall_self hδ.le, mem_closedBall_zero_iff.2 hnb⟩
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)
  let p : unitInterval → ℂ := fun t => (1 - (t : ℝ)) • a' + (t : ℝ) • a
  let q : unitInterval → ℂ := fun t => (1 - (t : ℝ)) • b' + (t : ℝ) • b
  have hd : ∀ t, Damps γ χ (p t) (q t) := fun t =>
    (hall _ _ (hε' (hA t).1) (hδ' (hB t).1) (by
      rintro _ ⟨u, v, hu, hv, huv, rfl⟩
      refine ⟨(⟨v, hv, by linarith⟩, p t, q t), ⟨trivial, hA t, hB t⟩, ?_⟩
      show (1 - v) • p t + v • q t = _
      rw [show 1 - v = u by linarith])).1
  have h0 : Damps γ χ a' b' := by simpa [p, q] using hd 0
  have h1 : Damps γ χ a b := by simpa [p, q] using hd 1
  refine ⟨h0.left, h0.right, ?_⟩
  rw [cut_eq hχ h0, cut_eq hχ h1]
  refine Circle.degree_eq_of_homotopic ⟨⟨⟨_, continuous_cutPhase_lift (a := p) (b := q)
    (χ := fun _ => χ) (by fun_prop) (by fun_prop) (hχ.comp continuous_snd) hd⟩, ?_, ?_⟩⟩
  · intro θ; simp [cutLoop, p, q]
  · intro θ; simp [cutLoop, p, q]

/-- The count is additive. -/
theorem cut_add {a b c : ℂ} (ha : a ∉ over γ) (hb : b ∉ over γ) (hc : c ∉ over γ)
    (hna : ‖a‖ ≤ 1) (hnb : ‖b‖ ≤ 1) (hnc : ‖c‖ ≤ 1) :
    cut γ a c = cut γ a b + cut γ b c := by
  have hsub : ({a, b, c} : Set ℂ) ⊆ closedBall 0 1 := by
    rintro w (rfl | rfl | rfl) <;> exact mem_closedBall_zero_iff.2 ‹_›
  obtain ⟨χ, hχ, hall⟩ := exists_damping (γ := γ)
    ((Set.toFinite ({a, b, c} : Set ℂ)).isCompact_convexHull (𝕜 := ℝ)) fun z hz hzo h1 => by
      rcases mem_of_mem_convexHull_of_norm_eq_one hsub hz h1 with rfl | rfl | rfl
      · exact ha hzo
      · exact hb hzo
      · exact hc hzo
  have hmem : ∀ w ∈ ({a, b, c} : Set ℂ), w ∈ convexHull ℝ ({a, b, c} : Set ℂ) :=
    fun w hw => subset_convexHull ℝ _ hw
  have hseg := fun {x y : ℂ} (hx : x ∈ ({a, b, c} : Set ℂ)) (hy : y ∈ ({a, b, c} : Set ℂ)) =>
    (convex_convexHull ℝ ({a, b, c} : Set ℂ)).segment_subset (hmem x hx) (hmem y hy)
  have hac := hall a c ha hc (hseg (by simp) (by simp))
  have hab := (hall a b ha hb (hseg (by simp) (by simp))).1
  have hbc := (hall b c hb hc (hseg (by simp) (by simp))).1
  have hpt : ∀ θ, cutLoop hχ hac.1 θ = cutLoop hχ hab θ ^ (1 : ℤ) * cutLoop hχ hbc θ ^ (1 : ℤ) := by
    intro θ
    have hz := lift_mem_over (γ := γ) θ
    simp only [cutLoop, ContinuousMap.coe_mk, cutPhase, zpow_one]
    by_cases hh : lift (γ θ) ∈ convexHull ℝ ({a, b, c} : Set ℂ)
    · rw [hac.2 _ hh hz, one_mul, one_mul, one_mul]
      exact exp_arg_ratio_mul (fun e => ha (e ▸ hz)) (fun e => hb (e ▸ hz)) fun e => hc (e ▸ hz)
    · rw [arg_ratio_add hh, mul_add, Circle.exp_add]
  rw [cut_eq hχ hac.1, cut_eq hχ hab, cut_eq hχ hbc]
  have h := Circle.degree_zpow_mul_zpow (cutLoop hχ hab) (cutLoop hχ hbc) 1 1
  rw [one_mul, one_mul] at h
  rw [← h]
  exact congrArg _ (ContinuousMap.ext hpt)

theorem cut_self {a : ℂ} (ha : a ∉ over γ) (hna : ‖a‖ ≤ 1) : cut γ a a = 0 := by
  linarith [cut_add ha ha ha hna hna hna]

end Surface.PolygonIntersection
