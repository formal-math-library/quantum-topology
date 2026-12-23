/-
The count of a loop between two glued points of the boundary, and the continuity of the potential.
-/
import Canon.Lemmas.Surface.PolygonIntersection.Potential

/-!
# The potential at the boundary of the polygon

For two glued boundary points the count of the loop between them is minus the symplectic product
of the jumps of the tents with the windings of the loop.  Hence the potential, the count from a
base point plus the symplectic product of the tents with the windings, respects the gluing and is
continuous on the surface off the loop.
-/

open Set Topology Complex Real Metric
open Canon.Skein (Disc polygonCode polygonEdgeCode)

noncomputable section

namespace Surface.PolygonIntersection

variable {g : ℕ}

theorem symplectic_congr {R : Type*} [CommRing R] {a a' b b' : ℕ → R}
    (ha : ∀ l, l % 4 < 2 → l + 3 ≤ 4 * g → a l = a' l)
    (hb : ∀ l, l % 4 < 2 → l + 3 ≤ 4 * g → b l = b' l) :
    symplectic g a b = symplectic g a' b' :=
  Finset.sum_congr rfl fun j hj => by
    have := Finset.mem_range.1 hj
    rw [ha _ (by omega) (by omega), ha _ (by omega) (by omega), hb _ (by omega) (by omega),
      hb _ (by omega) (by omega)]

theorem continuous_symplectic {A : Type*} [TopologicalSpace A] {a b : A → ℕ → ℝ}
    (ha : ∀ l, l % 4 < 2 → l + 3 ≤ 4 * g → Continuous fun p => a p l)
    (hb : ∀ l, l % 4 < 2 → l + 3 ≤ 4 * g → Continuous fun p => b p l) :
    Continuous fun p => symplectic g (a p) (b p) :=
  continuous_finsetSum _ fun j hj => by
    have := Finset.mem_range.1 hj
    exact ((ha _ (by omega) (by omega)).mul (hb _ (by omega) (by omega))).sub
      ((ha _ (by omega) (by omega)).mul (hb _ (by omega) (by omega)))

/-- The angle in `[0, 2 π)` of a point. -/
def turn (z : ℂ) : ℝ := 2 * π * Int.fract (arg z / (2 * π))

theorem turn_mem (z : ℂ) : turn z ∈ Ico 0 (2 * π) :=
  ⟨mul_nonneg (by positivity) (Int.fract_nonneg _),
    mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)⟩

theorem eq_cos_sin_turn {z : ℂ} (hz : ‖z‖ = 1) :
    z.re = Real.cos (turn z) ∧ z.im = Real.sin (turn z) := by
  have e : turn z = arg z - ⌊arg z / (2 * π)⌋ * (2 * π) := by
    rw [turn, Int.fract]
    field_simp
  rw [e, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi,
    Complex.cos_arg (norm_ne_zero_iff.1 (hz ▸ one_ne_zero)), Complex.sin_arg, hz, div_one, div_one]
  exact ⟨rfl, rfl⟩

theorem step_param (hg : 0 < g) (x p : ℂ) : step (param g x) (param g p) = step (turn x) (turn p) := by
  have hg' : (0 : ℝ) < 4 * g := by positivity
  have h : param g x < param g p ↔ turn x < turn p := by
    rw [param, param, turn, turn, mul_lt_mul_iff_right₀ hg',
      mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * π)]
  simp only [step, h]

/-- On the circle the side of a chord is read by the cyclic order. -/
theorem side_eq_step {a b z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z‖ = 1) (hza : z ≠ a)
    (hzb : z ≠ b) (hab : a ≠ b) :
    side a b z = step (turn b) (turn z) - step (turn a) (turn z) + step (turn a) (turn b) := by
  obtain ⟨za, zb⟩ := eq_cos_sin_turn hz
  obtain ⟨aa, ab⟩ := eq_cos_sin_turn ha
  obtain ⟨ba, bb⟩ := eq_cos_sin_turn hb
  have inj : ∀ {x y : ℂ}, ‖x‖ = 1 → ‖y‖ = 1 → x ≠ y → turn x ≠ turn y := fun hx hy hne e =>
    hne (Complex.ext (by rw [(eq_cos_sin_turn hx).1, (eq_cos_sin_turn hy).1, e])
      (by rw [(eq_cos_sin_turn hx).2, (eq_cos_sin_turn hy).2, e]))
  have sub_ne : z - b ≠ 0 := sub_ne_zero.2 hzb
  have him : (ratio a b z).im = 4 * Real.sin ((turn z - turn a) / 2) *
      Real.sin ((turn z - turn b) / 2) * Real.sin ((turn a - turn b) / 2) / normSq (z - b) := by
    rw [ratio, Complex.div_im, ← sub_div]
    congr 1
    rw [Complex.sub_re, Complex.sub_re, Complex.sub_im, Complex.sub_im, za, zb, aa, ab, ba, bb,
      Real.cos_sub_cos, Real.cos_sub_cos, Real.sin_sub_sin, Real.sin_sub_sin,
      show (turn a - turn b) / 2 = (turn z + turn a) / 2 - (turn z + turn b) / 2 by ring,
      Real.sin_sub ((turn z + turn a) / 2)]
    ring
  have hpos : 0 < normSq (z - b) := normSq_pos.2 sub_ne
  have hP : ∀ x y : ℂ, turn x ≠ turn y →
      (0 < Real.sin ((turn x - turn y) / 2) ↔ turn y < turn x) ∧
        (Real.sin ((turn x - turn y) / 2) < 0 ↔ turn x < turn y) := fun x y h => by
    have h1 := turn_mem x
    have h2 := turn_mem y
    rcases lt_or_gt_of_ne h with h' | h'
    · have hs := Real.sin_neg_of_neg_of_neg_pi_lt (x := (turn x - turn y) / 2) (by linarith)
        (by linarith [h1.1, h2.2])
      exact ⟨⟨fun h3 => absurd hs h3.not_gt, fun h3 => absurd h' h3.not_gt⟩, fun _ => h', fun _ => hs⟩
    · have hs := Real.sin_pos_of_pos_of_lt_pi (x := (turn x - turn y) / 2) (by linarith)
        (by linarith [h1.2, h2.1])
      exact ⟨⟨fun _ => h', fun _ => hs⟩, fun h3 => absurd hs h3.not_gt, fun h3 => absurd h' h3.not_gt⟩
  obtain ⟨A1, A2⟩ := hP z a (inj hz ha hza)
  obtain ⟨B1, B2⟩ := hP z b (inj hz hb hzb)
  obtain ⟨C1, C2⟩ := hP a b (inj ha hb hab)
  have hiff : (ratio a b z).im < 0 ↔ Real.sin ((turn z - turn a) / 2) *
      Real.sin ((turn z - turn b) / 2) * Real.sin ((turn a - turn b) / 2) < 0 := by
    rw [him, div_lt_iff₀ hpos, zero_mul]
    constructor <;> intro h <;> linarith
  rw [mul_neg_iff, mul_pos_iff, mul_neg_iff, A1, A2, B1, B2, C1, C2] at hiff
  rcases lt_or_gt_of_ne (inj hz ha hza) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (inj hz hb hzb) with h2 | h2 <;>
    rcases lt_or_gt_of_ne (inj ha hb hab) with h3 | h3 <;>
    first
    | linarith
    | simp [side, step, hiff, h1, h1.not_gt, h2, h2.not_gt, h3, h3.not_gt]

/-- All corners of the polygon are glued. -/
theorem mk_eq_of_corners {z z' : Disc} (hz : ‖(z : ℂ)‖ = 1) (hz' : ‖(z' : ℂ)‖ = 1)
    (h : Int.fract (param g z) = 0) (h' : Int.fract (param g z') = 0) :
    (Quotient.mk _ z : Space g) = Quotient.mk _ z' := by
  refine Quotient.sound ?_
  show polygonCode g z = polygonCode g z'
  rw [Canon.Skein.polygonCode, Canon.Skein.polygonCode, if_neg hz.not_lt, if_neg hz'.not_lt,
    polygonEdgeCode_eq, polygonEdgeCode_eq, if_pos h, if_pos h']

/-- Lifts of the loops of the tents along a loop. -/
theorem exists_windingLift (γ : C(Circle, Space g)) :
    ∃ T : ℕ → ℝ → ℝ, ∀ k, k % 4 < 2 → k + 3 ≤ 4 * g → Continuous (T k) ∧
      (∀ τ, T k (τ + 2 * π) = T k τ + winding γ k) ∧
      ∀ τ, ∃ m : ℤ, coord g k (lift (γ (Circle.exp τ))) - T k τ = m := by
  choose F hF using fun k => Circle.exists_lift ((collapse g k).comp γ)
  refine ⟨fun k τ => F k τ / (2 * π), fun k hk hk' => ⟨(F k).continuous.div_const _, fun τ => ?_,
    fun τ => ?_⟩⟩
  · show F k (τ + 2 * π) / (2 * π) = F k τ / (2 * π) + _
    rw [Circle.lift_add_two_pi (F k).continuous (hF k), winding]
    field_simp
  · have h := hF k τ
    rw [ContinuousMap.comp_apply, collapse_apply hk hk'] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    refine ⟨-m, ?_⟩
    show _ - F k τ / (2 * π) = _
    rw [hm]
    push_cast
    field_simp
    ring

variable {γ : C(Circle, Space g)}

/-- **The count between glued boundary points.** -/
theorem cut_glued {y y' : Disc} (hy : ‖(y : ℂ)‖ = 1) (hy' : ‖(y' : ℂ)‖ = 1)
    (hyy : (Quotient.mk _ y : Space g) = Quotient.mk _ y') (hne : (y : ℂ) ≠ y')
    (hoff : (y : ℂ) ∉ over γ) {n : ℕ → ℤ}
    (hn : ∀ l, l % 4 < 2 → l + 3 ≤ 4 * g → coord g l (y : ℂ) - coord g l (y' : ℂ) = n l) :
    cut γ y y' = -symplectic g n (winding γ) := by
  have hoff' : (y' : ℂ) ∉ over γ := by rwa [mem_over, ← hyy, ← mem_over]
  obtain ⟨χ, hχ, hall⟩ := exists_damping (γ := γ) (S := segment ℝ (y : ℂ) y')
    (by rw [← convexHull_pair]; exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ))
    fun z hz hzo h1 => by
      rcases mem_or_mem_of_mem_segment_of_norm_eq_one hy.le hy'.le hz h1 with rfl | rfl
      exacts [hoff hzo, hoff' hzo]
  have hd := (hall _ _ hoff hoff' subset_rfl).1
  let N : ℕ → ℝ := fun l => (n l : ℝ)
  let G : Unit × ℂ → ℝ := fun p => χ p.2 * arg (ratio (y : ℂ) y' p.2) + 2 * π * side y y' p.2 +
    2 * π * symplectic g N (fun l => coord g l p.2)
  have hGc : Continuous fun t : Circle => G ((), lift (γ t)) := by
    refine (continuous_comp_lift (g := g) (P := Unit) γ.continuous (range γ) mem_range_self
      (G := G) ?_ ?_).comp (Continuous.prodMk_right ())
    · have hz : Continuous fun q : {q : Unit × Disc // Quotient.mk _ q.2 ∈ range γ} =>
          (q.1.2 : ℂ) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      refine (continuous_mul_arg_add_side hne hy hy' hz (hχ.comp hz)
        (fun q => mem_closedBall_zero_iff.1 q.1.2.2)
        (fun q (e : (q.1.2 : ℂ) = y) => hoff (e ▸ (mem_over q.1.2).2 q.2))
        (fun q (e : (q.1.2 : ℂ) = y') => hoff' (e ▸ (mem_over q.1.2).2 q.2))
        fun q hq => hd.segment _ ((mem_over q.1.2).2 q.2) hq).add
        (continuous_const.mul (continuous_symplectic (fun _ _ _ => continuous_const)
          fun l _ hl => (continuous_coord hl).comp hz))
    · rintro - z z' hzS hzz
      obtain rfl | ⟨hn1, hn2, hglue⟩ := glued_of_mk_eq hzz
      · rfl
      have hzo : (z : ℂ) ∈ over γ := (mem_over z).2 hzS
      have hzo' : (z' : ℂ) ∈ over γ := (mem_over z').2 (hzz ▸ hzS)
      have hcor : ∀ w : Disc, ‖(w : ℂ)‖ = 1 → (w : ℂ) ∈ over γ → Int.fract (param g w) = 0 →
          Int.fract (param g y) ≠ 0 := fun w hw hwo hw0 hy0 =>
        hoff (by rw [mem_over, mk_eq_of_corners hy hw hy0 hw0, ← mem_over]; exact hwo)
      rcases Nat.eq_zero_or_pos g with hg0 | hg
      · exact absurd (by simp [param, hg0]) (hcor z hn1 hzo (by simp [param, hg0]))
      have hgy : Glued g (param g y) (param g y') := by
        obtain h | ⟨-, -, h⟩ := glued_of_mk_eq hyy
        · exact absurd (congrArg Subtype.val h) hne
        · exact h
      have pne : ∀ w v : Disc, ‖(w : ℂ)‖ = 1 → ‖(v : ℂ)‖ = 1 → (w : ℂ) ∈ over γ →
          (v : ℂ) ∉ over γ → param g w ≠ param g v := fun w v hw hv hwo hvo e =>
        hvo (param_injOn hg hw hv e ▸ hwo)
      have key := order_eq_neg_symplectic hgy hglue (pne z y hn1 hy hzo hoff)
        (pne z y' hn1 hy' hzo hoff') (pne z' y hn2 hy hzo' hoff) (pne z' y' hn2 hy' hzo' hoff')
        (by
          rintro ⟨k, hk⟩ ⟨m, hm⟩
          exact hcor z hn1 hzo (by rw [hm, Int.fract_natCast]) (by rw [hk, Int.fract_natCast]))
      rw [step_param hg, step_param hg, step_param hg, step_param hg,
        symplectic_congr (a' := N) (b' := fun l => coord g l (z : ℂ) - coord g l (z' : ℂ))
          (fun l hl hl' => by rw [← coord_of_norm_eq_one hy, ← coord_of_norm_eq_one hy']; exact hn l hl hl')
          (fun l _ _ => by rw [coord_of_norm_eq_one hn1, coord_of_norm_eq_one hn2])] at key
      have hsym : symplectic g N (fun l => coord g l (z : ℂ) - coord g l (z' : ℂ)) =
          symplectic g N (fun l => coord g l (z : ℂ)) - symplectic g N (fun l => coord g l (z' : ℂ)) := by
        rw [symplectic, symplectic, symplectic, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsym] at key
      simp only [G, hd.circle _ hzo hn1, hd.circle _ hzo' hn2,
        side_eq_step hy hy' hn1 (fun e : (z : ℂ) = y => hoff (e ▸ hzo))
          (fun e : (z : ℂ) = y' => hoff' (e ▸ hzo)) hne,
        side_eq_step hy hy' hn2 (fun e : (z' : ℂ) = y => hoff (e ▸ hzo'))
          (fun e : (z' : ℂ) = y' => hoff' (e ▸ hzo')) hne]
      linear_combination 2 * π * key
  obtain ⟨T, hT⟩ := exists_windingLift γ
  rw [cut_eq hχ hd]
  refine Circle.degree_eq_of_lift
    (F := fun τ => G ((), lift (γ (Circle.exp τ))) - 2 * π * symplectic g N (fun l => T l τ))
    ((hGc.comp Circle.exp.continuous).sub (continuous_const.mul (continuous_symplectic
      (fun _ _ _ => continuous_const) fun l hl hl' => (hT l hl hl').1))) (fun τ => ?_) (t := 0) ?_
  · choose m hm using fun l (hl : l % 4 < 2) (hl' : l + 3 ≤ 4 * g) => (hT l hl hl').2.2 τ
    let M : ℕ → ℤ := fun l => if h : l % 4 < 2 ∧ l + 3 ≤ 4 * g then m l h.1 h.2 else 0
    have hM : symplectic g N (fun l => coord g l (lift (γ (Circle.exp τ)))) -
        symplectic g N (fun l => T l τ) = ((symplectic g n M : ℤ) : ℝ) := by
      rw [← symplectic_intCast, symplectic_congr (g := g) (a := fun l => (n l : ℝ)) (a' := N)
        (b := fun l => (M l : ℝ)) (b' := fun l => coord g l (lift (γ (Circle.exp τ))) - T l τ)
        (fun _ _ _ => rfl) (fun l hl hl' => by simp only [M, dif_pos (And.intro hl hl'), hm l hl hl'])]
      rw [symplectic, symplectic, symplectic, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    obtain ⟨s, hs⟩ : ∃ s : ℤ, side (y : ℂ) y' (lift (γ (Circle.exp τ))) = s := by
      unfold side; split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    refine Circle.exp_eq_exp.2 ⟨s + symplectic g n M, ?_⟩
    simp only [G, hs]
    push_cast
    linear_combination 2 * π * hM
  · have hper : Circle.exp (0 + 2 * π) = Circle.exp 0 := by simp
    have hTs : symplectic g N (fun l => T l (0 + 2 * π)) =
        symplectic g N (fun l => T l 0) + ((symplectic g n (winding γ) : ℤ) : ℝ) := by
      rw [symplectic_congr (a' := N) (b' := fun l => T l 0 + (winding γ l : ℝ))
        (fun _ _ _ => rfl) (fun l hl hl' => (hT l hl hl').2.1 0), ← symplectic_intCast]
      rw [symplectic, symplectic, symplectic, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [hper, hTs]
    push_cast
    ring

/-- The potential of a loop: the count to a base point, corrected by the windings. -/
def potential (γ : C(Circle, Space g)) (base z : ℂ) : ℝ :=
  cut γ z base + symplectic g (fun l => coord g l z) (fun l => (winding γ l : ℝ))

/-- The potential respects the gluing. -/
theorem potential_eq_of_mk_eq {base : ℂ} (hb : base ∉ over γ) (hnb : ‖base‖ ≤ 1) {z z' : Disc}
    (hz : (z : ℂ) ∉ over γ) (h : (Quotient.mk _ z : Space g) = Quotient.mk _ z') :
    potential γ base z = potential γ base z' := by
  by_cases e : (z : ℂ) = z'
  · rw [e]
  obtain rfl | ⟨h1, h2, -⟩ := glued_of_mk_eq h
  · rfl
  have hz' : (z' : ℂ) ∉ over γ := by rwa [mem_over, ← h, ← mem_over]
  choose d hd using fun l (hl : l % 4 < 2) => exists_int_coord_sub (g := g) hl h
  let n : ℕ → ℤ := fun l => if hl : l % 4 < 2 then d l hl else 0
  have hn : ∀ l, l % 4 < 2 → l + 3 ≤ 4 * g → coord g l (z : ℂ) - coord g l (z' : ℂ) = n l :=
    fun l hl _ => by simp only [n, dif_pos hl]; exact hd l hl
  have hc : (cut γ z base : ℝ) = -((symplectic g n (winding γ) : ℤ) : ℝ) + cut γ z' base := by
    rw [cut_add hz hz' hb h1.le h2.le hnb, cut_glued h1 h2 h e hz hn]
    push_cast
    ring
  rw [potential, potential, hc, ← symplectic_intCast (R := ℝ) g n (winding γ),
    ← symplectic_congr (g := g) (a := (fun l => coord g l (z : ℂ)) - fun l => coord g l (z' : ℂ))
      (b := fun l => (winding γ l : ℝ)) (fun l hl hl' => hn l hl hl') (fun _ _ _ => rfl),
    symplectic_sub_left]
  ring

/-- The potential is continuous on the surface off the loop. -/
theorem continuous_potential_lift {T : Type*} [TopologicalSpace T] {f : T → Space g}
    (hf : Continuous f) (hoff : ∀ t, f t ∉ range γ) {base : ℂ} (hb : base ∉ over γ)
    (hnb : ‖base‖ ≤ 1) : Continuous fun t => potential γ base (lift (f t)) := by
  refine (continuous_comp_lift (g := g) (P := Unit) hf (range γ)ᶜ hoff
    (G := fun p => potential γ base p.2) ?_ ?_).comp (Continuous.prodMk_right ())
  · have hz : Continuous fun q : {q : Unit × Disc // Quotient.mk _ q.2 ∈ (range γ)ᶜ} =>
        (q.1.2 : ℂ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    refine Continuous.add ?_ (continuous_symplectic (fun l _ hl => (continuous_coord hl).comp hz)
      fun _ _ _ => continuous_const)
    refine continuous_iff_continuousAt.2 fun q => ?_
    have ho : (q.1.2 : ℂ) ∉ over γ := fun h => q.2 ((mem_over _).1 h)
    obtain ⟨ε, hε, heq⟩ := exists_cut_eq ho hb
    refine continuousAt_const.congr (f := fun _ => (cut γ q.1.2 base : ℝ)) ?_
    filter_upwards [hz.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)] with r hr
    rw [(heq _ base (mem_ball_iff_norm.1 hr) (by simpa using hε)
      (mem_closedBall_zero_iff.1 r.1.2.2) hnb (mem_closedBall_zero_iff.1 q.1.2.2) hnb).2.2]
  · intro _ z z' hz h
    exact potential_eq_of_mk_eq hb hnb (fun h' => hz ((mem_over _).1 h')) h

end Surface.PolygonIntersection
