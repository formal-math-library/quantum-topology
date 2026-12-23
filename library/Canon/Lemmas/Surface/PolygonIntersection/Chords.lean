/-
The chord loops of the polygon surface and their crossings.
-/
import Canon.Lemmas.Surface.PolygonIntersection.Crossings
import Canon.Lemmas.Surface.PolygonAngle
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Chord loops of the polygon surface

The chord loop of a side pair runs straight from a point of a side to the point glued to it; two
chord loops through different points cross at most once, transversally, inside the cell, and chord
loops of one side pair are homotopic.
-/

open Set Topology Complex Real Metric Filter
open Canon.Skein (Disc toDisc)

noncomputable section

namespace Surface.PolygonIntersection

variable {g : ℕ}

/-- Near `s` the loop runs in the open cell with velocity `v`. -/
def CellVelocity (γ : Circle → Space g) (s : Circle) (v : ℂ) : Prop :=
  ∃ a : ℝ → ball (0 : ℂ) 1, HasDerivAt (fun u => (a u : ℂ)) v 0 ∧ ∀ᶠ u in 𝓝 0,
    γ (s * Circle.exp u) = Quotient.mk _ ⟨a u, ball_subset_closedBall (a u).2⟩

theorem CellVelocity.hasDerivAt {γ : Circle → Space g} {s : Circle} {v : ℂ}
    (h : CellVelocity γ s v) :
    ‖lift (γ s)‖ < 1 ∧ HasDerivAt (fun u => lift (γ (s * Circle.exp u))) v 0 := by
  obtain ⟨a, ha, hev⟩ := h
  have e : ∀ u, γ (s * Circle.exp u) = Quotient.mk _ ⟨a u, ball_subset_closedBall (a u).2⟩ →
      lift (γ (s * Circle.exp u)) = a u := fun u hu => by
    rw [hu]
    exact lift_mk (mem_ball_zero_iff.1 (a u).2)
  refine ⟨?_, ha.congr_of_eventuallyEq (hev.mono e)⟩
  have := e 0 hev.self_of_nhds
  rw [Circle.exp_zero, mul_one] at this
  rw [this]
  exact mem_ball_zero_iff.1 (a 0).2

/-- The point at the parameter `u` of the boundary of the polygon. -/
def sidePoint (g : ℕ) (u : ℝ) : ℂ := Circle.exp (2 * π * (u / (4 * g)))

theorem norm_sidePoint (g : ℕ) (u : ℝ) : ‖sidePoint g u‖ = 1 := Circle.norm_coe _

theorem param_sidePoint {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 4 * g) : param g (sidePoint g u) = u :=
  Surface.polygonParam_circleExp (by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · simp at h1; linarith
    · exact h) h0 h1

/-- The two ends of the chord of the side `k` at `r` are glued. -/
theorem mk_sidePoint_eq {k : ℕ} (hk : k % 4 < 2) (hk' : k + 3 ≤ 4 * g) {r : ℝ} (hr : 0 < r)
    (hr' : r < 1) :
    (Quotient.mk _ (toDisc (sidePoint g (k + r))) : Space g) =
      Quotient.mk _ (toDisc (sidePoint g (k + 3 - r))) := by
  have hd : ∀ u, (toDisc (sidePoint g u) : ℂ) = sidePoint g u := fun u => by
    show sidePoint g u / ((max 1 ‖sidePoint g u‖ : ℝ) : ℂ) = _
    rw [norm_sidePoint]; simp
  have hk3 : (k : ℝ) + 3 ≤ 4 * g := by exact_mod_cast hk'
  refine Quotient.sound ?_
  show Canon.Skein.polygonCode g _ = Canon.Skein.polygonCode g _
  rw [Canon.Skein.polygonCode, Canon.Skein.polygonCode,
    if_neg (by rw [hd, norm_sidePoint]; exact lt_irrefl 1),
    if_neg (by rw [hd, norm_sidePoint]; exact lt_irrefl 1), polygonEdgeCode_eq, polygonEdgeCode_eq,
    hd, hd, param_sidePoint (by positivity) (by linarith),
    param_sidePoint (by linarith) (by linarith)]
  have f1 : Int.fract ((k : ℝ) + r) = r := Int.fract_eq_iff.2 ⟨hr.le, hr', k, by push_cast; ring⟩
  have f2 : Int.fract ((k : ℝ) + 3 - r) = 1 - r :=
    Int.fract_eq_iff.2 ⟨by linarith, by linarith, k + 2, by push_cast; ring⟩
  have k1 : ⌊(k : ℝ) + r⌋₊ = k :=
    (Nat.floor_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩
  have k2 : ⌊(k : ℝ) + 3 - r⌋₊ = k + 2 :=
    (Nat.floor_eq_iff (by linarith)).2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [f1, f2, k1, k2, if_neg hr.ne', if_neg (show ¬(1 - r = 0) by linarith), if_pos hk, if_neg (show ¬(k + 2) % 4 < 2 by omega),
    show (k + 2) / 4 = k / 4 by omega, show (k + 2) % 2 = k % 2 by omega, sub_sub_cancel]

/-- The point at `x` of the chord of the side `k` at `r`. -/
def chordPoint (g k : ℕ) (r x : ℝ) : ℂ :=
  sidePoint g (k + r) + x * (sidePoint g (k + 3 - r) - sidePoint g (k + r))

theorem continuous_chordPoint (g k : ℕ) : Continuous fun p : ℝ × ℝ => chordPoint g k p.1 p.2 := by
  unfold chordPoint sidePoint
  fun_prop

theorem chordPoint_mem_segment (g k : ℕ) (r : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    chordPoint g k r x ∈ segment ℝ (sidePoint g (k + r)) (sidePoint g (k + 3 - r)) :=
  ⟨1 - x, x, sub_nonneg.2 hx.2, hx.1, sub_add_cancel 1 x, by
    simp only [chordPoint, Complex.real_smul]; push_cast; ring⟩

theorem norm_chordPoint_le (g k : ℕ) (r : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖chordPoint g k r x‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 ((convex_closedBall 0 1).segment_subset
    (mem_closedBall_zero_iff.2 (norm_sidePoint _ _).le)
    (mem_closedBall_zero_iff.2 (norm_sidePoint _ _).le) (chordPoint_mem_segment g k r hx))

/-- The chords at varying points, as loops read on the line. -/
def chordMap (g k : ℕ) (r : ℝ) (τ : ℝ) : Space g :=
  Quotient.mk _ (toDisc (chordPoint g k r (Int.fract (τ / (2 * π)))))

/-- The chord loops of the side pair of `k` form a continuous family. -/
theorem continuous_chordMap {k : ℕ} (hk : k % 4 < 2) (hk' : k + 3 ≤ 4 * g) {A : Type*}
    [TopologicalSpace A] {r : A → ℝ} (hr : Continuous r) (h : ∀ a, r a ∈ Ioo (0 : ℝ) 1) :
    Continuous fun p : A × ℝ => chordMap g k (r p.1) p.2 := by
  have hd : Continuous toDisc := by
    refine Continuous.subtype_mk (continuous_id.div (continuous_ofReal.comp
      (continuous_const.max continuous_norm)) fun z => ?_) _
    exact Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (le_max_left 1 ‖z‖)).ne'
  have hc := ContinuousOn.comp_fract' (f := fun (a : A) (x : ℝ) =>
    (Quotient.mk _ (toDisc (chordPoint g k (r a) x)) : Space g))
    ((continuous_quotient_mk'.comp (hd.comp ((continuous_chordPoint g k).comp
      ((hr.comp continuous_fst).prodMk continuous_snd)))).continuousOn) fun a => by
      simp only [chordPoint, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul,
        add_sub_cancel]
      exact mk_sidePoint_eq hk hk' (h a).1 (h a).2
  exact hc.comp (continuous_fst.prodMk (continuous_snd.div_const _))

theorem periodic_chordMap (g k : ℕ) (r : ℝ) : Function.Periodic (chordMap g k r) (2 * π) :=
  fun τ => by
    simp only [chordMap]
    rw [add_div, div_self (by positivity), Int.fract_add_one]

/-- The chord loop of the side pair of `k` at `r`, as a function of the circle. -/
def chordFun (g k : ℕ) (r : ℝ) (θ : Circle) : Space g := chordMap g k r (arg (θ : ℂ))

theorem chordFun_exp (g k : ℕ) (r τ : ℝ) : chordFun g k r (Circle.exp τ) = chordMap g k r τ := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp τ))
  rw [chordFun, hm]
  exact (periodic_chordMap g k r).int_mul m τ

theorem continuous_chordFun {k : ℕ} (hk : k % 4 < 2) (hk' : k + 3 ≤ 4 * g) {A : Type*}
    [TopologicalSpace A] {r : A → ℝ} (hr : Continuous r) (h : ∀ a, r a ∈ Ioo (0 : ℝ) 1) :
    Continuous fun p : A × Circle => chordFun g k (r p.1) p.2 := by
  have hq : IsQuotientMap (Prod.map (id : A → A) (Circle.exp : ℝ → Circle)) :=
    (IsOpenMap.id.prodMap Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap).isQuotientMap
      (continuous_id.prodMap Circle.exp.continuous)
      (Function.surjective_id.prodMap fun θ => ⟨_, Circle.exp_arg θ⟩)
  rw [hq.continuous_iff]
  refine (continuous_chordMap hk hk' hr h).congr fun p => ?_
  exact (chordFun_exp g k _ _).symm

/-- A function that is continuous after adding an idle parameter is continuous. -/
theorem continuous_of_comp_snd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {F : X → Y}
    (h : Continuous fun p : Unit × X => F p.2) : Continuous F :=
  h.comp (Continuous.prodMk_right ())

theorem continuous_chordFun_const {k : ℕ} (hk : k % 4 < 2) (hk' : k + 3 ≤ 4 * g) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : Continuous (fun θ => chordFun g k r θ) := by
  have h : Continuous fun p : Unit × Circle => chordFun g k r p.2 :=
    continuous_chordFun (A := Unit) (r := fun _ => r) hk hk' continuous_const fun _ => hr
  exact continuous_of_comp_snd (F := fun θ => chordFun g k r θ) h

open Classical in
/-- The chord loop of the side pair of `k` at `r`. -/
def chord (g k : ℕ) (r : ℝ) : C(Circle, Space g) :=
  if h : k % 4 < 2 ∧ k + 3 ≤ 4 * g ∧ r ∈ Ioo (0 : ℝ) 1 then
    ⟨chordFun g k r, continuous_chordFun_const h.1 h.2.1 h.2.2⟩
  else ContinuousMap.const _ (Quotient.mk _ (toDisc 0))

theorem chord_exp {k : ℕ} (hk : k % 4 < 2) (hk' : k + 3 ≤ 4 * g) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (τ : ℝ) : chord g k r (Circle.exp τ) = chordMap g k r τ := by
  rw [chord, dif_pos ⟨hk, hk', hr⟩]
  exact chordFun_exp g k r τ

/-- Chord loops of one side pair are homotopic. -/
theorem homotopic_chord {k : ℕ} (hk : k % 4 < 2) (hk' : k + 3 ≤ 4 * g) {r r' : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo (0 : ℝ) 1) :
    (chord g k r).Homotopic (chord g k r') := by
  have hc := continuous_chordFun (g := g) hk hk' (A := unitInterval)
    (r := fun t => (1 - (t : ℝ)) * r + t * r') (by fun_prop) fun t =>
      (convex_Ioo (0 : ℝ) 1) hr hr' (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)
  refine ⟨⟨⟨_, hc⟩, fun θ => ?_, fun θ => ?_⟩⟩
  · rw [chord, dif_pos ⟨hk, hk', hr⟩]
    simp
  · rw [chord, dif_pos ⟨hk, hk', hr'⟩]
    simp

/-- A point of a line through two points of the circle lies on the circle only at them. -/
theorem eq_or_eq_of_norm_add_mul {P d : ℂ} {x : ℝ} (hP : ‖P‖ = 1) (hQ : ‖P + d‖ = 1)
    (hd : d ≠ 0) (hx : ‖P + x * d‖ = 1) : x = 0 ∨ x = 1 := by
  have key : ∀ {y : ℝ}, x * y ≠ 0 → 0 < x ∧ x < 1 → False := fun {y} _ hx' => by
    have e : P + x * d = (1 - x) • P + x • (P + d) := by
      simp only [Complex.real_smul]; push_cast; ring
    have hlt := norm_combo_lt_of_ne hP.le hQ.le (by simpa using hd) (sub_pos.2 hx'.2) hx'.1
      (sub_add_cancel 1 x)
    rw [← e, hx] at hlt
    exact hlt.false
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : (0 : ℝ) < 1 - x := by linarith
    have h1' : (1 : ℂ) - x ≠ 0 := by exact_mod_cast h1.ne'
    have e : P = (1 / (1 - x)) • (P + x * d) + (-x / (1 - x)) • (P + d) := by
      simp only [Complex.real_smul]; push_cast; field_simp; ring
    have hne : P + x * d ≠ P + d := fun e' => h1'
      (mul_right_cancel₀ hd (by linear_combination -e' : ((1 : ℂ) - x) * d = 0 * d))
    have hlt := norm_combo_lt_of_ne hx.le hQ.le hne (by positivity : 0 < 1 / (1 - x))
      (div_pos (by linarith) h1 : 0 < -x / (1 - x)) (by field_simp; ring)
    rw [← e, hP] at hlt
    exact absurd hlt (lt_irrefl _)
  · exact Or.inl h
  · rcases lt_trichotomy x 1 with h' | h' | h'
    · exact (key (y := 1) (by simpa using h.ne') ⟨h, h'⟩).elim
    · exact Or.inr h'
    · have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast h.ne'
      have e : P + d = (1 - 1 / x) • P + (1 / x) • (P + x * d) := by
        simp only [Complex.real_smul]; push_cast; field_simp; ring
      have hlt := norm_combo_lt_of_ne hP.le hx.le
        (fun e' => hd (by
          have e'' : (x : ℂ) * d = 0 := by linear_combination -e'
          exact (mul_eq_zero.1 e'').resolve_left hx0))
        (sub_pos.2 ((div_lt_one (by linarith)).2 h')) (by positivity : 0 < 1 / x)
        (sub_add_cancel 1 _)
      rw [← e, hQ] at hlt
      exact absurd hlt (lt_irrefl _)

theorem sidePoint_injOn {u u' : ℝ} (h0 : 0 ≤ u) (h1 : u < 4 * g) (h0' : 0 ≤ u') (h1' : u' < 4 * g)
    (h : sidePoint g u = sidePoint g u') : u = u' := by
  rw [← param_sidePoint h0 h1, h, param_sidePoint h0' h1']

theorem lift_chordMap {k : ℕ} {r τ : ℝ}
    (h : ‖chordPoint g k r (Int.fract (τ / (2 * π)))‖ < 1) :
    (toDisc (chordPoint g k r (Int.fract (τ / (2 * π)))) : ℂ) =
      chordPoint g k r (Int.fract (τ / (2 * π))) := by
  show chordPoint g k r _ / ((max 1 ‖chordPoint g k r (Int.fract (τ / (2 * π)))‖ : ℝ) : ℂ) = _
  rw [max_eq_left h.le]
  simp

theorem toDisc_chordPoint (g k : ℕ) (r : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (toDisc (chordPoint g k r x) : ℂ) = chordPoint g k r x := by
  show chordPoint g k r x / ((max 1 ‖chordPoint g k r x‖ : ℝ) : ℂ) = _
  rw [max_eq_left (norm_chordPoint_le g k r hx)]
  simp

/-- The velocity of the chord loop. -/
def chordVelocity (g k : ℕ) (r : ℝ) : ℂ :=
  ((1 / (2 * π) : ℝ) : ℂ) * (sidePoint g (k + 3 - r) - sidePoint g (k + r))

theorem chordPoint_of_norm_lt {g k : ℕ} {r x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (h : ‖chordPoint g k r x‖ < 1) : x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨hx.1.lt_of_ne fun e => ?_, hx.2.lt_of_ne fun e => ?_⟩
  · rw [← e] at h; simp [chordPoint, norm_sidePoint] at h
  · rw [e] at h; simp [chordPoint, norm_sidePoint] at h

/-- Inside the cell the chord loop runs straight. -/
theorem cellVelocity_chord {k : ℕ} (hk : k % 4 < 2) (hk' : k + 3 ≤ 4 * g) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) {τ : ℝ} (h : ‖chordPoint g k r (Int.fract (τ / (2 * π)))‖ < 1) :
    CellVelocity (chord g k r) (Circle.exp τ) (chordVelocity g k r) := by
  classical
  set x₀ := Int.fract (τ / (2 * π))
  have hx₀ := chordPoint_of_norm_lt ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ h
  let a : ℝ → ℂ := fun u => chordPoint g k r (x₀ + u / (2 * π))
  have hd : HasDerivAt a (chordVelocity g k r) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => x₀ + u / (2 * π)) (1 / (2 * π)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const _).const_add x₀
    exact (h1.ofReal_comp.mul_const _).const_add _
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ‖a u‖ < 1 := by
    have hlt : ‖a 0‖ < 1 := by simpa [a] using h
    exact (hd.continuousAt.norm.eventually (gt_mem_nhds hlt))
  have hev' : ∀ᶠ u in 𝓝 (0 : ℝ), x₀ + u / (2 * π) ∈ Ioo (0 : ℝ) 1 :=
    (continuous_const.add (continuous_id.div_const _)).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds (by simpa using hx₀))
  refine ⟨fun u => if hu : ‖a u‖ < 1 then ⟨a u, mem_ball_zero_iff.2 hu⟩
    else ⟨0, mem_ball_self one_pos⟩, ?_, ?_⟩
  · refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hev] with u hu
    rw [dif_pos hu]
  · filter_upwards [hev, hev'] with u hu hu'
    simp only [dif_pos hu]
    rw [← Circle.exp_add, chord_exp hk hk' hr, chordMap]
    congr 1
    refine Subtype.ext ?_
    have hf : Int.fract ((τ + u) / (2 * π)) = x₀ + u / (2 * π) := by
      rw [Int.fract_eq_iff]
      refine ⟨hu'.1.le, hu'.2, ⌊τ / (2 * π)⌋, ?_⟩
      simp only [x₀, Int.fract]
      ring
    rw [hf, toDisc_chordPoint g k r (Ioo_subset_Icc_self hu')]

/-- Two chord loops through different points cross at most once, transversally, in the cell. -/
theorem chord_crossing {k l : ℕ} (hk : k % 4 < 2) (hk' : k + 3 ≤ 4 * g) (hl : l % 4 < 2)
    (hl' : l + 3 ≤ 4 * g) {r r' : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo (0 : ℝ) 1)
    (hne : r ≠ r') (hne' : r ≠ 1 - r') :
    (∀ s t, chord g k r s = chord g l r' t →
        CellVelocity (chord g k r) s (chordVelocity g k r) ∧
        CellVelocity (chord g l r') t (chordVelocity g l r') ∧
        det (chordVelocity g k r) (chordVelocity g l r') ≠ 0) ∧
      {p : Circle × Circle | chord g k r p.1 = chord g l r' p.2}.Subsingleton := by
  set P := sidePoint g (k + r)
  set Q := sidePoint g (k + 3 - r)
  set P' := sidePoint g (l + r')
  set Q' := sidePoint g (l + 3 - r')
  have bk : (k : ℝ) + 3 ≤ 4 * g := by exact_mod_cast hk'
  have bl : (l : ℝ) + 3 ≤ 4 * g := by exact_mod_cast hl'
  have b1 : ∀ u ∈ ({(k : ℝ) + r, (k : ℝ) + 3 - r} : Set ℝ), 0 ≤ u ∧ u < 4 * g := by
    rintro u (rfl | rfl) <;> constructor <;> linarith [hr.1, hr.2, Nat.cast_nonneg (α := ℝ) k]
  have b2 : ∀ u ∈ ({(l : ℝ) + r', (l : ℝ) + 3 - r'} : Set ℝ), 0 ≤ u ∧ u < 4 * g := by
    rintro u (rfl | rfl) <;> constructor <;> linarith [hr'.1, hr'.2, Nat.cast_nonneg (α := ℝ) l]
  have hfr : ∀ {m n : ℤ} {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 →
      (m : ℝ) + a = n + b → a = b := fun {m n a b} ha hb e => by
    have h1 : Int.fract ((m : ℝ) + a) = a := by
      rw [Int.fract_intCast_add, Int.fract_eq_self.2 ⟨ha.1.le, ha.2⟩]
    rw [← h1, e, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨hb.1.le, hb.2⟩]
  have m1 : 1 - r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have m2 : 1 - r' ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
  have dist4 : ∀ u ∈ ({(k : ℝ) + r, (k : ℝ) + 3 - r} : Set ℝ),
      ∀ u' ∈ ({(l : ℝ) + r', (l : ℝ) + 3 - r'} : Set ℝ), u ≠ u' := by
    rintro u (rfl | rfl) u' (rfl | rfl) e
    · exact hne (hfr (m := k) (n := l) hr hr' (by push_cast; linarith))
    · exact hne' (hfr (m := k) (n := l + 2) hr m2 (by push_cast; linarith))
    · have := hfr (m := k + 2) (n := l) m1 hr' (by push_cast; linarith)
      exact hne' (by linarith)
    · have := hfr (m := k + 2) (n := l + 2) m1 m2 (by push_cast; linarith)
      exact hne (by linarith)
  have pne : ∀ u ∈ ({(k : ℝ) + r, (k : ℝ) + 3 - r} : Set ℝ),
      ∀ u' ∈ ({(l : ℝ) + r', (l : ℝ) + 3 - r'} : Set ℝ), sidePoint g u ≠ sidePoint g u' :=
    fun u hu u' hu' e => dist4 u hu u' hu'
      (sidePoint_injOn (b1 u hu).1 (b1 u hu).2 (b2 u' hu').1 (b2 u' hu').2 e)
  have hdP : Q - P ≠ 0 := sub_ne_zero.2 fun e => by
    have := sidePoint_injOn (b1 _ (by simp)).1 (b1 _ (by simp)).2 (b1 _ (by simp)).1
      (b1 _ (by simp)).2 e
    linarith [hr.2]
  -- common points
  have hend : ∀ {k : ℕ} {r x : ℝ}, x ∈ Icc (0 : ℝ) 1 → ‖chordPoint g k r x‖ = 1 →
      chordPoint g k r x = sidePoint g (k + r) ∨ chordPoint g k r x = sidePoint g (k + 3 - r) :=
    fun {k r x} hx h1 => mem_or_mem_of_mem_segment_of_norm_eq_one (norm_sidePoint _ _).le
      (norm_sidePoint _ _).le (chordPoint_mem_segment g k r hx) h1
  have common : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      (Quotient.mk _ (toDisc (chordPoint g k r x)) : Space g) =
        Quotient.mk _ (toDisc (chordPoint g l r' y)) →
      chordPoint g k r x = chordPoint g l r' y ∧ ‖chordPoint g k r x‖ < 1 := by
    intro x y hx hy e
    have hboth : chordPoint g k r x = chordPoint g l r' y → ‖chordPoint g k r x‖ < 1 := fun e' => by
      refine (norm_chordPoint_le g k r hx).lt_of_ne fun h1 => ?_
      rcases hend hx h1 with a | a <;> rcases hend hy (e' ▸ h1) with b | b <;>
        exact pne _ (by simp) _ (by simp) (a.symm.trans (e'.trans b))
    obtain h | ⟨n1, n2, hglue⟩ := glued_of_mk_eq e
    · have e' := congrArg Subtype.val h
      rw [toDisc_chordPoint g k r hx, toDisc_chordPoint g l r' hy] at e'
      exact ⟨e', hboth e'⟩
    · exfalso
      rw [toDisc_chordPoint g k r hx] at n1 hglue
      rw [toDisc_chordPoint g l r' hy] at n2 hglue
      have hx2 : ∀ u ∈ ({(k : ℝ) + r, (k : ℝ) + 3 - r} : Set ℝ),
          ∀ u' ∈ ({(l : ℝ) + r', (l : ℝ) + 3 - r'} : Set ℝ), ¬Glued g u u' := by
        intro u hu u' hu' hG
        obtain hG | ⟨m, m', rfl, rfl⟩ | ⟨j, -, -, s, hs, hs', hG⟩ := hG
        · exact dist4 u hu u' hu' hG
        · rcases hu with hu | hu
          · have h2 : ((m : ℤ) : ℝ) = ((k : ℤ) : ℝ) + r := by exact_mod_cast hu
            have h3 : Int.fract (((k : ℤ) : ℝ) + r) = r := by
              rw [Int.fract_intCast_add, Int.fract_eq_self.2 ⟨hr.1.le, hr.2⟩]
            rw [← h2, Int.fract_intCast] at h3
            linarith [hr.1]
          · rw [mem_singleton_iff] at hu
            have h2 : ((m : ℤ) : ℝ) = ((k + 2 : ℤ) : ℝ) + (1 - r) := by push_cast; linarith
            have h3 : Int.fract (((k + 2 : ℤ) : ℝ) + (1 - r)) = 1 - r := by
              rw [Int.fract_intCast_add, Int.fract_eq_self.2 ⟨m1.1.le, m1.2⟩]
            rw [← h2, Int.fract_intCast] at h3
            linarith [hr.2]
        · have hs2 : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have A : ∀ {u : ℝ}, (u = j + s ∨ u = j + 3 - s) → ∀ {m : ℤ} {a : ℝ}, a ∈ Ioo (0 : ℝ) 1 →
              u = m + a → a = s ∨ a = 1 - s := by
            rintro u (rfl | rfl) m a ha e
            · exact Or.inl (hfr (m := m) (n := j) ha ⟨hs, hs'⟩ (by push_cast; linarith))
            · exact Or.inr (hfr (m := m) (n := j + 2) ha hs2 (by push_cast; linarith))
          have hu1 : u = j + s ∨ u = j + 3 - s := hG.elim (fun h => Or.inl h.1) fun h => Or.inr h.2
          have hu2 : u' = j + s ∨ u' = j + 3 - s := hG.elim (fun h => Or.inr h.2) fun h => Or.inl h.1
          have r1 : r = s ∨ r = 1 - s := by
            rcases hu with hu | hu
            · exact A hu1 (m := k) hr (by push_cast; linarith)
            · rw [mem_singleton_iff] at hu
              rcases A hu1 (m := k + 2) m1 (by push_cast; linarith) with h | h
              · exact Or.inr (by linarith)
              · exact Or.inl (by linarith)
          have r2 : r' = s ∨ r' = 1 - s := by
            rcases hu' with hu' | hu'
            · exact A hu2 (m := l) hr' (by push_cast; linarith)
            · rw [mem_singleton_iff] at hu'
              rcases A hu2 (m := l + 2) m2 (by push_cast; linarith) with h | h
              · exact Or.inr (by linarith)
              · exact Or.inl (by linarith)
          rcases r1 with r1 | r1 <;> rcases r2 with r2 | r2 <;>
            first | exact hne (by linarith) | exact hne' (by linarith)
      rcases hend hx n1 with a | a <;> rcases hend hy n2 with b | b <;>
        rw [a, b, param_sidePoint (b1 _ (by simp)).1 (b1 _ (by simp)).2,
          param_sidePoint (b2 _ (by simp)).1 (b2 _ (by simp)).2] at hglue <;>
        exact hx2 _ (by simp) _ (by simp) hglue
  have indep : ∀ {x y : ℝ}, chordPoint g k r x = chordPoint g l r' y → det (Q - P) (Q' - P') ≠ 0 := by
    intro x y e h0
    obtain ⟨c, hc⟩ : ∃ c : ℝ, Q' - P' = c * (Q - P) := by
      refine ⟨((Q' - P') / (Q - P)).re, ?_⟩
      have him : ((Q' - P') / (Q - P)).im = 0 := by
        rw [Complex.div_im, ← sub_div, show (Q' - P').im * (Q - P).re - (Q' - P').re * (Q - P).im =
          det (Q - P) (Q' - P') by simp only [det]; ring, h0, zero_div]
      have hr0 : (((Q' - P') / (Q - P)).re : ℂ) = (Q' - P') / (Q - P) :=
        Complex.ext rfl (by rw [him]; rfl)
      rw [hr0, div_mul_cancel₀ _ hdP]
    have e' : P + x * (Q - P) = P' + y * (Q' - P') := e
    have hP' : P' = P + ((x - y * c : ℝ) : ℂ) * (Q - P) := by
      push_cast
      linear_combination -e' - (y : ℂ) * hc
    have hn := norm_sidePoint g (l + r')
    rw [show sidePoint g (l + r') = P' from rfl, hP'] at hn
    rcases eq_or_eq_of_norm_add_mul (norm_sidePoint _ _) (by rw [add_sub_cancel]; exact norm_sidePoint _ _)
      hdP hn with h | h
    · rw [h, Complex.ofReal_zero, zero_mul, add_zero] at hP'
      exact pne _ (by simp) _ (by simp) hP'.symm
    · rw [h, Complex.ofReal_one, one_mul, add_sub_cancel] at hP'
      exact pne _ (by simp) _ (by simp) hP'.symm
  refine ⟨fun s t e => ?_, ?_⟩
  · rw [← Circle.exp_arg s, ← Circle.exp_arg t, chord_exp hk hk' hr, chord_exp hl hl' hr'] at e
    obtain ⟨e', hlt⟩ := common ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ e
    refine ⟨?_, ?_, ?_⟩
    · have := cellVelocity_chord hk hk' hr hlt
      rwa [Circle.exp_arg] at this
    · have := cellVelocity_chord hl hl' hr' (τ := arg (t : ℂ)) (by rwa [← e'])
      rwa [Circle.exp_arg] at this
    · have := indep e'
      simp only [det, chordVelocity, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero] at this ⊢
      intro h
      refine this (mul_left_cancel₀ (by positivity : (1 / (2 * π)) * (1 / (2 * π)) ≠ (0 : ℝ)) ?_)
      linear_combination h
  · rintro ⟨s, t⟩ e ⟨s', t'⟩ e'
    simp only [mem_ofPred_eq] at e e'
    rw [← Circle.exp_arg s, ← Circle.exp_arg t, chord_exp hk hk' hr, chord_exp hl hl' hr'] at e
    rw [← Circle.exp_arg s', ← Circle.exp_arg t', chord_exp hk hk' hr, chord_exp hl hl' hr'] at e'
    obtain ⟨e, -⟩ := common ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ e
    obtain ⟨e', -⟩ := common ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ e'
    have hd := indep e
    set x := Int.fract (arg (s : ℂ) / (2 * π))
    set y := Int.fract (arg (t : ℂ) / (2 * π))
    set x' := Int.fract (arg (s' : ℂ) / (2 * π))
    set y' := Int.fract (arg (t' : ℂ) / (2 * π))
    have h1 : ((x - x' : ℝ) : ℂ) * (Q - P) = ((y - y' : ℝ) : ℂ) * (Q' - P') := by
      simp only [chordPoint] at e e'
      push_cast
      linear_combination e - e'
    have hd1 : (x - x') * det (Q - P) (Q' - P') = 0 := by
      have := congrArg (fun z => det z (Q' - P')) h1
      simp only [det, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero] at this ⊢
      linear_combination this
    have hd2 : (y - y') * det (Q - P) (Q' - P') = 0 := by
      have := congrArg (fun z => det (Q - P) z) h1
      simp only [det, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero] at this ⊢
      linear_combination -this
    have inj : ∀ {s s' : Circle}, Int.fract (arg (s : ℂ) / (2 * π)) =
        Int.fract (arg (s' : ℂ) / (2 * π)) → s = s' := fun {s s'} h => by
      obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 h
      rw [← Circle.exp_arg s, ← Circle.exp_arg s']
      exact Circle.exp_eq_exp.2 ⟨m, by field_simp at hm; linarith⟩
    exact Prod.ext (inj (sub_eq_zero.1 ((mul_eq_zero.1 hd1).resolve_right hd)))
      (inj (sub_eq_zero.1 ((mul_eq_zero.1 hd2).resolve_right hd)))

/-- The windings of the chord loops are the jumps of the tents along their side pairs. -/
theorem winding_chord {k l : ℕ} (hk : k % 4 < 2) (hk' : k + 3 ≤ 4 * g) (hl : l % 4 < 2)
    (hl' : l + 3 ≤ 4 * g) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    winding (chord g k r) l = -sideJump k l := by
  have bk : (k : ℝ) + 3 ≤ 4 * g := by exact_mod_cast hk'
  set h : ℝ → ℝ := fun x => coord g l (toDisc (chordPoint g k r x))
  have hd : Continuous toDisc := by
    refine Continuous.subtype_mk (continuous_id.div (continuous_ofReal.comp
      (continuous_const.max continuous_norm)) fun z => ?_) _
    exact Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (le_max_left 1 ‖z‖)).ne'
  have hc : Continuous h := (continuous_coord hl').comp (continuous_subtype_val.comp (hd.comp
    ((continuous_chordPoint g k).comp (Continuous.prodMk_right r))))
  have hd0 : h 0 = tent l (k + r) := by
    simp only [h]
    rw [toDisc_chordPoint g k r (left_mem_Icc.2 zero_le_one),
      show chordPoint g k r 0 = sidePoint g (k + r) by simp [chordPoint],
      coord_of_norm_eq_one (norm_sidePoint _ _),
      param_sidePoint (by linarith [hr.1, Nat.cast_nonneg (α := ℝ) k]) (by linarith [hr.2])]
  have hd1 : h 1 = tent l (k + 3 - r) := by
    simp only [h]
    rw [toDisc_chordPoint g k r (right_mem_Icc.2 zero_le_one),
      show chordPoint g k r 1 = sidePoint g (k + 3 - r) by simp [chordPoint],
      coord_of_norm_eq_one (norm_sidePoint _ _),
      param_sidePoint (by linarith [hr.2, Nat.cast_nonneg (α := ℝ) k]) (by linarith [hr.1])]
  have hj : h 1 - h 0 = -(sideJump k l : ℝ) := by
    rw [hd0, hd1, ← tent_sub_tent hk hl hr.1 hr.2]
    ring
  let G : ℝ → ℝ := fun x => h (Int.fract x) + (sideJump k l : ℝ) * Int.fract x -
    (sideJump k l : ℝ) * x
  have hG : Continuous G := (ContinuousOn.comp_fract''
    (f := fun x => h x + (sideJump k l : ℝ) * x)
    (hc.add (continuous_const.mul continuous_id)).continuousOn (by linarith)).sub
      (continuous_const.mul continuous_id)
  refine Circle.degree_eq_of_lift (F := fun τ => 2 * π * G (τ / (2 * π)))
    (continuous_const.mul (hG.comp (continuous_id.div_const _))) (fun τ => ?_) (t := 0) ?_
  · rw [ContinuousMap.comp_apply, chord_exp hk hk' hr, chordMap, collapse_apply hl hl']
    obtain ⟨d, hd⟩ := exists_int_coord_sub (g := g) hl
      (z' := toDisc (chordPoint g k r (Int.fract (τ / (2 * π))))) (Quotient.out_eq
        (Quotient.mk _ (toDisc (chordPoint g k r (Int.fract (τ / (2 * π))))) : Space g))
    refine Circle.exp_eq_exp.2 ⟨-sideJump k l * ⌊τ / (2 * π)⌋ - d, ?_⟩
    simp only [G, h, lift, Int.fract] at hd ⊢
    push_cast
    linear_combination -(2 * π) * hd
  · simp only [G, zero_add, zero_div]
    rw [show (2 * π) / (2 * π) = (1 : ℝ) by field_simp, Int.fract_one, Int.fract_zero]
    push_cast
    ring

/-- A chord loop meets itself only at equal parameters. -/
theorem chord_injective {k : ℕ} (hk : k % 4 < 2) (hk' : k + 3 ≤ 4 * g) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : Function.Injective (chord g k r) := by
  have bk : (k : ℝ) + 3 ≤ 4 * g := by exact_mod_cast hk'
  have hne : sidePoint g (k + r) ≠ sidePoint g (k + 3 - r) := fun e => by
    have := sidePoint_injOn (by linarith [hr.1, Nat.cast_nonneg (α := ℝ) k]) (by linarith [hr.2])
      (by linarith [hr.2, Nat.cast_nonneg (α := ℝ) k]) (by linarith [hr.1]) e
    linarith [hr.2]
  have hlt : ∀ {x : ℝ}, 0 < x → x < 1 → ‖chordPoint g k r x‖ < 1 := fun {x} h0 h1 => by
    have e : chordPoint g k r x =
        (1 - x) • sidePoint g (k + r) + x • sidePoint g (k + 3 - r) := by
      simp only [chordPoint, Complex.real_smul]; push_cast; ring
    rw [e]
    exact norm_combo_lt_of_ne (norm_sidePoint _ _).le (norm_sidePoint _ _).le hne (sub_pos.2 h1) h0
      (sub_add_cancel 1 x)
  intro s t e
  rw [← Circle.exp_arg s, ← Circle.exp_arg t, chord_exp hk hk' hr, chord_exp hk hk' hr] at e
  obtain ⟨m, hm⟩ : ∃ m : ℤ, arg (s : ℂ) / (2 * π) - arg (t : ℂ) / (2 * π) = m := by
    refine Int.fract_eq_fract.1 ?_
    set x := Int.fract (arg (s : ℂ) / (2 * π))
    set y := Int.fract (arg (t : ℂ) / (2 * π))
    have hx : x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hy : y ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hxy : chordPoint g k r x = chordPoint g k r y → x = y := fun h => by
      simp only [chordPoint, add_right_inj] at h
      exact_mod_cast mul_right_cancel₀ (sub_ne_zero.2 hne.symm) h
    obtain h | ⟨n1, n2, -⟩ := glued_of_mk_eq e
    · have h' := congrArg Subtype.val h
      rw [toDisc_chordPoint g k r (Ico_subset_Icc_self hx),
        toDisc_chordPoint g k r (Ico_subset_Icc_self hy)] at h'
      exact hxy h'
    · rw [toDisc_chordPoint g k r (Ico_subset_Icc_self hx)] at n1
      rw [toDisc_chordPoint g k r (Ico_subset_Icc_self hy)] at n2
      have hx0 : x = 0 := by
        by_contra h
        exact (hlt (hx.1.lt_of_ne (Ne.symm h)) hx.2).ne n1
      have hy0 : y = 0 := by
        by_contra h
        exact (hlt (hy.1.lt_of_ne (Ne.symm h)) hy.2).ne n2
      rw [hx0, hy0]
  rw [← Circle.exp_arg s, ← Circle.exp_arg t]
  exact Circle.exp_eq_exp.2 ⟨m, by field_simp at hm; linarith⟩

/-- All chords of one side pair are parallel. -/
theorem det_chordVelocity_self (g k : ℕ) (r r' : ℝ) :
    det (chordVelocity g k r) (chordVelocity g k r') = 0 := by
  have hre : ∀ u, (sidePoint g u).re = Real.cos (2 * π * (u / (4 * g))) := fun u => by
    rw [sidePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ u, (sidePoint g u).im = Real.sin (2 * π * (u / (4 * g))) := fun u => by
    rw [sidePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hm : ∀ a : ℝ, (2 * π * ((k + 3 - a) / (4 * g)) + 2 * π * ((k + a) / (4 * g))) / 2 =
      2 * π * ((k + 3 / 2) / (4 * g)) := fun a => by ring
  simp only [det, chordVelocity, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, hre, him, Real.cos_sub_cos,
    Real.sin_sub_sin, hm, zero_mul, sub_zero, add_zero]
  ring

/-- Chord loops of one side pair through different points are disjoint. -/
theorem chord_ne_chord {k : ℕ} (hk : k % 4 < 2) (hk' : k + 3 ≤ 4 * g) {r r' : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hr' : r' ∈ Ioo (0 : ℝ) 1) (hne : r ≠ r') (hne' : r ≠ 1 - r')
    (s t : Circle) : chord g k r s ≠ chord g k r' t := fun e =>
  ((chord_crossing hk hk' hk hk' hr hr' hne hne').1 s t e).2.2 (det_chordVelocity_self g k r r')

end Surface.PolygonIntersection
