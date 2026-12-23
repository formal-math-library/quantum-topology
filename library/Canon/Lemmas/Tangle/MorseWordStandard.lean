/-
The words of the elementary tangles: parallel strands read as the empty word, a crossing as one
box, the cup as one cup and the cap as one cap.
-/
import Canon.Lemmas.Tangle.DepthIsotopy
import Canon.Lemmas.Tangle.LevelWords
import Canon.Lemmas.Tangle.SmoothHump
import Canon.Tangle.Elementary

/-!
# The words of the elementary tangles

The diagrams of the elementary tangles of `Canon.Tangle.Elementary` are in general position with
respect to the height, and are read as words in the sense of `Canon.Lemmas.Tangle.MorseWord`.

* `TangleB.isMorseWord_nil_of_alone`: a diagram without critical points of the height and without
  double points reads as the empty word.
* `TangleB.isMorseWord_singleton`: a diagram all of whose critical points of the height and double
  points lie over one node reads as one slab without passive strands.
* `TangleB.isMorseWord_strands`, `TangleB.isMorseWord_crossing`, `TangleB.isMorseWord_cup`,
  `TangleB.isMorseWord_cap`: the words of the elementary tangles.
-/

open Autonomous.WordCat

namespace TangleB

namespace Curve

/-! ### Curves run backwards -/

/-- The velocity of a curve run forwards or backwards: running it backwards reverses the
velocity. -/
theorem deriv_directed (fwd : Bool) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    deriv (directed fwd γ) t =
      (if fwd then (1 : ℝ) else -1) • deriv γ (if fwd then t else 1 - t) := by
  cases fwd
  · have e : directed false γ = fun x => γ (1 - x) := rfl
    rw [e, deriv_comp_const_sub]
    simp
  · change deriv γ t = _
    simp

/-- A point of a curve run forwards or backwards, with its velocity, is a point of the curve with
its velocity or the opposite one. -/
theorem directed_jet_eq (fwd : Bool) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    (directed fwd γ t, deriv (directed fwd γ) t) =
      (γ (if fwd then t else 1 - t),
        (if fwd then (1 : ℝ) else -1) • deriv γ (if fwd then t else 1 - t)) :=
  Prod.ext rfl (deriv_directed fwd γ t)

/-- The middle point of a curve run forwards or backwards, with its velocity. -/
theorem directed_jet_half (fwd : Bool) (γ : ℝ → ℝ × ℝ × ℝ) :
    (directed fwd γ (1 / 2), deriv (directed fwd γ) (1 / 2)) =
      (γ (1 / 2), (if fwd then (1 : ℝ) else -1) • deriv γ (1 / 2)) := by
  rw [directed_jet_eq]
  cases fwd
  · norm_num
  · rfl

/-- The second derivative of the height at the middle point of a curve does not depend on the
direction in which the curve is run. -/
theorem iteratedDeriv_two_directed_half (fwd : Bool) (γ : ℝ → ℝ × ℝ × ℝ) :
    iteratedDeriv 2 (fun τ => (directed fwd γ τ).2.2) (1 / 2) =
      iteratedDeriv 2 (fun τ => (γ τ).2.2) (1 / 2) := by
  cases fwd
  · have e : (fun τ => (directed false γ τ).2.2) = fun τ => (fun u => (γ u).2.2) (1 - τ) := rfl
    rw [e, iteratedDeriv_comp_const_sub 2 (fun u => (γ u).2.2) 1]
    norm_num
  · rfl

/-! ### Strands that move sideways -/

/-- A sideways strand rises at unit speed. -/
theorem deriv_crossArc_snd_snd (a d e t : ℝ) : (deriv (crossArc a d e) t).2.2 = 1 := by
  rw [deriv_snd_snd ((crossArc_contDiff a d e).differentiable (by simp) t)]
  exact deriv_id t

/-! ### Arches -/

/-- The hump has a critical point at `1/2`. -/
theorem deriv_smoothHump_half : deriv smoothHump (1 / 2) = 0 := by
  rw [(smoothHump_hasDerivAt _).deriv, smoothStep_eq_half_iff.2 rfl]
  norm_num

/-- The critical point of the hump at `1/2` is nondegenerate: the second derivative there is
`-24`. -/
theorem iteratedDeriv_two_smoothHump_half : iteratedDeriv 2 smoothHump (1 / 2) = -24 := by
  have h1 : deriv smoothHump =
      fun t => 1 + ((-2) * smoothStep t + (1 - 2 * t) * deriv smoothStep t) :=
    funext fun t => (smoothHump_hasDerivAt t).deriv
  have hs2 : DifferentiableAt ℝ (deriv smoothStep) (1 / 2) :=
    ((contDiff_infty_iff_deriv.1 smoothStep_contDiff).2.differentiable (by simp)).differentiableAt
  have hA : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).const_sub 1
  have hD : HasDerivAt (fun t => 1 + ((-2) * smoothStep t + (1 - 2 * t) * deriv smoothStep t))
      (-2 * 6 + (-2 * deriv smoothStep (1 / 2) +
        (1 - 2 * (1 / 2)) * deriv (deriv smoothStep) (1 / 2))) (1 / 2) :=
    ((smoothStep_hasDerivAt_half.const_mul (-2)).add (hA.mul hs2.hasDerivAt)).const_add 1
  rw [iteratedDeriv_succ', iteratedDeriv_one, h1, hD.deriv, smoothStep_hasDerivAt_half.deriv]
  norm_num

/-- An arch has the height `1/2` only at its turning point. -/
theorem bendArc_height_eq_half_iff (a d : ℝ) (top : Bool) {t : ℝ} :
    (bendArc a d top t).2.2 = 1 / 2 ↔ t = 1 / 2 := by
  constructor
  · intro h
    by_contra hne
    have h1 := smoothHump_lt_half hne
    cases top
    · have h2 : smoothHump t = 1 / 2 := h
      linarith
    · have h2 : 1 - smoothHump t = 1 / 2 := h
      linarith
  · rintro rfl
    rw [bendArc_half]

/-- The velocity of an arch. -/
theorem bendArc_hasDerivAt (a d : ℝ) (top : Bool) (t : ℝ) :
    HasDerivAt (bendArc a d top)
      (d * deriv smoothStep t, 0, if top then -deriv smoothHump t else deriv smoothHump t) t := by
  have hs := (smoothStep_differentiableAt t).hasDerivAt
  have hh := (smoothHump_hasDerivAt t).differentiableAt.hasDerivAt
  have hx : HasDerivAt (fun t => a + d * smoothStep t) (d * deriv smoothStep t) t :=
    (hs.const_mul d).const_add a
  cases top
  · exact hx.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk hh)
  · exact hx.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hh.const_sub 1))

/-- Away from its turning point an arch is not horizontal. -/
theorem deriv_bendArc_snd_snd_ne_zero (a d : ℝ) (top : Bool) {t : ℝ} (h : t ≠ 1 / 2) :
    (deriv (bendArc a d top) t).2.2 ≠ 0 := by
  rw [(bendArc_hasDerivAt a d top t).deriv]
  have h0 : deriv smoothHump t ≠ 0 := by
    rcases lt_or_gt_of_ne h with h | h
    · exact (TangleB.deriv_smoothHump_pos h).ne'
    · exact (TangleB.deriv_smoothHump_neg h).ne
  cases top
  · exact h0
  · exact neg_ne_zero.2 h0

/-- The velocity of an arch at its turning point is horizontal. -/
theorem deriv_bendArc_half (a d : ℝ) (top : Bool) :
    deriv (bendArc a d top) (1 / 2) = (6 * d, 0, 0) := by
  rw [(bendArc_hasDerivAt a d top _).deriv, smoothStep_hasDerivAt_half.deriv,
    deriv_smoothHump_half]
  cases top <;> simp [mul_comm]

/-- The second derivative of the height along an arch at its turning point: positive for an
arch hanging from the top line, negative for an arch standing on the bottom line. -/
theorem iteratedDeriv_two_bendArc_half (a d : ℝ) (top : Bool) :
    iteratedDeriv 2 (fun τ => (bendArc a d top τ).2.2) (1 / 2) = if top then 24 else -24 := by
  cases top
  · exact iteratedDeriv_two_smoothHump_half
  · have e : (fun τ => (bendArc a d true τ).2.2) = fun τ => 1 - smoothHump τ := rfl
    rw [e, iteratedDeriv_const_sub two_pos, iteratedDeriv_neg, iteratedDeriv_two_smoothHump_half]
    norm_num

end Curve

variable {a c : ℕ}

/-! ### Diagrams with at most one node -/

/-- A level all of whose points are regular for the height and alone over their points of the
plane is regular. -/
theorem exists_isLevelWord_of_alone (T : TangleB a c) {z : ℝ}
    (h : ∀ j ∈ T.jets, j.1.2.2 = z →
      j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1) :
    ∃ l, T.IsLevelWord 0 T.width z l := by
  have hfin : {j | j ∈ T.jets ∧ j.1.2.2 = z}.Finite :=
    T.finite_jets_height_eq_of_nondegenerate fun κ t ht hz h0 =>
      absurd h0 (h _ (T.mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩) hz).1
  obtain ⟨l, hl⟩ := T.exists_isStrandWord_of_alone (x₀ := 0) (x₁ := T.width) hfin
    fun j hj => h j hj.1 hj.2.1
  exact ⟨l, T.isClearLevel_zero_width z, hl⟩

/-- A diagram without critical points of the height and without double points reads as the
empty word. -/
theorem isMorseWord_nil_of_alone (T : TangleB a c)
    (h : ∀ j ∈ T.jets, j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1) :
    T.IsMorseWord [] :=
  ⟨[], [], List.Pairwise.nil, fun _ hz => absurd hz List.not_mem_nil, List.Forall₂.nil, rfl,
    fun _ _ _ => ⟨T.exists_isLevelWord_of_alone fun j hj _ => h j hj,
      fun _ hm => absurd hm List.not_mem_nil⟩⟩

/-- A diagram with one node reads as one slab without passive strands: the node lies over the
point `(x, z₀)` of the plane, every point of the tangle at the height `z₀` lies over it, and the
points at the other heights are regular for the height and alone over their points of the
plane. -/
theorem isMorseWord_singleton (T : TangleB a c) {x z₀ : ℝ} {g : Gen RibbonCat.sig}
    (hx : 0 < x ∧ x < T.width) (hz : 0 < z₀ ∧ z₀ < T.height) (hnode : T.IsNode (x, z₀) g)
    (hlevel : ∀ j ∈ T.jets, j.1.2.2 = z₀ → j.1.1 = x)
    (h : ∀ j ∈ T.jets, j.1.2.2 ≠ z₀ →
      j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1) :
    T.IsMorseWord [⟨[], g, []⟩] := by
  refine ⟨[z₀], [[⟨[], g, []⟩]], List.pairwise_singleton _ _, fun z hz' => ?_,
    List.Forall₂.cons ?_ List.Forall₂.nil, rfl,
    fun z _ hz' => ⟨?_, fun _ hm => absurd hm List.not_mem_nil⟩⟩
  · rw [List.mem_singleton.1 hz']
    exact hz
  · refine isItemAt_nil_iff.2 ⟨_, ⟨T.isClearLevel_zero_width z₀, x, hx.1, hx.2, hnode, ?_, ?_⟩,
      rfl⟩
    · exact ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil,
        fun hj => absurd (hlevel j hj.1 hj.2.1) hj.2.2.2.ne⟩, List.Pairwise.nil,
        fun _ hj => absurd hj List.not_mem_nil, rfl⟩
    · exact ⟨[], fun j => ⟨fun hj => absurd hj List.not_mem_nil,
        fun hj => absurd (hlevel j hj.1 hj.2.1) hj.2.2.1.ne'⟩, List.Pairwise.nil,
        fun _ hj => absurd hj List.not_mem_nil, rfl⟩
  · have hne : z ≠ z₀ := fun e => hz' (List.mem_singleton.2 e)
    exact T.exists_isLevelWord_of_alone fun j hj hjz => h j hj (hjz.trans_ne hne)

/-! ### Parallel strands -/

/-- Vertical strands have the empty word. -/
theorem isMorseWord_strands (v : List Bool) : (strands v).IsMorseWord [] := by
  have key : ∀ j ∈ (strands v).jets, j.2.2.2 ≠ 0 ∧ j.1.2.1 = 0 := by
    rintro j (⟨i, t, -, rfl⟩ | ⟨k, -⟩)
    · refine ⟨?_, rfl⟩
      change (deriv (Curve.strand _ 1 (v.get i)) t).2.2 ≠ 0
      rw [Curve.deriv_strand]
      cases v.get i <;> norm_num
    · exact k.elim0
  exact (strands v).isMorseWord_nil_of_alone fun j hj => ⟨(key j hj).1, fun j' hj' hp =>
    eq_of_proj_eq_of_depth_eq hp ((key j' hj').2.trans (key j hj).2.symm)⟩

/-! ### Crossings -/

/-- A point of a crossing, with its velocity, is a point of one of the two sideways strands, with
the velocity of the strand or the opposite one. -/
theorem crossing_jets (pos up₀ up₁ : Bool) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ (crossing pos up₀ up₁).jets) :
    (∃ τ, j = (Curve.crossArc (1 / 2) 1 (crossSign pos) τ,
        (if up₀ then (1 : ℝ) else -1) • deriv (Curve.crossArc (1 / 2) 1 (crossSign pos)) τ)) ∨
      ∃ τ, j = (Curve.crossArc (3 / 2) (-1) (-crossSign pos) τ,
        (if up₁ then (1 : ℝ) else -1) •
          deriv (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) τ) := by
  rcases hj with ⟨i, t, -, rfl⟩ | ⟨k, -⟩
  · fin_cases i
    · exact Or.inl ⟨_, Curve.directed_jet_eq up₀ (Curve.crossArc (1 / 2) 1 (crossSign pos)) t⟩
    · exact Or.inr ⟨_, Curve.directed_jet_eq up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) t⟩
  · exact k.elim0

/-- The crossing reads as one box. -/
theorem isMorseWord_crossing (p s t : Bool) :
    (crossing p (!s) (!t)).IsMorseWord [⟨[], .box (p, s, t), []⟩] := by
  have hreg : ∀ j ∈ (crossing p (!s) (!t)).jets, j.2.2.2 ≠ 0 := by
    intro j hj
    rcases crossing_jets _ _ _ hj with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
    · change ((if (!s) = true then (1 : ℝ) else -1) • deriv (Curve.crossArc _ _ _) τ).2.2 ≠ 0
      rw [Prod.smul_snd, Prod.smul_snd, Curve.deriv_crossArc_snd_snd]
      cases s <;> norm_num
    · change ((if (!t) = true then (1 : ℝ) else -1) • deriv (Curve.crossArc _ _ _) τ).2.2 ≠ 0
      rw [Prod.smul_snd, Prod.smul_snd, Curve.deriv_crossArc_snd_snd]
      cases t <;> norm_num
  have hhalf : ∀ j ∈ (crossing p (!s) (!t)).jets, j.1.2.2 = 1 / 2 →
      j.1 = (1, crossSign p / 4, 1 / 2) ∨ j.1 = (1, -crossSign p / 4, 1 / 2) := by
    intro j hj hz
    rcases crossing_jets _ _ _ hj with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
    · obtain rfl : τ = 1 / 2 := hz
      left
      change Curve.crossArc (1 / 2) 1 (crossSign p) (1 / 2) = _
      rw [Curve.crossArc_half]
      norm_num
    · obtain rfl : τ = 1 / 2 := hz
      right
      change Curve.crossArc (3 / 2) (-1) (-crossSign p) (1 / 2) = _
      rw [Curve.crossArc_half]
      norm_num
  have hj0 : ((1, crossSign p / 4, 1 / 2), (if (!s) = true then (1 : ℝ) else -1) •
      ((6 : ℝ), (0 : ℝ), (1 : ℝ))) ∈ (crossing p (!s) (!t)).jets := by
    refine Or.inl ⟨0, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    change _ = (Curve.directed (!s) (Curve.crossArc (1 / 2) 1 (crossSign p)) (1 / 2),
      deriv (Curve.directed (!s) (Curve.crossArc (1 / 2) 1 (crossSign p))) (1 / 2))
    rw [Curve.directed_jet_half, Curve.crossArc_half, (Curve.crossArc_hasDerivAt_half _ _ _).deriv]
    norm_num
  have hj1 : ((1, -crossSign p / 4, 1 / 2), (if (!t) = true then (1 : ℝ) else -1) •
      ((-6 : ℝ), (0 : ℝ), (1 : ℝ))) ∈ (crossing p (!s) (!t)).jets := by
    refine Or.inl ⟨1, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    change _ = (Curve.directed (!t) (Curve.crossArc (3 / 2) (-1) (-crossSign p)) (1 / 2),
      deriv (Curve.directed (!t) (Curve.crossArc (3 / 2) (-1) (-crossSign p))) (1 / 2))
    rw [Curve.directed_jet_half, Curve.crossArc_half, (Curve.crossArc_hasDerivAt_half _ _ _).deriv]
    norm_num
  refine (crossing p (!s) (!t)).isMorseWord_singleton (x := 1) (z₀ := 1 / 2)
    ⟨one_pos, one_lt_two⟩ ⟨by norm_num, by change (1 / 2 : ℝ) < 1; norm_num⟩ ?_
    (fun j hj hz => ?_) (fun j hj hz => ?_)
  · refine ⟨_, hj0, _, hj1, rfl, rfl, ?_, fun j hj hq => hhalf j hj (Prod.ext_iff.1 hq).2, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    all_goals cases p <;> cases s <;> cases t <;> norm_num [crossSign]
  · rcases hhalf j hj hz with h | h <;> rw [h]
  · refine ⟨hreg j hj, fun j' hj' hp => ?_⟩
    have hx : j'.1.1 = j.1.1 := (Prod.ext_iff.1 hp).1
    have hh : j'.1.2.2 = j.1.2.2 := (Prod.ext_iff.1 hp).2
    rcases crossing_jets _ _ _ hj with ⟨τ, rfl⟩ | ⟨τ, rfl⟩ <;>
      rcases crossing_jets _ _ _ hj' with ⟨τ', rfl⟩ | ⟨τ', rfl⟩
    · obtain rfl : τ' = τ := hh
      rfl
    · obtain rfl : τ' = τ := hh
      have e2 : 3 / 2 + -1 * Curve.smoothStep τ' = 1 / 2 + 1 * Curve.smoothStep τ' := hx
      have e3 : Curve.smoothStep τ' = 1 / 2 := by linarith
      exact absurd (Curve.smoothStep_eq_half_iff.1 e3) hz
    · obtain rfl : τ' = τ := hh
      have e2 : 1 / 2 + 1 * Curve.smoothStep τ' = 3 / 2 + -1 * Curve.smoothStep τ' := hx
      have e3 : Curve.smoothStep τ' = 1 / 2 := by linarith
      exact absurd (Curve.smoothStep_eq_half_iff.1 e3) hz
    · obtain rfl : τ' = τ := hh
      rfl

/-! ### The cup and the cap -/

/-- A tangle of one arch in the box of width `2` and height `1`, with its feet over the points
`x = 1/2` and `x = 3/2`, reads as one cup if the arch hangs from the top line and as one cap if
it stands on the bottom line. -/
theorem isMorseWord_of_arc_eq_bendArc (T : TangleB 1 0) (fwd top : Bool)
    (hT : ∀ i, T.arc i = Curve.directed fwd (Curve.bendArc (1 / 2) 1 top)) (hw : T.width = 2)
    (hh : T.height = 1) :
    T.IsMorseWord [⟨[], cond top (Gen.cup fwd) (Gen.cap fwd), []⟩] := by
  have hjets : ∀ j ∈ T.jets, ∃ τ, j = (Curve.bendArc (1 / 2) 1 top τ,
      (if fwd then (1 : ℝ) else -1) • deriv (Curve.bendArc (1 / 2) 1 top) τ) := by
    rintro j (⟨i, t, -, rfl⟩ | ⟨k, -⟩)
    · rw [hT i]
      exact ⟨_, Curve.directed_jet_eq _ _ _⟩
    · exact k.elim0
  have hhalf : ∀ j ∈ T.jets, j.1.2.2 = 1 / 2 → j.1 = (1, 0, 1 / 2) := by
    intro j hj hz
    obtain ⟨τ, rfl⟩ := hjets j hj
    obtain rfl : τ = 1 / 2 := (Curve.bendArc_height_eq_half_iff _ _ _).1 hz
    change Curve.bendArc (1 / 2) 1 top (1 / 2) = _
    rw [Curve.bendArc_half]
    norm_num
  refine T.isMorseWord_singleton (x := 1) (z₀ := 1 / 2) ⟨one_pos, by rw [hw]; norm_num⟩
    ⟨by norm_num, by rw [hh]; norm_num⟩ ?_ (fun j hj hz => by rw [hhalf j hj hz])
    (fun j hj hz => ?_)
  · have e : T.comp (Sum.inl 0) = Curve.directed fwd (Curve.bendArc (1 / 2) 1 top) := hT 0
    have ej : (T.comp (Sum.inl 0) (1 / 2), deriv (T.comp (Sum.inl 0)) (1 / 2)) =
        ((1, 0, 1 / 2), (if fwd then (1 : ℝ) else -1) • ((6 : ℝ), (0 : ℝ), (0 : ℝ))) := by
      rw [e, Curve.directed_jet_half, Curve.bendArc_half, Curve.deriv_bendArc_half]
      norm_num
    have ep : T.comp (Sum.inl 0) (1 / 2) = (1, 0, 1 / 2) := congrArg Prod.fst ej
    have ed : deriv (T.comp (Sum.inl 0)) (1 / 2) =
        (if fwd then (1 : ℝ) else -1) • ((6 : ℝ), (0 : ℝ), (0 : ℝ)) := congrArg Prod.snd ej
    have hturn : T.IsTurn (1, 1 / 2) (!top) fwd := by
      refine ⟨Sum.inl 0, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ep]
        rfl
      · rw [ed]
        cases fwd <;> norm_num
      · rw [e, Curve.iteratedDeriv_two_directed_half, Curve.iteratedDeriv_two_bendArc_half]
        cases top <;> norm_num
      · rw [ed]
        cases fwd <;> norm_num
      · rw [ed]
        cases fwd <;> norm_num
      · intro j hj hq
        rw [ep]
        exact hhalf j hj (Prod.ext_iff.1 hq).2
    cases top
    · exact hturn
    · exact hturn
  · obtain ⟨τ, rfl⟩ := hjets j hj
    refine ⟨?_, fun j' hj' hp => ?_⟩
    · have hτ : τ ≠ 1 / 2 := fun e => hz ((Curve.bendArc_height_eq_half_iff _ _ _).2 e)
      have h0 := Curve.deriv_bendArc_snd_snd_ne_zero (1 / 2) 1 top hτ
      change ((if fwd then (1 : ℝ) else -1) • deriv (Curve.bendArc (1 / 2) 1 top) τ).2.2 ≠ 0
      rw [Prod.smul_snd, Prod.smul_snd, smul_eq_mul]
      cases fwd <;> simpa using h0
    · obtain ⟨τ', rfl⟩ := hjets j' hj'
      exact eq_of_proj_eq_of_depth_eq hp rfl

/-- The cup reads as one cup. -/
theorem isMorseWord_cup (s : Bool) : (cup s).IsMorseWord [⟨[], .cup s, []⟩] :=
  isMorseWord_of_arc_eq_bendArc (cup s) s true (fun _ => rfl) rfl rfl

/-- The cap reads as one cap. -/
theorem isMorseWord_cap (s : Bool) : (cap s).IsMorseWord [⟨[], .cap s, []⟩] :=
  isMorseWord_of_arc_eq_bendArc (cap s) s false (fun _ => rfl) rfl rfl

end TangleB
