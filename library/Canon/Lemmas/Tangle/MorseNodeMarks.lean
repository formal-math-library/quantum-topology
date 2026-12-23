/-
Marks on the branches of a node of a tangle diagram: where a point of a branch of a crossing,
of a cap or of a cup sits in the levels just below and just above the node.
-/
import Canon.Lemmas.Tangle.MorseWordStatics
import Canon.Lemmas.Tangle.MorseWordWindow
import Canon.Lemmas.Analysis.CriticalSigns

/-!
# Marks on the branches of a node

A level of a tangle diagram that carries one node reads, just below and just above the node, as
the source and the target of the slab of the node. Here we say where a point of a branch of the
node sits in these levels: which strands it has on its left and on its right.

* `TangleB.IsStrandWord.exists_cut_right`, `TangleB.IsStrandWord.exists_cut_left`: a window of a
  level is cut near one of its ends, with all its points on one side of the cut.
* `TangleB.IsLayerAt.exists_window`: a level with one node is cut into a window on the left of
  the node, a window around the node and a window on its right.
* `TangleB.isMarkAt_of_pair`, `TangleB.isMarkAt_of_pair_of_ne`: a mark at one of two points of a
  window, told from the other point by its side or by its direction.
* `TangleB.IsLayerAt.exists_eventually_isMarkAt_cross`, `_cap`, `_cup`: a mark on a branch of a
  crossing, or on a leg of a cap or of a cup, read in the levels near the node.
-/

open Set Filter Autonomous.WordCat
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Cutting a window of a level -/

/-- A window of a level that reads as the empty word contains no point of the level. -/
theorem IsStrandWord.not_mem_of_nil {T : TangleB a c} {x₀ x₁ z : ℝ}
    (h : T.IsStrandWord x₀ x₁ z []) (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    j ∉ T.levelJets x₀ x₁ z := by
  obtain ⟨js, hmem, -, -, hl⟩ := h
  have hjs : js = [] := by
    cases js with
    | nil => rfl
    | cons j' js' => simp [jetSigns] at hl
  intro hj
  have := (hmem j).2 hj
  rw [hjs] at this
  exact absurd this (List.not_mem_nil)

/-- Finitely many numbers below `x` are bounded by a number below `x`, which can be taken
above a given number below `x`. -/
private theorem exists_lt_of_forall_lt {α : Type*} (f : α → ℝ) (js : List α) {x₀ x : ℝ}
    (hx : x₀ < x) (h : ∀ j ∈ js, f j < x) : ∃ m, x₀ ≤ m ∧ m < x ∧ ∀ j ∈ js, f j ≤ m := by
  induction js with
  | nil => exact ⟨x₀, le_rfl, hx, fun j hj => absurd hj List.not_mem_nil⟩
  | cons j js ih =>
    obtain ⟨m, h0, h1, h2⟩ := ih fun j' hj' => h j' (List.mem_cons_of_mem _ hj')
    refine ⟨max (f j) m, le_trans h0 (le_max_right _ _),
      max_lt (h j List.mem_cons_self) h1, fun j' hj' => ?_⟩
    rcases List.mem_cons.1 hj' with rfl | hj'
    · exact le_max_left _ _
    · exact le_trans (h2 j' hj') (le_max_right _ _)

/-- A window of a level is cut near its right end: the points of the level stay in the left
part, no point lies over the cut and none in the right part. -/
theorem IsStrandWord.exists_cut_right {T : TangleB a c} {x₀ x z : ℝ} {l : List Bool}
    (h : T.IsStrandWord x₀ x z l) (hx : x₀ < x) :
    ∃ x', x₀ < x' ∧ x' < x ∧ T.IsStrandWord x₀ x' z l ∧ T.IsStrandWord x' x z [] ∧
      ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ x' := by
  obtain ⟨js, hmem, hpw, hreg, rfl⟩ := h
  obtain ⟨m, h0, h1, h2⟩ := exists_lt_of_forall_lt (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.1)
    js hx fun j hj => ((hmem j).1 hj).2.2.2
  have hm : m < (m + x) / 2 := by linarith
  have hm' : (m + x) / 2 < x := by linarith
  refine ⟨(m + x) / 2, lt_of_le_of_lt h0 hm, hm', ⟨js, fun j => ?_, hpw, hreg, rfl⟩,
    ⟨[], fun j => ?_, List.Pairwise.nil, fun j hj => absurd hj List.not_mem_nil, rfl⟩,
    fun j hj hz hjx => ?_⟩
  · constructor
    · intro hj
      have h := (hmem j).1 hj
      exact ⟨h.1, h.2.1, h.2.2.1, lt_of_le_of_lt (h2 j hj) hm⟩
    · rintro ⟨hjt, hz, hj0, hj1⟩
      exact (hmem j).2 ⟨hjt, hz, hj0, lt_trans hj1 hm'⟩
  · constructor
    · intro hj
      exact absurd hj List.not_mem_nil
    · rintro ⟨hjt, hz, hj0, hj1⟩
      have := h2 j ((hmem j).2 ⟨hjt, hz, lt_trans (lt_of_le_of_lt h0 hm) hj0, hj1⟩)
      exact absurd (lt_of_le_of_lt this hm) (not_lt.2 hj0.le)
  · have := h2 j ((hmem j).2 ⟨hj, hz, by rw [hjx]; exact lt_of_le_of_lt h0 hm,
      by rw [hjx]; exact hm'⟩)
    rw [hjx] at this
    exact absurd hm (not_lt.2 this)

/-- A window of a level is cut near its left end: the points of the level stay in the right
part, no point lies over the cut and none in the left part. -/
theorem IsStrandWord.exists_cut_left {T : TangleB a c} {x x₁ z : ℝ} {l : List Bool}
    (h : T.IsStrandWord x x₁ z l) (hx : x < x₁) :
    ∃ x', x < x' ∧ x' < x₁ ∧ T.IsStrandWord x' x₁ z l ∧ T.IsStrandWord x x' z [] ∧
      ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ x' := by
  obtain ⟨js, hmem, hpw, hreg, rfl⟩ := h
  obtain ⟨m, h0, h1, h2⟩ := exists_lt_of_forall_lt
    (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => -j.1.1) js (neg_lt_neg hx)
    fun j hj => neg_lt_neg ((hmem j).1 hj).2.2.1
  have hm : (-m + x) / 2 < -m := by linarith
  have hm' : x < (-m + x) / 2 := by linarith
  have hm1 : -m ≤ x₁ := by linarith
  have h2' : ∀ j ∈ js, -m ≤ j.1.1 := fun j hj => by linarith [h2 j hj]
  refine ⟨(-m + x) / 2, hm', lt_of_lt_of_le hm hm1, ⟨js, fun j => ?_, hpw, hreg, rfl⟩,
    ⟨[], fun j => ?_, List.Pairwise.nil, fun j hj => absurd hj List.not_mem_nil, rfl⟩,
    fun j hj hz hjx => ?_⟩
  · constructor
    · intro hj
      have h := (hmem j).1 hj
      exact ⟨h.1, h.2.1, lt_of_lt_of_le hm (h2' j hj), h.2.2.2⟩
    · rintro ⟨hjt, hz, hj0, hj1⟩
      exact (hmem j).2 ⟨hjt, hz, lt_trans hm' hj0, hj1⟩
  · constructor
    · intro hj
      exact absurd hj List.not_mem_nil
    · rintro ⟨hjt, hz, hj0, hj1⟩
      have := h2' j ((hmem j).2 ⟨hjt, hz, hj0, lt_of_lt_of_le (lt_trans hj1 hm) hm1⟩)
      exact absurd (lt_of_lt_of_le hm this) (not_lt.2 hj1.le)
  · have := h2' j ((hmem j).2 ⟨hj, hz, by rw [hjx]; exact hm',
      by rw [hjx]; exact lt_of_lt_of_le hm hm1⟩)
    rw [hjx] at this
    exact absurd hm (not_lt.2 this)

/-! ### The levels near a level with one node -/

/-- A level with one node is cut into three windows: near the level, the window on the left of
the node reads the left word of the slab, the window on its right the right word, and the
window around the node reads the source of the generator below the node and its target above
it. -/
theorem IsLayerAt.exists_window {T : TangleB a c} {x₀ x₁ z₀ : ℝ} {s : Slab RibbonCat.sig}
    (h : T.IsLayerAt x₀ x₁ z₀ s) (hz : 0 < z₀ ∧ z₀ < T.height) :
    ∃ x x' x'' : ℝ, x₀ < x' ∧ x' < x ∧ x < x'' ∧ x'' < x₁ ∧ T.IsNode (x, z₀) s.gen ∧
      ∀ᶠ z in 𝓝 z₀, T.IsLevelWord x₀ x' z s.left ∧ T.IsLevelWord x'' x₁ z s.right ∧
        (z < z₀ → T.IsLevelWord x' x'' z s.gen.dom) ∧
        (z₀ < z → T.IsLevelWord x' x'' z s.gen.cod) := by
  obtain ⟨hclear, x, hx0, hx1, hnode, hL, hR⟩ := h
  obtain ⟨x', h0', h'x, hL', hLn, hLc⟩ := hL.exists_cut_right hx0
  obtain ⟨x'', hx'', h''1, hR', hRn, hRc⟩ := hR.exists_cut_left hx1
  have hA : T.IsLevelWord x₀ x' z₀ s.left :=
    ⟨fun j hj hjz => ⟨(hclear j hj hjz).1, hLc j hj hjz⟩, hL'⟩
  have hB : T.IsLevelWord x'' x₁ z₀ s.right :=
    ⟨fun j hj hjz => ⟨hRc j hj hjz, (hclear j hj hjz).2⟩, hR'⟩
  have hC : T.IsLayerAt x' x'' z₀ ⟨[], s.gen, []⟩ :=
    ⟨fun j hj hjz => ⟨hLc j hj hjz, hRc j hj hjz⟩, x, h'x, hx'', hnode, hLn, hRn⟩
  refine ⟨x, x', x'', h0', h'x, hx'', h''1, hnode, ?_⟩
  filter_upwards [hA.eventually_nhds, hB.eventually_nhds, hC.eventually_nhds hz,
    Icc_mem_nhds hz.1 hz.2] with z h1 h2 h3 h4
  refine ⟨h1 h4, h2 h4, fun hlt => ?_, fun hlt => ?_⟩
  · simpa [Slab.src] using h3.1 hlt
  · simpa [Slab.tgt] using h3.2 hlt

/-! ### A marked point in the window around a node -/

/-- The parameters near a parameter of a component whose point lies strictly between the bottom
and the top of the box belong to the domain of the component. -/
private theorem familyDomain_mem_nhds (T : TangleB a c) {κ : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ familyDomain (a := a) (c := c) κ) (h0 : 0 < (T.comp κ t).2.2)
    (h1 : (T.comp κ t).2.2 < T.height) : familyDomain (a := a) (c := c) κ ∈ 𝓝 t := by
  rcases κ with i | j
  · have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    have hne0 : t ≠ 0 := by
      rintro rfl
      rcases (T.arc_zero_mem i).2.2.2 with h | h
      · exact absurd h h0.ne'
      · exact absurd h h1.ne
    have hne1 : t ≠ 1 := by
      rintro rfl
      rcases (T.arc_one_mem i).2.2.2 with h | h
      · exact absurd h h0.ne'
      · exact absurd h h1.ne
    exact mem_of_superset (Ioo_mem_nhds (lt_of_le_of_ne ht'.1 (Ne.symm hne0))
      (lt_of_le_of_ne ht'.2 hne1)) Ioo_subset_Icc_self
  · exact univ_mem

/-- A point of a component in the middle one of three adjacent windows of a level, all regular:
its direction is a letter of the word of the middle window, and a mark at the point reads between
the words on its two sides. -/
theorem exists_isMarkAt_of_isLevelWord {T : TangleB a c} {x₀ x' x'' x₁ z : ℝ}
    {L R l : List Bool} (h0 : x₀ < x') (h1 : x'' < x₁) (hL : T.IsLevelWord x₀ x' z L)
    (hR : T.IsLevelWord x'' x₁ z R) (hM : T.IsLevelWord x' x'' z l) (m : Mark a c)
    (hm : m.param ∈ familyDomain (a := a) (c := c) m.comp) (hz : m.height T = z)
    (hx' : x' < (T.comp m.comp m.param).1) (hx'' : (T.comp m.comp m.param).1 < x'') :
    ∃ l₁ l₂, l = l₁ ++ decide ((deriv (T.comp m.comp) m.param).2.2 < 0) :: l₂ ∧
      T.IsStrandWord x' (T.comp m.comp m.param).1 z l₁ ∧
      T.IsStrandWord (T.comp m.comp m.param).1 x'' z l₂ ∧
      T.IsMarkAt x₀ x₁ z m
        (twistSlabs m.mult (decide ((deriv (T.comp m.comp) m.param).2.2 < 0)) (L ++ l₁)
          (l₂ ++ R)) := by
  have hj : (T.comp m.comp m.param, deriv (T.comp m.comp) m.param) ∈ T.levelJets x' x'' z :=
    ⟨T.comp_mem_jets m.comp hm, hz, hx', hx''⟩
  obtain ⟨l₁, l₂, hl, h₁, h₂⟩ := hM.2.split_of_mem hj
  obtain ⟨js, hmem, hpw, hreg, -⟩ := hM.2
  refine ⟨l₁, l₂, hl, h₁, h₂, fun j hjt hjz => ⟨(hL.1 j hjt hjz).1, (hR.1 j hjt hjz).2⟩, hm, hz,
    lt_trans h0 hx', lt_trans hx'' h1, hreg _ ((hmem _).2 hj), fun j hjt hjp => ?_, L ++ l₁,
    l₂ ++ R, hL.2.append h₁ h0 hx' fun j hjt hjz => (hL.1 j hjt hjz).2,
    h₂.append hR.2 hx'' h1 fun j hjt hjz => (hR.1 j hjt hjz).1, rfl⟩
  have hjx : j.1.1 = (T.comp m.comp m.param).1 := by
    have := congrArg Prod.fst hjp
    exact this
  have hjz : j.1.2.2 = z := by
    have := congrArg Prod.snd hjp
    exact this.trans hz
  have hj' : j ∈ T.levelJets x' x'' z :=
    ⟨hjt, hjz, by rw [hjx]; exact hx', by rw [hjx]; exact hx''⟩
  by_contra hne
  exact fst_ne_of_pairwise_fst_lt hpw ((hmem j).2 hj') ((hmem _).2 hj)
    (fun h => hne (by rw [h])) hjx

/-- A word of two letters with a marked letter: the marked letter is the first or the second
one. -/
private theorem pair_eq_append_cons {u v σ : Bool} {l₁ l₂ : List Bool}
    (h : [u, v] = l₁ ++ σ :: l₂) :
    (l₁ = [] ∧ σ = u ∧ l₂ = [v]) ∨ (l₁ = [u] ∧ σ = v ∧ l₂ = []) := by
  rcases l₁ with _ | ⟨b, _ | ⟨b', l₁⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at h
    exact Or.inl ⟨rfl, h.1.symm, h.2.symm⟩
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    exact Or.inr ⟨rfl, rfl, h3.symm⟩
  · simp at h

/-! ### Branches of a node: functions of one variable -/

/-- Along a function with nonzero derivative, a second function with a derivative follows
the line of their slope up to an arbitrarily small multiple of the increment of the first. -/
private theorem eventually_abs_sub_le_of_hasDerivAt {X Z : ℝ → ℝ} {τ a' b ε : ℝ}
    (hX : HasDerivAt X a' τ) (hZ : HasDerivAt Z b τ) (hb : b ≠ 0) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 τ, |X r - X τ - a' / b * (Z r - Z τ)| ≤ ε * |Z r - Z τ| := by
  have hg : HasDerivAt (fun r => X r - X τ - a' / b * (Z r - Z τ)) 0 τ := by
    have h := (hX.sub_const (X τ)).fun_sub ((hZ.sub_const (Z τ)).const_mul (a' / b))
    rwa [div_mul_cancel₀ a' hb, sub_self] at h
  have hb' : 0 < |b| := abs_pos.2 hb
  have h1 := (hasDerivAt_iff_isLittleO.1 hg).bound (c := ε * (|b| / 2)) (by positivity)
  have h2 := (hasDerivAt_iff_isLittleO.1 hZ).bound (c := |b| / 2) (by positivity)
  filter_upwards [h1, h2] with r hr1 hr2
  simp only [sub_self, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs] at hr1 hr2
  have h3 : |b| / 2 * |r - τ| ≤ |Z r - Z τ| := by
    have h4 := abs_add_le (Z r - Z τ) (-(Z r - Z τ - (r - τ) * b))
    have e : (Z r - Z τ) + -(Z r - Z τ - (r - τ) * b) = (r - τ) * b := by ring
    rw [e, abs_neg, abs_mul] at h4
    nlinarith [abs_nonneg b, abs_nonneg (r - τ)]
  calc |X r - X τ - a' / b * (Z r - Z τ)| ≤ ε * (|b| / 2) * |r - τ| := hr1
    _ = ε * (|b| / 2 * |r - τ|) := by ring
    _ ≤ ε * |Z r - Z τ| := by gcongr

/-- Two branches through one point of the plane with different slopes: a point of the first
branch near the point has a point of the second branch at the same height, on the side of it
given by the slopes. -/
private theorem eventually_exists_eq_and_lt {X₁ Z₁ X₂ Z₂ : ℝ → ℝ} {τ₁ τ₂ a₁ b₁ a₂ b₂ : ℝ}
    (hX₁ : HasDerivAt X₁ a₁ τ₁) (hZ₁ : HasDerivAt Z₁ b₁ τ₁) (hX₂ : HasDerivAt X₂ a₂ τ₂)
    (hZ₂ : HasStrictDerivAt Z₂ b₂ τ₂) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hX : X₁ τ₁ = X₂ τ₂)
    (hZ : Z₁ τ₁ = Z₂ τ₂) (hne : a₁ / b₁ ≠ a₂ / b₂) {U : Set ℝ} (hU : U ∈ 𝓝 τ₂) :
    ∀ᶠ r in 𝓝 τ₁, ∃ r' ∈ U, Z₂ r' = Z₁ r ∧
      (0 < (a₁ / b₁ - a₂ / b₂) * (Z₁ r - Z₁ τ₁) → X₂ r' < X₁ r) ∧
      ((a₁ / b₁ - a₂ / b₂) * (Z₁ r - Z₁ τ₁) < 0 → X₁ r < X₂ r') := by
  have hm0 : a₁ / b₁ - a₂ / b₂ ≠ 0 := sub_ne_zero.2 hne
  have hε : 0 < |a₁ / b₁ - a₂ / b₂| / 3 := by positivity
  have h1 := eventually_abs_sub_le_of_hasDerivAt hX₁ hZ₁ hb₁ hε
  have h2 := eventually_abs_sub_le_of_hasDerivAt hX₂ hZ₂.hasDerivAt hb₂ hε
  have hV : Z₂ '' (U ∩ {r' | |X₂ r' - X₂ τ₂ - a₂ / b₂ * (Z₂ r' - Z₂ τ₂)| ≤
      |a₁ / b₁ - a₂ / b₂| / 3 * |Z₂ r' - Z₂ τ₂|}) ∈ 𝓝 (Z₁ τ₁) := by
    rw [hZ, ← hZ₂.map_nhds_eq hb₂]
    exact image_mem_map (inter_mem hU h2)
  filter_upwards [h1, hZ₁.continuousAt hV] with r hr1 hr2
  obtain ⟨r', ⟨hr'U, hr'2⟩, hr'Z⟩ := hr2
  have hd : Z₂ r' - Z₂ τ₂ = Z₁ r - Z₁ τ₁ := by rw [hr'Z, hZ]
  replace hr'2 : |X₂ r' - X₂ τ₂ - a₂ / b₂ * (Z₂ r' - Z₂ τ₂)| ≤
      |a₁ / b₁ - a₂ / b₂| / 3 * |Z₂ r' - Z₂ τ₂| := hr'2
  rw [hd] at hr'2
  have habs : |a₁ / b₁ - a₂ / b₂| / 3 * |Z₁ r - Z₁ τ₁| =
      |(a₁ / b₁ - a₂ / b₂) * (Z₁ r - Z₁ τ₁)| / 3 := by rw [abs_mul]; ring
  rw [habs] at hr1 hr'2
  have e1 := abs_le.1 hr1
  have e2 := abs_le.1 hr'2
  have hmd : (a₁ / b₁ - a₂ / b₂) * (Z₁ r - Z₁ τ₁) =
      a₁ / b₁ * (Z₁ r - Z₁ τ₁) - a₂ / b₂ * (Z₁ r - Z₁ τ₁) := by ring
  refine ⟨r', hr'U, hr'Z, fun hpos => ?_, fun hneg => ?_⟩
  · rw [abs_of_pos hpos] at e1 e2
    linarith [e1.1, e2.2]
  · rw [abs_of_neg hneg] at e1 e2
    linarith [e1.2, e2.1]

/-! ### Marks in a window with two points -/

/-- A mark at one of the two points of the middle window, with another point of the level in the
middle window: the mark is at the first point when the other point lies on its right, and at
the second point when it lies on its left. -/
theorem isMarkAt_of_pair {T : TangleB a c} {x₀ x' x'' x₁ z : ℝ} {L R : List Bool} {u v : Bool}
    (h0 : x₀ < x') (h1 : x'' < x₁) (hL : T.IsLevelWord x₀ x' z L)
    (hR : T.IsLevelWord x'' x₁ z R) (hM : T.IsLevelWord x' x'' z [u, v]) (m : Mark a c)
    (hm : m.param ∈ familyDomain (a := a) (c := c) m.comp) (hz : m.height T = z)
    (hx' : x' < (T.comp m.comp m.param).1) (hx'' : (T.comp m.comp m.param).1 < x'')
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.levelJets x' x'' z) :
    ((T.comp m.comp m.param).1 < j.1.1 →
        T.IsMarkAt x₀ x₁ z m (twistSlabs m.mult u L (v :: R))) ∧
      (j.1.1 < (T.comp m.comp m.param).1 →
        T.IsMarkAt x₀ x₁ z m (twistSlabs m.mult v (L ++ [u]) R)) := by
  obtain ⟨l₁, l₂, hl, h₁, h₂, hmark⟩ :=
    exists_isMarkAt_of_isLevelWord h0 h1 hL hR hM m hm hz hx' hx''
  rcases pair_eq_append_cons hl with ⟨rfl, hσ, rfl⟩ | ⟨rfl, hσ, rfl⟩
  · rw [hσ] at hmark
    exact ⟨fun _ => by simpa using hmark,
      fun hlt => absurd ⟨hj.1, hj.2.1, hj.2.2.1, hlt⟩ (h₁.not_mem_of_nil j)⟩
  · rw [hσ] at hmark
    exact ⟨fun hlt => absurd ⟨hj.1, hj.2.1, hlt, hj.2.2.2⟩ (h₂.not_mem_of_nil j),
      fun _ => by simpa using hmark⟩

/-- A mark at one of the two points of the middle window, which have different directions: the
direction of the marked point tells which of the two it is. -/
theorem isMarkAt_of_pair_of_ne {T : TangleB a c} {x₀ x' x'' x₁ z : ℝ} {L R : List Bool}
    {u v : Bool} (huv : u ≠ v) (h0 : x₀ < x') (h1 : x'' < x₁) (hL : T.IsLevelWord x₀ x' z L)
    (hR : T.IsLevelWord x'' x₁ z R) (hM : T.IsLevelWord x' x'' z [u, v]) (m : Mark a c)
    (hm : m.param ∈ familyDomain (a := a) (c := c) m.comp) (hz : m.height T = z)
    (hx' : x' < (T.comp m.comp m.param).1) (hx'' : (T.comp m.comp m.param).1 < x'') :
    (decide ((deriv (T.comp m.comp) m.param).2.2 < 0) = u →
        T.IsMarkAt x₀ x₁ z m (twistSlabs m.mult u L (v :: R))) ∧
      (decide ((deriv (T.comp m.comp) m.param).2.2 < 0) = v →
        T.IsMarkAt x₀ x₁ z m (twistSlabs m.mult v (L ++ [u]) R)) := by
  obtain ⟨l₁, l₂, hl, -, -, hmark⟩ :=
    exists_isMarkAt_of_isLevelWord h0 h1 hL hR hM m hm hz hx' hx''
  rcases pair_eq_append_cons hl with ⟨rfl, hσ, rfl⟩ | ⟨rfl, hσ, rfl⟩
  · rw [hσ] at hmark
    exact ⟨fun _ => by simpa using hmark, fun hv => absurd (hσ.symm.trans hv) huv⟩
  · rw [hσ] at hmark
    exact ⟨fun hu => absurd (hu.symm.trans hσ) huv, fun _ => by simpa using hmark⟩

/-- The height along a component of a tangle has the vertical velocity as its strict
derivative. -/
private theorem hasStrictDerivAt_comp_height (T : TangleB a c) (κ : Fin a ⊕ Fin c) (t : ℝ) :
    HasStrictDerivAt (fun τ => (T.comp κ τ).2.2) (deriv (T.comp κ) t).2.2 t := by
  have h := (T.contDiff_comp_height κ).hasStrictDerivAt (x := t) (by simp)
  rwa [T.deriv_comp_height κ t] at h

/-! ### The branches of a crossing -/

/-- Two branches of a tangle through one point of the plane, neither horizontal, with different
slopes `dx / dz`. A point of the first branch near the point lies in the window around it, and
the level of the point carries a point of the second branch in the window: on its left when the
difference of the slopes and the height above the crossing have the same sign, on its right
when they have opposite signs. -/
private theorem eventually_exists_mem_levelJets {T : TangleB a c} {x' x x'' z₀ : ℝ} (h'x : x' < x)
    (hx'' : x < x'') (hz : 0 < z₀ ∧ z₀ < T.height) {κ₁ κ₂ : Fin a ⊕ Fin c} {τ₁ τ₂ : ℝ}
    (hτ₁ : τ₁ ∈ familyDomain (a := a) (c := c) κ₁)
    (hτ₂ : τ₂ ∈ familyDomain (a := a) (c := c) κ₂) (hq₁ : proj (T.comp κ₁ τ₁) = (x, z₀))
    (hq₂ : proj (T.comp κ₂ τ₂) = (x, z₀)) (hv₁ : (deriv (T.comp κ₁) τ₁).2.2 ≠ 0)
    (hv₂ : (deriv (T.comp κ₂) τ₂).2.2 ≠ 0)
    (hne : (deriv (T.comp κ₁) τ₁).1 / (deriv (T.comp κ₁) τ₁).2.2 ≠
      (deriv (T.comp κ₂) τ₂).1 / (deriv (T.comp κ₂) τ₂).2.2) :
    ∀ᶠ r in 𝓝 τ₁, r ∈ familyDomain (a := a) (c := c) κ₁ ∧ x' < (T.comp κ₁ r).1 ∧
      (T.comp κ₁ r).1 < x'' ∧ ∃ j ∈ T.levelJets x' x'' (T.comp κ₁ r).2.2,
        (0 < ((deriv (T.comp κ₁) τ₁).1 / (deriv (T.comp κ₁) τ₁).2.2 -
            (deriv (T.comp κ₂) τ₂).1 / (deriv (T.comp κ₂) τ₂).2.2) * ((T.comp κ₁ r).2.2 - z₀) →
          j.1.1 < (T.comp κ₁ r).1) ∧
        (((deriv (T.comp κ₁) τ₁).1 / (deriv (T.comp κ₁) τ₁).2.2 -
            (deriv (T.comp κ₂) τ₂).1 / (deriv (T.comp κ₂) τ₂).2.2) * ((T.comp κ₁ r).2.2 - z₀) < 0 →
          (T.comp κ₁ r).1 < j.1.1) := by
  have hX₁ : (T.comp κ₁ τ₁).1 = x := by
    have := congrArg Prod.fst hq₁
    exact this
  have hZ₁ : (T.comp κ₁ τ₁).2.2 = z₀ := by
    have := congrArg Prod.snd hq₁
    exact this
  have hX₂ : (T.comp κ₂ τ₂).1 = x := by
    have := congrArg Prod.fst hq₂
    exact this
  have hZ₂ : (T.comp κ₂ τ₂).2.2 = z₀ := by
    have := congrArg Prod.snd hq₂
    exact this
  have hwin : ∀ (κ : Fin a ⊕ Fin c) (τ : ℝ), (T.comp κ τ).1 = x →
      ∀ᶠ r in 𝓝 τ, x' < (T.comp κ r).1 ∧ (T.comp κ r).1 < x'' := by
    intro κ τ hκ
    have hc : Tendsto (fun r => (T.comp κ r).1) (𝓝 τ) (𝓝 x) := by
      rw [← hκ]
      exact ((T.comp_contDiff κ).continuous.fst).tendsto τ
    exact hc.eventually (Ioo_mem_nhds h'x hx'')
  have hU : familyDomain (a := a) (c := c) κ₂ ∩
      {r' | x' < (T.comp κ₂ r').1 ∧ (T.comp κ₂ r').1 < x''} ∈ 𝓝 τ₂ :=
    inter_mem (T.familyDomain_mem_nhds hτ₂ (by rw [hZ₂]; exact hz.1) (by rw [hZ₂]; exact hz.2))
      (hwin κ₂ τ₂ hX₂)
  have key := eventually_exists_eq_and_lt (T.hasDerivAt_comp_fst κ₁ τ₁)
    (T.hasStrictDerivAt_comp_height κ₁ τ₁).hasDerivAt (T.hasDerivAt_comp_fst κ₂ τ₂)
    (T.hasStrictDerivAt_comp_height κ₂ τ₂) hv₁ hv₂ (hX₁.trans hX₂.symm) (hZ₁.trans hZ₂.symm)
    hne hU
  filter_upwards [T.familyDomain_mem_nhds hτ₁ (by rw [hZ₁]; exact hz.1)
    (by rw [hZ₁]; exact hz.2), hwin κ₁ τ₁ hX₁, key] with r hr1 hr2 hr3
  obtain ⟨r', ⟨hr'd, hr'x⟩, hr'Z, hpos, hneg⟩ := hr3
  rw [hZ₁] at hpos hneg
  exact ⟨hr1, hr2.1, hr2.2, (T.comp κ₂ r', deriv (T.comp κ₂) r'),
    ⟨T.comp_mem_jets κ₂ hr'd, hr'Z, hr'x.1, hr'x.2⟩, hpos, hneg⟩

/-- **Marks on the branches of a crossing.** Let a level strictly between the faces of the box
carry one crossing of kind `(p, s, t)`, between the sign words `L` and `R`. The two branches of
the crossing are parametrised near it, and a mark on the first branch, near the crossing, reads
between `L` and `t :: R` below the crossing and between `L ++ [t]` and `R` above it; a mark on
the second branch reads between `L ++ [s]` and `R` below and between `L` and `s :: R` above. -/
theorem IsLayerAt.exists_eventually_isMarkAt_cross {T : TangleB a c} {x₀ x₁ z₀ : ℝ}
    {L R : List Bool} {p s t : Bool} (h : T.IsLayerAt x₀ x₁ z₀ ⟨L, .box (p, s, t), R⟩)
    (hz : 0 < z₀ ∧ z₀ < T.height) :
    ∃ (κ κ' : Fin a ⊕ Fin c) (τ τ' : ℝ), τ ∈ familyDomain (a := a) (c := c) κ ∧
      τ' ∈ familyDomain (a := a) (c := c) κ' ∧ (T.comp κ τ).2.2 = z₀ ∧
      proj (T.comp κ τ) = proj (T.comp κ' τ') ∧ T.comp κ τ ≠ T.comp κ' τ' ∧
      (∀ n : ℤ, ∀ᶠ r in 𝓝[≠] τ,
        ((T.comp κ r).2.2 < z₀ →
          T.IsMarkAt x₀ x₁ (T.comp κ r).2.2 ⟨κ, r, n⟩ (twistSlabs n s L (t :: R))) ∧
        (z₀ < (T.comp κ r).2.2 →
          T.IsMarkAt x₀ x₁ (T.comp κ r).2.2 ⟨κ, r, n⟩ (twistSlabs n s (L ++ [t]) R))) ∧
      ∀ n : ℤ, ∀ᶠ r in 𝓝[≠] τ',
        ((T.comp κ' r).2.2 < z₀ →
          T.IsMarkAt x₀ x₁ (T.comp κ' r).2.2 ⟨κ', r, n⟩ (twistSlabs n t (L ++ [s]) R)) ∧
        (z₀ < (T.comp κ' r).2.2 →
          T.IsMarkAt x₀ x₁ (T.comp κ' r).2.2 ⟨κ', r, n⟩ (twistSlabs n t L (s :: R))) := by
  obtain ⟨x, x', x'', h0, h'x, hx'', h1, hnode, hW⟩ := h.exists_window hz
  obtain ⟨j, hj, j', hj', hjq, hj'q, hy, -, hv, hv', hslope, -, -, -⟩ :=
    (hnode : T.IsCross (x, z₀) p s t)
  obtain ⟨κ, τ, hτI, rfl⟩ := T.mem_jets_iff_comp.1 hj
  obtain ⟨κ', τ', hτ'I, rfl⟩ := T.mem_jets_iff_comp.1 hj'
  have hτ : τ ∈ familyDomain (a := a) (c := c) κ := by
    rcases κ with i | k
    exacts [hτI, mem_univ _]
  have hτ' : τ' ∈ familyDomain (a := a) (c := c) κ' := by
    rcases κ' with i | k
    exacts [hτ'I, mem_univ _]
  have hZ : (T.comp κ τ).2.2 = z₀ := by
    have := congrArg Prod.snd hjq
    exact this
  have hZ' : (T.comp κ' τ').2.2 = z₀ := by
    have := congrArg Prod.snd hj'q
    exact this
  have hZc : ∀ (κ : Fin a ⊕ Fin c) (τ : ℝ), (T.comp κ τ).2.2 = z₀ →
      Tendsto (fun r => (T.comp κ r).2.2) (𝓝 τ) (𝓝 z₀) := by
    intro κ τ hκ
    rw [← hκ]
    exact (T.contDiff_comp_height κ).continuous.tendsto τ
  refine ⟨κ, κ', τ, τ', hτ, hτ', hZ, hjq.trans hj'q.symm,
    fun heq => hy (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) heq), fun n => ?_, fun n => ?_⟩
  · refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [(hZc κ τ hZ).eventually hW, eventually_exists_mem_levelJets h'x hx'' hz hτ
      hτ' hjq hj'q hv hv' hslope.ne'] with r hr1 hr2
    obtain ⟨hr2, hr3, hr4, j, hj, hpos, hneg⟩ := hr2
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · exact (isMarkAt_of_pair h0 h1 hr1.1 hr1.2.1 (hr1.2.2.1 hlt) ⟨κ, r, n⟩ hr2 rfl hr3 hr4
        hj).1 (hneg (mul_neg_of_pos_of_neg (sub_pos.2 hslope) (sub_neg.2 hlt)))
    · exact (isMarkAt_of_pair h0 h1 hr1.1 hr1.2.1 (hr1.2.2.2 hlt) ⟨κ, r, n⟩ hr2 rfl hr3 hr4
        hj).2 (hpos (mul_pos (sub_pos.2 hslope) (sub_pos.2 hlt)))
  · refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [(hZc κ' τ' hZ').eventually hW, eventually_exists_mem_levelJets h'x hx'' hz
      hτ' hτ hj'q hjq hv' hv hslope.ne] with r hr1 hr2
    obtain ⟨hr2, hr3, hr4, j, hj, hpos, hneg⟩ := hr2
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · exact (isMarkAt_of_pair h0 h1 hr1.1 hr1.2.1 (hr1.2.2.1 hlt) ⟨κ', r, n⟩ hr2 rfl hr3 hr4
        hj).2 (hpos (mul_pos_of_neg_of_neg (sub_neg.2 hslope) (sub_neg.2 hlt)))
    · exact (isMarkAt_of_pair h0 h1 hr1.1 hr1.2.1 (hr1.2.2.2 hlt) ⟨κ', r, n⟩ hr2 rfl hr3 hr4
        hj).1 (hneg (mul_neg_of_neg_of_pos (sub_neg.2 hslope) (sub_pos.2 hlt)))

/-! ### The legs of a cap and of a cup -/

/-- The points of a component near a turning point of the diagram in a window: they lie in the
window, and their levels are near the level of the turning point. -/
private theorem eventually_turn {T : TangleB a c} {x' x x'' z₀ : ℝ} (h'x : x' < x) (hx'' : x < x'')
    (hz : 0 < z₀ ∧ z₀ < T.height) {κ : Fin a ⊕ Fin c} {τ : ℝ}
    (hτ : τ ∈ familyDomain (a := a) (c := c) κ) (hq : proj (T.comp κ τ) = (x, z₀))
    {P : ℝ → Prop} (hP : ∀ᶠ z in 𝓝 z₀, P z) :
    ∀ᶠ r in 𝓝 τ, r ∈ familyDomain (a := a) (c := c) κ ∧ x' < (T.comp κ r).1 ∧
      (T.comp κ r).1 < x'' ∧ P (T.comp κ r).2.2 := by
  have hX : (T.comp κ τ).1 = x := by
    have := congrArg Prod.fst hq
    exact this
  have hZ : (T.comp κ τ).2.2 = z₀ := by
    have := congrArg Prod.snd hq
    exact this
  have hXc : Tendsto (fun r => (T.comp κ r).1) (𝓝 τ) (𝓝 x) := by
    rw [← hX]
    exact ((T.comp_contDiff κ).continuous.fst).tendsto τ
  have hZc : Tendsto (fun r => (T.comp κ r).2.2) (𝓝 τ) (𝓝 z₀) := by
    rw [← hZ]
    exact (T.contDiff_comp_height κ).continuous.tendsto τ
  filter_upwards [T.familyDomain_mem_nhds hτ (by rw [hZ]; exact hz.1) (by rw [hZ]; exact hz.2),
    hXc.eventually (Ioo_mem_nhds h'x hx''), hZc.eventually hP] with r hr1 hr2 hr3
  exact ⟨hr1, hr2.1, hr2.2, hr3⟩

/-- The second derivative of the height along a component of a tangle, as the derivative of
the vertical velocity. -/
private theorem iteratedDeriv_two_comp_height (T : TangleB a c) (κ : Fin a ⊕ Fin c) (t : ℝ) :
    iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t =
      deriv (deriv fun τ => (T.comp κ τ).2.2) t := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- **Marks on the legs of a cap.** Let a level strictly between the faces of the box carry one
cap of sign `s`, between the sign words `L` and `R`. Near the top of the cap, a mark on the left
leg reads on a strand of sign `!s` between `L` and `s :: R`, a mark on the right leg on a strand
of sign `s` between `L ++ [!s]` and `R`; the mark is on the left leg before the top exactly
when `s` holds. -/
theorem IsLayerAt.exists_eventually_isMarkAt_cap {T : TangleB a c} {x₀ x₁ z₀ : ℝ}
    {L R : List Bool} {s : Bool} (h : T.IsLayerAt x₀ x₁ z₀ ⟨L, .cap s, R⟩)
    (hz : 0 < z₀ ∧ z₀ < T.height) :
    ∃ (κ : Fin a ⊕ Fin c) (τ : ℝ), τ ∈ familyDomain (a := a) (c := c) κ ∧
      (T.comp κ τ).2.2 = z₀ ∧ (deriv (T.comp κ) τ).2.2 = 0 ∧ ∀ n : ℤ,
      (∀ᶠ r in 𝓝[<] τ, T.IsMarkAt x₀ x₁ (T.comp κ r).2.2 ⟨κ, r, n⟩
        (if s then twistSlabs n (!s) L (s :: R) else twistSlabs n s (L ++ [!s]) R)) ∧
      ∀ᶠ r in 𝓝[>] τ, T.IsMarkAt x₀ x₁ (T.comp κ r).2.2 ⟨κ, r, n⟩
        (if s then twistSlabs n s (L ++ [!s]) R else twistSlabs n (!s) L (s :: R)) := by
  obtain ⟨x, x', x'', h0, h'x, hx'', h1, hnode, hW⟩ := h.exists_window hz
  obtain ⟨κ, τ, hτ, hq, hcrit, hsec, -, -, -⟩ := (hnode : T.IsTurn (x, z₀) true s)
  have hZ : (T.comp κ τ).2.2 = z₀ := by
    have := congrArg Prod.snd hq
    exact this
  refine ⟨κ, τ, hτ, hZ, hcrit, fun n => ?_⟩
  have hh := T.contDiff_comp_height κ
  have hA := MorseReparam.eventually_of_deriv_deriv_neg (h := fun r => (T.comp κ r).2.2)
    (hh.differentiable (by simp))
    ((contDiff_infty_iff_deriv.1 hh).2.differentiable (by simp) τ)
    (by rw [T.deriv_comp_height]; exact hcrit)
    (by rw [← T.iteratedDeriv_two_comp_height]; simpa using hsec)
  have hev := eventually_turn h'x hx'' hz hτ hq hW
  constructor
  · filter_upwards [nhdsWithin_le_nhds hev, hA.1] with r hr1 hr2
    obtain ⟨hr1, hr3, hr4, hr5⟩ := hr1
    rw [T.deriv_comp_height, hZ] at hr2
    have hE := isMarkAt_of_pair_of_ne (u := !s) (v := s) (by cases s <;> simp) h0 h1 hr5.1
      hr5.2.1 (hr5.2.2.1 hr2.2) ⟨κ, r, n⟩ hr1 rfl hr3 hr4
    have hσ : decide ((deriv (T.comp κ) r).2.2 < 0) = false :=
      decide_eq_false (not_lt.2 hr2.1.le)
    cases s
    · simpa using hE.2 hσ
    · simpa using hE.1 hσ
  · filter_upwards [nhdsWithin_le_nhds hev, hA.2] with r hr1 hr2
    obtain ⟨hr1, hr3, hr4, hr5⟩ := hr1
    rw [T.deriv_comp_height, hZ] at hr2
    have hE := isMarkAt_of_pair_of_ne (u := !s) (v := s) (by cases s <;> simp) h0 h1 hr5.1
      hr5.2.1 (hr5.2.2.1 hr2.2) ⟨κ, r, n⟩ hr1 rfl hr3 hr4
    have hσ : decide ((deriv (T.comp κ) r).2.2 < 0) = true := decide_eq_true hr2.1
    cases s
    · simpa using hE.1 hσ
    · simpa using hE.2 hσ

/-- **Marks on the legs of a cup.** Let a level strictly between the faces of the box carry one
cup of sign `s`, between the sign words `L` and `R`. Near the bottom of the cup, a mark on the
left leg reads on a strand of sign `s` between `L` and `!s :: R`, a mark on the right leg on a
strand of sign `!s` between `L ++ [s]` and `R`; the mark is on the left leg before the bottom
exactly when `s` holds. -/
theorem IsLayerAt.exists_eventually_isMarkAt_cup {T : TangleB a c} {x₀ x₁ z₀ : ℝ}
    {L R : List Bool} {s : Bool} (h : T.IsLayerAt x₀ x₁ z₀ ⟨L, .cup s, R⟩)
    (hz : 0 < z₀ ∧ z₀ < T.height) :
    ∃ (κ : Fin a ⊕ Fin c) (τ : ℝ), τ ∈ familyDomain (a := a) (c := c) κ ∧
      (T.comp κ τ).2.2 = z₀ ∧ (deriv (T.comp κ) τ).2.2 = 0 ∧ ∀ n : ℤ,
      (∀ᶠ r in 𝓝[<] τ, T.IsMarkAt x₀ x₁ (T.comp κ r).2.2 ⟨κ, r, n⟩
        (if s then twistSlabs n s L ((!s) :: R) else twistSlabs n (!s) (L ++ [s]) R)) ∧
      ∀ᶠ r in 𝓝[>] τ, T.IsMarkAt x₀ x₁ (T.comp κ r).2.2 ⟨κ, r, n⟩
        (if s then twistSlabs n (!s) (L ++ [s]) R else twistSlabs n s L ((!s) :: R)) := by
  obtain ⟨x, x', x'', h0, h'x, hx'', h1, hnode, hW⟩ := h.exists_window hz
  obtain ⟨κ, τ, hτ, hq, hcrit, hsec, -, -, -⟩ := (hnode : T.IsTurn (x, z₀) false s)
  have hZ : (T.comp κ τ).2.2 = z₀ := by
    have := congrArg Prod.snd hq
    exact this
  refine ⟨κ, τ, hτ, hZ, hcrit, fun n => ?_⟩
  have hh := T.contDiff_comp_height κ
  have hA := MorseReparam.eventually_of_deriv_deriv_pos (h := fun r => (T.comp κ r).2.2)
    (hh.differentiable (by simp))
    ((contDiff_infty_iff_deriv.1 hh).2.differentiable (by simp) τ)
    (by rw [T.deriv_comp_height]; exact hcrit)
    (by rw [← T.iteratedDeriv_two_comp_height]; simpa using hsec)
  have hev := eventually_turn h'x hx'' hz hτ hq hW
  constructor
  · filter_upwards [nhdsWithin_le_nhds hev, hA.1] with r hr1 hr2
    obtain ⟨hr1, hr3, hr4, hr5⟩ := hr1
    rw [T.deriv_comp_height, hZ] at hr2
    have hE := isMarkAt_of_pair_of_ne (u := s) (v := !s) (by cases s <;> simp) h0 h1 hr5.1
      hr5.2.1 (hr5.2.2.2 hr2.2) ⟨κ, r, n⟩ hr1 rfl hr3 hr4
    have hσ : decide ((deriv (T.comp κ) r).2.2 < 0) = true := decide_eq_true hr2.1
    cases s
    · simpa using hE.2 hσ
    · simpa using hE.1 hσ
  · filter_upwards [nhdsWithin_le_nhds hev, hA.2] with r hr1 hr2
    obtain ⟨hr1, hr3, hr4, hr5⟩ := hr1
    rw [T.deriv_comp_height, hZ] at hr2
    have hE := isMarkAt_of_pair_of_ne (u := s) (v := !s) (by cases s <;> simp) h0 h1 hr5.1
      hr5.2.1 (hr5.2.2.2 hr2.2) ⟨κ, r, n⟩ hr1 rfl hr3 hr4
    have hσ : decide ((deriv (T.comp κ) r).2.2 < 0) = false :=
      decide_eq_false (not_lt.2 hr2.1.le)
    cases s
    · simpa using hE.1 hσ
    · simpa using hE.2 hσ

end TangleB
