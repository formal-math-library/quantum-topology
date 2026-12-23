/-
The class of a framed tangle of vertical strands and one more strand that passes a block of
them, all in front of it or all behind it.
-/
import Canon.Lemmas.Tangle.GraphBraid.Mover
import Canon.Lemmas.Tangle.GraphBraid.Family
import Canon.Lemmas.Tangle.GraphBraid.Ramp
import Canon.Lemmas.Tangle.GraphBraid.Circles
import Canon.Lemmas.Tangle.Ribbon.StrandPass
import Canon.Lemmas.Tangle.Ribbon.WordClassBlackboard
import Canon.Lemmas.Tangle.FramedReverse

/-!
# One strand passing a block of vertical strands

A framed tangle with the blackboard framing consists of vertical strands and of one more strand,
a graph over the height, that starts on the left of a block of the vertical strands and ends on
its right, or the other way round, and is in front of every vertical strand it passes, or behind
every one of them. Whatever the path of the moving strand, the class of the tangle is the class
of the word of crossings of the moving strand with the strands of the block
(`TangleB.FramedHom.Stacking.isClassOf_strandPass`,
`TangleB.FramedHom.Stacking.isClassOf_blockPass`).

The tangle is deformed, by an isotopy of braids with the same order of depths, into one whose
moving strand runs at constant speed from its foot to its head, in front of or behind the plane
of the vertical strands, and the word of that tangle is read off.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

/-- Numbers strictly between `0` and `1` attached to the members of a finite list keep a common
distance from `0` and `1`. -/
theorem exists_unit_margin {α : Type*} (τ : α → ℝ) (B : List α) (h : ∀ a ∈ B, 0 < τ a ∧ τ a < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ a ∈ B, δ ≤ τ a ∧ τ a ≤ 1 - δ := by
  induction B with
  | nil => exact ⟨1 / 2, by norm_num, le_rfl, fun a ha => absurd ha List.not_mem_nil⟩
  | cons b B ih =>
    obtain ⟨δ, h0, h1, h2⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hb := h b List.mem_cons_self
    refine ⟨min δ (min (τ b) (1 - τ b)), lt_min h0 (lt_min hb.1 (by linarith [hb.2])),
      (min_le_left _ _).trans h1, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · have e1 : min δ (min (τ a) (1 - τ a)) ≤ τ a := (min_le_right _ _).trans (min_le_left _ _)
      have e2 : min δ (min (τ a) (1 - τ a)) ≤ 1 - τ a :=
        (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨e1, by linarith⟩
    · have e1 : min δ (min (τ b) (1 - τ b)) ≤ δ := min_le_left _ _
      exact ⟨e1.trans (h2 a ha).1, by linarith [(h2 a ha).2]⟩

/-- Splitting a list of strands at an abscissa: the strands on its left and those on its
right. -/
theorem filter_lt_append {L M : List (ℝ × Bool)} {x : ℝ} (hL : ∀ a ∈ L, a.1 < x)
    (hM : ∀ a ∈ M, x < a.1) :
    (L ++ M).filter (fun a => decide (a.1 < x)) = L ∧
      (L ++ M).filter (fun a => decide (x < a.1)) = M := by
  constructor
  · rw [List.filter_append, List.filter_eq_self.2 fun a ha => by simpa using hL a ha,
      List.filter_eq_nil_iff.2 fun a ha => by simpa using (hM a ha).le, List.append_nil]
  · rw [List.filter_append, List.filter_eq_nil_iff.2 fun a ha => by simpa using (hL a ha).le,
      List.filter_eq_self.2 fun a ha => by simpa using hM a ha, List.nil_append]

namespace IsMover

variable {W H : ℝ} {c : List (ℝ × Bool)}

section Nice

variable {p e σ δ : ℝ}

/-- The moving strand that runs at constant speed from the abscissa `p` to the abscissa `e`
stands over a vertical strand only at one height, where it runs at constant speed and at the
depth `σ`. -/
theorem rampPath_fst_eq (hH : 0 < H) (hpe : e ≠ p) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {a : ℝ × Bool}
    (hτ : (a.1 - p) / (e - p) < 0 ∨ 1 < (a.1 - p) / (e - p) ∨
      (a.1 - p) / (e - p) ∈ Icc δ (1 - δ))
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) H) (hx : (Curve.rampPath p e σ δ H z).1 = a.1) :
    (a.1 - p) / (e - p) ∈ Icc δ (1 - δ) ∧ z = H * ((a.1 - p) / (e - p)) := by
  have hne : e - p ≠ 0 := sub_ne_zero.2 hpe
  have ha : a.1 = p + (e - p) * ((a.1 - p) / (e - p)) := by field_simp; ring
  obtain ⟨r, hr, hxr⟩ := Curve.rampPath_fst_mem (p := p) (e := e) (σ := σ) (δ := δ) hH hz
  have hrτ : r = (a.1 - p) / (e - p) := by
    have h1 : (e - p) * r = (e - p) * ((a.1 - p) / (e - p)) := by
      rw [hx] at hxr
      linarith
    exact mul_left_cancel₀ hne h1
  have hmem : (a.1 - p) / (e - p) ∈ Icc δ (1 - δ) := by
    rcases hτ with h1 | h1 | h1
    · rw [← hrτ] at h1
      exact absurd hr.1 (not_le.2 h1)
    · rw [← hrτ] at h1
      exact absurd hr.2 (not_le.2 h1)
    · exact h1
  refine ⟨hmem, ?_⟩
  rw [ha] at hx
  exact (Curve.rampPath_fst_eq_iff hδ hδ' hH hpe hz hmem).1 hx

/-- Vertical strands and the strand that runs at constant speed from the abscissa `p` to the
abscissa `e`, at the depth `σ`, form a braid of graphs, when every vertical strand stands
outside the interval from `p` to `e` or well inside it. -/
theorem rampPath (hW : 0 < W) (hH : 0 < H) (hc : c.Pairwise fun a b => a.1 < b.1)
    (hcm : ∀ a ∈ c, 0 < a.1 ∧ a.1 < W) (hp : 0 < p ∧ p < W) (he : 0 < e ∧ e < W) (hpe : e ≠ p)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hσ : σ ≠ 0) (hσ' : |σ| < 1)
    (hτ : ∀ a ∈ c, (a.1 - p) / (e - p) < 0 ∨ 1 < (a.1 - p) / (e - p) ∨
      (a.1 - p) / (e - p) ∈ Icc δ (1 - δ)) :
    IsMover W H c (Curve.rampPath p e σ δ H) where
  width_pos := hW
  height_pos := hH
  sorted := hc
  strand_mem := hcm
  contDiff := Curve.rampPath_contDiff p e σ δ H
  mem := fun z hz => by
    obtain ⟨r, hr, hxr⟩ := Curve.rampPath_fst_mem (p := p) (e := e) (σ := σ) (δ := δ) hH hz
    have hy := abs_lt.1 ((Curve.abs_rampPath_snd_le p e σ δ H z).trans_lt hσ')
    refine ⟨?_, ?_, hy.1, hy.2⟩
    · rw [hxr]
      rcases le_total p e with h1 | h1
      · nlinarith [hr.1, hr.2, hp.1]
      · nlinarith [hr.1, hr.2, he.1]
    · rw [hxr]
      rcases le_total p e with h1 | h1
      · nlinarith [hr.1, hr.2, he.2]
      · nlinarith [hr.1, hr.2, hp.2]
  bot := by
    rw [Curve.rampPath_of_le hδ hδ' hH (by positivity)]
  top := by
    rw [Curve.rampPath_of_ge hδ hH (by nlinarith)]
  clear := fun z hz a ha hx => by
    obtain ⟨hmem, rfl⟩ := rampPath_fst_eq hH hpe hδ hδ' (hτ a ha) hz hx
    rw [Curve.rampPath_mul hδ hH hmem]
    exact hσ

end Nice

variable {q q' : ℝ → ℝ × ℝ}

/-- The word on the bottom line of a braid of vertical lines and one moving strand. -/
theorem botWord_tangle (h : IsMover W H c q) (s : Bool) (hclear : ∀ a ∈ c, (q 0).1 ≠ a.1) :
    (h.isGraphBraid.tangle (moverDirs c s)).botWord =
      (c.filter fun a => decide (a.1 < (q 0).1)).map Prod.snd ++
        s :: (c.filter fun a => decide ((q 0).1 < a.1)).map Prod.snd :=
  (IsLevelWord.eq_botWord (h.isLevelWord_tangle s ⟨le_rfl, h.height_pos.le⟩ hclear)).symm

/-- The word on the top line of a braid of vertical lines and one moving strand. -/
theorem topWord_tangle (h : IsMover W H c q) (s : Bool) (hclear : ∀ a ∈ c, (q H).1 ≠ a.1) :
    (h.isGraphBraid.tangle (moverDirs c s)).topWord =
      (c.filter fun a => decide (a.1 < (q H).1)).map Prod.snd ++
        s :: (c.filter fun a => decide ((q H).1 < a.1)).map Prod.snd :=
  (IsLevelWord.eq_topWord (h.isLevelWord_tangle s ⟨h.height_pos.le, le_rfl⟩ hclear)).symm

/-- The levels of the strands of a braid of vertical lines and one moving strand: the moving
strand lies in front of all the others, or behind all of them. -/
noncomputable def depthLevel (front : Bool) (n : ℕ) : Fin (n + 1) → ℝ :=
  Fin.cases (if front then -1 else 1) fun j => ((j : ℕ) + 1 : ℝ) / (2 * (n + 1))

theorem depthLevel_succ_mem (front : Bool) (n : ℕ) (j : Fin n) :
    0 < depthLevel front n j.succ ∧ depthLevel front n j.succ ≤ 1 / 2 := by
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hn : (0 : ℝ) < 2 * (n + 1) := by positivity
  show 0 < ((j : ℕ) + 1 : ℝ) / (2 * (n + 1)) ∧ ((j : ℕ) + 1 : ℝ) / (2 * (n + 1)) ≤ 1 / 2
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hn]
  linarith

theorem abs_depthLevel_le (front : Bool) (n : ℕ) (i : Fin (n + 1)) :
    |depthLevel front n i| ≤ 1 := by
  induction i using Fin.cases with
  | zero =>
    show |if front then (-1 : ℝ) else 1| ≤ 1
    cases front <;> simp
  | succ j =>
    have := depthLevel_succ_mem front n j
    rw [abs_le]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem depthLevel_injective (front : Bool) (n : ℕ) :
    Function.Injective (depthLevel front n) := by
  have h0 : ∀ j : Fin n, depthLevel front n 0 ≠ depthLevel front n j.succ := by
    intro j
    have := depthLevel_succ_mem front n j
    have e : depthLevel front n 0 = if front then -1 else 1 := rfl
    rw [e]
    cases front
    · simp only [Bool.false_eq_true, if_false]
      linarith [this.2]
    · simp only [if_true]
      linarith [this.1]
  intro i k hik
  induction i using Fin.cases with
  | zero =>
    induction k using Fin.cases with
    | zero => rfl
    | succ k => exact absurd hik (h0 k)
  | succ j =>
    induction k using Fin.cases with
    | zero => exact absurd hik.symm (h0 j)
    | succ k =>
      have hn : (0 : ℝ) < 2 * (n + 1) := by positivity
      have e : ((j : ℕ) + 1 : ℝ) / (2 * (n + 1)) = ((k : ℕ) + 1 : ℝ) / (2 * (n + 1)) := hik
      rw [div_left_inj' hn.ne'] at e
      have e' : (j : ℕ) = k := by exact_mod_cast (add_left_injective (1 : ℝ) e)
      rw [Fin.ext e']

/-- In a braid of vertical lines and one moving strand that is in front of every line it passes,
or behind every one of them, the strands are ordered in depth by their levels. -/
theorem depth_pos (h : IsMover W H c q) (front : Bool)
    (hf : ∀ z ∈ Icc (0 : ℝ) H, ∀ a ∈ c, (q z).1 = a.1 →
      if front then (q z).2 < 0 else 0 < (q z).2)
    (i k : Fin (c.length + 1)) (hik : i ≠ k) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) H)
    (hx : (moverStrands c q i z).1 = (moverStrands c q k z).1) :
    0 < (depthLevel front c.length i - depthLevel front c.length k) *
      ((moverStrands c q i z).2 - (moverStrands c q k z).2) := by
  have hz' : z ∈ Icc (0 : ℝ) H := Ioo_subset_Icc_self hz
  have e0 : depthLevel front c.length 0 = if front then -1 else 1 := rfl
  induction i using Fin.cases with
  | zero =>
    induction k using Fin.cases with
    | zero => exact absurd rfl hik
    | succ k =>
      have hk := depthLevel_succ_mem front c.length k
      have hy := hf z hz' _ (List.get_mem c k) hx
      rw [e0]
      simp only [moverStrands_zero, moverStrands_succ, sub_zero]
      cases front
      · simp only [Bool.false_eq_true, if_false] at hy ⊢
        exact mul_pos (by linarith [hk.2]) hy
      · simp only [if_true] at hy ⊢
        exact mul_pos_of_neg_of_neg (by linarith [hk.1]) hy
  | succ j =>
    induction k using Fin.cases with
    | zero =>
      have hj := depthLevel_succ_mem front c.length j
      have hy := hf z hz' _ (List.get_mem c j) hx.symm
      rw [e0]
      simp only [moverStrands_zero, moverStrands_succ, zero_sub]
      cases front
      · simp only [Bool.false_eq_true, if_false] at hy ⊢
        exact mul_pos_of_neg_of_neg (by linarith [hj.2]) (by linarith)
      · simp only [if_true] at hy ⊢
        exact mul_pos (by linarith [hj.1]) (by linarith)
    | succ k =>
      have e1 : (c.get j).1 = (c.get k).1 := hx
      exact absurd (by rw [h.get_injective e1]) hik

/-- **Moving strands with the same ends.** A framed tangle with the blackboard framing whose
image consists of vertical lines and of the graph of `q` is fixed-end isotopic to the braid of
the same vertical lines and of the graph of `q'`, with given directions, when `q` and `q'` have
the same ends, both moving strands are in front of every vertical line they pass, or both are
behind every one of them, and the two tangles have the same words on the bottom and top
lines. -/
theorem fixedEndIsotopic_of_carrier_eq (h : IsMover W H c q) (h' : IsMover W H c q')
    (hbot : q 0 = q' 0) (htop : q H = q' H) (front : Bool)
    (hf : ∀ z ∈ Icc (0 : ℝ) H, ∀ a ∈ c, (q z).1 = a.1 →
      if front then (q z).2 < 0 else 0 < (q z).2)
    (hf' : ∀ z ∈ Icc (0 : ℝ) H, ∀ a ∈ c, (q' z).1 = a.1 →
      if front then (q' z).2 < 0 else 0 < (q' z).2)
    (d : Fin (c.length + 1) → Bool) {X : FramedTangleB (c.length + 1) 0} (hX : X.IsBlackboard)
    (hw : X.width = W) (hh : X.height = H)
    (hcar : X.carrier = (h.isGraphBraid.tangle fun _ => false).carrier)
    (hb : X.botWord = (h'.isGraphBraid.tangle d).botWord)
    (ht : X.topWord = (h'.isGraphBraid.tangle d).topWord) :
    X.FixedEndIsotopic (FramedTangleB.graphBraid h'.isGraphBraid (isGraphFraming_zero H) d) := by
  have hiso := FramedTangleB.fixedEndIsotopic_graphBraid_of_depths h.isGraphBraid
    h'.isGraphBraid (fun i => by
      induction i using Fin.cases with
      | zero => exact hbot
      | succ j => rfl) (fun i => by
      induction i using Fin.cases with
      | zero => exact htop
      | succ j => rfl) (depthLevel front c.length) (abs_depthLevel_le front c.length)
    (depthLevel_injective front c.length) (fun i k hik z hz hx => h.depth_pos front hf i k hik hz hx)
    (fun i k hik z hz hx => h'.depth_pos front hf' i k hik hz hx)
  refine hiso.transfer hw.symm hh.symm ?_ rfl rfl ?_ hb ht
  · exact FramedTangleB.pairs_eq_of_isBlackboard_of_carrier_eq
      (FramedTangleB.graphBraid_isBlackboard _ _) hX hcar.symm
  · exact FramedTangleB.pairs_eq_of_isBlackboard_of_carrier_eq
      (FramedTangleB.graphBraid_isBlackboard _ _) (FramedTangleB.graphBraid_isBlackboard _ _)
      (h'.isGraphBraid.carrier_tangle_eq _ _)

end IsMover

namespace FramedHom.Stacking

open RibbonCat

variable (G : Stacking)

/-- **A standard strand passing a block from left to right.** Over given vertical strands, of
which those of `B` stand between the abscissas `p < e`, those of `L` on the left of `p` and
those of `R` on the right of `e`, there is a moving strand from `p` to `e`, in front of the
strands of `B` or behind them, whose braid has the class of the word of its crossings with the
strands of `B`. -/
theorem exists_isMover_strandPass {W H : ℝ} (hW : 0 < W) (hH : 0 < H) {L B R c : List (ℝ × Bool)}
    (hcdef : c = L ++ B ++ R) (hc : c.Pairwise fun a b => a.1 < b.1)
    (hcm : ∀ a ∈ c, 0 < a.1 ∧ a.1 < W) {p e : ℝ} (hp : 0 < p ∧ p < W)
    (he : 0 < e ∧ e < W) (hpe : p < e) (hL : ∀ a ∈ L, a.1 < p)
    (hB : ∀ a ∈ B, p < a.1 ∧ a.1 < e) (hR : ∀ a ∈ R, e < a.1) (front s : Bool) :
    ∃ (q' : ℝ → ℝ × ℝ) (h' : IsMover W H c q'), q' 0 = (p, 0) ∧ q' H = (e, 0) ∧
      (∀ z ∈ Icc (0 : ℝ) H, ∀ a ∈ c, (q' z).1 = a.1 →
        if front then (q' z).2 < 0 else 0 < (q' z).2) ∧
      (G.wordClass (strandPass front s (L.map Prod.snd) (B.map Prod.snd) (R.map Prod.snd))
        (isPath_strandPass front s _ _ _)).IsClassOf
        (FramedTangleB.graphBraid h'.isGraphBraid (isGraphFraming_zero H)
          (moverDirs c s)) := by
  have hep : 0 < e - p := sub_pos.2 hpe
  obtain ⟨δ, hδ, hδ', hm⟩ := exists_unit_margin (fun a : ℝ × Bool => (a.1 - p) / (e - p)) B
    fun a ha => ⟨div_pos (sub_pos.2 (hB a ha).1) hep,
      (div_lt_one hep).2 (by linarith [(hB a ha).2])⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = if front then -1 / 2 else 1 / 2 := ⟨_, rfl⟩
  have hσ : σ ≠ 0 := by rw [hσdef]; cases front <;> norm_num
  have hσ' : |σ| < 1 := by rw [hσdef]; cases front <;> norm_num [abs_lt]
  have hσf : decide (σ < 0) = front := by rw [hσdef]; cases front <;> norm_num
  have hτ : ∀ a ∈ c, (a.1 - p) / (e - p) < 0 ∨ 1 < (a.1 - p) / (e - p) ∨
      (a.1 - p) / (e - p) ∈ Icc δ (1 - δ) := by
    intro a ha
    rw [hcdef, List.append_assoc, List.mem_append, List.mem_append] at ha
    rcases ha with ha | ha | ha
    · exact Or.inl (div_neg_of_neg_of_pos (by linarith [hL a ha]) hep)
    · exact Or.inr (Or.inr (hm a ha))
    · exact Or.inr (Or.inl ((one_lt_div hep).2 (by linarith [hR a ha])))
  have h' : IsMover W H c (Curve.rampPath p e σ δ H) :=
    IsMover.rampPath hW hH hc hcm hp he hpe.ne' hδ hδ' hσ hσ' hτ
  have h0 : Curve.rampPath p e σ δ H 0 = (p, 0) :=
    Curve.rampPath_of_le hδ hδ' hH (by positivity)
  have h1 : Curve.rampPath p e σ δ H H = (e, 0) := Curve.rampPath_of_ge hδ hH (by nlinarith)
  refine ⟨_, h', h0, h1, fun z hz a ha hx => ?_, ?_⟩
  · obtain ⟨hmem, rfl⟩ := IsMover.rampPath_fst_eq hH hpe.ne' hδ hδ' (hτ a ha) hz hx
    rw [Curve.rampPath_mul hδ hH hmem, hσdef]
    cases front <;> norm_num
  -- the crossings
  obtain ⟨mid, hmid⟩ : ∃ mid : ℝ × Bool → Bool, mid = fun a => decide (p < a.1 ∧ a.1 < e) :=
    ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : List (Fin c.length),
      K = (List.finRange c.length).filter fun j => mid (c.get j) := ⟨_, rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z : Fin c.length → ℝ,
      Z = fun j => H * (((c.get j).1 - p) / (e - p)) := ⟨_, rfl⟩
  have hKmem : ∀ j, j ∈ K ↔ p < (c.get j).1 ∧ (c.get j).1 < e := by
    intro j
    rw [hKdef, List.mem_filter, hmid]
    simp [List.mem_finRange]
  have hKτ : ∀ j ∈ K, ((c.get j).1 - p) / (e - p) ∈ Icc δ (1 - δ) := by
    intro j hj
    have hj' := (hKmem j).1 hj
    rcases hτ _ (List.get_mem c j) with h2 | h2 | h2
    · exact absurd (div_pos (sub_pos.2 hj'.1) hep) (not_lt.2 h2.le)
    · exact absurd ((div_lt_one hep).2 (by linarith [hj'.2])) (not_lt.2 h2.le)
    · exact h2
  have hK : K.Pairwise fun j k => Z j < Z k := by
    rw [hKdef, hZdef]
    refine ((List.pairwise_lt_finRange c.length).filter _).imp fun {j k} hjk => ?_
    have := h'.get_lt_get hjk
    exact mul_lt_mul_of_pos_left ((div_lt_div_iff_of_pos_right hep).2 (by linarith)) hH
  have hZ : ∀ j ∈ K, 0 < Z j ∧ Z j < H ∧ (Curve.rampPath p e σ δ H (Z j)).1 = (c.get j).1 ∧
      0 < (deriv (Curve.rampPath p e σ δ H) (Z j)).1 := by
    intro j hj
    have hmem := hKτ j hj
    rw [hZdef]
    refine ⟨mul_pos hH (by linarith [hmem.1]), by nlinarith [hmem.2], ?_, ?_⟩
    · rw [Curve.rampPath_mul hδ hH hmem]
      show p + (e - p) * (((c.get j).1 - p) / (e - p)) = (c.get j).1
      field_simp
      ring
    · rw [Curve.deriv_rampPath_mul_fst hδ hH hmem]
      exact div_pos hep hH
  have hall : ∀ z ∈ Icc (0 : ℝ) H, ∀ j : Fin c.length,
      (Curve.rampPath p e σ δ H z).1 = (c.get j).1 → j ∈ K ∧ z = Z j := by
    intro z hz j hx
    obtain ⟨hmem, hzj⟩ := IsMover.rampPath_fst_eq hH hpe.ne' hδ hδ' (hτ _ (List.get_mem c j)) hz hx
    refine ⟨(hKmem j).2 ⟨?_, ?_⟩, by rw [hZdef]; exact hzj⟩
    · have h2 : 0 < ((c.get j).1 - p) / (e - p) := by linarith [hmem.1]
      have := (div_pos_iff_of_pos_right hep).1 h2
      linarith
    · have h2 : ((c.get j).1 - p) / (e - p) < 1 := by linarith [hmem.2]
      have := (div_lt_one hep).1 h2
      linarith
  have hM := h'.isMorseWord_tangle_right s K Z hK hZ hall
  -- the word
  have hfilter : c.filter mid = B := by
    rw [hcdef, hmid, List.filter_append, List.filter_append,
      List.filter_eq_nil_iff.2 fun a ha => by
        simp only [decide_eq_true_eq, not_and]
        exact fun h2 => absurd h2 (not_lt.2 (hL a ha).le),
      List.filter_eq_self.2 fun a ha => by simpa using hB a ha,
      List.filter_eq_nil_iff.2 fun a ha => by
        simp only [decide_eq_true_eq, not_and, not_lt]
        exact fun _ => (hR a ha).le]
    simp
  have hword : (K.map fun j => (⟨(c.filter fun a => decide (a.1 < (c.get j).1)).map Prod.snd,
        Gen.box (S := sig) (decide ((Curve.rampPath p e σ δ H (Z j)).2 < 0), s, (c.get j).2),
        (c.filter fun a => decide ((c.get j).1 < a.1)).map Prod.snd⟩ : Slab sig)) =
      strandPass front s (L.map Prod.snd) (B.map Prod.snd) (R.map Prod.snd) := by
    obtain ⟨F, hF⟩ : ∃ F : ℝ × Bool → Slab sig, F = fun b =>
        ⟨(c.filter fun a => decide (a.1 < b.1)).map Prod.snd, Gen.box (S := sig) (front, s, b.2),
          (c.filter fun a => decide (b.1 < a.1)).map Prod.snd⟩ := ⟨_, rfl⟩
    have e1 : (K.map fun j => (⟨(c.filter fun a => decide (a.1 < (c.get j).1)).map Prod.snd,
          Gen.box (S := sig) (decide ((Curve.rampPath p e σ δ H (Z j)).2 < 0), s, (c.get j).2),
          (c.filter fun a => decide ((c.get j).1 < a.1)).map Prod.snd⟩ : Slab sig)) =
        K.map fun j => F (c.get j) := by
      refine List.map_congr_left fun j hj => ?_
      have hy : (Curve.rampPath p e σ δ H (Z j)).2 = σ := by
        rw [hZdef]
        show (Curve.rampPath p e σ δ H (H * (((c.get j).1 - p) / (e - p)))).2 = σ
        rw [Curve.rampPath_mul hδ hH (hKτ j hj)]
      rw [hy, hσf, hF]
    rw [e1, hKdef, map_filter_finRange_get c mid F, hfilter, hF]
    subst hcdef
    exact map_eq_strandPass front s B L R hc
  rw [hword] at hM
  -- the ends
  have hclear0 : ∀ a ∈ c, (Curve.rampPath p e σ δ H 0).1 ≠ a.1 := by
    intro a ha
    rw [h0, hcdef, List.append_assoc, List.mem_append, List.mem_append] at *
    rcases ha with ha | ha | ha
    · exact (hL a ha).ne'
    · exact (hB a ha).1.ne
    · exact (hpe.trans (hR a ha)).ne
  have hbw : (h'.isGraphBraid.tangle (moverDirs c s)).botWord =
      L.map Prod.snd ++ s :: (B.map Prod.snd ++ R.map Prod.snd) := by
    rw [h'.botWord_tangle s hclear0, h0]
    have hsplit := filter_lt_append (L := L) (M := B ++ R) (x := p) hL fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact (hB a ha).1
      · exact hpe.trans (hR a ha)
    rw [hcdef, List.append_assoc, hsplit.1, hsplit.2, List.map_append]
  have hv : (h'.isGraphBraid.tangle (moverDirs c s)).HasVerticalEnds := by
    refine h'.isGraphBraid.hasVerticalEnds_tangle _ (ε := H * (δ / 3)) (by positivity)
      (fun i z hz => ?_) (fun i z hz => ?_)
    · induction i using Fin.cases with
      | zero =>
        show Curve.rampPath p e σ δ H z = Curve.rampPath p e σ δ H 0
        rw [h0, Curve.rampPath_of_le hδ hδ' hH hz.le]
      | succ j => rfl
    · induction i using Fin.cases with
      | zero =>
        show Curve.rampPath p e σ δ H z = Curve.rampPath p e σ δ H H
        rw [h1, Curve.rampPath_of_ge hδ hH (by nlinarith)]
      | succ j => rfl
  exact G.isClassOf_wordClass_of_botWord_eq _ _ (FramedTangleB.graphBraid_isBlackboard _ _) hv hM
    (isPath_strandPass front s _ _ _) hbw

/-- **A standard strand passing a block from right to left.** Over given vertical strands, of
which those of `B` stand between the abscissas `e < p`, those of `L` on the left of `e` and
those of `R` on the right of `p`, there is a moving strand from `p` to `e`, in front of the
strands of `B` or behind them, whose braid has the class of the word of its crossings with the
strands of `B`. -/
theorem exists_isMover_blockPass {W H : ℝ} (hW : 0 < W) (hH : 0 < H) {L B R c : List (ℝ × Bool)}
    (hcdef : c = L ++ B ++ R) (hc : c.Pairwise fun a b => a.1 < b.1)
    (hcm : ∀ a ∈ c, 0 < a.1 ∧ a.1 < W) {p e : ℝ} (hp : 0 < p ∧ p < W)
    (he : 0 < e ∧ e < W) (hpe : e < p) (hL : ∀ a ∈ L, a.1 < e)
    (hB : ∀ a ∈ B, e < a.1 ∧ a.1 < p) (hR : ∀ a ∈ R, p < a.1) (front s : Bool) :
    ∃ (q' : ℝ → ℝ × ℝ) (h' : IsMover W H c q'), q' 0 = (p, 0) ∧ q' H = (e, 0) ∧
      (∀ z ∈ Icc (0 : ℝ) H, ∀ a ∈ c, (q' z).1 = a.1 →
        if front then (q' z).2 < 0 else 0 < (q' z).2) ∧
      (G.wordClass (blockPass (!front) s (L.map Prod.snd) (B.map Prod.snd) (R.map Prod.snd))
        (isPath_blockPass (!front) s _ _ _)).IsClassOf
        (FramedTangleB.graphBraid h'.isGraphBraid (isGraphFraming_zero H)
          (moverDirs c s)) := by
  have hep : e - p < 0 := sub_neg.2 hpe
  have hne : e - p ≠ 0 := hep.ne
  obtain ⟨δ, hδ, hδ', hm⟩ := exists_unit_margin (fun a : ℝ × Bool => (a.1 - p) / (e - p)) B
    fun a ha => ⟨div_pos_of_neg_of_neg (by linarith [(hB a ha).2]) hep,
      (div_lt_one_of_neg hep).2 (by linarith [(hB a ha).1])⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = if front then -1 / 2 else 1 / 2 := ⟨_, rfl⟩
  have hσ : σ ≠ 0 := by rw [hσdef]; cases front <;> norm_num
  have hσ' : |σ| < 1 := by rw [hσdef]; cases front <;> norm_num [abs_lt]
  have hσf : decide (0 < σ) = !front := by rw [hσdef]; cases front <;> norm_num
  have hτ : ∀ a ∈ c, (a.1 - p) / (e - p) < 0 ∨ 1 < (a.1 - p) / (e - p) ∨
      (a.1 - p) / (e - p) ∈ Icc δ (1 - δ) := by
    intro a ha
    rw [hcdef, List.append_assoc, List.mem_append, List.mem_append] at ha
    rcases ha with ha | ha | ha
    · exact Or.inr (Or.inl ((one_lt_div_of_neg hep).2 (by linarith [hL a ha])))
    · exact Or.inr (Or.inr (hm a ha))
    · exact Or.inl (div_neg_of_pos_of_neg (by linarith [hR a ha]) hep)
  have h' : IsMover W H c (Curve.rampPath p e σ δ H) :=
    IsMover.rampPath hW hH hc hcm hp he hpe.ne hδ hδ' hσ hσ' hτ
  have h0 : Curve.rampPath p e σ δ H 0 = (p, 0) :=
    Curve.rampPath_of_le hδ hδ' hH (by positivity)
  have h1 : Curve.rampPath p e σ δ H H = (e, 0) := Curve.rampPath_of_ge hδ hH (by nlinarith)
  refine ⟨_, h', h0, h1, fun z hz a ha hx => ?_, ?_⟩
  · obtain ⟨hmem, rfl⟩ := IsMover.rampPath_fst_eq hH hpe.ne hδ hδ' (hτ a ha) hz hx
    rw [Curve.rampPath_mul hδ hH hmem, hσdef]
    cases front <;> norm_num
  -- the crossings
  obtain ⟨mid, hmid⟩ : ∃ mid : ℝ × Bool → Bool, mid = fun a => decide (e < a.1 ∧ a.1 < p) :=
    ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K : List (Fin c.length),
      K = ((List.finRange c.length).filter fun j => mid (c.get j)).reverse := ⟨_, rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z : Fin c.length → ℝ,
      Z = fun j => H * (((c.get j).1 - p) / (e - p)) := ⟨_, rfl⟩
  have hKmem : ∀ j, j ∈ K ↔ e < (c.get j).1 ∧ (c.get j).1 < p := by
    intro j
    rw [hKdef, List.mem_reverse, List.mem_filter, hmid]
    simp [List.mem_finRange]
  have hKτ : ∀ j ∈ K, ((c.get j).1 - p) / (e - p) ∈ Icc δ (1 - δ) := by
    intro j hj
    have hj' := (hKmem j).1 hj
    rcases hτ _ (List.get_mem c j) with h2 | h2 | h2
    · exact absurd (div_pos_of_neg_of_neg (by linarith [hj'.2]) hep) (not_lt.2 h2.le)
    · exact absurd ((div_lt_one_of_neg hep).2 (by linarith [hj'.1])) (not_lt.2 h2.le)
    · exact h2
  have hK : K.Pairwise fun j k => Z j < Z k := by
    rw [hKdef, hZdef, List.pairwise_reverse]
    refine ((List.pairwise_lt_finRange c.length).filter _).imp fun {j k} hjk => ?_
    have := h'.get_lt_get hjk
    exact mul_lt_mul_of_pos_left ((div_lt_div_right_of_neg hep).2 (by linarith)) hH
  have hZ : ∀ j ∈ K, 0 < Z j ∧ Z j < H ∧ (Curve.rampPath p e σ δ H (Z j)).1 = (c.get j).1 ∧
      (deriv (Curve.rampPath p e σ δ H) (Z j)).1 < 0 := by
    intro j hj
    have hmem := hKτ j hj
    rw [hZdef]
    refine ⟨mul_pos hH (by linarith [hmem.1]), by nlinarith [hmem.2], ?_, ?_⟩
    · rw [Curve.rampPath_mul hδ hH hmem]
      show p + (e - p) * (((c.get j).1 - p) / (e - p)) = (c.get j).1
      field_simp
      ring
    · rw [Curve.deriv_rampPath_mul_fst hδ hH hmem]
      exact div_neg_of_neg_of_pos hep hH
  have hall : ∀ z ∈ Icc (0 : ℝ) H, ∀ j : Fin c.length,
      (Curve.rampPath p e σ δ H z).1 = (c.get j).1 → j ∈ K ∧ z = Z j := by
    intro z hz j hx
    obtain ⟨hmem, hzj⟩ := IsMover.rampPath_fst_eq hH hpe.ne hδ hδ' (hτ _ (List.get_mem c j)) hz hx
    have ha : (c.get j).1 - p = (e - p) * (((c.get j).1 - p) / (e - p)) := by field_simp
    refine ⟨(hKmem j).2 ⟨?_, ?_⟩, by rw [hZdef]; exact hzj⟩
    · nlinarith [hmem.1, hmem.2]
    · nlinarith [hmem.1, hmem.2]
  have hM := h'.isMorseWord_tangle_left s K Z hK hZ hall
  -- the word
  have hfilter : c.filter mid = B := by
    rw [hcdef, hmid, List.filter_append, List.filter_append,
      List.filter_eq_nil_iff.2 fun a ha => by
        simp only [decide_eq_true_eq, not_and]
        exact fun h2 => absurd h2 (not_lt.2 (hL a ha).le),
      List.filter_eq_self.2 fun a ha => by simpa using hB a ha,
      List.filter_eq_nil_iff.2 fun a ha => by
        simp only [decide_eq_true_eq, not_and, not_lt]
        exact fun _ => (hR a ha).le]
    simp
  have hword : (K.map fun j => (⟨(c.filter fun a => decide (a.1 < (c.get j).1)).map Prod.snd,
        Gen.box (S := sig) (decide (0 < (Curve.rampPath p e σ δ H (Z j)).2), (c.get j).2, s),
        (c.filter fun a => decide ((c.get j).1 < a.1)).map Prod.snd⟩ : Slab sig)) =
      blockPass (!front) s (L.map Prod.snd) (B.map Prod.snd) (R.map Prod.snd) := by
    obtain ⟨F, hF⟩ : ∃ F : ℝ × Bool → Slab sig, F = fun b =>
        ⟨(c.filter fun a => decide (a.1 < b.1)).map Prod.snd,
          Gen.box (S := sig) (!front, b.2, s),
          (c.filter fun a => decide (b.1 < a.1)).map Prod.snd⟩ := ⟨_, rfl⟩
    have e1 : (K.map fun j => (⟨(c.filter fun a => decide (a.1 < (c.get j).1)).map Prod.snd,
          Gen.box (S := sig) (decide (0 < (Curve.rampPath p e σ δ H (Z j)).2), (c.get j).2, s),
          (c.filter fun a => decide ((c.get j).1 < a.1)).map Prod.snd⟩ : Slab sig)) =
        K.map fun j => F (c.get j) := by
      refine List.map_congr_left fun j hj => ?_
      have hy : (Curve.rampPath p e σ δ H (Z j)).2 = σ := by
        rw [hZdef]
        show (Curve.rampPath p e σ δ H (H * (((c.get j).1 - p) / (e - p)))).2 = σ
        rw [Curve.rampPath_mul hδ hH (hKτ j hj)]
      rw [hy, hσf, hF]
    rw [e1, hKdef, List.map_reverse, map_filter_finRange_get c mid F, hfilter, hF]
    subst hcdef
    exact reverse_map_eq_blockPass (!front) s B L R hc
  rw [hword] at hM
  -- the ends
  have hclear0 : ∀ a ∈ c, (Curve.rampPath p e σ δ H 0).1 ≠ a.1 := by
    intro a ha
    rw [h0, hcdef, List.append_assoc, List.mem_append, List.mem_append] at *
    rcases ha with ha | ha | ha
    · exact ((hL a ha).trans hpe).ne'
    · exact (hB a ha).2.ne'
    · exact (hR a ha).ne
  have hbw : (h'.isGraphBraid.tangle (moverDirs c s)).botWord =
      L.map Prod.snd ++ (B.map Prod.snd ++ s :: R.map Prod.snd) := by
    rw [h'.botWord_tangle s hclear0, h0]
    have hsplit := filter_lt_append (L := L ++ B) (M := R) (x := p) (fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact (hL a ha).trans hpe
      · exact (hB a ha).2) hR
    rw [hcdef, hsplit.1, hsplit.2, List.map_append, List.append_assoc]
  have hv : (h'.isGraphBraid.tangle (moverDirs c s)).HasVerticalEnds := by
    refine h'.isGraphBraid.hasVerticalEnds_tangle _ (ε := H * (δ / 3)) (by positivity)
      (fun i z hz => ?_) (fun i z hz => ?_)
    · induction i using Fin.cases with
      | zero =>
        show Curve.rampPath p e σ δ H z = Curve.rampPath p e σ δ H 0
        rw [h0, Curve.rampPath_of_le hδ hδ' hH hz.le]
      | succ j => rfl
    · induction i using Fin.cases with
      | zero =>
        show Curve.rampPath p e σ δ H z = Curve.rampPath p e σ δ H H
        rw [h1, Curve.rampPath_of_ge hδ hH (by nlinarith)]
      | succ j => rfl
  exact G.isClassOf_wordClass_of_botWord_eq _ _ (FramedTangleB.graphBraid_isBlackboard _ _) hv hM
    (isPath_blockPass (!front) s _ _ _) hbw

/-- The points of a tangle that consists of vertical lines and of the graph of a moving strand
lie on the strands of the braid of graphs. -/
theorem _root_.TangleB.exists_moverStrands_of_mem_carrier {H : ℝ} {c : List (ℝ × Bool)}
    {q : ℝ → ℝ × ℝ} {a k : ℕ} {T : TangleB a k}
    (hcar : ∀ P : ℝ × ℝ × ℝ, P ∈ T.carrier ↔ P.2.2 ∈ Icc (0 : ℝ) H ∧
      ((∃ a ∈ c, P.1 = a.1 ∧ P.2.1 = 0) ∨ (P.1 = (q P.2.2).1 ∧ P.2.1 = (q P.2.2).2))) :
    ∀ P ∈ T.carrier, P.2.2 ∈ Icc (0 : ℝ) H ∧ ∃ i, (P.1, P.2.1) = moverStrands c q i P.2.2 := by
  intro P hP
  obtain ⟨hz, ⟨b, hb, h1, h2⟩ | ⟨h1, h2⟩⟩ := (hcar P).1 hP
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hb
    exact ⟨hz, j.succ, Prod.ext h1 h2⟩
  · exact ⟨hz, 0, Prod.ext h1 h2⟩

/-- **The class of a strand passing a block from left to right.** A framed tangle `X` with the
blackboard framing consists of the vertical lines over the abscissas of `L`, `B` and `R` and of
the graph over the height of the plane curve `q`, which starts between the lines of `L` and
those of `B`, ends between the lines of `B` and those of `R`, and is in front of every vertical
line it passes (`front = true`), or behind every one of them (`front = false`). Then `X` is a
member of the class of the word in which a strand passes the strands of `B`, in front of them or
behind them; `s` and the second components of `L`, `B`, `R` are the signs of the strands on the
bottom line. -/
theorem isClassOf_strandPass {a k : ℕ} {X : FramedTangleB a k} (hX : X.IsBlackboard)
    {L B R : List (ℝ × Bool)} {q : ℝ → ℝ × ℝ}
    (hq : IsMover X.width X.height (L ++ B ++ R) q) (front s : Bool)
    (hcar : ∀ P : ℝ × ℝ × ℝ, P ∈ X.carrier ↔ P.2.2 ∈ Icc (0 : ℝ) X.height ∧
      ((∃ a ∈ L ++ B ++ R, P.1 = a.1 ∧ P.2.1 = 0) ∨
        (P.1 = (q P.2.2).1 ∧ P.2.1 = (q P.2.2).2)))
    (hfront : ∀ z ∈ Icc (0 : ℝ) X.height, ∀ a ∈ L ++ B ++ R, (q z).1 = a.1 →
      if front then (q z).2 < 0 else 0 < (q z).2)
    (hL : ∀ a ∈ L, a.1 < (q 0).1) (hB : ∀ a ∈ B, (q 0).1 < a.1 ∧ a.1 < (q X.height).1)
    (hR : ∀ a ∈ R, (q X.height).1 < a.1) (hpe : (q 0).1 < (q X.height).1)
    (hbot : X.botWord = L.map Prod.snd ++ s :: (B.map Prod.snd ++ R.map Prod.snd))
    (htop : X.topWord = L.map Prod.snd ++ (B.map Prod.snd ++ s :: R.map Prod.snd)) :
    (G.wordClass (strandPass front s (L.map Prod.snd) (B.map Prod.snd) (R.map Prod.snd))
      (isPath_strandPass front s _ _ _)).IsClassOf X := by
  obtain rfl : k = 0 := hq.isGraphBraid.eq_zero_of_carrier_subset
    (exists_moverStrands_of_mem_carrier hcar)
  obtain rfl : a = (L ++ B ++ R).length + 1 := by
    have h2 := X.toTangleB.length_topWord_add_length_botWord
    rw [show X.toTangleB.topWord = _ from htop, show X.toTangleB.botWord = _ from hbot] at h2
    simp only [List.length_append, List.length_cons, List.length_map] at h2 ⊢
    omega
  have h0m := hq.mem 0 ⟨le_rfl, hq.height_pos.le⟩
  have h1m := hq.mem X.height ⟨hq.height_pos.le, le_rfl⟩
  obtain ⟨q', h', h0, h1, hf', hcls⟩ := G.exists_isMover_strandPass hq.width_pos hq.height_pos
    rfl hq.sorted hq.strand_mem ⟨h0m.1, h0m.2.1⟩ ⟨h1m.1, h1m.2.1⟩ hpe hL hB hR front s
  have hiso := hq.fixedEndIsotopic_of_carrier_eq h' (Prod.ext (by rw [h0]) (by rw [h0, hq.bot]))
    (Prod.ext (by rw [h1]) (by rw [h1, hq.top])) front hfront hf' (moverDirs (L ++ B ++ R) s) hX
    rfl rfl (Set.ext fun P => (hcar P).trans (hq.mem_carrier_tangle _).symm)
    (hbot.trans hcls.1.1.symm) (htop.trans hcls.1.2.symm)
  exact hcls.of_freeEndIsotopic hiso.symm.isotopic.freeEndIsotopic

/-- **The class of a strand passing a block from right to left.** A framed tangle `X` with the
blackboard framing consists of the vertical lines over the abscissas of `L`, `B` and `R` and of
the graph over the height of the plane curve `q`, which starts between the lines of `B` and
those of `R`, ends between the lines of `L` and those of `B`, and is in front of every vertical
line it passes (`front = true`), or behind every one of them (`front = false`). Then `X` is a
member of the class of the word in which the strands of `B` pass the strand, behind it or in
front of it; `s` and the second components of `L`, `B`, `R` are the signs of the strands on the
bottom line. For `front = false` this is the word of the braiding of `B` with the strand. -/
theorem isClassOf_blockPass {a k : ℕ} {X : FramedTangleB a k} (hX : X.IsBlackboard)
    {L B R : List (ℝ × Bool)} {q : ℝ → ℝ × ℝ}
    (hq : IsMover X.width X.height (L ++ B ++ R) q) (front s : Bool)
    (hcar : ∀ P : ℝ × ℝ × ℝ, P ∈ X.carrier ↔ P.2.2 ∈ Icc (0 : ℝ) X.height ∧
      ((∃ a ∈ L ++ B ++ R, P.1 = a.1 ∧ P.2.1 = 0) ∨
        (P.1 = (q P.2.2).1 ∧ P.2.1 = (q P.2.2).2)))
    (hfront : ∀ z ∈ Icc (0 : ℝ) X.height, ∀ a ∈ L ++ B ++ R, (q z).1 = a.1 →
      if front then (q z).2 < 0 else 0 < (q z).2)
    (hL : ∀ a ∈ L, a.1 < (q X.height).1) (hB : ∀ a ∈ B, (q X.height).1 < a.1 ∧ a.1 < (q 0).1)
    (hR : ∀ a ∈ R, (q 0).1 < a.1) (hpe : (q X.height).1 < (q 0).1)
    (hbot : X.botWord = L.map Prod.snd ++ (B.map Prod.snd ++ s :: R.map Prod.snd))
    (htop : X.topWord = L.map Prod.snd ++ s :: (B.map Prod.snd ++ R.map Prod.snd)) :
    (G.wordClass (blockPass (!front) s (L.map Prod.snd) (B.map Prod.snd) (R.map Prod.snd))
      (isPath_blockPass (!front) s _ _ _)).IsClassOf X := by
  obtain rfl : k = 0 := hq.isGraphBraid.eq_zero_of_carrier_subset
    (exists_moverStrands_of_mem_carrier hcar)
  obtain rfl : a = (L ++ B ++ R).length + 1 := by
    have h2 := X.toTangleB.length_topWord_add_length_botWord
    rw [show X.toTangleB.topWord = _ from htop, show X.toTangleB.botWord = _ from hbot] at h2
    simp only [List.length_append, List.length_cons, List.length_map] at h2 ⊢
    omega
  have h0m := hq.mem 0 ⟨le_rfl, hq.height_pos.le⟩
  have h1m := hq.mem X.height ⟨hq.height_pos.le, le_rfl⟩
  obtain ⟨q', h', h0, h1, hf', hcls⟩ := G.exists_isMover_blockPass hq.width_pos hq.height_pos
    rfl hq.sorted hq.strand_mem ⟨h0m.1, h0m.2.1⟩ ⟨h1m.1, h1m.2.1⟩ hpe hL hB hR front s
  have hiso := hq.fixedEndIsotopic_of_carrier_eq h' (Prod.ext (by rw [h0]) (by rw [h0, hq.bot]))
    (Prod.ext (by rw [h1]) (by rw [h1, hq.top])) front hfront hf' (moverDirs (L ++ B ++ R) s) hX
    rfl rfl (Set.ext fun P => (hcar P).trans (hq.mem_carrier_tangle _).symm)
    (hbot.trans hcls.1.1.symm) (htop.trans hcls.1.2.symm)
  exact hcls.of_freeEndIsotopic hiso.symm.isotopic.freeEndIsotopic

end FramedHom.Stacking

end TangleB
