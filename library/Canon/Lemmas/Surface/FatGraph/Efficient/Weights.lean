/-
The weights of the chords of a fat map whose turns never degenerate.
-/
import Canon.Lemmas.Surface.FatGraph.Efficient.Monotone
import Canon.Lemmas.Surface.FatGraph.Growth
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Weights of chords

The turns inside the images of a fat map of a graph to itself and their images under the map,
weighted by the widths of their edges and discounted by the stretch factor, are weights on the
chord ends which are invariant and fill the short sides of the rectangles.

* `Surface.FatGraph.FatMap.IsLegal`: no turn inside an image ever degenerates.
* `Surface.FatGraph.FatMap.weight`: the weights.
* `Surface.FatGraph.FatMap.weight_invariant`, `Surface.FatGraph.FatMap.sum_weight`: invariance and
  the switch conditions.
-/

noncomputable section

open Classical Finset

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

namespace FatMap

/-- Over an interior point the other strand is a different one of the same vertex. -/
theorem nextStrand_spec (g : FatMap G H) {s : g.Strands} (h : (s.2 : ℕ) ≠ 0) :
    s.SameVertex (g.nextStrand s) ∧ s ≠ g.nextStrand s ∧ ((g.nextStrand s).2 : ℕ) ≠ 0 ∧
      (g.nextStrand s).1 = G.τ s.1 ∧ g.nextStrand (g.nextStrand s) = s := by
  have e : g.nextStrand s = g.strandCross s h := dif_neg h
  have := s.2.2
  have h0 : ((g.strandCross s h).2 : ℕ) ≠ 0 := by
    simp only [strandCross]
    omega
  refine ⟨e ▸ Or.inr ⟨h, Or.inr ⟨rfl, by simp only [strandCross]; omega⟩⟩,
    fun h' => G.τ_ne s.1 ?_, e ▸ h0, e ▸ rfl, g.σ_σ_of_ne_zero h⟩
  rw [e] at h'
  exact (congrArg Sigma.fst h').symm

variable (g : FatMap G G)

/-- The chord end of a turn inside an image. -/
def turnEnd (s : g.Strands) : G.Dart × ℕ :=
  (s.over, g.turnKey s (g.nextStrand s))

/-- No turn inside an image ever degenerates. -/
def IsLegal : Prop :=
  ∀ s : g.Strands, (s.2 : ℕ) ≠ 0 → ∀ k, (g.endImage^[k] (g.turnEnd s)).2 ≠ 0

/-- The chord ends of the turns of all images. -/
def takenEnds : Set (G.Dart × ℕ) :=
  {e | ∃ s : g.Strands, (s.2 : ℕ) ≠ 0 ∧ ∃ k, g.endImage^[k] (g.turnEnd s) = e}

variable {g}

theorem IsLegal.iterate_turnEnd (hg : g.IsLegal) {s : g.Strands} (h : (s.2 : ℕ) ≠ 0) (k : ℕ) :
    G.IsChordEnd (g.endImage^[k] (g.turnEnd s)) ∧
      G.mate (g.endImage^[k] (g.turnEnd s)) = g.endImage^[k] (g.turnEnd (g.nextStrand s)) := by
  obtain ⟨h₁, h₂, h₃, -, h₅⟩ := g.nextStrand_spec h
  induction k with
  | zero =>
    have hm := (g.turnKey_mate h₁ (fun hm => h hm.1) h₂).2 (hg s h 0)
    refine ⟨hm.1, ?_⟩
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, turnEnd, turnEnd, h₅, hm.2]
  | succ k ih =>
    have h0 := hg s h (k + 1)
    rw [Function.iterate_succ_apply'] at h0
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.2]
    have hs := (g.endImage_spec ih.1).2 h0
    exact ⟨hs.1, hs.2.symm⟩

theorem IsLegal.isChordEnd (hg : g.IsLegal) {e : G.Dart × ℕ} (he : e ∈ g.takenEnds) :
    G.IsChordEnd e := by
  obtain ⟨s, hs, k, rfl⟩ := he
  exact (hg.iterate_turnEnd hs k).1

theorem IsLegal.mate_mem (hg : g.IsLegal) {e : G.Dart × ℕ} (he : e ∈ g.takenEnds) :
    G.mate e ∈ g.takenEnds := by
  obtain ⟨s, hs, k, rfl⟩ := he
  exact ⟨g.nextStrand s, (g.nextStrand_spec hs).2.2.1, k, (hg.iterate_turnEnd hs k).2.symm⟩

theorem endImage_mem_takenEnds {e : G.Dart × ℕ} (he : e ∈ g.takenEnds) :
    g.endImage e ∈ g.takenEnds := by
  obtain ⟨s, hs, k, rfl⟩ := he
  exact ⟨s, hs, k + 1, Function.iterate_succ_apply' _ _ _⟩

theorem IsLegal.imageKey_pos (hg : g.IsLegal) {e : G.Dart × ℕ} (he : e ∈ g.takenEnds) :
    0 < g.imageKey e :=
  (hg.isChordEnd (endImage_mem_takenEnds he)).1

variable (g)

/-- The width carried to a chord end by the turns after a number of steps. -/
def turnMass (v : G.Dart → ℝ) (k : ℕ) (e : G.Dart × ℕ) : ℝ :=
  ∑ s ∈ univ.filter (fun s : g.Strands => (s.2 : ℕ) ≠ 0 ∧ g.endImage^[k] (g.turnEnd s) = e), v s.1

/-- The weight of a chord end, for the widths `v` and the factor `c`. -/
def weight (v : G.Dart → ℝ) (c : ℝ) (a : G.Dart) (r : ℕ) : ℝ :=
  ∑' k, g.turnMass v k (a, r) / c ^ (k + 1)

variable {g} {v : G.Dart → ℝ} {c : ℝ}

theorem turnMass_nonneg (hv : ∀ d, 0 < v d) (k : ℕ) (e : G.Dart × ℕ) : 0 ≤ g.turnMass v k e :=
  sum_nonneg fun s _ => (hv s.1).le

theorem summable_turnMass (hv : ∀ d, 0 < v d) (hc : 1 < c) (e : G.Dart × ℕ) :
    Summable fun k => g.turnMass v k e / c ^ (k + 1) := by
  have h0 : (0 : ℝ) < c := one_pos.trans hc
  refine Summable.of_nonneg_of_le (fun k => div_nonneg (turnMass_nonneg hv k e) (pow_pos h0 _).le)
    (fun k => ?_) ((summable_geometric_of_lt_one (inv_nonneg.2 h0.le)
      (inv_lt_one_of_one_lt₀ hc)).mul_left (∑ s : g.Strands, v s.1))
  calc g.turnMass v k e / c ^ (k + 1)
      ≤ (∑ s : g.Strands, v s.1) / c ^ k := by
        refine div_le_div₀ (sum_nonneg fun s _ => (hv s.1).le)
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => (hv s.1).le)
          (pow_pos h0 _) ?_
        exact pow_le_pow_right₀ hc.le (Nat.le_succ k)
    _ = _ := by rw [inv_pow, div_eq_mul_inv]

theorem weight_nonneg (hv : ∀ d, 0 < v d) (hc : 1 < c) (a : G.Dart) (r : ℕ) :
    0 ≤ g.weight v c a r :=
  tsum_nonneg fun k => div_nonneg (turnMass_nonneg hv k _) (pow_pos (one_pos.trans hc) _).le

/-- The positive weights are those of the turns of the images. -/
theorem weight_pos_iff (hv : ∀ d, 0 < v d) (hc : 1 < c) (a : G.Dart) (r : ℕ) :
    0 < g.weight v c a r ↔ (a, r) ∈ g.takenEnds := by
  have h0 : (0 : ℝ) < c := one_pos.trans hc
  constructor
  · intro h
    by_contra hne
    refine h.ne' ?_
    rw [weight, show (fun k => g.turnMass v k (a, r) / c ^ (k + 1)) = fun _ => (0 : ℝ) from ?_,
      tsum_zero]
    funext k
    rw [turnMass, sum_eq_zero, zero_div]
    exact fun s hs => absurd ⟨s, (mem_filter.1 hs).2.1, k, (mem_filter.1 hs).2.2⟩ hne
  · rintro ⟨s, hs, k, hk⟩
    refine (summable_turnMass hv hc _).tsum_pos
      (fun k => div_nonneg (turnMass_nonneg hv k _) (pow_pos h0 _).le) k
      (div_pos ?_ (pow_pos h0 _))
    exact sum_pos (fun s _ => hv s.1) ⟨s, mem_filter.2 ⟨mem_univ _, hs, hk⟩⟩

theorem weight_eq_zero (hv : ∀ d, 0 < v d) (hc : 1 < c) {a : G.Dart} {r : ℕ}
    (h : (a, r) ∉ g.takenEnds) : g.weight v c a r = 0 :=
  le_antisymm (not_lt.1 fun h' => h ((weight_pos_iff hv hc a r).1 h')) (weight_nonneg hv hc a r)

theorem IsLegal.weight_mate (hg : g.IsLegal) (hvτ : ∀ d, v (G.τ d) = v d) {e : G.Dart × ℕ}
    (he : G.IsChordEnd e) :
    g.weight v c (G.mate e).1 (G.mate e).2 = g.weight v c e.1 e.2 := by
  refine tsum_congr fun k => congrArg (· / c ^ (k + 1)) ?_
  refine sum_bij' (fun s _ => g.nextStrand s) (fun s _ => g.nextStrand s) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨-, h, hk⟩ := mem_filter.1 hs
    refine mem_filter.2 ⟨mem_univ _, (g.nextStrand_spec h).2.2.1, ?_⟩
    rw [← (hg.iterate_turnEnd h k).2, hk]
    exact mate_mate he
  · intro s hs
    obtain ⟨-, h, hk⟩ := mem_filter.1 hs
    refine mem_filter.2 ⟨mem_univ _, (g.nextStrand_spec h).2.2.1, ?_⟩
    rw [← (hg.iterate_turnEnd h k).2, hk]
  · exact fun s hs => (g.nextStrand_spec (mem_filter.1 hs).2.1).2.2.2.2
  · exact fun s hs => (g.nextStrand_spec (mem_filter.1 hs).2.1).2.2.2.2
  · intro s hs
    rw [(g.nextStrand_spec (mem_filter.1 hs).2.1).2.2.2.1, hvτ]

/-- **The weights are invariant.** -/
theorem IsLegal.weight_invariant (hg : g.IsLegal) (hv : ∀ d, 0 < v d) (hc : 1 < c) (h : G.Dart)
    (q : ℕ) :
    c * g.weight v c h q =
      (∑ s ∈ univ.filter (fun s : g.Strands =>
        (s.2 : ℕ) ≠ 0 ∧ s.over = h ∧ g.turnKey s (g.nextStrand s) = q), v s.1) +
      ∑ a ∈ univ.filter (fun a => (g.first a).over = h),
        ∑ r ∈ (range (G.keyBound a)).filter (fun r => g.imageKey (a, r) = q),
          g.weight v c a r := by
  have h0 : c ≠ 0 := (one_pos.trans hc).ne'
  rw [weight, (summable_turnMass hv hc _).tsum_eq_zero_add, mul_add]
  congr 1
  · rw [Nat.zero_add, pow_one, mul_div_cancel₀ _ h0, turnMass]
    exact sum_congr (filter_congr fun s _ => by simp [turnEnd, Prod.ext_iff]) fun _ _ => rfl
  rw [← tsum_mul_left, sum_sigma']
  rw [show (fun p : (_ : G.Dart) × ℕ => g.weight v c p.1 p.2) =
      fun p => ∑' k, g.turnMass v k (p.1, p.2) / c ^ (k + 1) from rfl,
    ← Summable.tsum_finsetSum fun p _ => summable_turnMass hv hc _]
  refine tsum_congr fun k => ?_
  rw [← sum_div, pow_succ' c (k + 1), mul_div_assoc', mul_div_mul_left _ _ h0]
  congr 1
  simp only [turnMass, sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : (s.2 : ℕ) ≠ 0 ∧ g.endImage^[k + 1] (g.turnEnd s) = (h, q)
  · obtain ⟨hs₀, hs₁⟩ := hs
    rw [if_pos ⟨hs₀, hs₁⟩]
    have hc' := (hg.iterate_turnEnd hs₀ k).1
    rw [Function.iterate_succ_apply'] at hs₁
    rcases hak : g.endImage^[k] (g.turnEnd s) with ⟨a, r⟩
    rw [hak] at hc' hs₁
    rw [endImage, Prod.mk.injEq] at hs₁
    rw [sum_eq_single_of_mem (⟨a, r⟩ : (_ : G.Dart) × ℕ)
      (mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hs₁.1⟩,
        mem_filter.2 ⟨mem_range.2 hc'.2, hs₁.2⟩⟩)
      (fun p _ hp => if_neg fun h' => by
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'.2
        exact hp (Sigma.ext h₁.symm (heq_of_eq h₂.symm)))]
    exact (if_pos ⟨hs₀, rfl⟩).symm
  · rw [if_neg hs, sum_eq_zero]
    intro p hp
    rw [if_neg]
    rintro ⟨h₁, h₂⟩
    obtain ⟨hp₁, hp₂⟩ := mem_sigma.1 hp
    refine hs ⟨h₁, ?_⟩
    rw [Function.iterate_succ_apply', h₂]
    exact Prod.ext (mem_filter.1 hp₁).2 (mem_filter.1 hp₂).2

/-- **The chord ends fill the short sides.** -/
theorem IsLegal.sum_weight (hg : g.IsLegal) (hv : ∀ d, 0 < v d) (hc : 1 < c)
    (hsum : ∀ h, ∑ s ∈ univ.filter (fun s : g.Strands => s.over = h), v s.1 = c * v h)
    (a : G.Dart) : ∑ r ∈ range (G.keyBound a), g.weight v c a r = v a := by
  set u : G.Dart → ℝ := fun a => ∑ r ∈ range (G.keyBound a), g.weight v c a r with hu
  -- the turns inside images and the chords from first strands fill the side
  have hrec : ∀ h, c * u h =
      (∑ s ∈ univ.filter (fun s : g.Strands => (s.2 : ℕ) ≠ 0 ∧ s.over = h), v s.1) +
        ∑ a ∈ univ.filter (fun a => (g.first a).over = h), u a := by
    intro h
    simp only [hu, mul_sum, hg.weight_invariant hv hc, sum_add_distrib]
    congr 1
    · have hmem : ∀ s ∈ univ.filter (fun s : g.Strands => (s.2 : ℕ) ≠ 0 ∧ s.over = h),
          g.turnKey s (g.nextStrand s) ∈ range (G.keyBound h) := fun s hs => by
        obtain ⟨-, hs₀, hs₁⟩ := mem_filter.1 hs
        exact mem_range.2 (hs₁ ▸ (hg.iterate_turnEnd hs₀ 0).1.2)
      rw [← sum_fiberwise_of_maps_to hmem]
      refine sum_congr rfl fun q _ => sum_congr ?_ fun _ _ => rfl
      ext s
      simp [and_assoc]
    · rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      have hover := (mem_filter.1 ha).2
      rw [sum_fiberwise_eq_sum_filter (range (G.keyBound a)) (range (G.keyBound h))
        (fun r => g.imageKey (a, r)) fun r => g.weight v c a r]
      refine sum_filter_of_ne fun r _ hne => mem_range.2 ?_
      rw [← hover]
      have he := endImage_mem_takenEnds (g := g) (not_not.1 fun h' => hne (weight_eq_zero hv hc h'))
      exact (hg.isChordEnd he).2
  -- the defect is shrunk by the map, so it vanishes
  have hsplit : ∀ h, (∑ s ∈ univ.filter (fun s : g.Strands => (s.2 : ℕ) ≠ 0 ∧ s.over = h), v s.1) +
      ∑ a ∈ univ.filter (fun a => (g.first a).over = h), v a = c * v h := by
    intro h
    rw [← hsum h, ← sum_filter_add_sum_filter_not (univ.filter fun s : g.Strands => s.over = h)
      (fun s => (s.2 : ℕ) ≠ 0)]
    congr 1
    · refine sum_congr ?_ fun _ _ => rfl
      ext s
      simp [and_comm]
    · refine sum_bij' (fun a _ => g.first a) (fun s _ => s.1) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        exact ⟨ha, not_not.2 rfl⟩
      · intro s hs
        simp only [mem_filter, mem_univ, true_and, not_not] at hs ⊢
        rw [← g.eq_first hs.2]
        exact hs.1
      · exact fun a _ => rfl
      · intro s hs
        simp only [mem_filter, not_not] at hs
        exact (g.eq_first hs.2).symm
      · exact fun a _ => rfl
  have hdef : ∀ h, c * (v h - u h) =
      ∑ a ∈ univ.filter (fun a => (g.first a).over = h), (v a - u a) := fun h => by
    rw [sum_sub_distrib, mul_sub, hrec h, ← hsplit h]
    ring
  have hle : c * ∑ h, |v h - u h| ≤ ∑ a, |v a - u a| := by
    calc c * ∑ h, |v h - u h| = ∑ h, |c * (v h - u h)| := by
          rw [mul_sum]
          exact sum_congr rfl fun h _ => by rw [abs_mul, abs_of_pos (one_pos.trans hc)]
      _ ≤ ∑ h, ∑ a ∈ univ.filter (fun a => (g.first a).over = h), |v a - u a| :=
          sum_le_sum fun h _ => hdef h ▸ abs_sum_le_sum_abs _ _
      _ = ∑ a, |v a - u a| := sum_fiberwise univ (fun a => (g.first a).over) fun a => |v a - u a|
  have hzero : ∑ h, |v h - u h| = 0 := by
    nlinarith [sum_nonneg fun h (_ : h ∈ (univ : Finset G.Dart)) => abs_nonneg (v h - u h)]
  have := (sum_eq_zero_iff_of_nonneg fun h _ => abs_nonneg _).1 hzero a (mem_univ a)
  linarith [abs_eq_zero.1 this]

/-- Every dart has a chord of a turn. -/
theorem IsLegal.exists_mem_takenEnds (hg : g.IsLegal) (hv : ∀ d, 0 < v d) (hc : 1 < c)
    (hsum : ∀ h, ∑ s ∈ univ.filter (fun s : g.Strands => s.over = h), v s.1 = c * v h)
    (a : G.Dart) : ∃ r, (a, r) ∈ g.takenEnds := by
  by_contra hne
  have := hg.sum_weight hv hc hsum a
  rw [sum_eq_zero fun r _ => weight_eq_zero hv hc fun h => hne ⟨r, h⟩] at this
  exact (hv a).ne this

/-- The sum of the widths of the strands over a dart, from the matrix. -/
theorem sum_filter_over (v : G.Dart → ℝ) (h : G.Dart) :
    ∑ s ∈ univ.filter (fun s : g.Strands => s.over = h), v s.1 =
      ∑ d, v d * g.matrix d h := by
  rw [sum_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter]
  dsimp only
  rw [sum_const, nsmul_eq_mul, mul_comm]
  refine congrArg (v d * ·) ?_
  have key : ∀ l : List G.Dart,
      ((univ.filter fun i : Fin l.length => l[i] = h).card : ℝ) = (l.count h : ℝ) := by
    intro l
    norm_cast
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.count_cons, ← ih, card_filter, card_filter]
      simp only [List.length_cons, Fin.sum_univ_succ]
      simp [add_comm]
      congr 1
  exact key (g.word d)

end FatMap

end FatGraph

end Surface

end
