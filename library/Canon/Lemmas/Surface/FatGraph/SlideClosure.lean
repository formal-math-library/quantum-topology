/-
The edges which the slide along a bundle takes with it.
-/
import Canon.Lemmas.Surface.FatGraph.Absorption
import Canon.Lemmas.Surface.FatGraph.BundleSplit

/-!
# The edges emptied by a slide

When the vertex of a bundle is slid across the dart `h` under it, the strands which start or end
at the vertex disappear from the images.  An edge whose image then has no letters left has to be
collapsed, and with it every edge whose image runs only over edges to be collapsed.  These edges
form a forest: a closed path in them has a balanced image, as the letters left out cancel at the
vertex of the bundle, and a representative kills no cycle.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.keptImage`: the image without the strands at the vertex.
* `Surface.FatGraph.FatMap.IsBundle.sum_keptImage`: the letters left out telescope.
* `Surface.FatGraph.FatMap.emptied`: the edges to be collapsed.
* `Surface.FatGraph.Represents.isContractible_emptied`: they form a forest.
-/

noncomputable section

open scoped Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

namespace FatMap

variable (g : FatMap G H) (s₀ : g.Strands)

/-- A strand with an end at the vertex of `s₀`. -/
def Touches (s : g.Strands) : Prop :=
  s₀.SameVertex s ∨ s₀.SameVertex (g.strandRev s)

/-- The image of a dart without the strands which end at the vertex of `s₀`. -/
def keptImage (d : G.Dart) : List H.Dart :=
  ((g.split.word d).filter fun s => ¬ g.Touches s₀ s).map Strand.over

/-- Reversal keeps the strands at the vertex. -/
theorem touches_strandRev (s : g.Strands) : g.Touches s₀ (g.strandRev s) ↔ g.Touches s₀ s := by
  rw [Touches, Touches, show g.strandRev (g.strandRev s) = s from g.subdivision.τ_τ s]
  exact or_comm

/-- The reversed dart has the reversed kept image. -/
theorem keptImage_τ (d : G.Dart) : g.keptImage s₀ (G.τ d) = H.revWalk (g.keptImage s₀ d) := by
  rw [keptImage, keptImage, g.split.word_τ]
  simp only [revWalk, List.filter_map, List.map_map, List.filter_reverse, ← List.map_reverse]
  refine congrArg₂ List.map (funext fun s => g.over_strandRev s) (congrArg _ ?_)
  exact List.filter_congr fun s _ => decide_eq_decide.2 (not_congr (g.touches_strandRev s₀ s))

/-- The darts under the strands of a dart form its image. -/
theorem map_over_split_word (d : G.Dart) : (g.split.word d).map Strand.over = g.word d := by
  show (g.splitWord d).map _ = _
  rw [splitWord, List.map_ofFn]
  exact List.ofFn_getElem

/-- The kept image is the image with letters left out. -/
theorem keptImage_sublist (d : G.Dart) : (g.keptImage s₀ d).Sublist (g.word d) := by
  have h := (List.filter_sublist (p := fun s => decide ¬ g.Touches s₀ s)
    (l := g.split.word d)).map (Strand.over (word := g.word))
  rwa [g.map_over_split_word] at h

/-- The dart of `s₀` loses a letter. -/
theorem length_keptImage_lt : (g.keptImage s₀ s₀.1).length < (g.word s₀.1).length := by
  rw [keptImage, List.length_map, ← g.length_splitWord]
  exact List.length_filter_lt_length_iff_exists.2
    ⟨s₀, g.mem_split_word s₀, by simp [Touches, g.strandSameVertex_refl]⟩

/-- The vertex of `s₀`, read on the darts of the source. -/
def bundleIndicator (d : G.Dart) : ℝ :=
  if s₀.SameVertex (g.first d) then 1 else 0

variable {g s₀} {h : H.Dart}

/-- The indicator is one of the vertices of the source. -/
theorem bundleIndicator_congr {c d : G.Dart} (hcd : G.SameVertex c d) :
    g.bundleIndicator s₀ c = g.bundleIndicator s₀ d := by
  have e : (g.first c).SameVertex (g.first d) := Or.inl ⟨rfl, rfl, hcd⟩
  simp only [bundleIndicator, show s₀.SameVertex (g.first c) ↔ s₀.SameVertex (g.first d) from
    ⟨fun k => strandSameVertex_trans k e,
      fun k => strandSameVertex_trans k (strandSameVertex_symm e)⟩]

/-- The vertex of a bundle is not marked. -/
theorem IsBundle.bundleIndicator_of_mem (hB : g.IsBundle h s₀) {d : G.Dart} (hd : d ∈ G.marked) :
    g.bundleIndicator s₀ d = 0 :=
  if_neg fun k => hB.not_marked (isMarked_of_sameVertex (strandSameVertex_symm k) ⟨rfl, hd⟩)

/-- **The letters left out telescope.**  Antisymmetric weights along the kept image are those
along the image less the weight of `h` times the difference of the ends. -/
theorem IsBundle.sum_keptImage (hB : g.IsBundle h s₀) {f : H.Dart → ℝ}
    (hf : ∀ x, f (H.τ x) = -f x) (d : G.Dart) :
    ((g.word d).map f).sum = ((g.keptImage s₀ d).map f).sum +
      f h * (g.bundleIndicator s₀ d - g.bundleIndicator s₀ (G.τ d)) := by
  set L := (g.word d).length with hL
  -- the vertex before the strand at a place, or the last one
  let P : ℕ → ℝ := fun j =>
    if hj : j < L then (if s₀.SameVertex (⟨d, ⟨j, hj⟩⟩ : g.Strands) then 1 else 0)
    else g.bundleIndicator s₀ (G.τ d)
  have hkey : ∀ i : Fin L, f (Strand.over (⟨d, i⟩ : g.Strands)) =
      (if g.Touches s₀ ⟨d, i⟩ then 0 else f (Strand.over (⟨d, i⟩ : g.Strands))) +
        f h * (P i - P (i + 1)) := by
    intro i
    have hi := i.2
    have hrev : (if s₀.SameVertex (g.strandRev ⟨d, i⟩) then (1 : ℝ) else 0) = P (i + 1) := by
      by_cases hj : (i : ℕ) + 1 < L
      · have e : (g.strandRev ⟨d, i⟩).SameVertex (⟨d, ⟨i + 1, hj⟩⟩ : g.Strands) := by
          refine Or.inr ⟨?_, Or.inr ⟨(G.τ_τ d).symm, ?_⟩⟩ <;>
            simp only [strandRev, g.length_word_reverse] <;> omega
        simp only [P, dif_pos hj, show s₀.SameVertex (g.strandRev ⟨d, i⟩) ↔
            s₀.SameVertex (⟨d, ⟨i + 1, hj⟩⟩ : g.Strands) from
          ⟨fun k => strandSameVertex_trans k e,
            fun k => strandSameVertex_trans k (strandSameVertex_symm e)⟩]
      · have e : g.strandRev ⟨d, i⟩ = g.first (G.τ d) :=
          strand_ext rfl (by simp only [strandRev, first]; omega)
        simp only [P, dif_neg hj, e, bundleIndicator]
    have hcur : P i = if s₀.SameVertex (⟨d, i⟩ : g.Strands) then 1 else 0 := by
      simp [P, hi]
    rw [hcur, ← hrev, Touches]
    by_cases h₁ : s₀.SameVertex (⟨d, i⟩ : g.Strands) <;>
      by_cases h₂ : s₀.SameVertex (g.strandRev (⟨d, i⟩ : g.Strands))
    · have e := hB.over_eq _ h₂
      rw [g.over_strandRev, hB.over_eq _ h₁] at e
      exact absurd e (H.τ_ne h)
    · simp [h₁, h₂, hB.over_eq _ h₁]
    · have e := hB.over_eq _ h₂
      rw [g.over_strandRev] at e
      have e' : Strand.over (⟨d, i⟩ : g.Strands) = H.τ h := by rw [← e, H.τ_τ]
      simp [h₁, h₂, e', hf]
    · simp [h₁, h₂]
  have hword : ((g.word d).map f).sum = ∑ i : Fin L, f (Strand.over (⟨d, i⟩ : g.Strands)) := by
    conv_lhs => rw [← List.ofFn_getElem (xs := g.word d), List.map_ofFn, List.sum_ofFn]
    rfl
  have hkept : ((g.keptImage s₀ d).map f).sum = ∑ i : Fin L,
      (if g.Touches s₀ ⟨d, i⟩ then 0 else f (Strand.over (⟨d, i⟩ : g.Strands))) := by
    rw [keptImage, List.map_map, show g.split.word d = g.splitWord d from rfl, splitWord]
    rw [show ∀ l : List g.Strands, ((l.filter fun s => ¬ g.Touches s₀ s).map
        (f ∘ Strand.over)).sum =
        (l.map fun s => if g.Touches s₀ s then 0 else f (Strand.over s)).sum from ?_,
      List.map_ofFn, List.sum_ofFn]
    · rfl
    · intro l
      induction l with
      | nil => rfl
      | cons a l ih => by_cases ha : g.Touches s₀ a <;> simp [ha, ← ih]
  have h0 : P 0 = g.bundleIndicator s₀ d := by
    have hpos : 0 < L := List.length_pos_of_ne_nil (g.word_ne_nil d)
    simp only [P, hpos, dif_pos]
    rfl
  have hlast : P L = g.bundleIndicator s₀ (G.τ d) := by simp [P]
  rw [hword, hkept, Finset.sum_congr rfl fun i _ => hkey i, Finset.sum_add_distrib,
    ← Finset.mul_sum, Fin.sum_univ_eq_sum_range fun i => P i - P (i + 1), Finset.sum_range_sub',
    h0, hlast]

variable (g : FatMap G G) (s₀ : g.Strands)

/-- The darts emptied in the given number of steps. -/
def emptiedBy : ℕ → Set G.Dart
  | 0 => ∅
  | n + 1 => {d | ∀ e ∈ g.keptImage s₀ d, e ∈ emptiedBy n}

/-- The darts which the slide empties, directly or one after the other. -/
def emptied : Set G.Dart :=
  ⋃ n, g.emptiedBy s₀ n

/-- More steps empty more. -/
theorem emptiedBy_mono : Monotone (g.emptiedBy s₀) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih => exact fun d hd e he => ih (hd e he)

theorem emptiedBy_τ : ∀ {n : ℕ} {d : G.Dart}, d ∈ g.emptiedBy s₀ n → G.τ d ∈ g.emptiedBy s₀ n
  | n + 1, d, hd => fun e he => by
    rw [keptImage_τ, revWalk, List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact emptiedBy_τ (hd x (List.mem_reverse.1 hx))

/-- The emptied darts form a subgraph. -/
theorem isSubgraph_emptied : G.IsSubgraph (g.emptied s₀) := fun d hd => by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hd
  exact Set.mem_iUnion.2 ⟨n, g.emptiedBy_τ s₀ hn⟩

/-- Finitely many emptied darts are emptied in a common number of steps. -/
theorem exists_emptiedBy : ∀ {l : List G.Dart}, (∀ x ∈ l, x ∈ g.emptied s₀) →
    ∃ n, ∀ x ∈ l, x ∈ g.emptiedBy s₀ n
  | [], _ => ⟨0, by simp⟩
  | x :: l, h => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (h x (List.mem_cons_self ..))
    obtain ⟨n, hn⟩ := exists_emptiedBy fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨max m n, List.forall_mem_cons.2 ⟨g.emptiedBy_mono s₀ (le_max_left m n) hm,
      fun y hy => g.emptiedBy_mono s₀ (le_max_right m n) (hn y hy)⟩⟩

/-- The emptied darts are those whose kept images consist of emptied darts. -/
theorem mem_emptied_iff {d : G.Dart} :
    d ∈ g.emptied s₀ ↔ ∀ e ∈ g.keptImage s₀ d, e ∈ g.emptied s₀ := by
  refine ⟨fun hd e he => ?_, fun hd => ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (g.emptiedBy_mono s₀ |> fun m => hd)
    exact Set.mem_iUnion.2 ⟨n, g.emptiedBy_mono s₀ n.le_succ hn e he⟩
  · obtain ⟨n, hn⟩ := g.exists_emptiedBy s₀ hd
    exact Set.mem_iUnion.2 ⟨n + 1, hn⟩

/-- A dart which is not emptied keeps a letter which is not. -/
theorem exists_mem_keptImage_notMem {d : G.Dart} (hd : d ∉ g.emptied s₀) :
    ∃ e ∈ g.keptImage s₀ d, e ∉ g.emptied s₀ := by
  simpa using mt (g.mem_emptied_iff s₀).2 hd

end FatMap

/-! ### The emptied edges form a forest -/

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) 1 S]
  {o : Manifold.Orientation (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) S}
  {f : HomeoMod o (∅ : Set S)}

/-- **The emptied edges form a forest** with at most one marked vertex in each tree. -/
theorem Represents.isContractible_emptied {g : FatMap G G} (hg : Represents g f) {h : G.Dart}
    {s₀ : g.Strands} (hB : g.IsBundle h s₀) : G.IsContractible (g.emptied s₀) := by
  refine isContractible_of_isBalanced (g.isSubgraph_emptied s₀) fun u v l hlA hw hends => ?_
  obtain ⟨n, hn⟩ := g.exists_emptiedBy s₀ hlA
  have hl : ∀ x, x ∉ g.emptiedBy s₀ n → l.count x = l.count (G.τ x) := fun x hx => by
    rw [List.count_eq_zero.2 fun h => hx (hn x h), List.count_eq_zero.2 fun h => hx ?_]
    simpa [G.τ_τ] using g.emptiedBy_τ s₀ (hn _ h)
  clear hn hlA
  induction n generalizing u v l with
  | zero =>
    have hbal : G.IsBalanced l := fun e => hl e (Set.notMem_empty e)
    refine ⟨?_, hbal⟩
    by_contra huv
    have h0 := hw.sum_sub (π := fun x => if G.SameVertex u x then (1 : ℝ) else 0) fun x y h => by
      simp only [show G.SameVertex u x ↔ G.SameVertex u y from
        ⟨fun k => k.trans h, fun k => k.trans h.symm⟩]
    rw [hbal.sum_eq_zero fun d => by rw [G.τ_τ]; ring, if_neg huv,
      if_pos (SameVertex.refl G u)] at h0
    norm_num at h0
  | succ n ih =>
    have himg : ∀ e, e ∉ g.emptiedBy s₀ n →
        (g.toWalkMap.wordImage l).count e = (g.toWalkMap.wordImage l).count (G.τ e) := by
      intro e he
      let w : G.Dart → ℝ := fun x => (if x = e then 1 else 0) - if x = G.τ e then 1 else 0
      have hw' : ∀ x, w (G.τ x) = -w x := fun x => by
        have e₁ : G.τ x = e ↔ x = G.τ e :=
          ⟨fun h => by rw [← h, G.τ_τ], fun h => by rw [h, G.τ_τ]⟩
        have e₂ : G.τ x = G.τ e ↔ x = e := (Function.Involutive.injective G.τ_τ).eq_iff
        simp only [w, e₁, e₂]
        ring
      have hcount : ∀ m : List G.Dart, (m.map w).sum = (m.count e : ℝ) - m.count (G.τ e) := by
        intro m
        induction m with
        | nil => simp
        | cons x m ih =>
          simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq, w]
          split_ifs <;> push_cast <;> ring
      let κ : G.Dart → ℝ := fun x => ((g.keptImage s₀ x).map w).sum
      have hκ : (l.map κ).sum = 0 := by
        refine sum_map_eq_zero (fun d => ?_) fun d => ?_
        · simp only [κ, g.keptImage_τ, revWalk, List.map_map, List.map_reverse, List.sum_reverse]
          rw [show (g.keptImage s₀ d).map (w ∘ G.τ) = (g.keptImage s₀ d).map fun x => -w x from
            List.map_congr_left fun x _ => hw' x]
          induction g.keptImage s₀ d with
          | nil => simp
          | cons x m ih => simp [ih, add_comm]
        · by_cases hd : d ∈ g.emptiedBy s₀ (n + 1)
          · refine Or.inr ((hcount _).trans ?_)
            rw [List.count_eq_zero.2 fun k => he (hd e k), List.count_eq_zero.2 fun k => he (by
              simpa [G.τ_τ] using g.emptiedBy_τ s₀ (hd _ k))]
            simp
          · exact Or.inl (hl d hd)
      have hsum : ∀ m : List G.Dart, ((g.toWalkMap.wordImage m).map w).sum = (m.map κ).sum +
          w h * (m.map fun x => g.bundleIndicator s₀ x - g.bundleIndicator s₀ (G.τ x)).sum := by
        intro m
        induction m with
        | nil => simp
        | cons x m ih =>
          simp only [WalkMap.wordImage_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, ih, hB.sum_keptImage hw' x, κ]
          ring
      have htel : g.bundleIndicator s₀ u = g.bundleIndicator s₀ v := hends.elim
        (fun k => FatMap.bundleIndicator_congr k)
        fun k => by rw [hB.bundleIndicator_of_mem k.1, hB.bundleIndicator_of_mem k.2]
      have h1 := hsum l
      rw [hκ, hw.sum_sub (fun x y k => FatMap.bundleIndicator_congr k), htel, sub_self, mul_zero,
        add_zero, hcount, sub_eq_zero] at h1
      exact_mod_cast h1
    have hends' : G.SameVertex (g.base u) (g.base v) ∨
        (g.base u ∈ G.marked ∧ g.base v ∈ G.marked) :=
      hends.imp g.toWalkMap.sameVertex_base fun k =>
        ⟨g.base_mem_marked u k.1, g.base_mem_marked v k.2⟩
    obtain ⟨hsame, hbal⟩ :=
      ih (g.base u) (g.base v) _ (g.toWalkMap.isWalk_wordImage hw) hends' himg
    have huv : G.SameVertex u v := hends.elim id fun k => g.marked_injective u k.1 v k.2 hsame
    exact ⟨huv, hg.isBalanced_of_wordImage (hw.congr_end huv.symm) hbal⟩

end FatGraph

end Surface

end
