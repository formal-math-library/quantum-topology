/-
The subdivision of the source of a fat map by its strands.
-/
import Canon.Lemmas.Surface.FatGraph.Moves

/-!
# Subdivision of a fat map

The strands of a fat map `g` are the darts of a fat graph, the source of `g` subdivided at the
points which go to vertices.  The map is the composite of the subdivision, which sends a dart to
the path of its strands, and of a map which sends every strand to the one dart under it.

* `Surface.FatGraph.FatMap.subdivision`: the subdivided source.
* `Surface.FatGraph.FatMap.split`: the source maps to its subdivision.
* `Surface.FatGraph.FatMap.unit`: the subdivision maps dart to dart into the target.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- A non-empty list is an edge path when its darts follow each other between the two ends. -/
theorem isWalk_of_getElem : ∀ {u v : G.Dart} {l : List G.Dart} (hl : l ≠ []),
    G.SameVertex u (l.head hl) →
    (∀ i, (h : i + 1 < l.length) → G.SameVertex (G.τ l[i]) l[i + 1]) →
    G.SameVertex (G.τ (l.getLast hl)) v → G.IsWalk u l v
  | _, _, [], hl, _, _, _ => absurd rfl hl
  | _, _, [_], _, h₁, _, h₃ => ⟨h₁, h₃⟩
  | _, _, a :: b :: l, _, h₁, h₂, h₃ => by
    refine ⟨h₁, isWalk_of_getElem (l := b :: l) (List.cons_ne_nil _ _) ?_ (fun i h => ?_) ?_⟩
    · exact h₂ 0 (by simp)
    · exact h₂ (i + 1) (by simp at h ⊢; omega)
    · simpa using h₃

/-- Consecutive darts of an edge path meet. -/
theorem IsWalk.sameVertex_getElem : ∀ {u v : G.Dart} {l : List G.Dart}, G.IsWalk u l v →
    ∀ i, (h : i + 1 < l.length) → G.SameVertex (G.τ l[i]) l[i + 1]
  | _, _, [], _, i, h => absurd h (by simp)
  | _, _, [_], _, i, h => absurd h (by simp)
  | _, _, _ :: _ :: _, hw, 0, _ => hw.2.1
  | _, _, _ :: b :: l, hw, i + 1, h =>
    IsWalk.sameVertex_getElem (l := b :: l) hw.2 i (by simp at h ⊢; omega)

/-- A walk map gives reversed darts images of one length. -/
theorem WalkMap.length_word_reverse (g : WalkMap G H) (d : G.Dart) :
    (g.word (G.τ d)).length = (g.word d).length := by
  rw [g.word_τ, revWalk, List.length_map, List.length_reverse]

/-- The least number with a property, for any way of deciding it. -/
private theorem find_eq_of {p : ℕ → Prop} {inst : DecidablePred p} (h : ∃ n, p n) {n : ℕ}
    (hn : p n) (hlt : ∀ k < n, ¬ p k) : @Nat.find p inst h = n :=
  (Nat.find_eq_iff h).2 ⟨hn, hlt⟩

namespace FatMap

variable (g : FatMap G H)

/-- Strands with one dart and one place are equal. -/
theorem strand_ext {word : G.Dart → List H.Dart} {s t : Strand word} (h₁ : s.1 = t.1)
    (h₂ : (s.2 : ℕ) = t.2) : s = t := by
  obtain ⟨d, i⟩ := s
  obtain ⟨e, j⟩ := t
  subst h₁
  exact congrArg (Sigma.mk d) (Fin.ext h₂)

/-- The reversed strand. -/
def strandRev (s : g.Strands) : g.Strands :=
  ⟨G.τ s.1, ⟨(g.word s.1).length - 1 - s.2, by
    rw [g.length_word_reverse]
    have := s.2.2
    omega⟩⟩

/-- The strand across an interior point. -/
def strandCross (s : g.Strands) (h : (s.2 : ℕ) ≠ 0) : g.Strands :=
  ⟨G.τ s.1, ⟨(g.word s.1).length - s.2, by
    rw [g.length_word_reverse]
    have := s.2.2
    omega⟩⟩

/-- The first strand of a permuted dart, or the strand across an interior point. -/
def strandStep (π : Equiv.Perm G.Dart) (s : g.Strands) : g.Strands :=
  if h : (s.2 : ℕ) = 0 then g.first (π s.1) else g.strandCross s h

/-- The steps of inverse permutations cancel. -/
theorem strandStep_strandStep {π ρ : Equiv.Perm G.Dart} (hπ : ∀ d, ρ (π d) = d) (s : g.Strands) :
    g.strandStep ρ (g.strandStep π s) = s := by
  by_cases h : (s.2 : ℕ) = 0
  · rw [show g.strandStep π s = g.first (π s.1) from dif_pos h]
    exact (dif_pos rfl).trans (strand_ext (hπ _) h.symm)
  · rw [show g.strandStep π s = g.strandCross s h from dif_neg h]
    have := s.2.2
    have hl := g.length_word_reverse s.1
    refine (dif_neg (show ((g.strandCross s h).2 : ℕ) ≠ 0 by
      simp only [strandCross]; omega)).trans ?_
    exact strand_ext (G.τ_τ _) (by simp only [strandCross]; omega)

/-- The strand after a strand at its tail in the subdivided source. -/
def nextStrand : Equiv.Perm g.Strands where
  toFun := g.strandStep G.σ
  invFun := g.strandStep G.σ⁻¹
  left_inv := g.strandStep_strandStep fun d => by simp
  right_inv := g.strandStep_strandStep fun d => by simp

/-- The source subdivided at the points over the vertices of the target. -/
abbrev subdivision : FatGraph where
  Dart := g.Strands
  σ := g.nextStrand
  τ := g.strandRev
  τ_τ s := by
    have := s.2.2
    have hl := g.length_word_reverse s.1
    exact strand_ext (G.τ_τ _) (by simp only [strandRev]; omega)
  τ_ne s h := G.τ_ne s.1 (congrArg Sigma.fst h)
  marked := {s : g.Strands | Strand.IsMarked s}
  σ_mem_marked s := by
    show Strand.IsMarked (g.strandStep G.σ s) ↔ Strand.IsMarked s
    by_cases h : (s.2 : ℕ) = 0
    · rw [show g.strandStep G.σ s = g.first (G.σ s.1) from dif_pos h]
      simp [Strand.IsMarked, first, h, G.σ_mem_marked]
    · rw [show g.strandStep G.σ s = g.strandCross s h from dif_neg h]
      have := s.2.2
      simp [Strand.IsMarked, strandCross, h]
      omega

/-- The rotation of the subdivision is the relation between strands. -/
theorem isNextStrand_iff (s t : g.Strands) :
    g.IsNextStrand s t ↔ g.subdivision.σ s = t := by
  have ht := t.2.2
  have hs := s.2.2
  have hl := g.length_word_reverse s.1
  change _ ↔ (if h : (s.2 : ℕ) = 0 then g.first (G.σ s.1) else g.strandCross s h) = t
  by_cases h : (s.2 : ℕ) = 0
  · rw [dif_pos h]
    refine ⟨?_, fun e => ?_⟩
    · rintro (⟨-, h₂, h₁⟩ | ⟨h', -⟩)
      exacts [strand_ext h₁.symm h₂.symm, absurd h h']
    · subst e
      exact Or.inl ⟨h, rfl, rfl⟩
  · rw [dif_neg h]
    refine ⟨?_, fun e => ?_⟩
    · rintro (⟨h', -⟩ | ⟨-, h₁, h₂⟩)
      exacts [absurd h' h, strand_ext h₁.symm (by simp only [strandCross]; omega)]
    · subst e
      exact Or.inr ⟨h, rfl, by simp only [strandCross]; omega⟩

/-- The reversal of the subdivision is the relation between strands. -/
theorem isRev_iff (s t : g.Strands) : Strand.IsRev s t ↔ g.subdivision.τ s = t := by
  have hs := s.2.2
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun e => ?_⟩
  · exact strand_ext h₁.symm (show (g.word s.1).length - 1 - (s.2 : ℕ) = t.2 by omega)
  · subst e
    exact ⟨rfl, by show (s.2 : ℕ) + ((g.word s.1).length - 1 - s.2) + 1 = _; omega⟩

/-- The rotation on the first strands is that of the source. -/
theorem σ_pow_first (k : ℕ) (d : G.Dart) :
    (g.subdivision.σ ^ k) (g.first d) = g.first ((G.σ ^ k) d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    exact (dif_pos rfl : g.strandStep G.σ (g.first ((G.σ ^ k) d)) = _)

/-- At an interior point the rotation is an involution. -/
theorem σ_σ_of_ne_zero {s : g.Strands} (h : (s.2 : ℕ) ≠ 0) :
    g.subdivision.σ (g.subdivision.σ s) = s := by
  have := s.2.2
  have hl := g.length_word_reverse s.1
  have h₁ : g.subdivision.σ s = g.strandCross s h := dif_neg h
  rw [h₁]
  refine (dif_neg (show ((g.strandCross s h).2 : ℕ) ≠ 0 by simp only [strandCross]; omega)).trans ?_
  exact strand_ext (G.τ_τ _) (by simp only [strandCross]; omega)

/-- The first strand is injective. -/
theorem first_injective : Function.Injective g.first :=
  fun _ _ h => congrArg Sigma.fst h

/-- A strand at place zero is a first strand. -/
theorem eq_first {s : g.Strands} (h : (s.2 : ℕ) = 0) : s = g.first s.1 :=
  strand_ext rfl h

/-- The vertices of the subdivision. -/
theorem subdivision_sameVertex (s t : g.Strands) :
    g.subdivision.SameVertex s t ↔ Strand.SameVertex s t := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    by_cases h0 : (s.2 : ℕ) = 0
    · rw [eq_first g h0] at hk
      rw [← show g.first ((G.σ ^ k) s.1) = t from (g.σ_pow_first k s.1).symm.trans hk]
      exact Or.inl ⟨h0, rfl, ⟨k, by simp [first]⟩⟩
    · right
      refine ⟨h0, ?_⟩
      have key : ∀ k, (g.subdivision.σ ^ k) s = s ∨
          (g.subdivision.σ ^ k) s = g.subdivision.σ s := by
        intro k
        induction k with
        | zero => exact Or.inl rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with ih | ih <;> rw [ih]
          exacts [Or.inr rfl, Or.inl (g.σ_σ_of_ne_zero h0)]
      rcases key k with h' | h'
      · exact Or.inl (h'.symm.trans hk)
      · refine Or.inr ?_
        rcases (g.isNextStrand_iff s t).2 (h'.symm.trans hk) with ⟨h'', -⟩ | ⟨-, h₁, h₂⟩
        exacts [absurd h'' h0, ⟨h₁, h₂⟩]
  · rintro (⟨hs, ht, h⟩ | ⟨hs, h | ⟨h₁, h₂⟩⟩)
    · obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      refine ⟨k, ?_⟩
      rw [zpow_natCast, eq_first g hs, σ_pow_first, hk]
      exact (eq_first g ht).symm
    · subst h
      exact Equiv.Perm.SameCycle.refl _ _
    · refine ⟨1, ?_⟩
      rw [zpow_one]
      exact (g.isNextStrand_iff s t).1 (Or.inr ⟨hs, h₁, h₂⟩)

/-- The rotation between first strands takes as many steps as in the source. -/
theorem steps_first (a b : G.Dart) :
    g.subdivision.steps (g.first a) (g.first b) = G.steps a b := by
  have hiff : ∀ i, (0 < i ∧ (g.subdivision.σ ^ i) (g.first a) = g.first b) ↔
      (0 < i ∧ (G.σ ^ i) a = b) := fun i => by
    rw [σ_pow_first]
    exact and_congr_right fun _ => g.first_injective.eq_iff
  unfold steps
  by_cases h : ∃ i, 0 < i ∧ (G.σ ^ i) a = b
  · have h' : ∃ i, 0 < i ∧ (g.subdivision.σ ^ i) (g.first a) = g.first b :=
      h.imp fun i => (hiff i).2
    rw [dif_pos h]
    exact (dif_pos h').trans (find_eq_of h' ((hiff _).2 (Nat.find_spec h))
      fun n hn hn' => Nat.find_min h hn ((hiff _).1 hn'))
  · rw [dif_neg h]
    exact dif_neg fun h' => h (h'.imp fun i => (hiff i).1)

/-- Three darts follow each other in the subdivision only at a vertex of the source. -/
theorem subdivision_btw (a b c : g.Strands) :
    g.subdivision.Btw a b c ↔
      (a.2 : ℕ) = 0 ∧ (b.2 : ℕ) = 0 ∧ (c.2 : ℕ) = 0 ∧ G.Btw a.1 b.1 c.1 := by
  constructor
  · rintro ⟨hab, hac, nab, nac, hlt⟩
    rcases (g.subdivision_sameVertex a b).1 hab with ⟨ha, hb, h₁⟩ | ⟨ha, hb⟩
    · rcases (g.subdivision_sameVertex a c).1 hac with ⟨-, hc, h₂⟩ | ⟨ha', -⟩
      swap
      · exact absurd ha ha'
      refine ⟨ha, hb, hc, h₁, h₂, fun e => nab (strand_ext e (ha.trans hb.symm)),
        fun e => nac (strand_ext e (ha.trans hc.symm)), ?_⟩
      rwa [eq_first g ha, eq_first g hb, eq_first g hc, steps_first, steps_first] at hlt
    · rcases (g.subdivision_sameVertex a c).1 hac with ⟨ha', -, -⟩ | ⟨-, hc⟩
      · exact absurd ha' ha
      exfalso
      rcases hb with rfl | ⟨hb₁, hb₂⟩
      · exact nab rfl
      rcases hc with rfl | ⟨hc₁, hc₂⟩
      · exact nac rfl
      rw [show b = c from strand_ext (hb₁.trans hc₁.symm) (by omega)] at hlt
      exact _root_.lt_irrefl _ hlt
  · rintro ⟨ha, hb, hc, h₁, h₂, n₁, n₂, hlt⟩
    refine ⟨(g.subdivision_sameVertex a b).2 (Or.inl ⟨ha, hb, h₁⟩),
      (g.subdivision_sameVertex a c).2 (Or.inl ⟨ha, hc, h₂⟩), fun e => n₁ (congrArg Sigma.fst e),
      fun e => n₂ (congrArg Sigma.fst e), ?_⟩
    rwa [eq_first g ha, eq_first g hb, eq_first g hc, steps_first, steps_first]

/-- The dart under the reversed strand. -/
theorem over_strandRev (s : g.Strands) :
    Strand.over (g.strandRev s) = H.τ (Strand.over s) := by
  have := s.2.2
  simp only [Strand.over, strandRev, Fin.getElem_fin, g.word_τ, revWalk, List.getElem_map,
    List.getElem_reverse]
  congr 2
  omega

/-- The darts under neighbouring strands of one image meet. -/
theorem sameVertex_over_nextStrand (s : g.Strands) :
    H.SameVertex (Strand.over s) (Strand.over (g.nextStrand s)) := by
  by_cases h : (s.2 : ℕ) = 0
  · rw [show g.nextStrand s = g.first (G.σ s.1) from dif_pos h, eq_first g h]
    have := g.base_σ s.1
    rwa [g.base_eq, g.base_eq, List.head_eq_getElem, List.head_eq_getElem] at this
  · rw [show g.nextStrand s = g.strandCross s h from dif_neg h]
    have := s.2.2
    have hw := (g.isWalk s.1).sameVertex_getElem ((s.2 : ℕ) - 1) (by omega)
    have e : Strand.over (g.strandCross s h) =
        H.τ ((g.word s.1)[(s.2 : ℕ) - 1]'(by omega)) := by
      simp only [Strand.over, strandCross, Fin.getElem_fin, g.word_τ, revWalk, List.getElem_map,
        List.getElem_reverse]
      congr 2
      omega
    rw [e]
    unfold SameVertex at hw ⊢
    simpa [Strand.over, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)] using hw.symm

/-- The image of a dart under the subdivision: its strands. -/
def splitWord (d : G.Dart) : List g.subdivision.Dart :=
  List.ofFn fun i : Fin (g.word d).length => ⟨d, i⟩

/-- The image has the length of the old image. -/
theorem length_splitWord (d : G.Dart) : (g.splitWord d).length = (g.word d).length :=
  List.length_ofFn

/-- A strand of the subdivision lies over the strand of its place. -/
theorem over_split (x : Strand g.splitWord) :
    Strand.over x = ⟨x.1, ⟨x.2, g.length_splitWord x.1 ▸ x.2.2⟩⟩ := by
  simp [Strand.over, splitWord]

/-- Different strands of the subdivision lie over different darts. -/
theorem over_split_injective :
    Function.Injective (Strand.over : Strand g.splitWord → g.subdivision.Dart) := fun x y h => by
  rw [over_split, over_split] at h
  exact strand_ext (congrArg Sigma.fst h :) (congrArg (fun s : g.Strands => (s.2 : ℕ)) h :)

/-- Strands of the subdivision are at one vertex with the darts under them. -/
theorem split_sameVertex (x y : Strand g.splitWord) :
    Strand.SameVertex x y ↔ g.subdivision.SameVertex (Strand.over x) (Strand.over y) := by
  rw [subdivision_sameVertex, Strand.SameVertex, Strand.SameVertex,
    g.over_split_injective.eq_iff, over_split, over_split]
  dsimp only
  rw [← g.length_splitWord x.1]

/-- **The subdivision of the source.** -/
def split : FatMap G g.subdivision where
  base d := g.first d
  word := g.splitWord
  base_σ d := (g.subdivision_sameVertex _ _).2 (Or.inl ⟨rfl, rfl, ⟨1, by rw [zpow_one]; rfl⟩⟩)
  word_τ d := by
    refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
    · simp [splitWord, revWalk, g.length_word_reverse]
    · simp only [splitWord, revWalk, List.getElem_map, List.getElem_reverse, List.getElem_ofFn,
        List.length_ofFn]
      refine strand_ext rfl ?_
      show i = (g.word d).length - 1 - ((g.word d).length - 1 - i)
      simp [splitWord, g.length_word_reverse] at h₁
      omega
  isWalk d := by
    have hn := List.length_pos_of_ne_nil (g.word_ne_nil d)
    have hne : g.splitWord d ≠ [] := fun h => by
      have := g.length_splitWord d
      rw [h] at this
      simp at this
      omega
    refine isWalk_of_getElem hne ?_ (fun i h => ?_) ?_
    · rw [show (g.splitWord d).head hne = g.first d by
        rw [List.head_eq_getElem]; simp [splitWord, first]]
      exact Equiv.Perm.SameCycle.refl _ _
    · rw [length_splitWord] at h
      simp only [splitWord, List.getElem_ofFn]
      refine (g.subdivision_sameVertex _ _).2 (Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩)
      · show (g.word d).length - 1 - i ≠ 0
        omega
      · show d = G.τ (G.τ d)
        rw [G.τ_τ]
      · show (g.word d).length - 1 - i + (i + 1) = (g.word (G.τ d)).length
        rw [g.length_word_reverse]
        omega
    · rw [List.getLast_eq_getElem]
      simp only [splitWord, List.getElem_ofFn, List.length_ofFn]
      refine (g.subdivision_sameVertex _ _).2 (Or.inl ⟨?_, rfl, Equiv.Perm.SameCycle.refl _ _⟩)
      show (g.word d).length - 1 - ((g.word d).length - 1) = 0
      omega
  word_ne_nil d h := by
    have := g.length_splitWord d
    rw [h] at this
    exact g.word_ne_nil d (List.length_eq_zero_iff.1 this.symm)
  base_eq d := by
    rw [List.head_eq_getElem]
    simp [splitWord, first]
  lt _ _ := False
  lt_over _ _ h := h.elim
  lt_irrefl _ := id
  lt_trans _ _ _ h _ := h
  lt_total _ _ h hne := absurd (g.over_split_injective h) hne
  lt_rev _ _ _ _ _ _ h := h
  ordered a b c ha hb hc h := by
    refine Or.inl ((g.subdivision_btw _ _ _).2 ?_)
    rw [over_split, over_split, over_split]
    exact ⟨ha, hb, hc, h⟩
  noncrossing a b c d _ _ hab h _ := hab <| by
    rcases h with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h⟩
    · exact (g.split_sameVertex a b).2 h.1
    all_goals simp at h
  base_mem_marked d hd := ⟨rfl, hd⟩
  exists_marked_over h hh :=
    ⟨h.1, hh.2, (g.subdivision_sameVertex _ _).2
      (Or.inl ⟨rfl, hh.1, Equiv.Perm.SameCycle.refl _ _⟩)⟩
  marked_injective d _ d' _ h := by
    rcases (g.subdivision_sameVertex _ _).1 h with ⟨-, -, h⟩ | ⟨h, -⟩
    exacts [h, absurd rfl h]

/-- The image of a strand in the target: the dart under it. -/
def unitWord (s : g.subdivision.Dart) : List H.Dart :=
  [Strand.over s]

/-- A strand of the map dart to dart is a strand of the map. -/
theorem over_unit (x : Strand g.unitWord) :
    Strand.over x = Strand.over x.1 := by
  simp [Strand.over, unitWord]

/-- All strands of the map dart to dart are first strands. -/
theorem unit_snd (x : Strand g.unitWord) : (x.2 : ℕ) = 0 := by
  have := x.2.2
  simp only [unitWord, List.length_singleton] at this
  omega

/-- Strands of the map dart to dart are at one vertex as in the subdivision. -/
theorem unit_sameVertex (x y : Strand g.unitWord) :
    Strand.SameVertex x y ↔ g.subdivision.SameVertex x.1 y.1 :=
  ⟨fun h => h.elim (fun h => h.2.2) fun h => absurd (g.unit_snd x) h.1,
    fun h => Or.inl ⟨g.unit_snd x, g.unit_snd y, h⟩⟩

/-- The cyclic order over the target does not see the subdivision. -/
theorem unit_cycBtw (x y z : Strand g.unitWord) :
    CycBtw (fun u v : Strand g.unitWord => g.lt u.1 v.1) x y z ↔
      CycBtw g.lt x.1 y.1 z.1 := by
  simp only [CycBtw, over_unit]

/-- **The subdivision maps dart to dart into the target.** -/
def unit : FatMap g.subdivision H where
  base s := Strand.over s
  word := g.unitWord
  base_σ s := g.sameVertex_over_nextStrand s
  word_τ s := by
    show [Strand.over (g.strandRev s)] = _
    simp [over_strandRev, unitWord, revWalk]
  isWalk s := by
    refine ⟨Equiv.Perm.SameCycle.refl _ _, ?_⟩
    show H.SameVertex (H.τ (Strand.over _)) (Strand.over (g.strandRev s))
    rw [over_strandRev]
    exact Equiv.Perm.SameCycle.refl _ _
  word_ne_nil s := List.cons_ne_nil _ _
  base_eq s := rfl
  lt x y := g.lt x.1 y.1
  lt_over x y h := by rw [over_unit, over_unit]; exact g.lt_over _ _ h
  lt_irrefl x := g.lt_irrefl x.1
  lt_trans x y z := g.lt_trans x.1 y.1 z.1
  lt_total x y h hne := g.lt_total _ _ (by rwa [over_unit, over_unit] at h) fun e =>
    hne (strand_ext e ((g.unit_snd x).trans (g.unit_snd y).symm))
  lt_rev x y x' y' hx hy := g.lt_rev _ _ _ _ ((g.isRev_iff _ _).2 hx.1.symm)
    ((g.isRev_iff _ _).2 hy.1.symm)
  ordered a b c _ _ _ h := by
    obtain ⟨ha, hb, hc, h⟩ := (g.subdivision_btw _ _ _).1 h
    exact (g.unit_cycBtw a b c).2 (g.ordered _ _ _ ha hb hc h)
  noncrossing a b c d hac hbd hab h := fun h' =>
    g.noncrossing _ _ _ _
      ((g.subdivision_sameVertex _ _).1 ((g.unit_sameVertex a c).1 hac))
      ((g.subdivision_sameVertex _ _).1 ((g.unit_sameVertex b d).1 hbd))
      (fun e => hab ((g.unit_sameVertex a b).2 ((g.subdivision_sameVertex _ _).2 e)))
      ((g.unit_cycBtw a b c).1 h) ((g.unit_cycBtw c d a).1 h')
  base_mem_marked s hs := by
    rw [eq_first g hs.1]
    have := g.base_mem_marked s.1 hs.2
    rw [g.base_eq, List.head_eq_getElem] at this
    exact this
  exists_marked_over h hh := by
    obtain ⟨d, hd, hd'⟩ := g.exists_marked_over h hh
    refine ⟨g.first d, ⟨rfl, hd⟩, ?_⟩
    rw [g.base_eq, List.head_eq_getElem] at hd'
    exact hd'
  marked_injective s hs t ht h := by
    refine (g.subdivision_sameVertex _ _).2
      (Or.inl ⟨hs.1, ht.1, g.marked_injective _ hs.2 _ ht.2 ?_⟩)
    rw [g.base_eq, g.base_eq, List.head_eq_getElem, List.head_eq_getElem]
    rwa [eq_first g hs.1, eq_first g ht.1] at h

/-- The words of the map dart to dart have length one. -/
theorem length_unit_word (s : g.subdivision.Dart) : (g.unit.word s).length = 1 :=
  rfl

/-- Substituting the darts under the strands gives back the image. -/
theorem flatMap_split_word (d : G.Dart) :
    (g.split.word d).flatMap g.unit.word = g.word d := by
  show (g.splitWord d).flatMap g.unitWord = g.word d
  unfold unitWord
  rw [← List.map_eq_flatMap, splitWord, List.map_ofFn]
  exact List.ofFn_getElem

/-- The order of the map dart to dart is that of the strands. -/
theorem unit_lt_iff (x y : g.unit.Strands) : g.unit.lt x y ↔ g.lt x.1 y.1 :=
  Iff.rfl

/-- An interior point of an edge is unmarked. -/
theorem notMem_marked_of_ne_zero {s : g.Strands} (h : (s.2 : ℕ) ≠ 0) :
    s ∉ g.subdivision.marked :=
  fun hs => h hs.1

/-- The first strand keeps and reflects being marked. -/
theorem first_mem_marked_iff (d : G.Dart) :
    g.first d ∈ g.subdivision.marked ↔ d ∈ G.marked :=
  ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- The first strands keep their rotation. -/
theorem σ_first (d : G.Dart) : g.subdivision.σ (g.first d) = g.first (G.σ d) := by
  simpa using g.σ_pow_first 1 d

/-- The subdivision sends the tail of a dart to the tail of its first strand. -/
theorem split_base (d : G.Dart) : g.split.base d = g.first d :=
  rfl

/-- Every dart of the subdivision lies in the image of its dart. -/
theorem mem_split_word (s : g.subdivision.Dart) : s ∈ g.split.word s.1 := by
  show s ∈ g.splitWord s.1
  rw [splitWord, List.mem_ofFn]
  exact ⟨s.2, rfl⟩

end FatMap

end FatGraph

end Surface

end
