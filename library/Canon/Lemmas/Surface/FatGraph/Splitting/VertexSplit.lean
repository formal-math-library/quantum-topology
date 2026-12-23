/-
Splitting a vertex of a fat graph along an interval of its darts.
-/
import Canon.Lemmas.Surface.FatGraph.Collapse.Slide
import Canon.Lemmas.Surface.FatGraph.Efficient.Chord
import Canon.Lemmas.Surface.FatGraph.Splitting.Noncrossing

/-!
# Splitting a vertex along an interval

The darts `a`, `σ a`, …, `σ ^ k a` get a vertex of their own, joined by a new edge to the vertex
of the other darts.  Collapsing the new edge gives the graph back.

* `Surface.FatGraph.IntervalSplit`: an interval at a vertex, with darts outside it.
* `Surface.FatGraph.IntervalSplit.graph`: the split graph.
* `Surface.FatGraph.IntervalSplit.sameVertex_inl_iff`, `Surface.FatGraph.IntervalSplit.btw_inl`:
  its vertices and cyclic orders.
* `Surface.FatGraph.IntervalSplit.isEdgeCollapse`: the collapse of the new edge.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- An interval of the darts at a vertex, with two darts or more inside and a dart outside. -/
structure IntervalSplit (G : FatGraph) where
  /-- The first dart. -/
  first : G.Dart
  /-- The number of steps to the last dart. -/
  len : ℕ
  /-- There are two darts or more. -/
  len_pos : 0 < len
  /-- A dart is outside. -/
  len_lt : len + 1 < G.valence first

namespace IntervalSplit

variable (P : G.IntervalSplit)

/-- The last dart of the interval. -/
def last : G.Dart :=
  (G.σ ^ P.len) P.first

/-- The first dart outside the interval. -/
def beyond : G.Dart :=
  G.σ P.last

/-- The last dart outside the interval. -/
def before : G.Dart :=
  G.σ⁻¹ P.first

theorem pow_inj {i j : ℕ} (hi : i < G.valence P.first) (hj : j < G.valence P.first) :
    (G.σ ^ i) P.first = (G.σ ^ j) P.first ↔ i = j := by
  refine ⟨fun e => by_contra fun hne => ?_, fun e => e ▸ rfl⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact pow_ne_pow h (show j < i + G.steps P.first P.first from
      lt_of_lt_of_le hj (Nat.le_add_left _ _)) e
  · exact pow_ne_pow h (show i < j + G.steps P.first P.first from
      lt_of_lt_of_le hi (Nat.le_add_left _ _)) e.symm

theorem before_eq : P.before = (G.σ ^ (G.valence P.first - 1)) P.first := by
  have h := P.len_lt
  rw [before, Equiv.Perm.inv_eq_iff_eq, ← Equiv.Perm.mul_apply, ← pow_succ',
    Nat.sub_add_cancel (by omega)]
  exact (pow_steps (SameVertex.refl G P.first)).symm

theorem beyond_eq : P.beyond = (G.σ ^ (P.len + 1)) P.first := by
  rw [beyond, last, pow_succ', Equiv.Perm.mul_apply]

theorem last_ne_before : P.last ≠ P.before := by
  have h := P.len_lt
  rw [before_eq, last, ne_eq, P.pow_inj (by omega) (by omega)]
  omega

theorem first_ne_beyond : P.first ≠ P.beyond := fun e => by
  have h := P.len_lt
  rw [beyond_eq] at e
  have := (P.pow_inj (i := 0) (by omega) (by omega)).1 e
  omega

/-- The rotation of the split graph. -/
def splitσ : Equiv.Perm (G.Dart ⊕ Bool) where
  toFun
    | .inl x => if x = P.last then .inr true else if x = P.before then .inr false else .inl (G.σ x)
    | .inr true => .inl P.first
    | .inr false => .inl P.beyond
  invFun
    | .inl x =>
      if x = P.first then .inr true else if x = P.beyond then .inr false else .inl (G.σ⁻¹ x)
    | .inr true => .inl P.last
    | .inr false => .inl P.before
  left_inv := by
    rintro (x | _ | _)
    · by_cases h₁ : x = P.last
      · simp [h₁]
      by_cases h₂ : x = P.before
      · simp [h₂, P.last_ne_before.symm]
      have e₁ : G.σ x ≠ P.first := fun e => h₂ (by rw [before, ← e]; simp)
      have e₂ : G.σ x ≠ P.beyond := fun e => h₁ (G.σ.injective e)
      simp [h₁, h₂, e₁, e₂]
    · simp [P.first_ne_beyond.symm]
    · simp
  right_inv := by
    rintro (x | _ | _)
    · by_cases h₁ : x = P.first
      · simp [h₁]
      by_cases h₂ : x = P.beyond
      · simp [h₂, P.first_ne_beyond.symm]
      have e₁ : G.σ⁻¹ x ≠ P.last := fun e => h₂ (by rw [beyond, ← e]; simp)
      have e₂ : G.σ⁻¹ x ≠ P.before := fun e => h₁ ((G.σ⁻¹).injective e)
      simp only [if_neg h₁, if_neg h₂, if_neg e₁, if_neg e₂]
      simp
    · simp [P.last_ne_before.symm]
    · simp

/-- The graph in which the interval has a vertex of its own. -/
@[reducible] def graph : FatGraph where
  Dart := G.Dart ⊕ Bool
  σ := P.splitσ
  τ := Sum.map G.τ not
  τ_τ := by rintro (d | b) <;> simp [G.τ_τ]
  τ_ne := by rintro (d | b) <;> simp [G.τ_ne]
  marked := ∅
  σ_mem_marked := fun _ => Iff.rfl

/-- The darts which are sent to the interval. -/
def near : G.Dart ⊕ Bool → Prop
  | .inl x => ∃ i ≤ P.len, (G.σ ^ i) P.first = x
  | .inr b => b = true

/-- The dart of the old graph at the vertex to which a dart is collapsed. -/
def old : G.Dart ⊕ Bool → G.Dart
  | .inl x => x
  | .inr b => if b = true then P.first else P.beyond

theorem σ_inl {x : G.Dart} (h₁ : x ≠ P.last) (h₂ : x ≠ P.before) :
    P.graph.σ (.inl x) = .inl (G.σ x) :=
  show (if x = P.last then _ else if x = P.before then _ else _) = _ by rw [if_neg h₁, if_neg h₂]

theorem σ_last : P.graph.σ (.inl P.last) = .inr true :=
  if_pos rfl

theorem σ_before : P.graph.σ (.inl P.before) = .inr false :=
  show (if P.before = P.last then _ else if P.before = P.before then _ else _) = _ by
    rw [if_neg P.last_ne_before.symm, if_pos rfl]

theorem sameVertex_old (x : P.graph.Dart) : G.SameVertex (P.old x) (P.old (P.graph.σ x)) := by
  have hb : G.SameVertex P.first P.beyond := by
    rw [beyond_eq]; exact sameVertex_σ_pow _ _
  rcases x with x | _ | _
  · by_cases h₁ : x = P.last
    · subst h₁
      rw [σ_last]
      exact (sameVertex_σ_pow P.first P.len).symm
    by_cases h₂ : x = P.before
    · subst h₂
      rw [σ_before]
      refine SameVertex.trans ?_ hb
      show G.SameVertex P.before P.first
      simpa [before] using sameVertex_σ (G.σ⁻¹ P.first)
    · rw [σ_inl P h₁ h₂]
      exact sameVertex_σ x
  · exact SameVertex.refl G P.beyond
  · exact SameVertex.refl G P.first

theorem near_σ (x : P.graph.Dart) : P.near (P.graph.σ x) ↔ P.near x := by
  have h := P.len_lt
  rcases x with x | _ | _
  · by_cases h₁ : x = P.last
    · subst h₁
      rw [σ_last]
      exact iff_of_true rfl ⟨P.len, le_rfl, rfl⟩
    by_cases h₂ : x = P.before
    · subst h₂
      rw [σ_before]
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨i, hi, e⟩
      rw [before_eq, P.pow_inj (by omega) (by omega)] at e
      omega
    rw [σ_inl P h₁ h₂]
    constructor
    · rintro ⟨i, hi, e⟩
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact absurd (by rw [before, show P.first = G.σ x from e]; simp) h₂
      · refine ⟨i - 1, by omega, G.σ.injective ?_⟩
        rw [← e, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos]
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i + 1, ?_, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
      exact Nat.lt_of_le_of_ne hi fun e => h₁ (by rw [e]; rfl)
  · refine iff_of_false ?_ Bool.false_ne_true
    rintro ⟨i, hi, e⟩
    rw [beyond_eq, P.pow_inj (by omega) (by omega)] at e
    omega
  · exact iff_of_true ⟨0, Nat.zero_le _, rfl⟩ rfl

/-- What the vertices of the split graph keep. -/
theorem sameVertex_imp {x y : P.graph.Dart} (h : P.graph.SameVertex x y) :
    G.SameVertex (P.old x) (P.old y) ∧ (P.near x ↔ P.near y) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact ⟨SameVertex.refl G _, Iff.rfl⟩
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ⟨ih.1.trans (P.sameVertex_old _), ih.2.trans (P.near_σ _).symm⟩

theorem pow_inl_of_forall {x : G.Dart} :
    ∀ {i : ℕ}, (∀ j < i, (G.σ ^ j) x ≠ P.last ∧ (G.σ ^ j) x ≠ P.before) →
      (P.graph.σ ^ i) (.inl x) = .inl ((G.σ ^ i) x)
  | 0, _ => rfl
  | i + 1, h => by
    rw [pow_succ', Equiv.Perm.mul_apply,
      pow_inl_of_forall fun j hj => h j (hj.trans i.lt_succ_self),
      σ_inl P (h i i.lt_succ_self).1 (h i i.lt_succ_self).2, pow_succ', Equiv.Perm.mul_apply]

theorem pow_near {i : ℕ} (hi : i ≤ P.len) :
    (P.graph.σ ^ i) (.inl P.first) = .inl ((G.σ ^ i) P.first) := by
  have h := P.len_lt
  refine P.pow_inl_of_forall fun j hj => ?_
  rw [before_eq, last, ne_eq, ne_eq, P.pow_inj (by omega) (by omega),
    P.pow_inj (by omega) (by omega)]
  omega

theorem pow_far {i : ℕ} (hi : P.len + 1 + i < G.valence P.first) :
    (P.graph.σ ^ i) (.inl P.beyond) = .inl ((G.σ ^ i) P.beyond) := by
  refine P.pow_inl_of_forall fun j hj => ?_
  rw [before_eq, last, beyond_eq, ← Equiv.Perm.mul_apply, ← pow_add, ne_eq, ne_eq,
    P.pow_inj (by omega) (by omega), P.pow_inj (by omega) (by omega)]
  omega

theorem pow_other {x : G.Dart} (h : ¬ G.SameVertex P.first x) (i : ℕ) :
    (P.graph.σ ^ i) (.inl x) = .inl ((G.σ ^ i) x) := by
  refine P.pow_inl_of_forall fun j _ => ⟨fun e => h ?_, fun e => h ?_⟩
  · have h₁ : G.SameVertex x P.last := e ▸ sameVertex_σ_pow x j
    exact (sameVertex_σ_pow P.first P.len).trans h₁.symm
  · have h₁ : G.SameVertex x P.before := e ▸ sameVertex_σ_pow x j
    rw [before_eq] at h₁
    exact (sameVertex_σ_pow P.first _).trans h₁.symm

/-- **The vertices of the split graph.** -/
theorem sameVertex_inl_iff {x y : G.Dart} :
    P.graph.SameVertex (.inl x) (.inl y) ↔
      G.SameVertex x y ∧ (P.near (.inl x) ↔ P.near (.inl y)) := by
  refine ⟨fun h => P.sameVertex_imp h, fun ⟨hv, hn⟩ => ?_⟩
  by_cases hx : G.SameVertex P.first x
  · obtain ⟨i, hi, rfl⟩ := hx.exists_pow_lt
    obtain ⟨j, hj, rfl⟩ := (hx.trans hv).exists_pow_lt
    have hiff : ∀ n < G.valence P.first, (P.near (.inl ((G.σ ^ n) P.first)) ↔ n ≤ P.len) :=
      fun n hn' => ⟨fun ⟨m, hm, e⟩ => by
        have := (P.pow_inj (by have := P.len_lt; omega) hn').1 e; omega, fun h => ⟨n, h, rfl⟩⟩
    rw [hiff i hi, hiff j hj] at hn
    by_cases hin : i ≤ P.len
    · rw [← P.pow_near hin, ← P.pow_near (hn.1 hin)]
      exact (sameVertex_σ_pow _ _).symm.trans (sameVertex_σ_pow _ _)
    · have e : ∀ n, ¬ n ≤ P.len → n < G.valence P.first →
          (Sum.inl ((G.σ ^ n) P.first) : P.graph.Dart) =
            (P.graph.σ ^ (n - (P.len + 1))) (.inl P.beyond) := fun n hn₁ hn₂ => by
        rw [P.pow_far (by omega), beyond_eq, ← Equiv.Perm.mul_apply, ← pow_add,
          Nat.sub_add_cancel (by omega)]
      rw [e i hin hi, e j (fun h => hin (hn.2 h)) hj]
      exact (sameVertex_σ_pow _ _).symm.trans (sameVertex_σ_pow _ _)
  · obtain ⟨i, -, rfl⟩ := hv.exists_pow_lt
    rw [← P.pow_other hx i]
    exact sameVertex_σ_pow _ _

/-- A segment of a vertex of the split graph. -/
theorem btw_of_segment {x : G.Dart} {L i j l : ℕ} (hL : L ≤ G.valence x)
    (hseg : ∀ n < L, (P.graph.σ ^ n) (.inl x) = .inl ((G.σ ^ n) x))
    (hL' : ∀ n, 0 < n → n < L → (P.graph.σ ^ n) (.inl x) ≠ .inl x)
    (hi : i < L) (hj : j < L) (hl : l < L)
    (h : P.graph.Btw (.inl ((G.σ ^ i) x)) (.inl ((G.σ ^ j) x)) (.inl ((G.σ ^ l) x))) :
    G.Btw ((G.σ ^ i) x) ((G.σ ^ j) x) ((G.σ ^ l) x) := by
  have hN : L ≤ P.graph.valence (.inl x) := by
    by_contra hlt
    exact hL' _ (valence_pos _) (not_le.1 hlt) (pow_steps (SameVertex.refl _ _))
  rw [← hseg i hi, ← hseg j hj, ← hseg l hl,
    btw_pow_iff (hi.trans_le hN) (hj.trans_le hN) (hl.trans_le hN)] at h
  exact (btw_pow_iff (hi.trans_le hL) (hj.trans_le hL) (hl.trans_le hL)).2 h

/-- **The cyclic orders of the split graph are those of the graph.** -/
theorem btw_inl {x y z : G.Dart} (h : P.graph.Btw (.inl x) (.inl y) (.inl z)) :
    G.Btw x y z := by
  obtain ⟨hxy, hny⟩ := P.sameVertex_inl_iff.1 h.1
  obtain ⟨hxz, hnz⟩ := P.sameVertex_inl_iff.1 h.2.1
  have hlen := P.len_lt
  by_cases hx : G.SameVertex P.first x
  · obtain ⟨i, hi, rfl⟩ := hx.exists_pow_lt
    obtain ⟨j, hj, rfl⟩ := (hx.trans hxy).exists_pow_lt
    obtain ⟨l, hl, rfl⟩ := (hx.trans hxz).exists_pow_lt
    have hiff : ∀ n < G.valence P.first, (P.near (.inl ((G.σ ^ n) P.first)) ↔ n ≤ P.len) :=
      fun n hn' => ⟨fun ⟨m, hm, e⟩ => by
        have := (P.pow_inj (by omega) hn').1 e; omega, fun h => ⟨n, h, rfl⟩⟩
    rw [hiff i hi, hiff j hj] at hny
    rw [hiff i hi, hiff l hl] at hnz
    by_cases hin : i ≤ P.len
    · refine P.btw_of_segment (L := P.len + 1) (by omega) (fun n hn => P.pow_near (by omega))
        (fun n h0 hn e => ?_) (by omega) (by have := hny.1 hin; omega)
        (by have := hnz.1 hin; omega) h
      rw [P.pow_near (by omega)] at e
      have e' : (G.σ ^ n) P.first = (G.σ ^ 0) P.first := Sum.inl.inj e
      have := (P.pow_inj (by omega) (by omega)).1 e'
      omega
    · have e : ∀ n, ¬ n ≤ P.len →
          (G.σ ^ n) P.first = (G.σ ^ (n - (P.len + 1))) P.beyond := fun n hn₁ => by
        rw [beyond_eq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
      have hvb : G.valence P.beyond = G.valence P.first := by
        rw [beyond_eq]
        exact valence_σ_pow _ _
      rw [e i hin, e j (fun h => hin (hny.2 h)), e l (fun h => hin (hnz.2 h))] at h ⊢
      refine P.btw_of_segment (L := G.valence P.first - (P.len + 1)) (by omega)
        (fun n hn => P.pow_far (by omega)) (fun n h0 hn e' => ?_) (by omega) (by omega) (by omega) h
      rw [P.pow_far (by omega)] at e'
      have e'' := Sum.inl.inj e'
      rw [beyond_eq, ← Equiv.Perm.mul_apply, ← pow_add,
        P.pow_inj (by omega) (by omega)] at e''
      omega
  · obtain ⟨j, hj, rfl⟩ := hxy.exists_pow_lt
    obtain ⟨l, hl, rfl⟩ := hxz.exists_pow_lt
    exact P.btw_of_segment (i := 0) le_rfl (fun n _ => P.pow_other hx n) (fun n h0 hn e => by
      rw [P.pow_other hx] at e
      exact pow_ne_pow (i := 0) (a := x) h0
        (show n < 0 + G.steps x x by simpa [valence] using hn) (Sum.inl.inj e).symm)
      (valence_pos x) hj hl h

/-- The map onto the graph which collapses the new edge. -/
def collapse : WalkMap P.graph G where
  base := P.old
  word
    | .inl x => [x]
    | .inr _ => []
  base_σ := P.sameVertex_old
  word_τ := by rintro (x | b) <;> rfl
  isWalk := by
    have hb : G.SameVertex P.first P.beyond := by
      rw [beyond_eq]; exact sameVertex_σ_pow _ _
    rintro (x | _ | _)
    · exact isWalk_singleton x
    · exact hb.symm
    · exact hb

/-- **The new edge can be collapsed.** -/
theorem isEdgeCollapse : P.collapse.IsEdgeCollapse (.inr true : P.graph.Dart) := by
  refine ⟨fun k => ?_, Or.inl Sum.inl_ne_inr, ?_, ?_, fun d => ⟨.inl d, rfl⟩, ?_,
    WalkMap.next_eq_of_chain ?_⟩
  · exact Bool.false_ne_true ((P.sameVertex_imp k).2.1 rfl)
  · rintro (d | _ | _) <;> simp [collapse]
  · rintro (d | b) <;> simp [collapse]
  · rintro (d | b) (e | c) a' h h' <;> simp [collapse] at h h'
    rw [h, h']
  rintro (d | b) a' h <;> simp [collapse] at h
  subst h
  by_cases h₁ : G.τ d = P.last
  · refine ⟨2, by omega, fun i h0 hi => ?_, ?_⟩
    · interval_cases i
      show P.collapse.word (P.graph.σ (.inl (G.τ d))) = []
      rw [h₁, σ_last]
      rfl
    · show P.collapse.word (P.graph.σ (P.graph.τ (P.graph.σ (.inl (G.τ d))))) = [G.next d]
      rw [h₁, σ_last, next, h₁]
      rfl
  by_cases h₂ : G.τ d = P.before
  · refine ⟨2, by omega, fun i h0 hi => ?_, ?_⟩
    · interval_cases i
      show P.collapse.word (P.graph.σ (.inl (G.τ d))) = []
      rw [h₂, σ_before]
      rfl
    · show P.collapse.word (P.graph.σ (P.graph.τ (P.graph.σ (.inl (G.τ d))))) = [G.next d]
      rw [h₂, σ_before, next, h₂, before]
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
      rfl
  · refine ⟨1, Nat.one_pos, fun i h0 hi => by omega, ?_⟩
    show P.collapse.word (P.graph.σ (.inl (G.τ d))) = [G.next d]
    rw [σ_inl P h₁ h₂]
    rfl

/-- No vertex of the split graph has valence one. -/
theorem σ_ne (hG : ∀ d, G.σ d ≠ d) (x : P.graph.Dart) : P.graph.σ x ≠ x := by
  rcases x with x | _ | _
  · by_cases h₁ : x = P.last
    · subst h₁
      rw [σ_last]
      exact Sum.inr_ne_inl
    by_cases h₂ : x = P.before
    · subst h₂
      rw [σ_before]
      exact Sum.inr_ne_inl
    rw [σ_inl P h₁ h₂]
    exact fun e => hG x (Sum.inl.inj e)
  · exact Sum.inl_ne_inr
  · exact Sum.inl_ne_inr

end IntervalSplit

end FatGraph

end Surface

end
