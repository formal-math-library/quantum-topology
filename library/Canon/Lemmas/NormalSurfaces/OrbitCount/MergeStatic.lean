/-
Counting the orbits of interval pairings: the merge and static steps keep the census.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.Fold
import Canon.Lemmas.NormalSurfaces.OrbitCount.Merge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# The census of a state

The orbits found so far together with the census of what remains form the total of a state.  The
start has the census of the given system as total, and merging two pairings or removing the points
above all tops keeps validity and the total.
-/

namespace NormalSurfaces.OrbitCount

open Relation Finset

/-- The relation of a system at the start: its edges and a loop at each marked point. -/
def InitialGen (N : ℕ) (ps : List Pairing) (mark : List (ℕ × ℤ)) (u v : ℕ × Bool) : Prop :=
  (∃ p ∈ ps, p.Edge u v) ∨ u.1 < N ∧ 0 < valueAt mark u.1 ∧ v.1 = u.1 ∧ v.2 = !u.2

/-- The multiset that a list of orbits with their numbers describes. -/
def expand {M : Type*} (L : List (ℕ × M × Bool)) : Multiset (M × Bool) :=
  (L.map fun x => Multiset.replicate x.1 x.2).sum

/-- The relation is preserved by exchanging the lifts. -/
theorem isEven_initialGen (N : ℕ) (ps : List Pairing) (mark : List (ℕ × ℤ)) :
    IsEven (InitialGen N ps mark) := by
  rintro u v (⟨p, hp, h⟩ | ⟨h₁, h₂, h₃, h₄⟩)
  · exact .inl ⟨p, hp, Pairing.isEven_edge u v h⟩
  · exact .inr ⟨h₁, h₂, h₃, by simp [h₄]⟩

/-- More pairings generate more. -/
theorem eqvGen_listEdge_mono {ps ps' : List Pairing} {L L' : List (ℕ × ℕ)} (h : ps ⊆ ps')
    (hL : L ⊆ L') {u v : ℕ × Bool} (huv : EqvGen (ListEdge ps L) u v) :
    EqvGen (ListEdge ps' L') u v := by
  refine EqvGen.eqvGen_le ?_ _ _ huv
  rintro u v (⟨p, hp, he⟩ | ⟨l, hl, he⟩)
  · exact .rel _ _ (.inl ⟨p, h hp, he⟩)
  · exact .rel _ _ (.inr ⟨l, hL hl, he⟩)

/-- A marked interval counts positively. -/
theorem valueAt_markJumps_pos {L : List (ℕ × ℕ)} (hL : ∀ l ∈ L, l.1 ≤ l.2) (i : ℕ) :
    0 ≤ valueAt (markJumps L) i ∧
      (0 < valueAt (markJumps L) i ↔ ∃ l ∈ L, l.1 ≤ i ∧ i < l.2) := by
  rw [valueAt_markJumps L hL]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  simp [List.countP_pos_iff]

/-- Replacing pairings by others with the same orbits, and adding the marks that go with them,
keeps the generated relation. -/
theorem eqvGen_replace {N : ℕ} {ps ps' : List Pairing} {L : List (ℕ × ℕ)}
    {mark : List (ℕ × ℤ)} (hmark : ∀ i < N, 0 ≤ valueAt mark i)
    (hL : ∀ l ∈ L, l.1 ≤ l.2 ∧ l.2 ≤ N)
    (hps : ∀ u v, EqvGen (ListEdge ps []) u v ↔ EqvGen (ListEdge ps' L) u v) (u v : ℕ × Bool) :
    EqvGen (InitialGen N ps mark) u v ↔
      EqvGen (InitialGen N ps' (mark ++ markJumps L)) u v := by
  have hpos := fun i => valueAt_markJumps_pos (fun l hl => (hL l hl).1) i
  refine eqvGen_congr ?_ ?_ u v
  · rintro a b (⟨p, hp, h⟩ | ⟨h₁, h₂, h₃⟩)
    · refine EqvGen.eqvGen_le ?_ _ _ ((hps a b).1 (.rel _ _ (.inl ⟨p, hp, h⟩)))
      rintro x y (⟨q, hq, hxy⟩ | ⟨l, hl, h₁, h₂, h₃⟩)
      · exact .rel _ _ (.inl ⟨q, hq, hxy⟩)
      · have hx : x.1 < N := h₂.trans_le (hL l hl).2
        refine .rel _ _ (.inr ⟨hx, ?_, h₃⟩)
        rw [valueAt_append]
        have := (hpos x.1).2.2 ⟨l, hl, h₁, h₂⟩
        have := hmark _ hx
        omega
    · refine .rel _ _ (.inr ⟨h₁, ?_, h₃⟩)
      rw [valueAt_append]
      have := (hpos a.1).1
      omega
  · have lift : ∀ a b, ListEdge ps' L a b → EqvGen (InitialGen N ps mark) a b := fun a b h =>
      EqvGen.eqvGen_le (fun x y hxy => by
        rcases hxy with ⟨q, hq, hxy⟩ | ⟨l, hl, -⟩
        · exact .rel _ _ (.inl ⟨q, hq, hxy⟩)
        · simp at hl) _ _ ((hps a b).2 (.rel _ _ h))
    rintro a b (⟨p, hp, h⟩ | ⟨h₁, h₂, h₃, h₄⟩)
    · exact lift a b (.inl ⟨p, hp, h⟩)
    · by_cases hm : 0 < valueAt mark a.1
      · exact .rel _ _ (.inr ⟨h₁, hm, h₃, h₄⟩)
      · rw [valueAt_append] at h₂
        obtain ⟨l, hl, h₅, h₆⟩ := (hpos a.1).2.1 (by omega)
        exact lift a b (.inr ⟨l, hl, h₅, h₆, h₃, h₄⟩)

/-- What is below the least of some numbers is below each of them. -/
theorem lt_foldl_min_iff (l : List ℕ) (a i : ℕ) :
    i < l.foldl min a ↔ i < a ∧ ∀ p ∈ l, i < p := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp [ih, and_assoc]

namespace Pairing

/-- A normal pairing links only points below its top. -/
theorem IsNormal.edge_lt {p : Pairing} (hp : p.IsNormal) {u v : ℕ × Bool} (h : p.Edge u v) :
    u.1 < p.top ∧ v.1 < p.top := by
  obtain ⟨x, hx, h₁, h₂, -⟩ := h
  have := hp.low_lt_high
  have := image_lt_top (p := p) hx
  simp only [top] at *
  omega

end Pairing

namespace State

variable {M : Type*} [AddCommGroup M] {s : State M}

/-- The orbits found and the census of what remains. -/
noncomputable def total (s : State M) : Multiset (M × Bool) :=
  expand s.found + census s.bound s.Gen (valueAt s.weight)

/-- The greatest top is the least bound on the tops. -/
theorem maxTop_le_iff {ps : List Pairing} {n : ℕ} : maxTop ps ≤ n ↔ ∀ p ∈ ps, p.top ≤ n := by
  suffices H : ∀ (ps : List Pairing) (a : ℕ),
      (ps.map Pairing.top).foldl max a ≤ n ↔ a ≤ n ∧ ∀ p ∈ ps, p.top ≤ n by
    simp [maxTop, H]
  intro ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro a
    simp only [List.map_cons, List.foldl_cons, ih, List.forall_mem_cons, max_le_iff, and_assoc]

omit [AddCommGroup M] in
/-- The relation of a state is that of its pairings and marks. -/
theorem gen_eq : s.Gen = InitialGen s.bound s.pairings s.mark := rfl

omit [AddCommGroup M] in
/-- A state starts valid. -/
theorem isValid_start {N : ℕ} {ps : List Pairing}
    (hps : ∀ p ∈ ps, p.low + p.width ≤ N ∧ p.high + p.width ≤ N) (weight : List (ℕ × M))
    {mark : List (ℕ × ℤ)} (hmark : ∀ i < N, 0 ≤ valueAt mark i) :
    (start N ps weight mark).IsValid := by
  constructor
  · intro p hp
    simp only [start, List.mem_filterMap, List.mem_map] at hp
    obtain ⟨_, ⟨q, hq, rfl⟩, hpq⟩ := hp
    exact (Pairing.normalise_valid (hps q hq).1 (hps q hq).2).1 p hpq
  · intro i hi
    simp only [start, valueAt_append]
    have := hmark i hi
    have := (valueAt_markJumps_pos (L := (ps.map Pairing.normalise).flatMap Prod.snd) ?_ i).1
    · omega
    · intro l hl
      simp only [List.mem_flatMap, List.mem_map] at hl
      obtain ⟨_, ⟨q, hq, rfl⟩, hl⟩ := hl
      exact ((Pairing.normalise_valid (hps q hq).1 (hps q hq).2).2 l hl).1

/-- The census at the start is that of the given system. -/
theorem total_start {N : ℕ} {ps : List Pairing}
    (hps : ∀ p ∈ ps, p.low + p.width ≤ N ∧ p.high + p.width ≤ N) (weight : List (ℕ × M))
    {mark : List (ℕ × ℤ)} (hmark : ∀ i < N, 0 ≤ valueAt mark i) :
    (start N ps weight mark).total = census N (InitialGen N ps mark) (valueAt weight) := by
  rw [total, start, gen_eq]
  simp only [expand, List.map_nil, List.sum_nil, zero_add]
  refine census_congr (fun u v _ => (eqvGen_replace hmark ?_ ?_ u v).symm) fun _ _ => rfl
  · intro l hl
    simp only [List.mem_flatMap, List.mem_map] at hl
    obtain ⟨_, ⟨q, hq, rfl⟩, hl⟩ := hl
    exact (Pairing.normalise_valid (hps q hq).1 (hps q hq).2).2 l hl
  · refine eqvGen_congr ?_ ?_
    · rintro a b (⟨p, hp, h⟩ | ⟨l, hl, -⟩)
      · refine eqvGen_listEdge_mono ?_ ?_ ((Pairing.normalise_eqv a b).1 (.rel _ _ h))
        · intro q hq
          simp only [List.mem_filterMap, List.mem_map]
          exact ⟨p.normalise, ⟨p, hp, rfl⟩, by simpa using hq⟩
        · intro l hl
          simp only [List.mem_flatMap, List.mem_map]
          exact ⟨p.normalise, ⟨p, hp, rfl⟩, hl⟩
      · simp at hl
    · intro a b h
      obtain ⟨p, hp, hab⟩ : ∃ p ∈ ps, EqvGen p.Edge a b := by
        rcases h with ⟨q, hq, h⟩ | ⟨l, hl, h⟩
        · simp only [List.mem_filterMap, List.mem_map] at hq
          obtain ⟨_, ⟨p, hp, rfl⟩, hpq⟩ := hq
          exact ⟨p, hp, (Pairing.normalise_eqv a b).2 (.rel _ _ (.inl ⟨q, by simp [hpq], h⟩))⟩
        · simp only [List.mem_flatMap, List.mem_map] at hl
          obtain ⟨_, ⟨p, hp, rfl⟩, hpl⟩ := hl
          exact ⟨p, hp, (Pairing.normalise_eqv a b).2 (.rel _ _ (.inr ⟨l, hpl, h⟩))⟩
      exact EqvGen.eqvGen_le (fun x y hxy => .rel _ _ (.inl ⟨p, hp, hxy⟩)) _ _ hab

/-- Merging keeps validity and the census. -/
theorem mergeStep_spec (hs : s.IsValid) {p q : Pairing} (hpq : (p, q) ∈ s.mergeable) :
    (s.mergeStep p q).IsValid ∧ (s.mergeStep p q).total = s.total := by
  simp only [mergeable, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq] at hpq
  obtain ⟨p', hp, q', ⟨hq, hm⟩, rfl, rfl⟩ := hpq
  obtain ⟨hpn, hpt⟩ := hs.1 p' hp
  obtain ⟨hqn, hqt⟩ := hs.1 q' (List.mem_of_mem_erase hq)
  obtain ⟨hn, htop, hL⟩ := Pairing.merge_valid hpn hqn hm
  have hperm : s.pairings.Perm (p' :: q' :: (s.pairings.erase p').erase q') :=
    (List.perm_cons_erase hp).trans ((List.perm_cons_erase hq).cons p')
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro r hr
    simp only [mergeStep, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨hn, htop.trans_le (max_le hpt hqt)⟩
    · exact hs.1 r (List.mem_of_mem_erase (List.mem_of_mem_erase hr))
  · intro i hi
    have := (valueAt_markJumps_pos (fun l hl => (hL l hl).1) i).1
    have := hs.2 i hi
    simp only [mergeStep, valueAt_append]
    omega
  · simp only [total, gen_eq, mergeStep]
    congr 1
    refine census_congr (fun u v _ => (eqvGen_replace hs.2
      (fun l hl => ⟨(hL l hl).1, (hL l hl).2.trans (max_le hpt hqt)⟩) ?_ u v).symm) fun _ _ => rfl
    refine eqvGen_congr ?_ ?_
    · rintro a b (⟨r, hr, h⟩ | ⟨l, hl, -⟩)
      · rcases List.mem_cons.1 (hperm.subset hr) with rfl | hr'
        · refine eqvGen_listEdge_mono (List.cons_subset_cons _ (List.nil_subset _))
            (List.Subset.refl _) ((Pairing.merge_eqv hpn hqn hm a b).1 ?_)
          exact .rel _ _ (.inl ⟨_, List.mem_cons_self, h⟩)
        rcases List.mem_cons.1 hr' with rfl | hr'
        · refine eqvGen_listEdge_mono (List.cons_subset_cons _ (List.nil_subset _))
            (List.Subset.refl _) ((Pairing.merge_eqv hpn hqn hm a b).1 ?_)
          exact .rel _ _ (.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
        · exact .rel _ _ (.inl ⟨r, List.mem_cons_of_mem _ hr', h⟩)
      · simp at hl
    · intro a b h
      have hsub : [p', q'] ⊆ s.pairings := by
        simp [hp, List.mem_of_mem_erase hq]
      rcases h with ⟨r, hr, h⟩ | hloop
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact eqvGen_listEdge_mono hsub (List.Subset.refl _)
            ((Pairing.merge_eqv hpn hqn hm a b).2 (.rel _ _ (.inl ⟨_, List.mem_cons_self, h⟩)))
        · exact .rel _ _ (.inl ⟨r, List.mem_of_mem_erase (List.mem_of_mem_erase hr), h⟩)
      · exact eqvGen_listEdge_mono hsub (List.Subset.refl _)
          ((Pairing.merge_eqv hpn hqn hm a b).2 (.rel _ _ (.inr hloop)))

omit [AddCommGroup M] in
/-- The pieces between consecutive cuts cover `[e, N)`: a function that is constant between
given places is listed by the cuts, each with the distance to the next one. -/
theorem expand_cuts (F : ℕ → M × Bool) {e N : ℕ} (P : List ℕ)
    (hF : ∀ b i, b ≤ i → (∀ c ∈ P, ¬(b < c ∧ c ≤ i)) → F i = F b) :
    expand ((e :: P.filter fun c => decide (e < c) && decide (c < N)).dedup.map fun b =>
        (((e :: P.filter fun c => decide (e < c) && decide (c < N)).dedup.filter
          fun c => b < c).foldl min N - b, F b)) =
      (Ico e N).val.map F := by
  classical
  set cuts := (e :: P.filter fun c => decide (e < c) && decide (c < N)).dedup with hcuts
  have hmem : ∀ c, c ∈ cuts ↔ c = e ∨ c ∈ P ∧ e < c ∧ c < N := by
    intro c
    simp [hcuts]
  have hnext : ∀ b i, (i < (cuts.filter fun c => b < c).foldl min N ↔
      i < N ∧ ∀ c ∈ cuts, b < c → i < c) := fun b i => by simp [lt_foldl_min_iff]
  have hpiece : ∀ b ∈ cuts.toFinset,
      ∀ i ∈ Ico b ((cuts.filter fun c => b < c).foldl min N), F i = F b := by
    intro b hb i hi
    rw [mem_Ico, hnext] at hi
    refine hF b i hi.1 fun c hc ⟨hbc, hci⟩ => ?_
    have := (hmem b).1 (List.mem_toFinset.1 hb)
    have := hi.2.2 c ((hmem _).2 (.inr ⟨hc, by omega, by omega⟩)) hbc
    omega
  have hcover : Ico e N = cuts.toFinset.biUnion
      fun b => Ico b ((cuts.filter fun c => b < c).foldl min N) := by
    ext i
    simp only [mem_biUnion, mem_Ico, List.mem_toFinset, hnext]
    constructor
    · rintro ⟨hei, hiN⟩
      have hne : ((cuts.toFinset).filter (· ≤ i)).Nonempty := ⟨e, by simp [hmem, hei]⟩
      have hmax := max'_mem _ hne
      simp only [mem_filter, List.mem_toFinset] at hmax
      refine ⟨_, hmax.1, hmax.2, hiN, fun c hc hlt => ?_⟩
      by_contra hci
      have := le_max' ((cuts.toFinset).filter (· ≤ i)) c (by simp [hc]; omega)
      omega
    · rintro ⟨b, hb, hbi, hiN, -⟩
      have := (hmem b).1 hb
      omega
  rw [expand, List.map_map, ← List.sum_toFinset _ (List.nodup_dedup _)]
  calc ∑ b ∈ cuts.toFinset, _
      = ∑ b ∈ cuts.toFinset,
          ∑ i ∈ Ico b ((cuts.filter fun c => b < c).foldl min N), {F i} := by
        refine sum_congr rfl fun b hb => ?_
        rw [sum_congr rfl fun i hi => by rw [hpiece b hb i hi], sum_const, Nat.card_Ico,
          Multiset.nsmul_singleton]
        rfl
    _ = ∑ i ∈ Ico e N, {F i} := by
        rw [hcover, sum_biUnion]
        intro a ha b hb hab
        simp only [Function.onFun, Finset.disjoint_left, mem_Ico, hnext]
        rintro i ⟨hai, -, ha'⟩ ⟨hbi, -, hb'⟩
        rcases lt_trichotomy a b with h | h | h
        · have := ha' b (List.mem_toFinset.1 hb) h; omega
        · exact hab h
        · have := hb' a (List.mem_toFinset.1 ha) h; omega
    _ = _ := by
        rw [← Finset.sum_map_val,
          ← Multiset.sum_map_singleton ((Ico e N).val.map F), Multiset.map_map]
        rfl

omit [AddCommGroup M] in
/-- The orbits do not cross a number above all tops: below it they are those of the system cut
there, above it they are single marked or unmarked points. -/
private theorem static_classes (hs : s.IsValid) {e : ℕ} (he : ∀ p ∈ s.pairings, p.top ≤ e) :
    ∀ u v, EqvGen s.Gen u v →
      u.1 < e ∧ v.1 < e ∧
          EqvGen (InitialGen e s.pairings (s.mark.filter fun j => j.1 < e)) u v ∨
        e ≤ u.1 ∧ v.1 = u.1 ∧ (u.2 = v.2 ∨ u.1 < s.bound ∧ 0 < valueAt s.mark u.1) := by
  intro u v h
  induction h with
  | rel u v h =>
    by_cases hu : u.1 < e
    · left
      rcases h with ⟨p, hp, h⟩ | ⟨h₁, h₂, h₃⟩
      · have := (hs.1 p hp).1.edge_lt h
        have := he p hp
        exact ⟨hu, by omega, .rel _ _ (.inl ⟨p, hp, h⟩)⟩
      · refine ⟨hu, by omega, .rel _ _ (.inr ⟨hu, ?_, h₃⟩)⟩
        rwa [valueAt_filter_lt _ hu]
    · right
      rcases h with ⟨p, hp, h⟩ | ⟨h₁, h₂, h₃, -⟩
      · have := (hs.1 p hp).1.edge_lt h
        have := he p hp
        omega
      · exact ⟨Nat.le_of_not_lt hu, h₃, .inr ⟨h₁, h₂⟩⟩
  | refl u =>
    by_cases hu : u.1 < e
    · exact .inl ⟨hu, hu, .refl _⟩
    · exact .inr ⟨Nat.le_of_not_lt hu, rfl, .inl rfl⟩
  | symm u v _ ih =>
    rcases ih with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · exact .inl ⟨h₂, h₁, .symm _ _ h₃⟩
    · exact .inr ⟨h₂ ▸ h₁, h₂.symm, h₃.imp Eq.symm fun h => h₂ ▸ h⟩
  | trans u v w _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;> rcases ih₂ with ⟨h₄, h₅, h₆⟩ | ⟨h₄, h₅, h₆⟩
    · exact .inl ⟨h₁, h₅, .trans _ _ _ h₃ h₆⟩
    · omega
    · omega
    · refine .inr ⟨h₁, h₅.trans h₂, ?_⟩
      rcases h₃ with h₃ | h₃
      · rcases h₆ with h₆ | h₆
        · exact .inl (h₃.trans h₆)
        · exact .inr (h₂ ▸ h₆)
      · exact .inr h₃

/-- Removing the points above all tops keeps validity and the census. -/
theorem staticStep_spec (hs : s.IsValid) {e : ℕ} (he : ∀ p ∈ s.pairings, p.top ≤ e)
    (heN : e ≤ s.bound) : (s.staticStep e).IsValid ∧ (s.staticStep e).total = s.total := by
  classical
  refine ⟨⟨fun p hp => ⟨(hs.1 p hp).1, he p hp⟩, fun i hi => ?_⟩, ?_⟩
  · simp only [staticStep] at hi ⊢
    rw [valueAt_filter_lt _ hi]
    exact hs.2 i (hi.trans_le heN)
  -- the edges do not cross the cut
  have hG : ∀ u v, s.Gen u v → u.1 = v.1 ∨ u.1 < e ∧ v.1 < e := by
    rintro u v (⟨p, hp, h⟩ | ⟨-, -, h, -⟩)
    · have := (hs.1 p hp).1.edge_lt h
      have := he p hp
      exact .inr ⟨by omega, by omega⟩
    · exact .inl h.symm
  set T := InitialGen e s.pairings (s.mark.filter fun j => j.1 < e) with hT
  have hnew : ∀ u v, T u v → s.Gen u v := by
    rintro u v (⟨p, hp, h⟩ | ⟨h₁, h₂, h₃⟩)
    · exact .inl ⟨p, hp, h⟩
    · rw [valueAt_filter_lt _ h₁] at h₂
      exact .inr ⟨h₁.trans_le heN, h₂, h₃⟩
  have hold := static_classes hs he
  have hodd : ∀ i ∈ Ico e s.bound,
      EqvGen s.Gen (i, false) (i, true) ↔ 0 < valueAt s.mark i := by
    intro i hi
    rw [mem_Ico] at hi
    refine ⟨fun h => ?_, fun h => .rel _ _ (.inr ⟨hi.2, h, rfl, rfl⟩)⟩
    rcases hold _ _ h with h | ⟨-, -, h | h⟩
    · exact absurd h.1 hi.1.not_gt
    · simp at h
    · exact h.2
  simp only [total, staticStep]
  rw [census_static heN hG, census_congr (G := s.Gen) (G' := T) (N := e)
    (f := valueAt s.weight) (f' := valueAt (s.weight.filter fun j => j.1 < e))
    (fun u v hu => ⟨fun h => ?_, EqvGen.eqvGen_le (fun a b h => .rel _ _ (hnew a b h)) _ _⟩)
    fun i hi => (valueAt_filter_lt _ hi).symm]
  · rw [show (⟨e, s.pairings, s.weight.filter fun j => j.1 < e, s.mark.filter fun j => j.1 < e,
      _⟩ : State M).Gen = T from rfl]
    rw [add_comm (census e T _), ← add_assoc]
    congr 1
    rw [expand, List.map_append, List.sum_append]
    congr 1
    rw [show (Ico e s.bound).val.map (fun i => (valueAt s.weight i,
        decide (EqvGen s.Gen (i, false) (i, true)))) = (Ico e s.bound).val.map fun i =>
          (valueAt s.weight i, decide (0 < valueAt s.mark i)) from
      Multiset.map_congr rfl fun i hi => by simp only [hodd i hi]]
    refine expand_cuts (fun i => (valueAt s.weight i, decide (0 < valueAt s.mark i)))
      (s.weight.map Prod.fst ++ s.mark.map Prod.fst) fun b i hbi hclear => ?_
    have hstable : ∀ c ∈ s.weight.map Prod.fst ++ s.mark.map Prod.fst, (c ≤ i ↔ c ≤ b) :=
      fun c hc => ⟨fun h => Nat.le_of_not_lt fun hbc => hclear c hc ⟨hbc, h⟩,
        fun h => h.trans hbi⟩
    have hw : valueAt s.weight i = valueAt s.weight b := by
      unfold valueAt
      congr 2
      exact List.filter_congr fun j hj => decide_eq_decide.2
        (hstable _ (List.mem_append_left _ (List.mem_map_of_mem hj)))
    have hm : valueAt s.mark i = valueAt s.mark b := by
      unfold valueAt
      congr 2
      exact List.filter_congr fun j hj => decide_eq_decide.2
        (hstable _ (List.mem_append_right _ (List.mem_map_of_mem hj)))
    rw [hw, hm]
  · rcases hold _ _ h with ⟨-, -, h⟩ | h
    · exact h
    · omega

end State

end NormalSurfaces.OrbitCount
