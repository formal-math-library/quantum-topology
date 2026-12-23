/-
Unlinked families of chords on a circularly ordered set.
-/
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Unlinked families of chords

A group acts freely, with finitely many orbits, on a circularly ordered set `V` in which every
element has a successor and a predecessor and every pair is crossed by finitely many translates
of any other pair.  An invariant family of pairwise unlinked chords which contains all pairs of
neighbours cuts the disc into regions, and the successor of a side of a region is read off from
the order alone.  All darts of one region lie on the same side of every chord.

## Main definitions and results

* `LowDimensionalTopology.Lerf.Chords.Circle`: the setting.
* `LowDimensionalTopology.Lerf.Chords.Family`: an invariant unlinked family.
* `LowDimensionalTopology.Lerf.Chords.Family.next`: the next side of a region.
* `LowDimensionalTopology.Lerf.Chords.Family.onSide_next`: sides of one region are on one side of a chord.
-/

open Set

namespace LowDimensionalTopology.Lerf.Chords

/-- A circular order on `V`, invariant under a free action of `G` with finitely many orbits, with
successors and predecessors, in which a pair is crossed by finitely many translates of a pair. -/
structure Circle (G V : Type*) [Group G] [MulAction G V] where
  /-- `cyc a b c`: going round from `a` one meets `b` strictly before `c`. -/
  cyc : V → V → V → Prop
  rot : ∀ {a b c}, cyc a b c → cyc b c a
  asymm : ∀ {a b c}, cyc a b c → ¬ cyc c b a
  trans : ∀ {a b c d}, cyc a b c → cyc a c d → cyc a b d
  total : ∀ {a b c}, a ≠ b → b ≠ c → a ≠ c → cyc a b c ∨ cyc c b a
  smul_iff : ∀ (g : G) {a b c}, cyc (g • a) (g • b) (g • c) ↔ cyc a b c
  free : ∀ (g : G) (a : V), g • a = a → g = 1
  orbits : ∃ Q : Finset V, ∀ v, ∃ g : G, ∃ q ∈ Q, g • q = v
  /-- The immediate successor of a point in the cyclic order. -/
  next : V → V
  next_ne : ∀ a, next a ≠ a
  not_cyc_next : ∀ a z, ¬ cyc a z (next a)
  finite_linked : ∀ a b c d, {g : G | cyc a (g • c) b ∧ cyc b (g • d) a}.Finite

variable {G V : Type*} [Group G] [MulAction G V] (K : Circle G V)

namespace Circle

variable {K} {a b c d p q : V}

theorem rot' (h : K.cyc a b c) : K.cyc c a b := K.rot (K.rot h)

theorem ne₁₂ (h : K.cyc a b c) : a ≠ b := by
  rintro rfl
  exact K.asymm h (K.rot' h)

theorem ne₁₃ (h : K.cyc a b c) : a ≠ c := by
  rintro rfl
  exact K.asymm h h

theorem ne₂₃ (h : K.cyc a b c) : b ≠ c := K.ne₁₂ (K.rot h)

theorem not_cyc₁₁ : ¬ K.cyc a a b := fun h => K.ne₁₂ h rfl

theorem not_cyc₂₂ : ¬ K.cyc a b b := fun h => K.ne₂₃ h rfl

/-- Two steps along one arc, seen from the middle point. -/
theorem trans' (h : K.cyc a b c) (h' : K.cyc a c d) : K.cyc b c d :=
  K.rot' (K.trans (K.rot h') (K.rot' h))

/-- Refining the second step of an arc. -/
theorem trans_left (h : K.cyc a b d) (h' : K.cyc b c d) : K.cyc a b c ∧ K.cyc a c d :=
  ⟨K.rot' (K.trans h' (K.rot h)), K.rot (K.trans (K.rot' h) (K.rot' h'))⟩

/-- The arc from `a` to its successor is empty. -/
theorem eq_next_of_forall_not_cyc (hab : a ≠ b) (h : ∀ z, ¬ K.cyc a z b) : b = K.next a := by
  by_contra hne
  rcases K.total hab hne (K.next_ne a).symm with h1 | h1
  · exact K.not_cyc_next a b h1
  · exact h (K.next a) (K.rot' h1)

variable (K)

theorem next_smul (g : G) (a : V) : K.next (g • a) = g • K.next a := by
  refine (K.eq_next_of_forall_not_cyc (fun h => K.next_ne a (smul_left_cancel g h).symm)
    fun z hz => ?_).symm
  rw [← smul_inv_smul g z, K.smul_iff] at hz
  exact K.not_cyc_next a _ hz

theorem next_injective : Function.Injective K.next := by
  intro a b h
  by_contra hne
  rcases K.total hne (fun e : b = K.next b => K.next_ne b e.symm)
    (fun e : a = K.next b => K.next_ne a (h.trans e.symm)) with h1 | h1
  · exact K.not_cyc_next a b (h ▸ h1)
  · exact K.not_cyc_next b a (K.rot h1)

/-- Two pairs are linked when each separates the other. -/
def Linked (a b c d : V) : Prop :=
  (K.cyc a c b ∧ K.cyc b d a) ∨ (K.cyc a d b ∧ K.cyc b c a)

variable {K}

theorem linked_symm (h : K.Linked a b c d) : K.Linked c d a b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨K.trans' h1 (K.rot (K.rot h2)),
      K.rot' (K.trans h1 (K.rot (K.rot h2)))⟩
  · exact Or.inl ⟨K.rot' (K.trans h1 (K.rot (K.rot h2))), K.trans' h1 (K.rot (K.rot h2))⟩

theorem not_linked_next : ¬ K.Linked a (K.next a) c d := by
  rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact K.not_cyc_next _ _ h

theorem linked_swap₂ : K.Linked a b c d ↔ K.Linked a b d c := or_comm

theorem linked_swap₁ : K.Linked a b c d ↔ K.Linked b a c d := by
  simp only [Linked]; tauto

theorem linked_smul (g : G) : K.Linked (g • a) (g • b) (g • c) (g • d) ↔ K.Linked a b c d := by
  simp only [Linked, K.smul_iff]

variable (K)

theorem finite_setOf_linked_smul (a b c d : V) :
    {g : G | K.Linked a b (g • c) (g • d)}.Finite :=
  (K.finite_linked a b c d).union (K.finite_linked a b d c)

end Circle

/-- An invariant family of pairwise unlinked chords with finitely many at each point, which
contains every pair of neighbours. -/
structure Family where
  /-- The chords. -/
  adj : V → V → Prop
  symm : ∀ {a b}, adj a b → adj b a
  irrefl : ∀ a, ¬ adj a a
  smul_iff : ∀ (g : G) {a b}, adj (g • a) (g • b) ↔ adj a b
  adj_next : ∀ a, adj a (K.next a)
  unlinked : ∀ {a b c d}, adj a b → adj c d → ¬ K.Linked a b c d
  finite_adj : ∀ a, {b | adj a b}.Finite

namespace Circle

/-- The dart from `a` to `b` lies on the side of the chord from `p` to `q` which is the arc from
`p` to `q`: either it is that chord, or one of its ends is inside the arc. -/
def OnSide (p q a b : V) : Prop := (a = p ∧ b = q) ∨ K.cyc p a q ∨ K.cyc p b q

end Circle

namespace Family

variable {K} (M : Family K) {a b z p q : V}

theorem ne (h : M.adj a b) : a ≠ b := fun e => M.irrefl a (e ▸ h)

/-- No chord leaves an arc under a chord from inside it. -/
theorem not_cross (hpq : M.adj p q) (hab : M.adj a b) (ha : K.cyc p a q) : ¬ K.cyc q b p :=
  fun hb => M.unlinked hpq hab (Or.inl ⟨ha, hb⟩)

/-- A chord other than `p q` has both ends that are not ends of `p q` on one side of it. -/
theorem onSide_iff_left (hpq : M.adj p q) (hab : M.adj a b) (hap : a ≠ p) (haq : a ≠ q) :
    K.OnSide p q a b ↔ K.cyc p a q := by
  refine ⟨?_, fun h => Or.inr (Or.inl h)⟩
  rintro (⟨rfl, -⟩ | h | h)
  · exact absurd rfl hap
  · exact h
  · rcases K.total (Ne.symm hap) haq (M.ne hpq) with h1 | h1
    · exact h1
    · exact absurd h1 (M.not_cross hpq (M.symm hab) h)

/-- The darts of regions: directed chords with something inside their arc. -/
abbrev Dart : Type _ := {d : V × V // M.adj d.1 d.2 ∧ d.2 ≠ K.next d.1}

theorem cyc_next (d : M.Dart) : K.cyc d.1.1 (K.next d.1.1) d.1.2 := by
  rcases K.total (K.next_ne d.1.1).symm (Ne.symm d.2.2) (M.ne d.2.1) with h | h
  · exact h
  · exact absurd (K.rot (K.rot h)) (K.not_cyc_next _ _)

/-- There is a last chord at `a` inside the arc from `a` to `b`. -/
theorem exists_last (d : M.Dart) : ∃ z, M.adj d.1.1 z ∧ K.cyc d.1.1 z d.1.2 ∧
    ∀ w, M.adj d.1.1 w → K.cyc d.1.1 w d.1.2 → ¬ K.cyc d.1.1 z w := by
  obtain ⟨⟨a, b⟩, hab, hne⟩ := d
  have key : ∀ s : Set V, s.Finite → (∀ w ∈ s, K.cyc a w b) → s.Nonempty →
      ∃ z ∈ s, ∀ w ∈ s, ¬ K.cyc a z w := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact fun _ h => absurd h Set.not_nonempty_empty
    | @insert x t hx _ ih =>
      intro hin _
      rcases t.eq_empty_or_nonempty with rfl | ht
      · refine ⟨x, by simp, fun w hw => ?_⟩
        obtain rfl : w = x := by simpa using hw
        exact K.not_cyc₂₂
      obtain ⟨z, hz, hmax⟩ := ih (fun w hw => hin w (Set.mem_insert_of_mem _ hw)) ht
      by_cases hzx : K.cyc a z x
      · refine ⟨x, Set.mem_insert _ _, fun w hw h => ?_⟩
        rcases Set.mem_insert_iff.1 hw with rfl | hw
        · exact K.not_cyc₂₂ h
        · exact hmax w hw (K.trans hzx h)
      · refine ⟨z, Set.mem_insert_of_mem _ hz, fun w hw h => ?_⟩
        rcases Set.mem_insert_iff.1 hw with rfl | hw
        · exact hzx h
        · exact hmax w hw h
  obtain ⟨z, hz, hmax⟩ := key {w | M.adj a w ∧ K.cyc a w b}
    ((M.finite_adj a).subset fun w hw => hw.1) (fun w hw => hw.2)
    ⟨K.next a, M.adj_next a, M.cyc_next ⟨(a, b), hab, hne⟩⟩
  exact ⟨z, hz.1, hz.2, fun w h1 h2 => hmax w ⟨h1, h2⟩⟩

/-- The last chord at the first end of a dart inside its arc. -/
noncomputable def last (d : M.Dart) : V := (M.exists_last d).choose

theorem adj_last (d : M.Dart) : M.adj d.1.1 (M.last d) := (M.exists_last d).choose_spec.1

theorem cyc_last (d : M.Dart) : K.cyc d.1.1 (M.last d) d.1.2 := (M.exists_last d).choose_spec.2.1

theorem not_cyc_last (d : M.Dart) {w : V} (hw : M.adj d.1.1 w) (hw' : K.cyc d.1.1 w d.1.2) :
    ¬ K.cyc d.1.1 (M.last d) w := (M.exists_last d).choose_spec.2.2 w hw hw'

/-- The next side of the region of a dart. -/
noncomputable def next (d : M.Dart) : M.Dart :=
  ⟨(M.last d, d.1.1), M.symm (M.adj_last d), fun h => K.not_cyc_next (M.last d) d.1.2
    (h ▸ K.rot (M.cyc_last d))⟩

/-- Two sides of a region at their common vertex: no chord comes between. -/
theorem cyc_last_iff (d : M.Dart) (hq : M.adj d.1.1 q) :
    (K.cyc d.1.1 d.1.2 q → K.cyc d.1.1 (M.last d) q) ∧
      (K.cyc d.1.1 (M.last d) q → q ≠ d.1.2 → K.cyc d.1.1 d.1.2 q) := by
  refine ⟨fun h => K.trans (M.cyc_last d) h, fun h hne => ?_⟩
  rcases K.total (M.ne d.2.1) hne.symm (M.ne hq) with h1 | h1
  · exact h1
  · exact absurd h (M.not_cyc_last d hq (K.rot h1 |> K.rot))

/-- Consecutive sides of a region lie on the same side of every chord. -/
theorem onSide_next (d : M.Dart) (hpq : M.adj p q) :
    K.OnSide p q (M.next d).1.1 (M.next d).1.2 ↔ K.OnSide p q d.1.1 d.1.2 := by
  obtain ⟨hab, -⟩ := d.2
  have haz := M.adj_last d
  have hc := M.cyc_last d
  show K.OnSide p q (M.last d) d.1.1 ↔ _
  generalize hz : M.last d = z at haz hc
  by_cases hap : d.1.1 = p
  · subst hap
    by_cases hqb : q = d.1.2
    · subst hqb
      exact iff_of_true (Or.inr (Or.inl hc)) (Or.inl ⟨rfl, rfl⟩)
    by_cases hqz : q = z
    · subst hqz
      refine iff_of_false ?_ ?_
      · rintro (⟨h, -⟩ | h | h)
        · exact M.ne haz h.symm
        · exact K.not_cyc₂₂ h
        · exact K.not_cyc₁₁ h
      · rintro (⟨-, h⟩ | h | h)
        · exact hqb h.symm
        · exact K.not_cyc₁₁ h
        · exact K.asymm h (K.rot hc)
    obtain ⟨h1, h2⟩ := M.cyc_last_iff d hpq
    rw [hz] at h1 h2
    constructor
    · rintro (⟨h, -⟩ | h | h)
      · exact absurd h.symm (M.ne haz)
      · exact Or.inr (Or.inr (h2 h hqb))
      · exact absurd h K.not_cyc₁₁
    · rintro (⟨-, h⟩ | h | h)
      · exact absurd h.symm hqb
      · exact absurd h K.not_cyc₁₁
      · exact Or.inr (Or.inl (h1 h))
  by_cases haq : d.1.1 = q
  · subst haq
    by_cases hpb : p = d.1.2
    · subst hpb
      refine iff_of_false ?_ ?_
      · rintro (⟨h, -⟩ | h | h)
        · exact K.ne₂₃ hc h
        · exact K.asymm hc h
        · exact K.not_cyc₂₂ h
      · rintro (⟨h, -⟩ | h | h)
        · exact M.ne hab h
        · exact K.not_cyc₂₂ h
        · exact K.not_cyc₁₁ h
    by_cases hpz : p = z
    · subst hpz
      exact iff_of_true (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (K.rot hc)))
    obtain ⟨h1, h2⟩ := M.cyc_last_iff d (M.symm hpq)
    rw [hz] at h1 h2
    constructor
    · rintro (⟨h, -⟩ | h | h)
      · exact absurd h.symm hpz
      · refine Or.inr (Or.inr ?_)
        rcases K.total hpb (M.ne hab).symm (M.ne hpq) with h3 | h3
        · exact h3
        · exact absurd (h1 h3) (K.asymm h)
      · exact absurd h K.not_cyc₂₂
    · rintro (⟨h, -⟩ | h | h)
      · exact absurd h hap
      · exact absurd h K.not_cyc₂₂
      · refine Or.inr (Or.inl ?_)
        rcases K.total hpz (M.ne haz).symm (M.ne hpq) with h3 | h3
        · exact h3
        · exact absurd (h2 h3 hpb) (K.asymm h)
  rw [M.onSide_iff_left hpq hab hap haq]
  constructor
  · rintro (⟨-, h⟩ | h | h)
    · exact absurd h haq
    · exact (M.onSide_iff_left hpq haz hap haq).1 (Or.inr (Or.inr h))
    · exact h
  · exact fun h => Or.inr (Or.inr h)

end Family

end LowDimensionalTopology.Lerf.Chords
