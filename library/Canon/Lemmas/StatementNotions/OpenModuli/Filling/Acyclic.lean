/-
A gradient field on the complex of filling systems of arcs of a surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Descent
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Prod.Lex
import Mathlib.Logic.Function.Basic

/-!
# The complex of filling systems

A surface with components `i` is given by the groups `G i` and the cyclically ordered sets `C i` of
the lifts of the free parts of the boundary. Its cells are the filling systems of arcs; the faces of
a cell are obtained by adding one arc. We fix a cell `t` to which no arc can be added, and number
its arcs, with a direction each. A cell `b ≠ t` is matched with the cell obtained from it by adding
or removing the third side of the wedge of the first arc of `t` that is not in `b`. This is a
gradient field with the critical cell `t`.

## Main definitions

* `StatementNotions.OpenModuli.FillingCell`, `StatementNotions.OpenModuli.IsFace`.
* `StatementNotions.OpenModuli.GradientPair`: the pairs of the gradient field.

## Main results

* `StatementNotions.OpenModuli.exists_gradientPair`: all cells but `t` occur in pairs.
-/

namespace StatementNotions.OpenModuli

open FareySet

variable {ι : Type*} (G C : ι → Type*) [∀ i, Group (G i)] [∀ i, CircularOrder (C i)]
  [∀ i, MulAction (G i) (C i)]

/-- A filling system on each component. -/
abbrev FillingCell : Type _ := {b : ∀ i, Set (Sym2 (C i)) // ∀ i, IsFilling (G i) (b i)}

variable {G C}

/-- The cell `a` is a face of `b`: it has one more arc. -/
def IsFace (b a : FillingCell G C) : Prop :=
  ∃ (i : ι) (p q : C i), s(p, q) ∉ b.1 i ∧ a.1 i = b.1 i ∪ translates (G i) p q ∧
    ∀ j ≠ i, a.1 j = b.1 j

/-- The first arc in the list `e` that is not in `b` is the `j`-th, and its wedge has the neighbours
`u` and `v`. -/
structure IsStage {N : ℕ} (e : Fin N → Σ i, C i × C i) (b : ∀ i, Set (Sym2 (C i))) (j : Fin N)
    (u v : C (e j).1) : Prop where
  notMem : s((e j).2.1, (e j).2.2) ∉ b (e j).1
  mem : ∀ k < j, s((e k).2.1, (e k).2.2) ∈ b (e k).1
  wedge : IsWedge (b (e j).1) (e j).2.1 (e j).2.2 u v

/-- The stage of a system is unique. -/
theorem IsStage.unique {N : ℕ} {e : Fin N → Σ i, C i × C i} {b : ∀ i, Set (Sym2 (C i))}
    {j j' : Fin N} {u v : C (e j).1} {u' v' : C (e j').1} (h : IsStage e b j u v)
    (h' : IsStage e b j' u' v') : ∃ hj : j' = j, hj ▸ u' = u ∧ hj ▸ v' = v := by
  obtain rfl : j' = j := by
    rcases lt_trichotomy j' j with hlt | rfl | hlt
    · exact (h'.notMem (h.mem _ hlt)).elim
    · rfl
    · exact (h.notMem (h'.mem _ hlt)).elim
  exact ⟨rfl, h.wedge.unique h'.wedge⟩

section Stage

variable [∀ i, IsFareyAction (G i) (C i)] {N : ℕ} {e : Fin N → Σ i, C i × C i} {t : FillingCell G C}

/-- Every cell other than `t` has a stage. -/
theorem exists_isStage (hC : ∀ i x, IsFreePart (G i) (x : C i))
    (ht : ∀ b : FillingCell G C, (∀ i, t.1 i ⊆ b.1 i) → b = t)
    (het : ∀ i, ∀ s ∈ t.1 i, ∃ j q, e j = ⟨i, q⟩ ∧ s ∈ translates (G i) q.1 q.2)
    (he : ∀ j, s((e j).2.1, (e j).2.2) ∈ t.1 (e j).1) {b : FillingCell G C} (hb : b ≠ t) :
    ∃ j u v, IsStage e b.1 j u v := by
  have hne : {j | s((e j).2.1, (e j).2.2) ∉ b.1 (e j).1}.Nonempty := by
    by_contra hne
    refine hb (ht b fun i s hs => ?_)
    obtain ⟨j, q, hj, g, rfl⟩ := het i s hs
    have hjb : s((e j).2.1, (e j).2.2) ∈ b.1 (e j).1 := by
      by_contra hjb
      exact hne ⟨j, hjb⟩
    rw [hj] at hjb
    exact (b.2 i).smul_mem g _ _ hjb
  obtain ⟨j, hj, hmin⟩ := wellFounded_lt.has_min _ hne
  obtain ⟨u, v, h⟩ := (b.2 (e j).1).exists_isWedge (hC _ (e j).2.1)
    ((t.2 (e j).1).ne _ _ (he j)) hj
  exact ⟨j, u, v, hj, fun k hk => not_not.1 fun hk' => hmin k hk' hk, h⟩

omit [∀ i, IsFareyAction (G i) (C i)] in
/-- The arcs of a system have no self-crossings. -/
theorem isSimple_of_mem (he : ∀ j, s((e j).2.1, (e j).2.2) ∈ t.1 (e j).1) (j : Fin N) :
    IsSimple (G (e j).1) (e j).2.1 (e j).2.2 := fun g =>
  (t.2 _).not_crosses _ ((t.2 _).smul_mem g _ _ (he j)) _ (he j)

variable {b b' : FillingCell G C} {j : Fin N} {u v : C (e j).1}

/-- Adding the third side of the wedge does not change the stage. -/
theorem IsStage.union (he : ∀ j, s((e j).2.1, (e j).2.2) ∈ t.1 (e j).1) (h : IsStage e b.1 j u v)
    (h₁ : b'.1 (e j).1 = b.1 (e j).1 ∪ translates (G (e j).1) u v)
    (h₂ : ∀ i ≠ (e j).1, b'.1 i = b.1 i) : IsStage e b'.1 j u v where
  notMem := by
    rw [h₁]
    rintro (hm | ⟨g, hg⟩)
    · exact h.notMem hm
    · have hc := (crosses_map_smul_iff g).2 h.wedge.crosses
      simp only [Sym2.map_mk] at hc
      rw [← hg] at hc
      exact isSimple_of_mem he j g hc.symm
  mem k hk := by
    by_cases hkj : (e k).1 = (e j).1
    · have : b.1 (e k).1 ⊆ b'.1 (e k).1 := by
        rw [hkj, h₁]
        exact Set.subset_union_left
      exact this (h.mem k hk)
    · rw [h₂ _ hkj]
      exact h.mem k hk
  wedge := by
    rw [h₁]
    exact h.wedge.union (b.2 _)

/-- Removing the third side of the wedge does not change the stage. -/
theorem IsStage.diff (he : ∀ j, s((e j).2.1, (e j).2.2) ∈ t.1 (e j).1) (h : IsStage e b.1 j u v)
    (h₁ : b'.1 (e j).1 = b.1 (e j).1 \ translates (G (e j).1) u v)
    (h₂ : ∀ i ≠ (e j).1, b'.1 i = b.1 i) : IsStage e b'.1 j u v where
  notMem := by
    rw [h₁]
    exact fun hm => h.notMem hm.1
  mem k hk := by
    by_cases hkj : (e k).1 = (e j).1
    · have : b.1 (e k).1 ∩ t.1 (e k).1 ⊆ b'.1 (e k).1 := by
        rw [hkj, h₁]
        rintro s ⟨hs, hst⟩
        refine ⟨hs, ?_⟩
        rintro ⟨g, rfl⟩
        refine (t.2 _).not_crosses _ ?_ _ (he j) h.wedge.crosses
        simpa using (t.2 _).smul_mem g⁻¹ _ _ hst
      exact this ⟨h.mem k hk, he k⟩
    · rw [h₂ _ hkj]
      exact h.mem k hk
  wedge := by
    rw [h₁]
    exact h.wedge.diff (b.2 _) (isSimple_of_mem he j)

end Stage

/-- A pair of the gradient field: a cell that does not contain the third side of its wedge. -/
structure GradientPair {N : ℕ} (e : Fin N → Σ i, C i × C i) where
  /-- The cell. -/
  upper : FillingCell G C
  /-- The number of the first missing arc. -/
  stage : Fin N
  /-- The first neighbour. -/
  left : C (e stage).1
  /-- The second neighbour. -/
  right : C (e stage).1
  isStage : IsStage e upper.1 stage left right
  notMem : s(left, right) ∉ upper.1 (e stage).1

namespace GradientPair

variable [∀ i, IsFareyAction (G i) (C i)] {N : ℕ} {e : Fin N → Σ i, C i × C i}

omit [∀ i, IsFareyAction (G i) (C i)] in
theorem ext_upper {a a' : GradientPair (G := G) e} (h : a.upper = a'.upper) : a = a' := by
  obtain ⟨b, j, u, v, h₁, h₂⟩ := a
  obtain ⟨b', j', u', v', h₁', h₂'⟩ := a'
  obtain rfl : b = b' := h
  obtain ⟨rfl, rfl, rfl⟩ := h₁.unique h₁'
  rfl

open Classical in
/-- The partner of the cell, which contains the third side. -/
noncomputable def lower (a : GradientPair (G := G) e) : FillingCell G C :=
  ⟨Function.update a.upper.1 (e a.stage).1
    (a.upper.1 (e a.stage).1 ∪ translates (G (e a.stage).1) a.left a.right), fun i => by
      by_cases hi : i = (e a.stage).1
      · subst hi
        rw [Function.update_self]
        exact a.isStage.wedge.isFilling_union (a.upper.2 _)
      · rw [Function.update_of_ne hi]
        exact a.upper.2 i⟩

theorem lower_self (a : GradientPair (G := G) e) : a.lower.1 (e a.stage).1 =
    a.upper.1 (e a.stage).1 ∪ translates (G (e a.stage).1) a.left a.right := by
  simp [lower]

theorem lower_of_ne (a : GradientPair (G := G) e) {i : ι} (hi : i ≠ (e a.stage).1) :
    a.lower.1 i = a.upper.1 i := by
  simp [lower, hi]

theorem isStage_lower {t : FillingCell G C} (he : ∀ j, s((e j).2.1, (e j).2.2) ∈ t.1 (e j).1)
    (a : GradientPair (G := G) e) : IsStage e a.lower.1 a.stage a.left a.right :=
  a.isStage.union he a.lower_self fun _ => a.lower_of_ne

/-- The rank of a pair: first the number of arcs of `t` that follow, then the number of crossings
with the missing arc. -/
noncomputable def rank (a : GradientPair (G := G) e) : ℕ ×ₗ ℕ :=
  toLex (N - a.stage, {s ∈ a.upper.1 (e a.stage).1 |
    Crosses s s((e a.stage).2.1, (e a.stage).2.2)}.ncard)

/-- The rank decreases along the gradient. -/
theorem rank_lt {t : FillingCell G C} (he : ∀ j, s((e j).2.1, (e j).2.2) ∈ t.1 (e j).1)
    {a a' : GradientPair (G := G) e} (ha : a' ≠ a) (h : IsFace a.upper a'.lower) :
    a'.rank < a.rank := by
  obtain ⟨i, p, q, hpq, hi, hi'⟩ := h
  have hs := isStage_lower he a'
  have hsub : ∀ k, a.upper.1 k ⊆ a'.lower.1 k := by
    intro k
    by_cases hk : k = i
    · rw [hk, hi]
      exact Set.subset_union_left
    · rw [hi' k hk]
  have hle : a.stage ≤ a'.stage := by
    by_contra hlt
    exact hs.notMem (hsub _ (a.isStage.mem _ (not_le.1 hlt)))
  rw [rank, rank, Prod.Lex.toLex_lt_toLex]
  rcases hle.lt_or_eq with hlt | heq
  · left
    have := a'.stage.2
    have : a.stage.val < a'.stage.val := hlt
    simp only
    omega
  right
  refine ⟨by rw [heq], ?_⟩
  have h₁ := a'.lower_self
  have h₂ := fun k => a'.lower_of_ne (i := k)
  have hne : a'.upper ≠ a.upper := fun e => ha (ext_upper e)
  generalize a'.lower = c at *
  obtain ⟨b', j', u', v', hb', hu'⟩ := a'
  obtain ⟨b, j, u, v, hb, hu⟩ := a
  obtain rfl : j = j' := heq
  simp only at *
  have hdisj : c.1 (e j).1 \ translates (G (e j).1) u' v' = b'.1 (e j).1 := by
    rw [h₁]
    ext s
    refine ⟨fun hs => hs.1.resolve_right hs.2, fun hs => ⟨Or.inl hs, ?_⟩⟩
    rintro ⟨g, rfl⟩
    exact hu' (by simpa using (b'.2 _).smul_mem g⁻¹ _ _ hs)
  have hm : s(u', v') ∈ c.1 (e j).1 := by
    rw [h₁]
    exact Or.inr (mem_translates_self u' v')
  by_cases hij : i = (e j).1
  · subst hij
    rw [← hdisj]
    rw [hi] at hm ⊢
    refine hb.wedge.ncard_crosses_lt (b.2 _) (isSimple_of_mem he j) hu hpq (hi ▸ c.2 _)
      (hi ▸ hs.wedge) hm fun h => hne ?_
    refine Subtype.ext (funext fun k => ?_)
    by_cases hk : k = (e j).1
    · rw [hk, ← hdisj, hi, h]
    · rw [← h₂ k hk, hi' k hk]
  · have hw := hs.wedge
    rw [hi' _ fun h => hij h.symm] at hw hm
    obtain ⟨rfl, rfl⟩ := hb.wedge.unique hw
    exact (hu hm).elim

end GradientPair

/-- If an arc that crosses `t` is removed from a cell that contains some arcs of `t`, the cell still
contains these. -/
theorem subset_of_crosses {t a b : FillingCell G C} {s : ∀ i, Set (Sym2 (C i))}
    (hs : ∀ i, s i ⊆ t.1 i) (ha : ∀ i, s i ⊆ a.1 i) {i : ι} {p q : C i}
    (hi : a.1 i = b.1 i ∪ translates (G i) p q) (hi' : ∀ j ≠ i, a.1 j = b.1 j)
    (h : ∃ r ∈ t.1 i, Crosses s(p, q) r) (j : ι) : s j ⊆ b.1 j := by
  obtain ⟨r, hr, hc⟩ := h
  by_cases hj : j = i
  · subst hj
    intro x hx
    refine ((hi ▸ ha j hx : x ∈ b.1 j ∪ translates (G j) p q)).resolve_right ?_
    rintro ⟨g, rfl⟩
    refine (t.2 j).not_crosses _ ?_ r hr hc
    simpa using (t.2 j).smul_mem g⁻¹ _ _ (hs j hx)
  · rw [← hi' j hj]
    exact ha j

/-- Every cell other than `t` occurs in one pair of the gradient field. -/
theorem exists_gradientPair [∀ i, IsFareyAction (G i) (C i)]
    (hC : ∀ i x, IsFreePart (G i) (x : C i)) {t : FillingCell G C}
    (ht : ∀ b : FillingCell G C, (∀ i, t.1 i ⊆ b.1 i) → b = t) {N : ℕ}
    {e : Fin N → Σ i, C i × C i} (he : ∀ j, s((e j).2.1, (e j).2.2) ∈ t.1 (e j).1)
    (het : ∀ i, ∀ s ∈ t.1 i, ∃ j q, e j = ⟨i, q⟩ ∧ s ∈ translates (G i) q.1 q.2)
    {x : FillingCell G C} (hx : x ≠ t) :
    (∃ a : GradientPair (G := G) e, a.lower = x) ∨ ∃ a : GradientPair (G := G) e, a.upper = x := by
  obtain ⟨j, u, v, h⟩ := exists_isStage hC ht het he hx
  by_cases huv : s(u, v) ∈ x.1 (e j).1
  · left
    classical
    let b : FillingCell G C := ⟨Function.update x.1 (e j).1
      (x.1 (e j).1 \ translates (G (e j).1) u v), fun i => by
        by_cases hi : i = (e j).1
        · subst hi
          rw [Function.update_self]
          exact h.wedge.isFilling_diff (x.2 _)
            (h.wedge.left_notMem (x.2 _) (isSimple_of_mem he j))
            (h.wedge.right_notMem (x.2 _) (isSimple_of_mem he j))
        · rw [Function.update_of_ne hi]
          exact x.2 i⟩
    have hb : b.1 (e j).1 = x.1 (e j).1 \ translates (G (e j).1) u v := by simp [b]
    have hb' : ∀ i ≠ (e j).1, b.1 i = x.1 i := fun i hi => by simp [b, hi]
    let a : GradientPair (G := G) e := ⟨b, j, u, v, h.diff he hb hb', fun hm => by
      rw [hb] at hm
      exact hm.2 (mem_translates_self u v)⟩
    refine ⟨a, Subtype.ext (funext fun i => ?_)⟩
    by_cases hi : i = (e j).1
    · subst hi
      rw [a.lower_self]
      change b.1 _ ∪ _ = _
      rw [hb]
      refine Set.sdiff_union_of_subset ?_
      rintro _ ⟨g, rfl⟩
      exact (x.2 _).smul_mem g _ _ huv
    · rw [a.lower_of_ne hi]
      exact hb' i hi
  · exact Or.inr ⟨⟨x, j, u, v, h, huv⟩, rfl⟩

end StatementNotions.OpenModuli
