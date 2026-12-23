import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonSegment

/-!
# Walks along one side of a dual cycle

A cycle of tetrahedra meeting the core, consecutive ones through middle triangles, is followed on
one of its sides by a closed chain of corners. The orientation makes the chain close after one
turn, so the sum along it of an additive weight is the sum round the cycle.

## Main definitions

* `Canon.IsDualCycle`, `Canon.dualCycleSide`.

## Main results

* `Canon.IsCoreComplex.exists_ribbon_walk`.
-/

noncomputable section

open Finset

namespace Canon

variable {V : Type} [Fintype V] [LinearOrder V]

/-- A periodic list of distinct tetrahedra meeting the core, consecutive ones through middle
triangles. -/
structure IsDualCycle (K : Set (Finset V)) (C : Finset V) (k : ℕ) (τ : ℕ → Finset V) : Prop where
  three_le : 3 ≤ k
  periodic : ∀ i, τ (i + k) = τ i
  tet : ∀ i, IsMiddleFace K C (τ i) ∧ (τ i).card = 4
  wall : ∀ i, IsMiddleFace K C (τ i ∩ τ (i + 1)) ∧ (τ i ∩ τ (i + 1)).card = 3
  injOn : Set.InjOn τ (Set.Iio k)

/-- The tetrahedra of a dual cycle and the triangles between consecutive ones. -/
def dualCycleSide (k : ℕ) (τ : ℕ → Finset V) : Finset (Finset V) :=
  (range k).image τ ∪ (range k).image fun i => τ i ∩ τ (i + 1)

/-- The sum of a function of two consecutive members of a list. -/
def stepSum {α A : Type*} [AddCommGroup A] (f : α → α → A) : List α → A
  | a :: b :: l => f a b + stepSum f (b :: l)
  | _ => 0

theorem stepSum_append_cons {α A : Type*} [AddCommGroup A] (f : α → α → A) (l : List α) (b : α)
    (l' : List α) : stepSum f (l ++ b :: l') = stepSum f (l ++ [b]) + stepSum f (b :: l') := by
  induction l with
  | nil => simp [stepSum]
  | cons a l ih =>
    cases l with
    | nil => simp [stepSum]
    | cons c l =>
      simp only [List.cons_append, stepSum] at ih ⊢
      rw [ih, add_assoc]

theorem stepSum_eq_sum_range {α A : Type*} [AddCommGroup A] (f : α → α → A) (l : List α) (d : α) :
    stepSum f l = ∑ i ∈ range (l.length - 1), f (l.getD i d) (l.getD (i + 1) d) := by
  induction l with
  | nil => simp [stepSum]
  | cons a l ih =>
    cases l with
    | nil => simp [stepSum]
    | cons c l =>
      rw [stepSum, ih]
      simp [sum_range_succ' _ l.length, add_comm]

/-- The change of a weight of corners along a step. -/
def stepWeight {A : Type*} [AddCommGroup A] (w : Finset V → Finset V → A)
    (p p' : RibbonCorner V) : A :=
  w p.2.1 p.2.2 - w p.2.1 p'.2.2

omit [Fintype V] [LinearOrder V] in
theorem stepWeight_of_eq {A : Type*} [AddCommGroup A] (w : Finset V → Finset V → A)
    {p p' : RibbonCorner V} (h : p.2.2 = p'.2.2) : stepWeight w p p' = 0 := by
  rw [stepWeight, h, sub_self]

omit [Fintype V] [LinearOrder V] in
theorem stepSum_eq_zero {A : Type*} [AddCommGroup A] (w : Finset V → Finset V → A)
    {t : Finset V} (l : List (RibbonCorner V)) (h : ∀ p ∈ l, p.2.2 = t) :
    stepSum (stepWeight w) l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons c l =>
      rw [stepSum, ih fun p hp => h p (List.mem_cons_of_mem _ hp), stepWeight_of_eq, add_zero]
      rw [h a (by simp), h c (by simp)]

variable {K : Set (Finset V)} {C : Finset V} {o : Finset V → ℤ} {k : ℕ} {τ : ℕ → Finset V}

namespace IsDualCycle

variable (hτ : IsDualCycle K C k τ)
include hτ

omit [Fintype V] in
theorem apply_mod (i : ℕ) : τ (i % k) = τ i :=
  Function.Periodic.map_mod_nat hτ.periodic i

omit [Fintype V] in
theorem eq_iff (i j : ℕ) : τ i = τ j ↔ i % k = j % k := by
  refine ⟨fun h => hτ.injOn (Nat.mod_lt _ (by linarith [hτ.three_le]))
    (Nat.mod_lt _ (by linarith [hτ.three_le])) (by rw [hτ.apply_mod, hτ.apply_mod, h]),
    fun h => ?_⟩
  rw [← hτ.apply_mod i, h, hτ.apply_mod]

omit [Fintype V] in
theorem ne_succ (i : ℕ) : τ i ≠ τ (i + 1) := fun e => by
  have := (hτ.wall i).2
  rw [← e, inter_self, (hτ.tet i).2] at this
  omega

omit [Fintype V] in
theorem mem_side_tet (i : ℕ) : τ i ∈ dualCycleSide k τ := by
  rw [← hτ.apply_mod i]
  exact mem_union_left _
    (mem_image_of_mem _ (mem_range.2 (Nat.mod_lt _ (by linarith [hτ.three_le]))))

omit [Fintype V] in
theorem mem_side_wall (i : ℕ) : τ i ∩ τ (i + 1) ∈ dualCycleSide k τ := by
  refine mem_union_right _ (mem_image.2 ⟨i % k, mem_range.2 (Nat.mod_lt _
    (by linarith [hτ.three_le])), ?_⟩)
  rw [hτ.apply_mod, (hτ.eq_iff (i % k + 1) (i + 1)).2 (Nat.mod_add_mod i k 1)]

omit [Fintype V] in
theorem middle_of_mem_side {g : Finset V} (hg : g ∈ dualCycleSide k τ) :
    IsMiddleFace K C g ∧ (g.card = 4 ∧ (∃ i, g = τ i) ∨ g.card = 3 ∧ ∃ i, g = τ i ∩ τ (i + 1)) := by
  rcases mem_union.1 hg with hg | hg <;> obtain ⟨i, -, rfl⟩ := mem_image.1 hg
  exacts [⟨(hτ.tet i).1, .inl ⟨(hτ.tet i).2, i, rfl⟩⟩,
    ⟨(hτ.wall i).1, .inr ⟨(hτ.wall i).2, i, rfl⟩⟩]

variable (h : IsCoreComplex K C o)
include h

omit [Fintype V] in
/-- Only the two tetrahedra of a wall contain it. -/
theorem eq_or_eq_of_wall_subset {t : Finset V} (ht : t ∈ K) (ht4 : t.card = 4) {i : ℕ}
    (hsub : τ i ∩ τ (i + 1) ⊆ t) : t = τ i ∨ t = τ (i + 1) := by
  obtain ⟨u, u', -, hu, -⟩ := h.exists_opposite _ (hτ.wall i).1.mem (hτ.wall i).2
  have h₁ := (hu _).1 ⟨(hτ.tet i).1.mem, (hτ.tet i).2, inter_subset_left⟩
  have h₂ := (hu _).1 ⟨(hτ.tet (i + 1)).1.mem, (hτ.tet (i + 1)).2, inter_subset_right⟩
  have h₃ := (hu t).1 ⟨ht, ht4, hsub⟩
  have hne := hτ.ne_succ i
  grind

omit [Fintype V] in
/-- The side of a dual cycle is closed upwards. -/
theorem mem_side_of_subset {g x : Finset V} (hg : g ∈ dualCycleSide k τ) (hx : x ∈ K)
    (hgx : g ⊆ x) : x ∈ dualCycleSide k τ := by
  have hcard := card_le_card hgx
  have h4 := h.card_le x hx
  obtain ⟨-, ⟨hg4, i, rfl⟩ | ⟨hg3, i, rfl⟩⟩ := hτ.middle_of_mem_side hg
  · rw [← eq_of_subset_of_card_le hgx (by omega)]; exact hg
  · rcases (show x.card = 3 ∨ x.card = 4 by omega) with hx3 | hx4
    · rw [← eq_of_subset_of_card_le hgx (by omega)]; exact hg
    · rcases hτ.eq_or_eq_of_wall_subset h hx hx4 hgx with rfl | rfl
      exacts [hτ.mem_side_tet i, hτ.mem_side_tet (i + 1)]

omit [Fintype V] in
theorem notMem_side {j : ℕ} {x : Finset V} (hx : x.card ≤ 3) (hxt : x ⊆ τ (j + 1))
    (h₁ : x ≠ τ j ∩ τ (j + 1)) (h₂ : x ≠ τ (j + 1) ∩ τ (j + 1 + 1)) :
    x ∉ dualCycleSide k τ := fun hg => by
  obtain ⟨-, ⟨hg4, -⟩ | ⟨-, i, rfl⟩⟩ := hτ.middle_of_mem_side hg
  · omega
  rcases hτ.eq_or_eq_of_wall_subset h (hτ.tet _).1.mem (hτ.tet _).2 hxt with e | e
  · refine h₂ ?_
    have e' := (hτ.eq_iff _ _).1 e
    rw [(hτ.eq_iff i (j + 1)).2 e'.symm, (hτ.eq_iff (i + 1) (j + 1 + 1)).2
      (by rw [Nat.add_mod i, ← e', ← Nat.add_mod])]
  · refine h₁ ?_
    have e' : j % k = i % k := Nat.ModEq.add_right_cancel' 1 ((hτ.eq_iff _ _).1 e)
    rw [(hτ.eq_iff i j).2 e'.symm, (hτ.eq_iff (i + 1) (j + 1)).2
      (by rw [Nat.add_mod i, ← e', ← Nat.add_mod])]

omit [Fintype V] in
theorem wall_ne_succ (j : ℕ) : τ j ∩ τ (j + 1) ≠ τ (j + 1) ∩ τ (j + 1 + 1) := fun e => by
  rcases hτ.eq_or_eq_of_wall_subset h (hτ.tet (j + 1 + 1)).1.mem (hτ.tet (j + 1 + 1)).2
    (i := j) (e.le.trans inter_subset_right) with h' | h'
  · have h₂ := (hτ.eq_iff _ _).1 h'
    have := Nat.sub_mod_eq_zero_of_mod_eq h₂
    rw [show j + 1 + 1 - j = 2 by omega, Nat.mod_eq_of_lt (by linarith [hτ.three_le])] at this
    omega
  · exact hτ.ne_succ (j + 1) h'.symm

omit [Fintype V] in
theorem wall_inj {i j : ℕ} (hij : τ i ∩ τ (i + 1) = τ j ∩ τ (j + 1)) : τ i = τ j := by
  rcases hτ.eq_or_eq_of_wall_subset h (hτ.tet i).1.mem (hτ.tet i).2
    (i := j) (hij.ge.trans inter_subset_left) with e | e
  · exact e
  rcases hτ.eq_or_eq_of_wall_subset h (hτ.tet (i + 1)).1.mem (hτ.tet (i + 1)).2
    (i := j) (hij.ge.trans inter_subset_right) with e' | e'
  · have h₁ := (hτ.eq_iff _ _).1 e
    have h₂ := (hτ.eq_iff _ _).1 e'
    have h₃ : (j + 2) % k = j % k := by
      rw [← h₂, show j + 2 = j + 1 + 1 by omega, Nat.add_mod, ← h₁, ← Nat.add_mod]
    have := Nat.sub_mod_eq_zero_of_mod_eq h₃
    rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by linarith [hτ.three_le])] at this
    omega
  · exact absurd (e.trans e'.symm) (hτ.ne_succ i)

end IsDualCycle

variable (h : IsCoreComplex K C o)
include h

/-- A closed chain of distinct corners along one side of a dual cycle, with the sums of additive
weights along it. -/
theorem IsCoreComplex.exists_ribbon_walk (hτ : IsDualCycle K C k τ) :
    ∃ l : List (RibbonCorner V), 3 ≤ l.length ∧ l.Nodup ∧
      (∀ p ∈ l, IsRibbonCorner K C (dualCycleSide k τ) p) ∧
      (∀ a ∈ l.head?, List.IsChain IsRibbonStep (l ++ [a])) ∧
      ∀ (A : Type) [AddCommGroup A] (w : Finset V → Finset V → A),
        (∀ a b c, IsMiddleFace K C a → b ∈ K → c ∈ K → a ⊂ b → b ⊂ c →
          w a c = w a b + w b c) →
        ∀ a ∈ l.head?, stepSum (stepWeight w) (l ++ [a]) = ∑ i ∈ range k,
          (w (τ (i + 1) ∩ τ (i + 1 + 1)) (τ (i + 1)) -
            w (τ (i + 1) ∩ τ (i + 1 + 1)) (τ (i + 1 + 1))) := by
  classical
  set e : ℕ → Finset V := fun i => τ i ∩ τ (i + 1) with he
  have hseg := fun j => h.exists_segment (hτ.tet (j + 1)).1.mem (hτ.tet (j + 1)).2
    (hτ.wall j).1 (hτ.wall j).2 inter_subset_right
    (hτ.wall (j + 1)).1 (hτ.wall (j + 1)).2 inter_subset_left
    (hτ.wall_ne_succ h j) isUnit_one
  choose a a' L ha ha2 hae has ha' ha2' hae' has' hhead hlast hnd hchain hL using hseg
  have hne : ∀ j, L j ≠ [] := fun j e' => by have := hhead j; simp [e'] at this
  -- consecutive tetrahedra share the edge
  have hlink : ∀ j j', τ (j + 1) ∩ τ (j + 1 + 1) = τ j' ∩ τ (j' + 1) →
      τ (j' + 1) = τ (j + 1 + 1) → a j' = a' j := by
    intro j j' hw ht
    have h₁ := has j'
    rw [← hw, ht, h.sideSign_opposite (hτ.tet (j + 1)).1.mem (hτ.tet (j + 1)).2
      (hτ.tet (j + 1 + 1)).1.mem (hτ.tet (j + 1 + 1)).2 (hτ.ne_succ _) (hτ.wall (j + 1)).1.mem
      (hτ.wall (j + 1)).2 inter_subset_left inter_subset_right] at h₁
    obtain ⟨x, y, -, -, hiff, hsum⟩ := h.exists_middle_edges (hτ.wall (j + 1)).1 (hτ.wall (j + 1)).2
    have hop : sideSign C o (τ (j + 1)) (τ (j + 1) ∩ τ (j + 1 + 1)) x +
        sideSign C o (τ (j + 1)) (τ (j + 1) ∩ τ (j + 1 + 1)) y = 0 := by
      simp only [sideSign]
      linear_combination (o (τ (j + 1)) *
        simplexIncidence (τ (j + 1) ∩ τ (j + 1 + 1)) (τ (j + 1))) * hsum
    have h₂ := has' j
    rcases (hiff _).1 ⟨ha j', ha2 j', hw ▸ hae j'⟩ with e₁ | e₁ <;>
      rcases (hiff _).1 ⟨ha' j, ha2' j, hae' j⟩ with e₂ | e₂
    all_goals first
      | exact e₁.trans e₂.symm
      | (rw [e₁] at h₁; rw [e₂] at h₂; omega)
  -- the passage of a tetrahedron and the corner at the next wall
  set S : ℕ → List (RibbonCorner V) := fun j => L j ++ [(a' j ∩ C, a' j, e (j + 1))]
  have hxe : ∀ j, a' j ⊂ e (j + 1) := fun j => (hae' j).ssubset_of_ne fun e' => by
    have := (hτ.wall (j + 1)).2
    rw [← e', ha2' j] at this
    omega
  have het : ∀ j, e (j + 1) ⊂ τ (j + 1) ∧ e (j + 1) ⊂ τ (j + 1 + 1) := fun j =>
    ⟨inter_subset_left.ssubset_of_ne fun e' => by
      have := (hτ.wall (j + 1)).2; rw [e', (hτ.tet (j + 1)).2] at this; omega,
    inter_subset_right.ssubset_of_ne fun e' => by
      have := (hτ.wall (j + 1)).2; rw [e', (hτ.tet (j + 1 + 1)).2] at this; omega⟩
  have hexit : ∀ j, IsRibbonStep (a' j ∩ C, a' j, τ (j + 1)) (a' j ∩ C, a' j, e (j + 1)) :=
    fun j => .of_flag (by simp [(het j).1.ne.symm]) (.inl rfl)
      (by ext; simp only [cornerFlag, mem_insert, mem_singleton]; tauto)
      (ha' j).inter_ssubset (hxe j) (het j).1
  have hentry : ∀ j, IsRibbonStep (a' j ∩ C, a' j, e (j + 1))
      (a' j ∩ C, a' j, τ (j + 1 + 1)) :=
    fun j => .of_flag (by simp [(het j).2.ne]) (.inl rfl)
      (by ext; simp only [cornerFlag, mem_insert, mem_singleton]; tauto)
      (ha' j).inter_ssubset (hxe j) (het j).2
  have hSc : ∀ j, ∀ p ∈ S j, IsRibbonCorner K C (dualCycleSide k τ) p ∧
      (p.2.2 = τ (j + 1) ∨ p.2.2 = e (j + 1)) := by
    intro j p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hL j p hp
      exact ⟨⟨h₁, h₂, h₃, h₄, h₉ ▸ h₆, hτ.notMem_side h h₅ h₆ h₇ h₈,
        h₉ ▸ hτ.mem_side_tet (j + 1)⟩, .inl h₉⟩
    · obtain rfl := List.mem_singleton.1 hp
      refine ⟨⟨inter_subset_right, (ha' j).inter_nonempty, inter_subset_left, ha' j, hae' j,
        fun hg => ?_, hτ.mem_side_wall (j + 1)⟩, .inr rfl⟩
      have := ha2' j
      obtain ⟨-, ⟨h4, -⟩ | ⟨h3, -⟩⟩ := hτ.middle_of_mem_side (show a' j ∈ _ from hg) <;>
        omega
  have hSnd : ∀ j, (S j).Nodup := fun j => List.nodup_append.2 ⟨hnd j, List.nodup_singleton _,
    fun p hp q hq e' => by
      obtain rfl := List.mem_singleton.1 hq
      exact (het j).1.ne
        ((congrArg (fun r => r.2.2) e').symm.trans (hL j p hp).2.2.2.2.2.2.2.2)⟩
  have hSl : ∀ j, (S j).getLast? = some (a' j ∩ C, a' j, e (j + 1)) := fun j => by simp [S]
  have hSh : ∀ j, (S j).head? = some (a j ∩ C, a j, τ (j + 1)) := fun j => by
    simp [S, List.head?_append, hhead j]
  have hSch : ∀ j, List.IsChain IsRibbonStep (S j) := fun j =>
    List.isChain_append.2 ⟨hchain j, List.isChain_singleton _, fun x hx y hy => by
      rw [hlast j] at hx
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      exact hexit j⟩
  let W : ℕ → List (RibbonCorner V) := fun j => (List.range (j + 1)).flatMap S
  have hW : ∀ j, W (j + 1) = W j ++ S (j + 1) := fun j => by
    simp [W, List.range_succ, List.flatMap_append]
  have hW0 : W 0 = S 0 := by simp [W]
  have hWh : ∀ j, (W j).head? = some (a 0 ∩ C, a 0, τ 1) := fun j => by
    induction j with
    | zero => rw [hW0]; exact hSh 0
    | succ j ih => rw [hW, List.head?_append, ih]; rfl
  have hWl : ∀ j, (W j).getLast? = some (a' j ∩ C, a' j, e (j + 1)) := fun j => by
    cases j with
    | zero => rw [hW0]; exact hSl 0
    | succ j => rw [hW, List.getLast?_append, hSl]; rfl
  have hnext : ∀ j, a (j + 1) = a' j := fun j => hlink j (j + 1) rfl rfl
  have hWch : ∀ j, List.IsChain IsRibbonStep (W j) := fun j => by
    induction j with
    | zero => rw [hW0]; exact hSch 0
    | succ j ih =>
      rw [hW]
      refine List.isChain_append.2 ⟨ih, hSch _, fun x hx y hy => ?_⟩
      rw [hWl] at hx
      rw [hSh, hnext] at hy
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      exact hentry j
  have hk : k - 1 + 1 = k := by have := hτ.three_le; omega
  have hclose : a 0 = a' (k - 1) := hlink (k - 1) 0
    (by rw [hk, (hτ.eq_iff k 0).2 (by simp), (hτ.eq_iff (k + 1) (0 + 1)).2 (by simp)])
    (by rw [hk, (hτ.eq_iff (k + 1) (0 + 1)).2 (by simp)])
  refine ⟨W (k - 1), ?_, ?_, fun p hp => ?_, fun x hx => ?_, fun A _ w hw x hx => ?_⟩
  · have : ∀ j, j + 1 ≤ (W j).length := fun j => by
      induction j with
      | zero => simp [W, S]
      | succ j ih => rw [hW]; simp [S]; omega
    exact le_trans (hk.symm ▸ hτ.three_le) (this (k - 1))
  · refine List.nodup_flatMap.2 ⟨fun j _ => hSnd j, ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij => ?_
    rw [List.mem_range, hk] at hi hj
    intro p hpi hpj
    obtain ⟨-, hpi⟩ := hSc i p hpi
    obtain ⟨-, hpj⟩ := hSc j p hpj
    have hcard : ∀ m, (τ (m + 1)).card = 4 ∧ (e (m + 1)).card = 3 :=
      fun m => ⟨(hτ.tet _).2, (hτ.wall _).2⟩
    have key : τ (i + 1) = τ (j + 1) := by
      have := hcard i
      have := hcard j
      rcases hpi with e₁ | e₁ <;> rcases hpj with e₂ | e₂ <;> rw [e₁] at e₂
      · exact e₂
      · have := congrArg Finset.card e₂; omega
      · have := congrArg Finset.card e₂; omega
      · exact hτ.wall_inj h e₂
    have h' := Nat.ModEq.add_right_cancel' 1 ((hτ.eq_iff _ _).1 key)
    exact hij (Nat.ModEq.eq_of_lt_of_lt h' hi hj)
  · obtain ⟨j, -, hp⟩ := List.mem_flatMap.1 hp
    exact (hSc j p hp).1
  · rw [hWh] at hx
    obtain rfl := Option.some.inj hx
    refine List.isChain_append.2 ⟨hWch _, List.isChain_singleton _, fun u hu v hv => ?_⟩
    rw [hWl] at hu
    obtain rfl := Option.some.inj hu
    obtain rfl := Option.some.inj hv
    have := hentry (k - 1)
    rw [hk, (hτ.eq_iff (k + 1) 1).2 (by simp)] at this
    rwa [hclose, hk]
  · rw [hWh] at hx
    obtain rfl := Option.some.inj hx
    have hexitw : ∀ j, w (a' j) (τ (j + 1)) - w (a' j) (e (j + 1)) = w (e (j + 1)) (τ (j + 1)) :=
      fun j => by rw [hw _ _ _ (ha' j) (hτ.wall _).1.mem (hτ.tet _).1.mem (hxe j) (het j).1]; abel
    have hentw : ∀ j, w (a' j) (e (j + 1)) - w (a' j) (τ (j + 1 + 1)) =
        -w (e (j + 1)) (τ (j + 1 + 1)) :=
      fun j => by rw [hw _ _ _ (ha' j) (hτ.wall _).1.mem (hτ.tet _).1.mem (hxe j) (het j).2]; abel
    have hS : ∀ j, stepSum (stepWeight w) (S j) = w (e (j + 1)) (τ (j + 1)) := fun j => by
      obtain ⟨l₀, hl₀⟩ := List.getLast?_eq_some_iff.1 (hlast j)
      simp only [S, hl₀, List.append_assoc, List.singleton_append]
      rw [stepSum_append_cons, stepSum_eq_zero w _ fun p hp => (hL j p (hl₀ ▸ hp)).2.2.2.2.2.2.2.2]
      simp [stepSum, stepWeight, hexitw]
    have happ : ∀ (l : List (RibbonCorner V)) u v l', l.getLast? = some u →
        stepSum (stepWeight w) (l ++ v :: l') =
          stepSum (stepWeight w) l + stepWeight w u v + stepSum (stepWeight w) (v :: l') := by
      intro l u v l' hu
      obtain ⟨l₀, rfl⟩ := List.getLast?_eq_some_iff.1 hu
      rw [stepSum_append_cons, List.append_assoc, List.singleton_append, stepSum_append_cons]
      simp [stepSum]
    have hsum : ∀ j, stepSum (stepWeight w) (W j) =
        ∑ i ∈ range j, (w (e (i + 1)) (τ (i + 1)) - w (e (i + 1)) (τ (i + 1 + 1))) +
          w (e (j + 1)) (τ (j + 1)) := fun j => by
      induction j with
      | zero => rw [hW0, hS]; simp
      | succ j ih =>
        obtain ⟨y, l', hl'⟩ := List.exists_cons_of_ne_nil
          (show S (j + 1) ≠ [] by simp [S])
        have hy := hSh (j + 1)
        rw [hl', List.head?_cons, hnext] at hy
        obtain rfl := Option.some.inj hy
        rw [hW, hl', happ _ _ _ _ (hWl j), ← hl', hS, ih, sum_range_succ]
        simp only [stepWeight, hentw]
        abel
    have hlast' := happ (W (k - 1)) _ (a 0 ∩ C, a 0, τ 1) [] (hWl _)
    simp only [stepSum, add_zero] at hlast'
    have hτk : τ 1 = τ (k - 1 + 1 + 1) := by rw [hk]; exact ((hτ.eq_iff (k + 1) 1).2 (by simp)).symm
    rw [hlast', hsum, stepWeight, hτk]
    simp only [hentw]
    conv_rhs => rw [← hk, sum_range_succ]
    simp only [he, hk]
    abel

end Canon

end
