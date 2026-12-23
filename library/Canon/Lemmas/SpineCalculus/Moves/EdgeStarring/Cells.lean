/-
The lists of vertex sets while an edge is starred.
-/
import Canon.Lemmas.SpineCalculus.Moves.Weights.RecutPatch

/-!
# The vertex sets of the stages of starring an edge

The ends of an edge are numbered `0` and `1`, the new vertex `2` and the vertices around the edge
`3` to `n + 2`. After a 1–4 move at the last tetrahedron of the ring and `k` moves 2–3 the sets of
numbers of the tetrahedra in the star are those of `stageCells n k`; one 3–2 move then leaves the
cones from the new vertex, `coneCells n`.

## Main definitions

* `SpineCalculus.EdgeStarring.ringCells`, `SpineCalculus.EdgeStarring.stageCells`,
  `SpineCalculus.EdgeStarring.coneCells`: the lists.

## Main results

* `SpineCalculus.EdgeStarring.flipCells_first`, `SpineCalculus.EdgeStarring.flipCells_next`,
  `SpineCalculus.EdgeStarring.flipCells_last`: the moves carry one list to the next.
-/

noncomputable section

open Finset SpineCalculus.LinkedTriangulation

namespace SpineCalculus.EdgeStarring

/-- Sets of four increasing numbers are equal only for equal numbers. -/
theorem quad_eq_iff {x y z w x' y' z' w' : ℕ} (h₁ : x < y) (h₂ : y < z) (h₃ : z < w)
    (h₁' : x' < y') (h₂' : y' < z') (h₃' : z' < w') :
    ({x, y, z, w} : Finset ℕ) = {x', y', z', w'} ↔ x = x' ∧ y = y' ∧ z = z' ∧ w = w' := by
  refine ⟨fun h => ?_, fun ⟨e₁, e₂, e₃, e₄⟩ => by rw [e₁, e₂, e₃, e₄]⟩
  have hl : ∀ i, (i = x ∨ i = y ∨ i = z ∨ i = w) → i = x' ∨ i = y' ∨ i = z' ∨ i = w' :=
    fun i hi => by
    simpa [h] using (show i ∈ ({x, y, z, w} : Finset ℕ) by simpa using hi)
  have hr : ∀ i, (i = x' ∨ i = y' ∨ i = z' ∨ i = w') → i = x ∨ i = y ∨ i = z ∨ i = w :=
    fun i hi => by
    simpa [← h] using (show i ∈ ({x', y', z', w'} : Finset ℕ) by simpa using hi)
  have e₁ : x = x' := by
    have := hl x (Or.inl rfl)
    have := hr x' (Or.inl rfl)
    omega
  have e₄ : w = w' := by
    have := hl w (.inr (.inr (.inr rfl)))
    have := hr w' (.inr (.inr (.inr rfl)))
    omega
  have e₂ : y = y' := by
    have := hl y (.inr (.inl rfl))
    have := hr y' (.inr (.inl rfl))
    omega
  have e₃ : z = z' := by
    have := hl z (.inr (.inr (.inl rfl)))
    have := hr z' (.inr (.inr (.inl rfl)))
    omega
  exact ⟨e₁, e₂, e₃, e₄⟩

/-- The increasing numbers of a tetrahedron around an edge with `n` of them. -/
def RingQuad (n x y z w : ℕ) : Prop :=
  x = 0 ∧ y = 1 ∧ (z = 3 ∧ w = n + 2 ∨ 3 ≤ z ∧ z ≤ n + 1 ∧ w = z + 1)

/-- The increasing numbers of a tetrahedron of the `k`-th stage. -/
def StageQuad (n k x y z w : ℕ) : Prop :=
  x = 0 ∧ y = 1 ∧ z = 2 ∧ (w = n + 2 ∨ w = k + 3) ∨
    x = 0 ∧ y = 1 ∧ k + 3 ≤ z ∧ z ≤ n + 1 ∧ w = z + 1 ∨
    x ≤ 1 ∧ y = 2 ∧ (z = 3 ∧ w = n + 2 ∨ 3 ≤ z ∧ z ≤ k + 2 ∧ w = z + 1)

/-- The increasing numbers of a cone from the new vertex. -/
def ConeQuad (n x y z w : ℕ) : Prop :=
  x ≤ 1 ∧ y = 2 ∧ (z = 3 ∧ w = n + 2 ∨ 3 ≤ z ∧ z ≤ n + 1 ∧ w = z + 1)

/-- The numbers of a set of names. -/
def toNat {N : ℕ} (c : Finset (Fin N)) : Finset ℕ :=
  c.map Fin.valEmbedding

/-- A set of names is told by its numbers. -/
theorem toNat_injective (N : ℕ) : Function.Injective (toNat (N := N)) :=
  Finset.map_injective _

/-- The sets of names whose numbers are four increasing ones with a property. -/
def quadCells (N : ℕ) (Q : ℕ → ℕ → ℕ → ℕ → Prop) : Finset (Finset (Fin N)) :=
  open Classical in univ.filter fun c => ∃ x y z w, Q x y z w ∧ toNat c = {x, y, z, w}

/-- The tetrahedra around the edge. -/
def ringCells (n : ℕ) : Finset (Finset (Fin (n + 3))) :=
  quadCells _ (RingQuad n)

/-- The tetrahedra of the `k`-th stage. -/
def stageCells (n k : ℕ) : Finset (Finset (Fin (n + 3))) :=
  quadCells _ (StageQuad n k)

/-- The cones from the new vertex. -/
def coneCells (n : ℕ) : Finset (Finset (Fin (n + 3))) :=
  quadCells _ (ConeQuad n)

/-- Membership in a list of sets of four numbers. -/
theorem mem_quadCells {N : ℕ} {Q : ℕ → ℕ → ℕ → ℕ → Prop} {c : Finset (Fin N)} :
    c ∈ quadCells N Q ↔ ∃ x y z w, Q x y z w ∧ toNat c = {x, y, z, w} := by
  simp [quadCells]

/-- The numbers of five names without one. -/
theorem toNat_nameSet {N : ℕ} (idx : Fin 5 → Fin N) (p : Fin 5) :
    toNat (nameSet idx p) = (univ.erase p).image fun i => (idx i : ℕ) := by
  rw [toNat, nameSet, map_eq_image, image_image]
  rfl

/-- A flip exchanges lists given by four increasing numbers as those numbers say. -/
theorem flipCells_quadCells {N : ℕ} {idx : Fin 5 → Fin N} (hidx : Function.Injective idx)
    (P : Finset (Fin 5)) {Q Q' : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : ∀ u : Finset ℕ, (∃ x y z w, Q' x y z w ∧ u = {x, y, z, w}) ↔
      ((∃ x y z w, Q x y z w ∧ u = {x, y, z, w}) ∧ ∀ p ∈ P, u ≠ toNat (nameSet idx p)) ∨
        ∃ q ∈ Pᶜ, u = toNat (nameSet idx q)) :
    flipCells (P.image idx) (Pᶜ.image idx) (quadCells N Q) = quadCells N Q' := by
  have herase : ∀ p, (P.image idx ∪ Pᶜ.image idx).erase (idx p) = nameSet idx p := fun p => by
    rw [← image_union, union_compl, nameSet, image_erase hidx]
  ext c
  simp only [flipCells, image_image, Function.comp_def, herase, mem_union, mem_sdiff,
    mem_quadCells, Finset.mem_image, h (toNat c), (toNat_injective N).eq_iff, not_exists, not_and,
    ne_eq, eq_comm (a := c)]

variable {n : ℕ}

/-- The name with a given number. -/
def vert (n i : ℕ) : Fin (n + 3) :=
  ⟨min i (n + 2), by omega⟩

/-- Its number. -/
theorem val_vert {i : ℕ} (h : i ≤ n + 2) : (vert n i : ℕ) = i :=
  min_eq_left h

/-- The names of the first move: a 1–4 move at the last tetrahedron. -/
def firstNames (n : ℕ) : Fin 5 → Fin (n + 3) :=
  ![vert n 2, vert n 0, vert n 1, vert n 3, vert n (n + 2)]

/-- The names of the move after `k` moves 2–3, a further 2–3 move. -/
def nextNames (n k : ℕ) : Fin 5 → Fin (n + 3) :=
  ![vert n 2, vert n (k + 4), vert n 0, vert n 1, vert n (k + 3)]

/-- The names of the last move, a 3–2 move. -/
def lastNames (n : ℕ) : Fin 5 → Fin (n + 3) :=
  ![vert n 2, vert n (n + 1), vert n (n + 2), vert n 0, vert n 1]

/-- Different names of the first move have different numbers. -/
theorem firstNames_injective (hn : 3 ≤ n) : Function.Injective (firstNames n) := fun i j h => by
  have h' := congrArg Fin.val h
  fin_cases i <;> fin_cases j <;> simp [firstNames, vert] at h' ⊢ <;> omega

/-- Different names of a middle move have different numbers. -/
theorem nextNames_injective {k : ℕ} (hk : k + 3 ≤ n) : Function.Injective (nextNames n k) :=
  fun i j h => by
    have h' := congrArg Fin.val h
    fin_cases i <;> fin_cases j <;> simp [nextNames, vert] at h' ⊢ <;> omega

/-- Different names of the last move have different numbers. -/
theorem lastNames_injective (hn : 3 ≤ n) : Function.Injective (lastNames n) := fun i j h => by
  have h' := congrArg Fin.val h
  fin_cases i <;> fin_cases j <;> simp [lastNames, vert] at h' ⊢ <;> omega

/-- The sets of the first move. -/
theorem toNat_nameSet_first (hn : 3 ≤ n) :
    toNat (nameSet (firstNames n) 0) = {0, 1, 3, n + 2} ∧
      toNat (nameSet (firstNames n) 1) = {1, 2, 3, n + 2} ∧
      toNat (nameSet (firstNames n) 2) = {0, 2, 3, n + 2} ∧
      toNat (nameSet (firstNames n) 3) = {0, 1, 2, n + 2} ∧
      toNat (nameSet (firstNames n) 4) = {0, 1, 2, 3} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;>
    simp [toNat_nameSet, firstNames, vert, Fin.exists_fin_succ] <;> omega

/-- The sets of a middle move. -/
theorem toNat_nameSet_next {k : ℕ} (hk : k + 3 ≤ n) :
    toNat (nameSet (nextNames n k) 0) = {0, 1, k + 3, k + 4} ∧
      toNat (nameSet (nextNames n k) 1) = {0, 1, 2, k + 3} ∧
      toNat (nameSet (nextNames n k) 2) = {1, 2, k + 3, k + 4} ∧
      toNat (nameSet (nextNames n k) 3) = {0, 2, k + 3, k + 4} ∧
      toNat (nameSet (nextNames n k) 4) = {0, 1, 2, k + 4} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;>
    simp [toNat_nameSet, nextNames, vert, Fin.exists_fin_succ] <;> omega

/-- The sets of the last move. -/
theorem toNat_nameSet_last (hn : 3 ≤ n) :
    toNat (nameSet (lastNames n) 0) = {0, 1, n + 1, n + 2} ∧
      toNat (nameSet (lastNames n) 1) = {0, 1, 2, n + 2} ∧
      toNat (nameSet (lastNames n) 2) = {0, 1, 2, n + 1} ∧
      toNat (nameSet (lastNames n) 3) = {1, 2, n + 1, n + 2} ∧
      toNat (nameSet (lastNames n) 4) = {0, 2, n + 1, n + 2} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;>
    simp [toNat_nameSet, lastNames, vert, Fin.exists_fin_succ] <;> omega

/-- The first move leads from the ring to the stage `0`. -/
theorem flipCells_first (hn : 3 ≤ n) :
    flipCells (({0} : Finset (Fin 5)).image (firstNames n))
      (({0} : Finset (Fin 5))ᶜ.image (firstNames n)) (ringCells n) = stageCells n 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := toNat_nameSet_first hn
  refine flipCells_quadCells (firstNames_injective hn) _ fun u => ?_
  simp only [Fin.exists_fin_succ, Finset.mem_compl, Finset.mem_singleton, forall_eq,
    IsEmpty.exists_iff,
    or_false, Fin.succ_ne_zero, not_false_iff, not_true, false_and, true_and, false_or]
  rw [show (0 : Fin 4).succ = (1 : Fin 5) from rfl,
    show (0 : Fin 3).succ.succ = (2 : Fin 5) from rfl,
    show (0 : Fin 2).succ.succ.succ = (3 : Fin 5) from rfl,
    show (0 : Fin 1).succ.succ.succ.succ = (4 : Fin 5) from rfl, h0, h1, h2, h3, h4]
  constructor
  · rintro ⟨x, y, z, w, hQ, rfl⟩
    by_cases hy : y = 2 ∨ z = 2
    · right
      rw [quad_eq_iff, quad_eq_iff, quad_eq_iff, quad_eq_iff] <;> simp only [StageQuad] at hQ <;>
        omega
    · refine Or.inl ⟨⟨x, y, z, w, ?_, rfl⟩, ?_⟩
      · simp only [StageQuad, RingQuad] at hQ ⊢
        omega
      · rw [Ne, quad_eq_iff] <;> simp only [StageQuad] at hQ <;> omega
  · rintro (⟨⟨x, y, z, w, hQ, rfl⟩, hne⟩ | rfl | rfl | rfl | rfl)
    · refine ⟨x, y, z, w, ?_, rfl⟩
      rw [Ne, quad_eq_iff] at hne <;> simp only [RingQuad, StageQuad] at hQ ⊢ <;> omega
    all_goals
      refine ⟨_, _, _, _, ?_, rfl⟩
      simp [StageQuad]

/-- A 2–3 move leads from one stage to the next. -/
theorem flipCells_next {k : ℕ} (hk : k + 3 ≤ n) :
    flipCells (({0, 1} : Finset (Fin 5)).image (nextNames n k))
      (({0, 1} : Finset (Fin 5))ᶜ.image (nextNames n k)) (stageCells n k) =
        stageCells n (k + 1) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := toNat_nameSet_next hk
  refine flipCells_quadCells (nextNames_injective hk) _ fun u => ?_
  simp only [show ({0, 1} : Finset (Fin 5))ᶜ = {2, 3, 4} by decide, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, h0, h1,
    h2, h3, h4]
  constructor
  · rintro ⟨x, y, z, w, hQ, rfl⟩
    rcases hQ with ⟨rfl, rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, hz, hz', rfl⟩ |
      ⟨hx, rfl, ⟨rfl, rfl⟩ | ⟨hz, hz', rfl⟩⟩
    · refine Or.inl ⟨⟨_, _, _, _, Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩, rfl⟩, ?_⟩
      constructor <;> rw [Ne, quad_eq_iff] <;> omega
    · exact Or.inr (Or.inr (Or.inr rfl))
    · refine Or.inl ⟨⟨_, _, _, _, Or.inr (Or.inl ⟨rfl, rfl, by omega, hz', rfl⟩), rfl⟩, ?_⟩
      constructor <;> rw [Ne, quad_eq_iff] <;> omega
    · refine Or.inl ⟨⟨_, _, _, _, Or.inr (Or.inr ⟨hx, rfl, Or.inl ⟨rfl, rfl⟩⟩), rfl⟩, ?_⟩
      constructor <;> rw [Ne, quad_eq_iff] <;> omega
    · obtain hz'' | rfl : z ≤ k + 2 ∨ z = k + 3 := by omega
      · refine Or.inl ⟨⟨_, _, _, _, Or.inr (Or.inr ⟨hx, rfl, Or.inr ⟨hz, hz'', rfl⟩⟩), rfl⟩, ?_⟩
        constructor <;> rw [Ne, quad_eq_iff] <;> omega
      · obtain rfl | rfl : x = 1 ∨ x = 0 := by omega
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
  · rintro (⟨⟨x, y, z, w, hQ, rfl⟩, hne, hne'⟩ | rfl | rfl | rfl)
    · refine ⟨x, y, z, w, ?_, rfl⟩
      rcases hQ with ⟨rfl, rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, hz, hz', rfl⟩ |
        ⟨hx, rfl, ⟨rfl, rfl⟩ | ⟨hz, hz', rfl⟩⟩
      · exact Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩
      · exact absurd rfl hne'
      · refine Or.inr (Or.inl ⟨rfl, rfl, ?_, hz', rfl⟩)
        by_contra hlt
        exact hne (by rw [show z = k + 3 by omega])
      · exact Or.inr (Or.inr ⟨hx, rfl, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Or.inr (Or.inr ⟨hx, rfl, Or.inr ⟨hz, by omega, rfl⟩⟩)
    · exact ⟨_, _, _, _, Or.inr (Or.inr ⟨le_rfl, rfl, Or.inr ⟨by omega, le_rfl, rfl⟩⟩), rfl⟩
    · exact ⟨_, _, _, _, Or.inr (Or.inr ⟨zero_le_one, rfl, Or.inr ⟨by omega, le_rfl, rfl⟩⟩), rfl⟩
    · exact ⟨_, _, _, _, Or.inl ⟨rfl, rfl, rfl, Or.inr rfl⟩, rfl⟩

/-- The 3–2 move leads from the last stage to the cones. -/
theorem flipCells_last (hn : 3 ≤ n) :
    flipCells (({0, 1, 2} : Finset (Fin 5)).image (lastNames n))
      (({0, 1, 2} : Finset (Fin 5))ᶜ.image (lastNames n)) (stageCells n (n - 2)) =
        coneCells n := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := toNat_nameSet_last hn
  refine flipCells_quadCells (lastNames_injective hn) _ fun u => ?_
  simp only [show ({0, 1, 2} : Finset (Fin 5))ᶜ = {3, 4} by decide, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, h0, h1,
    h2, h3, h4]
  constructor
  · rintro ⟨x, y, z, w, hQ, rfl⟩
    by_cases hnew : z = n + 1
    · right
      rw [quad_eq_iff, quad_eq_iff] <;> simp only [ConeQuad] at hQ <;> omega
    · refine Or.inl ⟨⟨x, y, z, w, ?_, rfl⟩, ?_, ?_, ?_⟩
      · simp only [ConeQuad, StageQuad] at hQ ⊢
        omega
      all_goals rw [Ne, quad_eq_iff] <;> simp only [ConeQuad] at hQ <;> omega
  · rintro (⟨⟨x, y, z, w, hQ, rfl⟩, hne, hne', hne''⟩ | rfl | rfl)
    · refine ⟨x, y, z, w, ?_, rfl⟩
      rw [Ne, quad_eq_iff] at hne hne' hne'' <;> simp only [ConeQuad, StageQuad] at hQ ⊢ <;> omega
    all_goals
      refine ⟨_, _, _, _, ?_, rfl⟩
      simp [ConeQuad]
      omega

/-- A number is among those of a set exactly when its name is in it. -/
theorem vert_mem_iff {i : ℕ} (h : i ≤ n + 2) (c : Finset (Fin (n + 3))) :
    vert n i ∈ c ↔ i ∈ toNat c := by
  conv_rhs => rw [← val_vert h]
  exact (Finset.mem_map' (f := Fin.valEmbedding)).symm

/-- The tetrahedra of a ring lack the new vertex. -/
theorem two_notMem_of_mem_ringCells (hn : 3 ≤ n) {c : Finset (Fin (n + 3))} (hc : c ∈ ringCells n) :
    firstNames n 0 ∉ c := by
  obtain ⟨x, y, z, w, hQ, hu⟩ := mem_quadCells.1 hc
  show vert n 2 ∉ c
  rw [vert_mem_iff (by omega), hu]
  simp only [RingQuad] at hQ
  simp
  omega

/-- What a middle move finds: the two old tetrahedra share the edge and are alone at their common
face. -/
theorem shared_next {k : ℕ} (hk : k + 3 ≤ n) {p q : Fin 5} (hp : p ∈ ({0, 1} : Finset (Fin 5)))
    (hq : q ∈ ({0, 1} : Finset (Fin 5))) (hpq : p ≠ q) :
    {vert n 0, vert n 1} ⊆ nameSet (nextNames n k) p ∩ nameSet (nextNames n k) q ∧
      ∀ c ∈ stageCells n k, nameSet (nextNames n k) p ∩ nameSet (nextNames n k) q ⊆ c →
        c = nameSet (nextNames n k) p ∨ c = nameSet (nextNames n k) q := by
  have hmem : ∀ j, j = 2 ∨ j = 3 ∨ j = 4 →
      nextNames n k j ∈ nameSet (nextNames n k) p ∩ nameSet (nextNames n k) q := fun j hj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rw [Finset.mem_inter, mem_nameSet, mem_nameSet]
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      exact ⟨⟨j, by rintro rfl; simp at hj, rfl⟩, ⟨j, by rintro rfl; simp at hj, rfl⟩⟩
  refine ⟨insert_subset_iff.2 ⟨hmem 2 (.inl rfl), singleton_subset_iff.2
    (hmem 3 (.inr (.inl rfl)))⟩,
    fun c hc hsub => ?_⟩
  obtain ⟨h0, h1, -⟩ := toNat_nameSet_next hk
  obtain ⟨x, y, z, w, hQ, hu⟩ := mem_quadCells.1 hc
  have m0 := (vert_mem_iff (by omega) c).1 (hsub (hmem 2 (.inl rfl)))
  have m1 := (vert_mem_iff (by omega) c).1 (hsub (hmem 3 (.inr (.inl rfl))))
  have m2 := (vert_mem_iff (by omega) c).1 (hsub (hmem 4 (.inr (.inr rfl))))
  simp only [hu, Finset.mem_insert, Finset.mem_singleton] at m0 m1 m2
  have key : c = nameSet (nextNames n k) 0 ∨ c = nameSet (nextNames n k) 1 := by
    simp only [← (toNat_injective _).eq_iff, h0, h1, hu]
    rcases hQ with ⟨rfl, rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, hz, hz', rfl⟩ |
      ⟨hx, rfl, ⟨rfl, rfl⟩ | ⟨hz, hz', rfl⟩⟩
    · omega
    · exact Or.inr rfl
    · exact Or.inl (by rw [show z = k + 3 by omega])
    · omega
    · omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  exacts [absurd rfl hpq, key, key.symm, absurd rfl hpq]

/-- Every other tetrahedron of a stage lacks a vertex before a middle move. -/
theorem kept_next {k : ℕ} (hk : k + 3 ≤ n) {c : Finset (Fin (n + 3))} (hc : c ∈ stageCells n k)
    (h : ∀ p ∈ ({0, 1} : Finset (Fin 5)), c ≠ nameSet (nextNames n k) p) :
    ∃ p ∈ ({0, 1} : Finset (Fin 5)), nextNames n k p ∉ c := by
  obtain ⟨h0, h1, -⟩ := toNat_nameSet_next hk
  have hne := fun p hp => (toNat_injective _).ne (h p hp)
  obtain ⟨x, y, z, w, hQ, hu⟩ := mem_quadCells.1 hc
  by_contra hall
  push Not at hall
  have m0 := (vert_mem_iff (by omega) c).1 (hall 0 (by simp))
  have m1 := (vert_mem_iff (by omega) c).1 (hall 1 (by simp))
  simp only [hu, Finset.mem_insert, Finset.mem_singleton] at m0 m1
  rcases hQ with ⟨rfl, rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, hz, hz', rfl⟩ |
    ⟨hx, rfl, ⟨rfl, rfl⟩ | ⟨hz, hz', rfl⟩⟩ <;> omega

/-- What the last move finds: the three old tetrahedra share the edge and two of them are alone
at their common face. -/
theorem shared_last (hn : 3 ≤ n) {p q : Fin 5} (hp : p ∈ ({0, 1, 2} : Finset (Fin 5)))
    (hq : q ∈ ({0, 1, 2} : Finset (Fin 5))) :
    {vert n 0, vert n 1} ⊆ nameSet (lastNames n) p ∩ nameSet (lastNames n) q ∧
      ∀ c ∈ stageCells n (n - 2), nameSet (lastNames n) p ∩ nameSet (lastNames n) q ⊆ c →
        c = nameSet (lastNames n) p ∨ c = nameSet (lastNames n) q := by
  have hp' : p ≠ 3 ∧ p ≠ 4 := by revert hp; revert p; decide
  have hq' : q ≠ 3 ∧ q ≠ 4 := by revert hq; revert q; decide
  have hmem : ∀ j, j ≠ p → j ≠ q →
      lastNames n j ∈ nameSet (lastNames n) p ∩ nameSet (lastNames n) q := fun j hjp hjq =>
    Finset.mem_inter.2 ⟨mem_nameSet.2 ⟨j, hjp, rfl⟩, mem_nameSet.2 ⟨j, hjq, rfl⟩⟩
  refine ⟨insert_subset_iff.2 ⟨hmem 3 hp'.1.symm hq'.1.symm,
    singleton_subset_iff.2 (hmem 4 hp'.2.symm hq'.2.symm)⟩, fun c hc hsub => ?_⟩
  obtain ⟨h0, h1, h2, -⟩ := toNat_nameSet_last hn
  obtain ⟨x, y, z, w, hQ, hu⟩ := mem_quadCells.1 hc
  have m0 := Finset.mem_map_of_mem Fin.valEmbedding (hsub (hmem 3 hp'.1.symm hq'.1.symm))
  have m1 := Finset.mem_map_of_mem Fin.valEmbedding (hsub (hmem 4 hp'.2.symm hq'.2.symm))
  have hold : ∃ r ∈ ({0, 1, 2} : Finset (Fin 5)), c = nameSet (lastNames n) r := by
    simp only [Fin.valEmbedding_apply, ← toNat.eq_def, hu] at m0 m1
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      ← (toNat_injective _).eq_iff, h0, h1, h2, hu]
    simp [lastNames, vert] at m0 m1
    rcases hQ with ⟨rfl, rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, hz, hz', rfl⟩ |
      ⟨hx, rfl, ⟨rfl, rfl⟩ | ⟨hz, hz', rfl⟩⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by rw [show n - 2 + 3 = n + 1 by omega]))
    · exact Or.inl (by rw [show z = n + 1 by omega])
    all_goals omega
  obtain ⟨r, -, rfl⟩ := hold
  -- the missed name is `p` or `q`, as the set has all names that they share
  by_contra hne
  push Not at hne
  obtain ⟨i, hi, hir⟩ := mem_nameSet.1 (hsub (hmem r (fun e => hne.1 (by rw [e]))
    fun e => hne.2 (by rw [e])))
  exact hi (lastNames_injective hn hir)

/-- Every other tetrahedron lacks a vertex before the last move. -/
theorem kept_last (hn : 3 ≤ n) {c : Finset (Fin (n + 3))} (hc : c ∈ stageCells n (n - 2)) :
    ∃ p ∈ ({0, 1, 2} : Finset (Fin 5)), lastNames n p ∉ c := by
  obtain ⟨x, y, z, w, hQ, hu⟩ := mem_quadCells.1 hc
  by_contra hall
  push Not at hall
  have m0 := (vert_mem_iff (by omega) c).1 (hall 0 (by simp))
  have m1 := (vert_mem_iff (by omega) c).1 (hall 1 (by simp))
  have m2 := (vert_mem_iff (by omega) c).1 (hall 2 (by simp))
  simp only [hu, Finset.mem_insert, Finset.mem_singleton] at m0 m1 m2
  simp only [StageQuad] at hQ
  omega

/-- The sets missing a name of `P` are in the stage before a middle move. -/
theorem nameSet_mem_next {k : ℕ} (hk : k + 3 ≤ n) {p : Fin 5}
    (hp : p ∈ ({0, 1} : Finset (Fin 5))) : nameSet (nextNames n k) p ∈ stageCells n k := by
  obtain ⟨h0, h1, -⟩ := toNat_nameSet_next hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact mem_quadCells.2 ⟨_, _, _, _, Or.inr (Or.inl ⟨rfl, rfl, le_rfl, by omega, rfl⟩), h0⟩
  · exact mem_quadCells.2 ⟨_, _, _, _, Or.inl ⟨rfl, rfl, rfl, Or.inr rfl⟩, h1⟩

/-- The sets missing a name of `P` are in the last stage. -/
theorem nameSet_mem_last (hn : 3 ≤ n) {p : Fin 5} (hp : p ∈ ({0, 1, 2} : Finset (Fin 5))) :
    nameSet (lastNames n) p ∈ stageCells n (n - 2) := by
  obtain ⟨h0, h1, h2, -⟩ := toNat_nameSet_last hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact mem_quadCells.2
      ⟨_, _, _, _, Or.inr (Or.inl ⟨rfl, rfl, by omega, le_rfl, rfl⟩), h0⟩
  · exact mem_quadCells.2 ⟨_, _, _, _, Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩, h1⟩
  · exact mem_quadCells.2 ⟨_, _, _, _, Or.inl ⟨rfl, rfl, rfl, Or.inr (by omega)⟩, h2⟩

end SpineCalculus.EdgeStarring

end
