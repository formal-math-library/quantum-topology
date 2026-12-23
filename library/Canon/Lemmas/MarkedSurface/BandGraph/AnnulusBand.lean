/-
The band graphs of the core of the annulus with one marked point on each boundary circle.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.TestPaths
import Canon.Lemmas.Surface.TriangulationOfSides
import Canon.MarkedSurface.BandGraph.GoodMatching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum

/-!
# The band of the annulus with one mark on each side

Two triangles share both arcs. There are four closed paths with two crossings and none with one;
each has three good matchings, of heights none, the tile of the arc `1`, and both.
-/

noncomputable section

namespace MarkedSurface.AnnulusBand

/-- The sides of the two triangles. -/
def sides : Fin 2 → Fin 3 → Fin 2 ⊕ Fin 2 :=
  ![![Sum.inr 0, Sum.inl 0, Sum.inl 1], ![Sum.inl 1, Sum.inr 1, Sum.inl 0]]

/-- The triangles of the four closed paths with two crossings. -/
def faces : Fin 4 → Fin 3 → Fin 2 := ![![0, 1, 0], ![0, 1, 0], ![1, 0, 1], ![1, 0, 1]]

/-- Their sides of exit. -/
def exits : Fin 4 → Fin 2 → Fin 3 := ![![1, 0], ![2, 2], ![2, 2], ![0, 1]]

/-- Their sides of entry. -/
def entries : Fin 4 → Fin 2 → Fin 3 := ![![2, 2], ![0, 1], ![1, 0], ![2, 2]]

/-- Their crossed arcs. -/
def labels : Fin 4 → Fin 2 → Fin 2 := ![![0, 1], ![1, 0], ![0, 1], ![1, 0]]

/-- The four paths. -/
def band (k : Fin 4) : CrossingPath sides 2 where
  exists_triangulation :=
    Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel)
  face := faces k
  exit := exits k
  entry := entries k
  label := labels k
  side_exit j := by fin_cases k <;> fin_cases j <;> rfl
  side_entry j := by fin_cases k <;> fin_cases j <;> rfl
  exit_ne_entry j := by fin_cases k <;> fin_cases j <;> decide
  entry_ne_exit j j' h := by fin_cases k <;> fin_cases j <;> fin_cases j' <;> simp at h <;> decide

set_option synthInstance.maxSize 1000 in
/-- A closed path with two crossings is one of the four. -/
theorem exists_eq_band {c : CrossingPath sides 2} (hc : c.IsClosed) : ∃ k, c = band k := by
  have key : ∀ (F : Fin 3 → Fin 2) (X N : Fin 2 → Fin 3),
      (∀ j : Fin 2, ∃ l, sides (F j.castSucc) (X j) = Sum.inl l ∧
        sides (F j.succ) (N j) = Sum.inl l ∧ (F j.castSucc, X j) ≠ (F j.succ, N j)) →
      (N 0 ≠ X 1 ∧ F 0 = F 2 ∧ N 1 ≠ X 0) →
      ∃ k, F = faces k ∧ X = exits k ∧ N = entries k := by
    unfold sides faces exits entries
    decide +kernel
  obtain ⟨_, F, X, N, L, h1, h2, h3, h4⟩ := c
  obtain ⟨k, rfl, rfl, rfl⟩ := key F X N (fun j => ⟨L j, h1 j, h2 j, h3 j⟩)
    ⟨h4 0 1 rfl, hc.2.1, hc.2.2 1 0 rfl rfl⟩
  obtain rfl : L = labels k :=
    funext fun j => Sum.inl_injective ((h1 j).symm.trans ((band k).side_exit j))
  exact ⟨k, rfl⟩

/-- A closed path has at least two crossings. -/
theorem two_le {n m d : ℕ} {s : Fin n → Fin 3 → Fin 2 ⊕ Fin m}
    (h : (⟨n, m, s⟩ : Σ n m : ℕ, Fin n → Fin 3 → Fin 2 ⊕ Fin m) = ⟨2, 2, sides⟩)
    {c : CrossingPath s d} (hc : c.IsClosed) : 2 ≤ d := by
  cases h
  obtain ⟨hpos, hF, hne⟩ := hc
  by_contra hlt
  obtain rfl : d = 1 := by omega
  have key : ∀ (f : Fin 2) (a b : Fin 3) (i : Fin 2), sides f a = Sum.inl i →
      sides f b = Sum.inl i → a = b := by
    unfold sides
    decide
  have h2 := c.side_entry 0
  rw [show (Fin.succ 0 : Fin 2) = Fin.last 1 from rfl, ← hF] at h2
  exact hne 0 0 rfl rfl (key _ _ _ _ h2 (c.side_exit 0))

/-- Edges are equal when their tile and side are. -/
@[instance_reducible]
def edgeDecEq (k : Fin 4) : DecidableEq (band k).SnakeEdge :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

attribute [local instance] edgeDecEq

/-- The edges of the three matchings of each path: the lowest, the middle and the highest. -/
def table : Fin 4 → Fin 3 → Finset (Fin 2 × Fin 4) :=
  let t : Fin 3 → Finset (Fin 2 × Fin 4) :=
    ![{(0, 1), (1, 1), (1, 3)}, {(0, 1), (0, 3), (1, 2)}, {(0, 0), (0, 2), (1, 2)}]
  let u : Fin 3 → Finset (Fin 2 × Fin 4) :=
    ![{(0, 1), (0, 3), (1, 3)}, {(0, 0), (0, 2), (1, 3)}, {(0, 0), (1, 0), (1, 2)}]
  ![t, u, t, u]

/-- The three matchings. -/
def matching (k : Fin 4) (i : Fin 3) : Finset (band k).SnakeEdge :=
  Finset.univ.filter fun e => e.1 ∈ table k i

/-- The arcs crossed in the tiles under the three matchings. -/
def height : Fin 3 → Finset (Fin 2) := ![∅, {1}, Finset.univ]

/-- One corner for each vertex of the snake graph of a path. -/
def rep (k : Fin 4) (p : Fin 2 × Fin 4) : Fin 2 × Fin 4 :=
  if p = (1, (band k).sharedIn 0 1) then (0, (band k).sharedOut 0 1)
  else if p = (1, (band k).sharedIn 0 1 + 1) then (0, (band k).sharedOut 0 1 + 1) else p

/-- The chosen corners detect perfect matchings. -/
theorem isPerfectMatching_iff (k : Fin 4) (P : Finset (band k).SnakeEdge) :
    (band k).IsPerfectMatching P ↔ ∀ p, ∃! e, e ∈ P ∧
      (rep k p = rep k e.1 ∨ rep k p = rep k (e.1.1, e.1.2 + 1)) :=
  BandTestPaths.isPerfectMatching_iff_forall (band k)
    (by revert k P; unfold CrossingPath.CornerGlued rep; decide +kernel)
    (by revert k P; unfold CrossingPath.CornerGlued rep; decide +kernel) P

/-- The good matchings of the four paths. -/
theorem mem_goodMatchings (k : Fin 4) (P : Finset (band k).SnakeEdge) :
    P ∈ (band k).goodMatchings ↔ ∃ i, P = matching k i := by
  have key : ∀ (k : Fin 4) (P : Finset (band k).SnakeEdge),
      ((∀ p, ∃! e, e ∈ P ∧ (rep k p = rep k e.1 ∨ rep k p = rep k (e.1.1, e.1.2 + 1))) ∧
        ∃ e ∈ P, (band k).IsCutEdge e) ↔ ∃ i, P = matching k i := by
    unfold CrossingPath.IsCutEdge rep matching table ExistsUnique
    decide +kernel
  rw [← key k P, ← isPerfectMatching_iff]
  simp [CrossingPath.mem_goodMatchings, CrossingPath.perfectMatchings]

/-- The lowest matching is the minimal one. -/
theorem isMinimalMatching_iff (k : Fin 4) (P : Finset (band k).SnakeEdge) :
    (band k).IsMinimalMatching P ↔ P = matching k 0 := by
  have key : ∀ (k : Fin 4) (P : Finset (band k).SnakeEdge),
      ((∀ p, ∃! e, e ∈ P ∧ (rep k p = rep k e.1 ∨ rep k p = rep k (e.1.1, e.1.2 + 1))) ∧
        (∀ e ∈ P, ∀ j : Fin 2, (e.1.1 : ℕ) + 1 = j → e.1.2 ≠ (band k).sharedOut e.1.1 j) ∧
          ∃ e ∈ P, (e.1.1 : ℕ) = 0 ∧ e.1.2 = 1) ↔ P = matching k 0 := by
    unfold rep matching table ExistsUnique
    decide +kernel
  rw [← key k P, ← isPerfectMatching_iff]
  rfl

/-- The height sets over the lowest matching, by their arcs. -/
theorem isHeightSet_iff (k : Fin 4) (i : Fin 3) (J : Finset (Fin 2)) :
    (band k).IsHeightSet (matching k 0) (matching k i) J ↔ J.image (band k).label = height i := by
  have key : ∀ (k : Fin 4) (i : Fin 3) (J : Finset (Fin 2)),
      (∀ e, ¬ (e ∈ matching k i ↔ e ∈ matching k 0) ↔
          (J.filter fun j => ∃ s, e.1 = (j, s) ∨ ((e.1.1 : ℕ) + 1 = j ∧
            s = (band k).sharedIn e.1.1 j ∧ e.1.2 = (band k).sharedOut e.1.1 j)).card % 2 = 1) ↔
        J.image (band k).label = height i := by
    unfold matching table height
    decide +kernel
  have hP : (band k).IsPerfectMatching (matching k i) := by
    have h := (mem_goodMatchings k _).2 ⟨i, rfl⟩
    simp only [CrossingPath.mem_goodMatchings, CrossingPath.perfectMatchings, Finset.mem_filter,
      Finset.mem_univ, true_and] at h
    exact h.1
  rw [← key k i J]
  simp only [CrossingPath.IsHeightSet, (isMinimalMatching_iff k _).2 rfl, hP, true_and]
  refine forall_congr' fun e => iff_congr Iff.rfl ?_
  rw [Nat.odd_iff]
  unfold CrossingPath.IsTileEdge
  convert Iff.rfl

/-- A product over labels of edges is a product of powers of the two weights. -/
theorem matchingWeight_eq {A : Type*} [CommMonoid A] {F E : Type*} {s : F → Fin 3 → Fin 2 ⊕ E}
    [DecidableEq E] {d : ℕ} (c : CrossingPath s d) (w : Fin 2 → A) (P : Finset c.SnakeEdge) :
    c.matchingWeight w P = ∏ i, w i ^ (P.filter fun e => c.edgeLabel e = Sum.inl i).card := by
  have h : ∀ e, Sum.elim w (fun _ => (1 : A)) (c.edgeLabel e) =
      ∏ i, if c.edgeLabel e = Sum.inl i then w i else 1 := fun e => by
    cases c.edgeLabel e <;> simp
  simp only [CrossingPath.matchingWeight, h]
  rw [Finset.prod_comm]
  simp [Finset.prod_ite]

/-- The weights of the three good matchings. -/
theorem goodWeight_matching {A : Type*} [CommGroupWithZero A] (w : Fin 2 → A) (k : Fin 4)
    (hk : (band k).IsClosed)
    (i : Fin 3) : (band k).goodWeight hk w (matching k i) = ![w 0 ^ 2, 1, w 1 ^ 2] i := by
  have key : ∀ (k : Fin 4) (i : Fin 3), ((band k).cutLabel Nat.two_pos).isRight = true ∧ ∀ t : Fin 2,
      ((matching k i).filter fun e => (band k).edgeLabel e = Sum.inl t).card =
        (![![2, 0], ![0, 0], ![0, 2]] : Fin 3 → Fin 2 → ℕ) i t := by
    unfold matching table CrossingPath.edgeLabel CrossingPath.cutLabel
    decide +kernel
  obtain ⟨hc, hn⟩ := key k i
  obtain ⟨b, hb⟩ := Sum.isRight_iff.1 hc
  rw [show (band k).goodWeight hk w (matching k i) = (band k).matchingWeight w (matching k i) from
    (mul_one _).symm.trans (by
      have h := (band k).goodWeight_mul_cut hk w
        (P := matching k i) (by
          have h := (mem_goodMatchings k _).2 ⟨i, rfl⟩
          simp only [CrossingPath.mem_goodMatchings] at h
          exact h.2)
      rwa [show (band k).cutLabel hk.1 = _ from hb, Sum.elim_inr] at h), matchingWeight_eq, Fin.prod_univ_two,
    hn, hn]
  match i with
  | 0 => exact (congrArg₂ (· * ·) rfl (pow_zero _)).trans (mul_one _)
  | 1 => exact (congrArg₂ (· * ·) (pow_zero _) (pow_zero _)).trans (mul_one _)
  | 2 => exact (congrArg₂ (· * ·) (pow_zero _) rfl).trans (one_mul _)

variable {n m : ℕ} {s : Fin n → Fin 3 → Fin 2 ⊕ Fin m}

/-- What the band graph of a closed path with two crossings is: both arcs are crossed, there are
three good matchings, of known weights, and their height sets over the minimal matching are
known. -/
theorem exists_data (h : (⟨n, m, s⟩ : Σ n m : ℕ, Fin n → Fin 3 → Fin 2 ⊕ Fin m) = ⟨2, 2, sides⟩)
    {c : CrossingPath s 2} (hc : c.IsClosed) (A : Type*) [CommGroupWithZero A] :
    Function.Bijective c.label ∧ ∃ Q : Fin 3 → Finset c.SnakeEdge, Function.Injective Q ∧
      (∀ P, P ∈ c.goodMatchings ↔ ∃ i, P = Q i) ∧ (∀ P, c.IsMinimalMatching P ↔ P = Q 0) ∧
      (∀ i J, c.IsHeightSet (Q 0) (Q i) J ↔ J.image c.label = height i) ∧
      ∀ (w : Fin 2 → A) i, c.goodWeight hc w (Q i) = ![w 0 ^ 2, 1, w 1 ^ 2] i := by
  cases h
  obtain ⟨k, rfl⟩ := exists_eq_band hc
  refine ⟨?_, matching k, ?_, mem_goodMatchings k, isMinimalMatching_iff k,
    fun i J => isHeightSet_iff k i J,
    fun w => goodWeight_matching w k hc⟩
  · have key : ∀ k : Fin 4, (∀ a b, (band k).label a = (band k).label b → a = b) ∧
        ∀ b, ∃ a, (band k).label a = b := by
      decide +kernel
    exact ⟨fun a b => (key k).1 a b, (key k).2⟩
  · have key : ∀ (k : Fin 4) (i j : Fin 3), matching k i = matching k j → i = j := by
      unfold matching table
      decide +kernel
    exact key k

end MarkedSurface.AnnulusBand

end
