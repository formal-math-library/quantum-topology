/-
The diagonal slices of a plane partition with three legs.
-/
import Canon.Lemmas.TopologicalVertex.InterlacingPaths
import Canon.Lemmas.TopologicalVertex.PlanePartitions

/-!
# Diagonal slices

The slice with number `c` of a configuration lists the heights along the diagonal `y - x = c`
outside the third leg.  The slices interlace, the boundary of the third diagram telling the
direction, and they are constant for `c` far to the left and to the right.  This identifies
configurations with such bi-infinite chains, twice the volume becoming the weight of the chain up
to a shift.

## Main results

* `TopologicalVertex.slicesEquiv`: configurations as chains of slices.
* `TopologicalVertex.two_mul_volume`: the volume by the weight of the chain.
* `TopologicalVertex.pathEquiv`: the chains constant outside a window as chains along a word.
-/

noncomputable section

namespace TopologicalVertex

open YoungDiagram

/-- Every diagonal leaves a diagram. -/
theorem exists_start (ν : YoungDiagram) (c : ℤ) : ∃ x : ℕ, (ν.rowLen x : ℤ) ≤ x + c :=
  ⟨ν.colLen 0 + c.natAbs, by rw [rowLen_eq_zero (Nat.le_add_right _ _)]; omega⟩

/-- The first row at which the diagonal `y - x = c` is outside the diagram. -/
def start (ν : YoungDiagram) (c : ℤ) : ℕ := Nat.find (exists_start ν c)

/-- A point of a diagonal is outside exactly from its start on. -/
theorem start_le_iff {ν : YoungDiagram} {c : ℤ} {x : ℕ} :
    start ν c ≤ x ↔ (ν.rowLen x : ℤ) ≤ x + c := by
  refine ⟨fun h => ?_, fun h => Nat.find_le h⟩
  have h1 := Nat.find_spec (exists_start ν c)
  have h2 := ν.rowLen_anti (start ν c) x h
  change (ν.rowLen (start ν c) : ℤ) ≤ start ν c + c at h1
  omega

/-- The start has a column that is not negative. -/
theorem start_add_nonneg (ν : YoungDiagram) (c : ℤ) : 0 ≤ (start ν c : ℤ) + c := by
  have := (start_le_iff (ν := ν) (c := c)).1 le_rfl
  omega

/-- Membership in the diagram by the starts of the diagonals. -/
theorem notMem_iff_start_le {ν : YoungDiagram} {x y : ℕ} :
    (x, y) ∉ ν ↔ start ν ((y : ℤ) - x) ≤ x := by
  rw [mem_iff_lt_rowLen, start_le_iff]
  omega

/-- The start moves back by at most one per diagonal. -/
theorem start_succ (ν : YoungDiagram) (c : ℤ) :
    start ν (c + 1) ≤ start ν c ∧ start ν c ≤ start ν (c + 1) + 1 := by
  have h1 := (start_le_iff (ν := ν) (c := c)).1 le_rfl
  have h2 := (start_le_iff (ν := ν) (c := c + 1)).1 le_rfl
  have h3 := ν.rowLen_anti (start ν (c + 1)) (start ν (c + 1) + 1) (Nat.le_succ _)
  exact ⟨start_le_iff.2 (by omega), start_le_iff.2 (by omega)⟩

/-- Far to the left the diagonals start at the first column. -/
theorem start_left (ν : YoungDiagram) {c : ℤ} (h : c ≤ -(ν.colLen 0 : ℤ)) :
    (start ν c : ℤ) = -c := by
  have h1 := start_add_nonneg ν c
  have h2 : start ν c ≤ (-c).toNat := by
    refine start_le_iff.2 ?_
    rw [rowLen_eq_zero (by omega)]
    omega
  omega

/-- Far to the right the diagonals start at the first row. -/
theorem start_right (ν : YoungDiagram) {c : ℤ} (h : (ν.rowLen 0 : ℤ) ≤ c) : start ν c = 0 :=
  Nat.le_zero.1 (start_le_iff.2 (by omega))

/-- The boundary of the diagram steps back between the diagonals `c` and `c + 1`. -/
def IsGrow (ν : YoungDiagram) (c : ℤ) : Prop := start ν c = start ν (c + 1) + 1

open Classical in
/-- The step between the slices `c` and `c + 1`, with its weight. -/
def stepAt (ν : YoungDiagram) (c : ℤ) : Step :=
  if IsGrow ν c then .grow (-(2 * c + 1)) else .shrink (2 * c + 1)

/-- The two cases of a step. -/
theorem start_cases (ν : YoungDiagram) (c : ℤ) :
    (IsGrow ν c ∧ start ν c = start ν (c + 1) + 1) ∨
      (¬ IsGrow ν c ∧ start ν c = start ν (c + 1)) := by
  have := start_succ ν c
  by_cases h : IsGrow ν c
  · exact Or.inl ⟨h, h⟩
  · refine Or.inr ⟨h, ?_⟩
    unfold IsGrow at h
    omega

/-- Every diagram makes each step with itself. -/
theorem stepAt_rel_self (ν : YoungDiagram) (c : ℤ) (a : YoungDiagram) :
    (stepAt ν c).Rel a a := by
  unfold stepAt
  split_ifs <;> exact interlaces_self a

/-- The weight of a step is linear in the numbers of cells. -/
theorem weight_stepAt (ν : YoungDiagram) (c : ℤ) (a b : YoungDiagram) :
    (stepAt ν c).weight a b = -(2 * c + 1) * ((b.cells.card : ℤ) - a.cells.card) := by
  unfold stepAt
  split_ifs
  · rfl
  · simp only [Step.weight]
    ring

/-- The chain `s` is `a` up to `-N` and `b` from `N` on. -/
def Stable (N : ℕ) (a b : YoungDiagram) (s : ℤ → YoungDiagram) : Prop :=
  (∀ c : ℤ, c ≤ -(N : ℤ) → s c = a) ∧ ∀ c : ℤ, (N : ℤ) ≤ c → s c = b

/-- A wider window is stable too. -/
theorem Stable.mono {N N' : ℕ} {a b : YoungDiagram} {s : ℤ → YoungDiagram} (h : Stable N a b s)
    (hN : N ≤ N') : Stable N' a b s :=
  ⟨fun c hc => h.1 c (by omega), fun c hc => h.2 c (by omega)⟩

/-- A bi-infinite chain of slices from `a` to `b`. -/
@[ext]
structure Slices (ν a b : YoungDiagram) where
  /-- The slices. -/
  slice : ℤ → YoungDiagram
  /-- Consecutive slices interlace. -/
  rel : ∀ c, (stepAt ν c).Rel (slice c) (slice (c + 1))
  /-- The slices are constant far out. -/
  stable : ∃ N, Stable N a b slice

/-- The weight of the steps in a window. -/
def windowWeight (ν : YoungDiagram) (N : ℕ) (s : ℤ → YoungDiagram) : ℤ :=
  ∑ c ∈ Finset.Ico (-(N : ℤ)) N, (stepAt ν c).weight (s c) (s (c + 1))

/-- Widening a stable window keeps the weight. -/
theorem windowWeight_eq {ν a b : YoungDiagram} {N N' : ℕ} {s : ℤ → YoungDiagram}
    (h : Stable N a b s) (hN : N ≤ N') : windowWeight ν N' s = windowWeight ν N s := by
  refine (Finset.sum_subset (fun c hc => ?_) fun c _ hc => ?_).symm
  · simp only [Finset.mem_Ico] at hc ⊢
    omega
  · simp only [Finset.mem_Ico, not_and, not_lt] at hc
    rw [weight_stepAt]
    rcases lt_or_ge c (-(N : ℤ)) with hlt | hge
    · rw [h.1 c (by omega), h.1 (c + 1) (by omega), sub_self, mul_zero]
    · rw [h.2 c (hc hge), h.2 (c + 1) (by have := hc hge; omega), sub_self, mul_zero]

/-- The weight of a chain. -/
def Slices.weight {ν a b : YoungDiagram} (s : Slices ν a b) : ℤ :=
  windowWeight ν s.stable.choose s.slice

/-- The weight by any stable window. -/
theorem Slices.weight_eq {ν a b : YoungDiagram} (s : Slices ν a b) {N : ℕ}
    (h : Stable N a b s.slice) : s.weight = windowWeight ν N s.slice := by
  rcases le_total s.stable.choose N with hle | hle
  · exact (windowWeight_eq s.stable.choose_spec hle).symm
  · exact windowWeight_eq h hle

/-! ### Windows -/

/-- The word of the steps from the diagonal `l` on. -/
def windowWord (ν : YoungDiagram) : ℤ → ℕ → List Step
  | _, 0 => []
  | l, k + 1 => stepAt ν l :: windowWord ν (l + 1) k

/-- The chains that are constant outside an interval. -/
abbrev Window (ν : YoungDiagram) (l : ℤ) (k : ℕ) (a b : YoungDiagram) : Type :=
  {s : ℤ → YoungDiagram //
    (∀ c ≤ l, s c = a) ∧ (∀ c, l + k ≤ c → s c = b) ∧ ∀ c, (stepAt ν c).Rel (s c) (s (c + 1))}

/-- Chains constant outside an interval are chains along its word. -/
theorem exists_pathEquiv (ν : YoungDiagram) : ∀ (k : ℕ) (l : ℤ) (a b : YoungDiagram),
    ∃ e : Window ν l k a b ≃ Path (windowWord ν l k) a b, ∀ s,
      Path.weight _ _ _ (e s) =
        ∑ i ∈ Finset.range k, (stepAt ν (l + i)).weight (s.1 (l + i)) (s.1 (l + i + 1)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro l a b
    refine ⟨
      { toFun := fun s => ⟨(s.2.1 l le_rfl).symm.trans (s.2.2.1 l (by simp))⟩
        invFun := fun p => ⟨fun _ => a, fun _ _ => rfl, fun _ _ => p.down,
          fun c => stepAt_rel_self ν c a⟩
        left_inv := fun s => Subtype.ext (funext fun c => by
          rcases le_total c l with h | h
          · exact (s.2.1 c h).symm
          · exact ((s.2.2.1 c (by simpa using h)).trans
              ((s.2.2.1 l (by simp)).symm.trans (s.2.1 l le_rfl))).symm)
        right_inv := fun _ => rfl }, fun _ => rfl⟩
  | succ k ih =>
    intro l a b
    choose e he using fun ξ : YoungDiagram => ih (l + 1) ξ b
    let tail : ∀ s : Window ν l (k + 1) a b, Window ν (l + 1) k (s.1 (l + 1)) b := fun s =>
      ⟨fun c => if c ≤ l then s.1 (l + 1) else s.1 c, fun c hc => by
          simp only
          split_ifs with h
          · rfl
          · rw [show c = l + 1 by omega],
        fun c hc => by
          simp only
          rw [if_neg (by omega)]
          exact s.2.2.1 c (by push_cast; omega),
        fun c => by
          simp only
          by_cases h : c + 1 ≤ l
          · rw [if_pos h, if_pos (by omega)]
            exact stepAt_rel_self ν c _
          · rw [if_neg h]
            by_cases h' : c ≤ l
            · rw [if_pos h', show c + 1 = l + 1 by omega]
              exact stepAt_rel_self ν c _
            · rw [if_neg h']
              exact s.2.2.2 c⟩
    let glue : ∀ ξ : {ξ // (stepAt ν l).Rel a ξ},
        Window ν (l + 1) k ξ.1 b → Window ν l (k + 1) a b := fun ξ s =>
      ⟨fun c => if c ≤ l then a else s.1 c, fun c hc => if_pos hc,
        fun c hc => by
          simp only
          rw [if_neg (by omega)]
          exact s.2.2.1 c (by push_cast at hc; omega),
        fun c => by
          simp only
          by_cases h : c + 1 ≤ l
          · rw [if_pos h, if_pos (by omega)]
            exact stepAt_rel_self ν c _
          · rw [if_neg h]
            by_cases h' : c ≤ l
            · rw [if_pos h', s.2.1 (c + 1) (by omega), show c = l by omega]
              exact ξ.2
            · rw [if_neg h']
              exact s.2.2.2 c⟩
    have hfirst : ∀ s : Window ν l (k + 1) a b, (stepAt ν l).Rel a (s.1 (l + 1)) := fun s => by
      have := s.2.2.2 l
      rwa [s.2.1 l le_rfl] at this
    let e₁ : Window ν l (k + 1) a b ≃ Σ ξ : {ξ // (stepAt ν l).Rel a ξ}, Window ν (l + 1) k ξ.1 b :=
      { toFun := fun s => ⟨⟨s.1 (l + 1), hfirst s⟩, tail s⟩
        invFun := fun p => glue p.1 p.2
        left_inv := fun s => Subtype.ext (funext fun c => by
          simp only [glue, tail]
          split_ifs with h
          · exact (s.2.1 c h).symm
          · rfl)
        right_inv := fun p => by
          obtain ⟨⟨ξ, hξ⟩, s⟩ := p
          have hs : s.1 (l + 1) = ξ := s.2.1 (l + 1) le_rfl
          have hg : (glue ⟨ξ, hξ⟩ s).1 (l + 1) = ξ := by simp [glue, hs]
          refine Sigma.ext (Subtype.ext hg) ?_
          refine (Subtype.heq_iff_coe_eq fun c => by simp only [hg]).2 (funext fun c => ?_)
          simp only [tail, glue]
          split_ifs with h1 h2
          · exact absurd h2 (by omega)
          · rw [hs, s.2.1 c (by omega)]
          · rfl }
    refine ⟨e₁.trans
      { toFun := fun p => ⟨p.1, e p.1.1 p.2⟩
        invFun := fun p => ⟨p.1, (e p.1.1).symm p.2⟩
        left_inv := fun p => by
          obtain ⟨ξ, p⟩ := p
          exact congrArg (Sigma.mk ξ) ((e ξ.1).symm_apply_apply p)
        right_inv := fun p => by
          obtain ⟨ξ, p⟩ := p
          exact congrArg (Sigma.mk ξ) ((e ξ.1).apply_symm_apply p) }, fun s => ?_⟩
    change (stepAt ν l).weight a (s.1 (l + 1)) +
      Path.weight _ _ _ (e (s.1 (l + 1)) (tail s)) = _
    rw [he, Finset.sum_range_succ', Nat.cast_zero, add_zero, s.2.1 l le_rfl, add_comm]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [tail]
    rw [if_neg (by omega), if_neg (by omega)]
    push_cast
    rw [show l + 1 + (i : ℤ) = l + ((i : ℤ) + 1) by ring]

/-- The stable chains of a window. -/
theorem exists_stableEquiv (ν a b : YoungDiagram) (N : ℕ) :
    ∃ e : {s : Slices ν a b // Stable N a b s.slice} ≃
        Path (windowWord ν (-(N : ℤ)) (2 * N)) a b,
      ∀ s, Path.weight _ _ _ (e s) = s.1.weight := by
  obtain ⟨e, he⟩ := exists_pathEquiv ν (2 * N) (-(N : ℤ)) a b
  let e₁ : {s : Slices ν a b // Stable N a b s.slice} ≃ Window ν (-(N : ℤ)) (2 * N) a b :=
    { toFun := fun s => ⟨s.1.slice, s.2.1, fun c hc => s.2.2 c (by push_cast at hc; omega),
        s.1.rel⟩
      invFun := fun s => ⟨⟨s.1, s.2.2.2,
          ⟨N, s.2.1, fun c hc => s.2.2.1 c (by push_cast; omega)⟩⟩,
        s.2.1, fun c hc => s.2.2.1 c (by push_cast; omega)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e₁.trans e, fun s => ?_⟩
  rw [Equiv.trans_apply, he, s.1.weight_eq s.2, windowWeight]
  refine Finset.sum_bij' (fun i _ => -(N : ℤ) + i) (fun c _ => (c + N).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
    omega
  · intro c hc
    simp only [Finset.mem_range, Finset.mem_Ico] at hc ⊢
    omega
  · intro i _
    simp
  · intro c hc
    simp only [Finset.mem_Ico] at hc
    omega
  · intro i _
    rfl

/-! ### The slices of a configuration -/

variable {l m n : YoungDiagram}

/-- The height at a point of a diagonal beyond its start. -/
def diagHeight (π : Configuration l m n) (c : ℤ) (i : ℕ) : ℕ :=
  π.height (start n c + i) ((start n c : ℤ) + i + c).toNat

/-- The point of a diagonal is outside the third leg. -/
theorem diag_notMem (n : YoungDiagram) (c : ℤ) (i : ℕ) :
    (start n c + i, ((start n c : ℤ) + i + c).toNat) ∉ n := by
  have h := start_add_nonneg n c
  rw [notMem_iff_start_le,
    show ((((start n c : ℤ) + i + c).toNat : ℕ) : ℤ) - (start n c + i : ℕ) = c by omega]
  omega

/-- The heights along a diagonal decrease. -/
theorem diagHeight_anti (π : Configuration l m n) (c : ℤ) (i : ℕ) :
    diagHeight π c (i + 1) ≤ diagHeight π c i :=
  π.height_anti (by omega) (by omega) (diag_notMem n c i)

/-- The heights along a diagonal vanish far out. -/
theorem exists_diagHeight_eq_zero (π : Configuration l m n) (c : ℤ) :
    ∃ L, ∀ i, L ≤ i → diagHeight π c i = 0 := by
  obtain ⟨K, hl, -, -, -, hx, -⟩ := π.exists_bound
  refine ⟨K + c.natAbs, fun i hi => ?_⟩
  rw [diagHeight, hx _ _ (by omega)]
  exact rowLen_eq_zero (by omega)

/-- The slice with number `c`. -/
def sliceOf (π : Configuration l m n) (c : ℤ) : YoungDiagram :=
  ofRowFun (diagHeight π c) (exists_diagHeight_eq_zero π c).choose (diagHeight_anti π c)

/-- The rows of a slice. -/
theorem rowLen_sliceOf (π : Configuration l m n) (c : ℤ) (i : ℕ) :
    (sliceOf π c).rowLen i = diagHeight π c i :=
  rowLen_ofRowFun _ _ _ (exists_diagHeight_eq_zero π c).choose_spec i

/-- The slices of a configuration are stable. -/
theorem stable_sliceOf (π : Configuration l m n) {K : ℕ} (hn : n.colLen 0 ≤ K)
    (hn' : n.rowLen 0 ≤ K) (hx : ∀ x y, K ≤ x → π.height x y = l.rowLen y)
    (hy : ∀ x y, K ≤ y → π.height x y = m.colLen x) :
    Stable K l m.transpose (sliceOf π) := by
  refine ⟨fun c hc => diagram_ext fun i => ?_, fun c hc => diagram_ext fun i => ?_⟩
  · have := start_left n (c := c) (by omega)
    rw [rowLen_sliceOf, diagHeight, hx _ _ (by omega)]
    congr 1
    omega
  · rw [rowLen_sliceOf, diagHeight, start_right n (c := c) (by omega), hy _ _ (by omega),
      rowLen_transpose, zero_add]

/-- The slices of a configuration interlace. -/
theorem rel_sliceOf (π : Configuration l m n) (c : ℤ) :
    (stepAt n c).Rel (sliceOf π c) (sliceOf π (c + 1)) := by
  have h1 := start_add_nonneg n c
  have h2 := start_add_nonneg n (c + 1)
  unfold stepAt
  rcases start_cases n c with ⟨hg, hs⟩ | ⟨hg, hs⟩
  · rw [if_pos hg]
    intro i
    simp only [rowLen_sliceOf, diagHeight]
    exact ⟨π.height_anti (by omega) (by omega) (diag_notMem n (c + 1) i),
      π.height_anti (by omega) (by omega) (diag_notMem n c i)⟩
  · rw [if_neg hg]
    intro i
    simp only [rowLen_sliceOf, diagHeight]
    exact ⟨π.height_anti (by omega) (by omega) (diag_notMem n c i),
      π.height_anti (by omega) (by omega) (diag_notMem n (c + 1) i)⟩

/-- The chain of slices of a configuration. -/
def toSlices (π : Configuration l m n) : Slices n l m.transpose where
  slice := sliceOf π
  rel := rel_sliceOf π
  stable := by
    obtain ⟨K, -, -, h1, h2, hx, hy⟩ := π.exists_bound
    exact ⟨K, stable_sliceOf π h1 h2 hx hy⟩

/-- The height function of a chain of slices. -/
def chainHeight (s : Slices n l m.transpose) (x y : ℕ) : ℕ :=
  (s.slice ((y : ℤ) - x)).rowLen (x - start n ((y : ℤ) - x))

/-- The heights of a chain decrease in the second coordinate. -/
theorem chainHeight_succ_right (s : Slices n l m.transpose) {x y : ℕ} (h : (x, y) ∉ n) :
    chainHeight s x (y + 1) ≤ chainHeight s x y := by
  have h0 := notMem_iff_start_le.1 h
  have hr := s.rel ((y : ℤ) - x)
  unfold chainHeight
  rw [show ((y + 1 : ℕ) : ℤ) - x = (y : ℤ) - x + 1 by push_cast; ring]
  unfold stepAt at hr
  rcases start_cases n ((y : ℤ) - x) with ⟨hg, hs⟩ | ⟨hg, hs⟩
  · rw [if_pos hg] at hr
    rw [show x - start n ((y : ℤ) - x + 1) = x - start n ((y : ℤ) - x) + 1 by omega]
    exact (hr _).2
  · rw [if_neg hg] at hr
    rw [show x - start n ((y : ℤ) - x + 1) = x - start n ((y : ℤ) - x) by omega]
    exact (hr _).1

/-- The heights of a chain decrease in the first coordinate. -/
theorem chainHeight_succ_left (s : Slices n l m.transpose) {x y : ℕ} (h : (x, y) ∉ n) :
    chainHeight s (x + 1) y ≤ chainHeight s x y := by
  have h0 := notMem_iff_start_le.1 h
  have hr := s.rel ((y : ℤ) - x - 1)
  rw [sub_add_cancel] at hr
  unfold chainHeight
  rw [show (y : ℤ) - (x + 1 : ℕ) = (y : ℤ) - x - 1 by push_cast; ring]
  unfold stepAt at hr
  have hc := start_cases n ((y : ℤ) - x - 1)
  rw [sub_add_cancel] at hc
  rcases hc with ⟨hg, hs⟩ | ⟨hg, hs⟩
  · rw [if_pos hg] at hr
    rw [show x + 1 - start n ((y : ℤ) - x - 1) = x - start n ((y : ℤ) - x) by omega]
    exact (hr _).1
  · rw [if_neg hg] at hr
    rw [show x + 1 - start n ((y : ℤ) - x - 1) = x - start n ((y : ℤ) - x) + 1 by omega]
    exact (hr _).2

/-- The heights of a chain decrease. -/
theorem chainHeight_anti (s : Slices n l m.transpose) {x y x' y' : ℕ} (hx : x ≤ x') (hy : y ≤ y')
    (h : (x, y) ∉ n) : chainHeight s x' y' ≤ chainHeight s x y := by
  have h1 : chainHeight s x' y ≤ chainHeight s x y := by
    induction x', hx using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      exact (chainHeight_succ_left s fun hm => h (n.up_left_mem hk le_rfl hm)).trans ih
  refine le_trans ?_ h1
  induction y', hy using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    exact (chainHeight_succ_right s fun hm => h (n.up_left_mem hx hk hm)).trans ih

/-- Beyond a bound the heights of a chain are those of the legs. -/
theorem exists_chain_bound (s : Slices n l m.transpose) :
    ∃ K : ℕ, n.colLen 0 ≤ K ∧ n.rowLen 0 ≤ K ∧
      (∀ x y, K ≤ x → chainHeight s x y = l.rowLen y) ∧
      ∀ x y, K ≤ y → chainHeight s x y = m.colLen x := by
  obtain ⟨N, hN⟩ := s.stable
  obtain ⟨R, hR⟩ : ∃ R, ∀ c : ℤ, c ∈ Finset.Icc (-(N : ℤ)) N → (s.slice c).colLen 0 ≤ R :=
    ⟨(Finset.Icc (-(N : ℤ)) N).sup fun c => (s.slice c).colLen 0,
      fun c hc => Finset.le_sup (f := fun c => (s.slice c).colLen 0) hc⟩
  set B := N + n.colLen 0 + n.rowLen 0 with hB
  have hstart : ∀ c : ℤ, -(B : ℤ) ≤ c → start n c ≤ 2 * B := fun c hc => by
    refine start_le_iff.2 ?_
    rw [rowLen_eq_zero (by omega : n.colLen 0 ≤ 2 * B)]
    omega
  refine ⟨3 * B + R + l.colLen 0 + m.rowLen 0, by omega, by omega, fun x y hx => ?_,
    fun x y hy => ?_⟩
  · set c : ℤ := (y : ℤ) - x with hc
    by_cases h1 : c ≤ -(B : ℤ)
    · have := start_left n (c := c) (by omega)
      rw [chainHeight, ← hc, hN.1 c (by omega)]
      congr 1
      omega
    · have hl0 : l.rowLen y = 0 := rowLen_eq_zero (by omega)
      have hst := hstart c (by omega)
      rw [chainHeight, ← hc, hl0]
      refine rowLen_eq_zero ?_
      by_cases h2 : c ≤ N
      · by_cases h3 : -(N : ℤ) ≤ c
        · have := hR c (Finset.mem_Icc.2 ⟨h3, h2⟩)
          omega
        · rw [hN.1 c (by omega)]
          omega
      · rw [hN.2 c (by omega), colLen_transpose]
        omega
  · set c : ℤ := (y : ℤ) - x with hc
    by_cases h1 : (B : ℤ) ≤ c
    · rw [chainHeight, ← hc, hN.2 c (by omega), start_right n (c := c) (by omega),
        rowLen_transpose]
      congr 1
    · have hm0 : m.colLen x = 0 := by
        rw [← rowLen_transpose]
        exact rowLen_eq_zero (by rw [colLen_transpose]; omega)
      have hst : start n c ≤ 2 * B ∨ (start n c : ℤ) = -c :=
        (le_or_gt (-(B : ℤ)) c).imp (hstart c) fun h => start_left n (by omega)
      rw [chainHeight, ← hc, hm0]
      refine rowLen_eq_zero ?_
      by_cases h2 : -(N : ℤ) ≤ c
      · by_cases h3 : c ≤ N
        · have := hR c (Finset.mem_Icc.2 ⟨h2, h3⟩)
          have := hstart c (by omega)
          omega
        · rw [hN.2 c (by omega), colLen_transpose]
          have := hstart c (by omega)
          omega
      · rw [hN.1 c (by omega)]
        omega

/-- The heights of a chain are at least those of the legs. -/
theorem le_chainHeight (s : Slices n l m.transpose) {x y : ℕ} (h : (x, y) ∉ n) :
    l.rowLen y ≤ chainHeight s x y ∧ m.colLen x ≤ chainHeight s x y := by
  obtain ⟨K, -, -, hx, hy⟩ := exists_chain_bound s
  exact ⟨(hx (max x K) y (le_max_right _ _)).symm.le.trans
      (chainHeight_anti s (le_max_left _ _) le_rfl h),
    (hy x (max y K) (le_max_right _ _)).symm.le.trans
      (chainHeight_anti s le_rfl (le_max_left _ _) h)⟩

/-- The configuration of a chain of slices. -/
def ofSlices (s : Slices n l m.transpose) : Configuration l m n where
  carrier := {p | (p.1, p.2.1) ∈ n ∨ p.2.2 < chainHeight s p.1 p.2.1}
  isLowerSet := by
    rintro ⟨x', y', z'⟩ ⟨x, y, z⟩ ⟨hx, hy, hz⟩ h
    by_cases hn : (x, y) ∈ n
    · exact Or.inl hn
    · refine Or.inr ?_
      rcases h with h | h
      · exact absurd (n.up_left_mem hx hy h) hn
      · exact lt_of_le_of_lt hz (h.trans_le (chainHeight_anti s hx hy hn))
  legs_subset := by
    rintro ⟨x, y, z⟩ ((h | h) | h)
    · by_cases hn : (x, y) ∈ n
      · exact Or.inl hn
      · exact Or.inr ((mem_iff_lt_rowLen.1 h).trans_le (le_chainHeight s hn).1)
    · by_cases hn : (x, y) ∈ n
      · exact Or.inl hn
      · exact Or.inr ((mem_iff_lt_colLen.1 h).trans_le (le_chainHeight s hn).2)
    · exact Or.inl h
  finite := by
    obtain ⟨K, -, -, hx, hy⟩ := exists_chain_bound s
    refine (((Finset.range K ×ˢ Finset.range K).sigma fun p =>
      Finset.range (chainHeight s p.1 p.2)).finite_toSet.image
        fun q => (q.1.1, q.1.2, q.2)).subset ?_
    rintro ⟨x, y, z⟩ ⟨hc, hleg⟩
    simp only [Set.mem_union, not_or] at hleg
    rcases hc with h | h
    · exact absurd h hleg.2
    refine ⟨⟨(x, y), z⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨?_, ?_⟩, h⟩
    · by_contra hge
      exact hleg.1.1 (mem_iff_lt_rowLen.2 ((hx x y (not_lt.1 hge)).symm ▸ h) : (y, z) ∈ l)
    · by_contra hge
      exact hleg.1.2 (mem_iff_lt_colLen.2 ((hy x y (not_lt.1 hge)).symm ▸ h) : (z, x) ∈ m)

/-- The heights of the configuration of a chain. -/
theorem height_ofSlices (s : Slices n l m.transpose) {x y : ℕ} (h : (x, y) ∉ n) :
    (ofSlices s).height x y = chainHeight s x y :=
  eq_of_forall_lt_iff fun z => by
    rw [← (ofSlices s).mem_carrier_iff h]
    exact ⟨fun hz => hz.resolve_left h, Or.inr⟩

/-- **Configurations are chains of slices.** -/
def slicesEquiv (l m n : YoungDiagram) : Configuration l m n ≃ Slices n l m.transpose where
  toFun := toSlices
  invFun := ofSlices
  left_inv π := Configuration.ext (Set.ext fun ⟨x, y, z⟩ => by
    by_cases h : (x, y) ∈ n
    · exact iff_of_true (Or.inl h) (π.mem_carrier_of_mem h)
    · have h0 := notMem_iff_start_le.1 h
      have hh : chainHeight (toSlices π) x y = π.height x y := by
        simp only [chainHeight, toSlices, rowLen_sliceOf, diagHeight]
        congr 1 <;> omega
      rw [π.mem_carrier_iff h, ← hh]
      exact ⟨fun hz => hz.resolve_left h, Or.inr⟩)
  right_inv s := Slices.ext (funext fun c => diagram_ext fun i => by
    have h0 := start_add_nonneg n c
    simp only [toSlices, rowLen_sliceOf, diagHeight]
    rw [height_ofSlices s (diag_notMem n c i), chainHeight,
      show ((((start n c : ℤ) + i + c).toNat : ℕ) : ℤ) - (start n c + i : ℕ) = c by omega,
      Nat.add_sub_cancel_left])

/-- Summation by parts over a symmetric window. -/
theorem two_mul_sum_Icc (f : ℤ → ℤ) : ∀ N : ℕ, 2 * ∑ c ∈ Finset.Icc (-(N : ℤ)) N, f c =
    (∑ c ∈ Finset.Ico (-(N : ℤ)) N, -(2 * c + 1) * (f (c + 1) - f c)) +
      (2 * N + 1) * (f (-(N : ℤ)) + f N)
  | 0 => by
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.Ico_self, Finset.sum_singleton,
      Finset.sum_empty]
    ring
  | N + 1 => by
    have h1 : Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N)) := by
      ext c
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2 : Finset.Ico (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert (N : ℤ) (Finset.Ico (-(N : ℤ)) N)) := by
      ext c
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [h1, h2, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have ih := two_mul_sum_Icc f N
    push_cast
    rw [show -((N : ℤ) + 1) + 1 = -(N : ℤ) by ring]
    linear_combination ih

/-- The number `∑ (2 i + 1) μ_i` of a diagram, rows numbered from zero. -/
def legShift (μ : YoungDiagram) : ℤ :=
  ∑ i ∈ Finset.range (μ.colLen 0), (2 * (i : ℤ) + 1) * μ.rowLen i

/-- **The volume by the slices.** -/
theorem two_mul_volume (π : Configuration l m n) :
    2 * π.volume = (toSlices π).weight - legShift l - legShift m.transpose := by
  classical
  obtain ⟨K, hl, hm, hn, hn', hx, hy⟩ := π.exists_bound
  have hst := stable_sliceOf π hn hn' hx hy
  have l0 : ∀ y, K ≤ y → l.rowLen y = 0 := fun y h => rowLen_eq_zero (hl.trans h)
  have m0 : ∀ x, K ≤ x → m.colLen x = 0 := fun x h => by
    rw [← rowLen_transpose]
    exact rowLen_eq_zero (by rw [colLen_transpose]; omega)
  have hV := π.volume_eq_sum (K := 3 * K) (by omega) (by omega) (by omega) (by omega)
    (fun x y h => hx x y (by omega)) fun x y h => hy x y (by omega)
  set box := Finset.range (3 * K) ×ˢ Finset.range (3 * K) with hbox
  have memBox : ∀ x y, (x, y) ∈ box ↔ x < 3 * K ∧ y < 3 * K := fun x y => by simp [hbox]
  set F := box.filter fun p => (p.2 : ℤ) - p.1 ∈ Finset.Icc (-(K : ℤ)) K with hF
  have hfar : ∀ p ∈ box, p ∉ F →
      (π.height p.1 p.2 : ℤ) - l.rowLen p.2 - m.colLen p.1 = 0 := by
    intro p hp hpF
    simp only [hF, Finset.mem_filter, hp, true_and, Finset.mem_Icc, not_and, not_le] at hpF
    rcases lt_or_ge ((p.2 : ℤ) - p.1) (-(K : ℤ)) with h | h
    · rw [hx _ _ (by omega), m0 _ (by omega)]
      simp
    · rw [hy _ _ (by have := hpF h; omega), l0 _ (by have := hpF h; omega)]
      simp
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hfar, ← hF, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib] at hV
  have hdiag : ∀ c ∈ Finset.Icc (-(K : ℤ)) K,
      ∑ p ∈ box with (p.2 : ℤ) - p.1 = c, (π.height p.1 p.2 : ℤ) =
        ((sliceOf π c).cells.card : ℤ) := by
    intro c hc
    simp only [Finset.mem_Icc] at hc
    have h0 := start_add_nonneg n c
    have hs : start n c ≤ 2 * K := by
      refine start_le_iff.2 ?_
      rw [rowLen_eq_zero (by omega : n.colLen 0 ≤ 2 * K)]
      omega
    set L := 3 * K - max (start n c) ((start n c : ℤ) + c).toNat with hL
    have hzero : ∀ i, L ≤ i → diagHeight π c i = 0 := by
      intro i hi
      rcases le_total 0 c with hc0 | hc0
      · rw [diagHeight, hy _ _ (by omega), m0 _ (by omega)]
      · rw [diagHeight, hx _ _ (by omega), l0 _ (by omega)]
    have hcol : (sliceOf π c).colLen 0 ≤ L := by
      by_contra hlt
      have h1 : 0 < (sliceOf π c).rowLen L :=
        mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 (not_le.1 hlt))
      rw [rowLen_sliceOf, hzero L le_rfl] at h1
      omega
    rw [card_eq_sum_range _ hcol, Nat.cast_sum]
    refine (Finset.sum_of_injOn (fun i => (start n c + i, ((start n c : ℤ) + i + c).toNat))
      ?_ ?_ ?_ ?_).symm
    · intro i _ j _ h
      have := (Prod.mk.injEq _ _ _ _).mp h
      omega
    · intro i hi
      simp only [Finset.coe_range, Set.mem_Iio] at hi
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, memBox]
      omega
    · rintro ⟨x, y⟩ hp hni
      simp only [Finset.mem_filter, memBox] at hp
      obtain ⟨⟨hx3, hy3⟩, hxy⟩ := hp
      have hmem : (x, y) ∈ n := by
        by_contra hno
        have h1 := notMem_iff_start_le.1 hno
        rw [hxy] at h1
        refine hni ⟨x - start n c, ?_, ?_⟩
        · simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · simp only [Prod.mk.injEq]
          omega
      exact_mod_cast (if_pos hmem : π.height x y = 0)
    · intro i _
      rw [rowLen_sliceOf]
      rfl
  have hfib : ∑ p ∈ F, (π.height p.1 p.2 : ℤ) =
      ∑ c ∈ Finset.Icc (-(K : ℤ)) K, ((sliceOf π c).cells.card : ℤ) := by
    rw [← Finset.sum_congr rfl hdiag, hF]
    exact (Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.2 : ℤ) - p.1)
      (fun p hp => (Finset.mem_filter.1 hp).2) _).symm.trans
      (Finset.sum_congr rfl fun c hc => Finset.sum_congr (Finset.ext fun p => by
        simp only [Finset.mem_filter]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, h.2 ▸ hc⟩, h.2⟩) fun _ _ => rfl)
  have hlam : ∑ p ∈ F, (l.rowLen p.2 : ℤ) =
      ∑ y ∈ Finset.range K, (((y : ℤ) + K + 1) * l.rowLen y) := by
    rw [hF, Finset.sum_filter, hbox, Finset.sum_product_right,
      ← Finset.sum_subset (Finset.range_subset_range.2 (by omega : K ≤ 3 * K))
        (fun y _ hy => by simp [l0 y (not_lt.1 fun h => hy (Finset.mem_range.2 h))])]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_range] at hy
    rw [← Finset.sum_filter]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul,
      show (Finset.range (3 * K)).filter (fun x : ℕ => (y : ℤ) - x ∈ Finset.Icc (-(K : ℤ)) K) =
        Finset.range (y + K + 1) by ext x; simp; omega, Finset.card_range]
    push_cast
    ring
  have hmu : ∑ p ∈ F, (m.colLen p.1 : ℤ) =
      ∑ x ∈ Finset.range K, (((x : ℤ) + K + 1) * m.colLen x) := by
    rw [hF, Finset.sum_filter, hbox, Finset.sum_product,
      ← Finset.sum_subset (Finset.range_subset_range.2 (by omega : K ≤ 3 * K))
        (fun x _ hx => by simp [m0 x (not_lt.1 fun h => hx (Finset.mem_range.2 h))])]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    rw [← Finset.sum_filter]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul,
      show (Finset.range (3 * K)).filter (fun y : ℕ => (y : ℤ) - x ∈ Finset.Icc (-(K : ℤ)) K) =
        Finset.range (x + K + 1) by ext y; simp; omega, Finset.card_range]
    push_cast
    ring
  have hshift : ∀ (μ : YoungDiagram), μ.colLen 0 ≤ K →
      legShift μ = ∑ i ∈ Finset.range K, (2 * (i : ℤ) + 1) * μ.rowLen i := fun μ hμ =>
    Finset.sum_subset (Finset.range_subset_range.2 hμ) fun i _ hi => by
      rw [rowLen_eq_zero (not_lt.1 fun h => hi (Finset.mem_range.2 h))]
      simp
  have hw : (toSlices π).weight = ∑ c ∈ Finset.Ico (-(K : ℤ)) K,
      -(2 * c + 1) * (((sliceOf π (c + 1)).cells.card : ℤ) - (sliceOf π c).cells.card) := by
    rw [(toSlices π).weight_eq (N := K) hst]
    exact Finset.sum_congr rfl fun c _ => weight_stepAt _ _ _ _
  have habel := two_mul_sum_Icc (fun c => ((sliceOf π c).cells.card : ℤ)) K
  rw [hst.1 _ le_rfl, hst.2 _ le_rfl, card_eq_sum_range l hl,
    card_eq_sum_range m.transpose (by rw [colLen_transpose]; omega : m.transpose.colLen 0 ≤ K)]
    at habel
  push_cast at habel
  rw [hV, hfib, hlam, hmu, hw, hshift l hl, hshift m.transpose (by rw [colLen_transpose]; omega),
    mul_sub, mul_sub, habel]
  simp only [rowLen_transpose, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [add_sub_assoc, sub_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  conv_rhs => rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end TopologicalVertex
