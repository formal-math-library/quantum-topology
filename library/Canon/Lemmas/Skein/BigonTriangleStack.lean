/-
Stacks of arcs across the bigon without a point of its right edge.
-/
import Canon.Lemmas.Skein.BigonTriangleFill
import Canon.Lemmas.Skein.EdgeWord

/-!
# Stacks of arcs in the model triangle

In the strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge, an arc across the
strip at the level `0` joins the left edge to the lower right edge, and an arc at the level `1`
joins the left edge to the upper right edge.  A *stack of arcs* consists of `N` such arcs, the
`k`-th at the constant height `k`: arcs at the same level lie one above the other.

## Main definitions

* `Skein.BigonTriangle.levelStack κ σ`: the stack of the arcs at the levels `κ k ∈ {0, 1}`, the
  `k`-th at the height `k`, with the states `σ k`.
* `Skein.BigonTriangle.stackTangle ηD μD ηU μU`: the stack of `n` lower arcs, at the heights
  `0, …, n - 1`, below `m` upper arcs, at the heights `n, …, n + m - 1`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- Arcs across the strip at any levels, the `k`-th at the constant height `k`, are ribbons of a
tangle of the bigon: arcs at the same level lie one above the other. -/
theorem isRibbonFamily_heights {N : ℕ} (y : Fin N → ℝ) :
    IsRibbonFamily (fun (_ : Fin N) t => t) (fun k _ => y k)
      (fun k _ => ((k : ℕ) : ℝ)) where
  contDiffOn_fst := fun _ => contDiffOn_id
  contDiffOn_snd := fun _ => contDiffOn_const
  contDiffOn_height := fun _ => contDiffOn_const
  mem_Icc := fun _ _ ht => ht
  boundary_iff := fun _ _ _ => Iff.rfl
  velocity := fun _ t _ => Or.inl ⟨1, one_ne_zero, hasDerivWithinAt_id t _⟩
  separated := by
    intro j j' t _ t' _ e1 _
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, e1⟩
    · exact Or.inr (lt_of_lt_of_le (by norm_num) (one_le_abs_sub hj))
  ends_separated := by
    intro j j' t _ t' _ e1
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, e1⟩
    · exact Or.inr (lt_of_lt_of_le (by norm_num) (one_le_abs_sub hj))

end Bigon

namespace BigonTriangle

variable {N : ℕ} {L : Type*}

/-- The two levels of the arcs of a stack are not the level of the removed point. -/
theorem level_ne_half (k : Fin 2) : (![0, 1] : Fin 2 → ℝ) k ≠ 1 / 2 := by
  fin_cases k <;> norm_num

/-- Arcs across the strip at the levels `0` and `1`, the `k`-th at the constant height `k`, are
ribbons of a tangle of the surface. -/
theorem isRibbonFamily_levelStack (κ : Fin N → Fin 2) :
    IsRibbonFamily (fun (_ : Fin N) t => t) (fun k _ => (![0, 1] : Fin 2 → ℝ) (κ k))
      (fun k _ => ((k : ℕ) : ℝ)) :=
  (Bigon.isRibbonFamily_heights fun k => (![0, 1] : Fin 2 → ℝ) (κ k)).triangle
    fun k _ _ _ => level_ne_half (κ k)

/-- **A stack of arcs.**  The stated tangle of `N` arcs across the strip, the `k`-th at the
level `0` (if `κ k = 0`) or `1` (if `κ k = 1`) and at the constant height `k`, with the label
`σ k false` on its left end and `σ k true` on its right end. -/
def levelStack (κ : Fin N → Fin 2) (σ : Fin N → Bool → L) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L :=
  ribbonTangle _ _ _ (isRibbonFamily_levelStack κ) σ

/-- The points of a stack of arcs. -/
theorem mem_levelStack_bands (κ : Fin N → Fin 2) (σ : Fin N → Bool → L) (q : surface × ℝ) :
    q ∈ (levelStack κ σ).1.1 ↔
      ∃ k, (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) (κ k) ∧
        |q.2 - ((k : ℕ) : ℝ)| ≤ 1 / 4 := by
  rw [levelStack, mem_ribbonTangle_bands]
  refine exists_congr fun k => ?_
  constructor
  · rintro ⟨t, -, -, e2, e3⟩
    exact ⟨e2, e3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨_, (q.1 : Icc (0 : ℝ) 1 × ℝ).1.2, rfl, h2, h3⟩

/-- The points of the ends of a stack of arcs with the label `l`. -/
theorem mem_levelStack_ends (κ : Fin N → Fin 2) (σ : Fin N → Bool → L) (l : L)
    (q : surface × ℝ) :
    q ∈ (levelStack κ σ).1.2 l ↔
      ∃ k, (σ k false = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) (κ k) ∧
          |q.2 - ((k : ℕ) : ℝ)| ≤ 1 / 4) ∨
        (σ k true = l ∧ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
          (q.1 : Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) (κ k) ∧
          |q.2 - ((k : ℕ) : ℝ)| ≤ 1 / 4) := by
  rw [levelStack, mem_ribbonTangle_ends]

/-- The levels of the arcs of a stack of `n` lower arcs below `m` upper arcs. -/
def stackLevel (n m : ℕ) : Fin (n + m) → Fin 2 :=
  Fin.append (fun _ : Fin n => 0) (fun _ : Fin m => 1)

/-- **The stack of upper arcs above lower arcs.**  The stated tangle of `n` lower arcs, at the
constant heights `0, …, n - 1`, and `m` upper arcs, at the constant heights `n, …, n + m - 1`.
The `j`-th lower arc has the state `ηD j` on the left edge and the state `μD j` on the lower
right edge; the `i`-th upper arc has the state `ηU i` on the left edge and the state `μU i` on
the upper right edge.  So the indices increase with the height on each of the three edges. -/
def stackTangle {n m : ℕ} (ηD μD : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ :=
  levelStack (stackLevel n m) (Bigon.endLabels (Fin.append ηD ηU) (Fin.append μD μU))

/-! ### A stack of arcs as a product of arcs -/

/-- A stack of no arcs is the empty tangle. -/
theorem levelStack_zero (κ : Fin 0 → Fin 2) (σ : Fin 0 → Bool → L) :
    levelStack κ σ = StatedTangle.empty _ _ L := by
  apply Subtype.ext
  apply Prod.ext
  · ext q
    rw [mem_levelStack_bands]
    exact ⟨fun ⟨k, _⟩ => k.elim0, fun h => h.elim⟩
  · funext l
    ext q
    rw [mem_levelStack_ends]
    exact ⟨fun ⟨k, _⟩ => k.elim0, fun h => h.elim⟩

/-- **The lowest arc of a stack.**  A stack of `N + 1` arcs is isotopic to the stack of its
`N` upper arcs, stacked above its lowest arc. -/
theorem isotopic_stack_levelStack (κ : Fin (N + 1) → Fin 2) (σ : Fin (N + 1) → Bool → L) :
    ((levelStack (fun k => κ k.succ) fun k => σ k.succ).stack
      (arcTangle (κ 0) (σ 0))).IsotopicB (levelStack κ σ) := by
  have hsub : ∀ (x : ℝ) (k : Fin N), x - 1 - ((k : ℕ) : ℝ) = x - ((k.succ : ℕ) : ℝ) := by
    intro x k
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  have hzero : ∀ x : ℝ, x - (((0 : Fin (N + 1)) : ℕ) : ℝ) = x := by
    intro x
    rw [Fin.val_zero, Nat.cast_zero, sub_zero]
  refine StatedTangle.isotopic_stack_of_le (fun p hp => ?_) (fun q hq => ?_)
    (Prod.ext (Set.ext fun q => ?_) (funext fun l => Set.ext fun q => ?_))
  · obtain ⟨k, -, hk⟩ := (mem_levelStack_bands _ _ p).1 hp
    have h1 := (abs_le.1 hk).1
    have h2 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · exact (abs_le.1 ((mem_arcTangle_bands _ _ q).1 hq).2).2
  · show q ∈ (levelStack κ σ).1.1 ↔ _
    rw [mem_levelStack_bands, mem_union, mem_image_add_one, Prod.map_id, image_id,
      mem_levelStack_bands, mem_arcTangle_bands]
    constructor
    · rintro ⟨k, hy, hq⟩
      induction k using Fin.cases with
      | zero => exact Or.inr ⟨hy, by rwa [hzero] at hq⟩
      | succ k => exact Or.inl ⟨k, hy, by rwa [hsub]⟩
    · rintro (⟨k, hy, hq⟩ | ⟨hy, hq⟩)
      · exact ⟨k.succ, hy, by rwa [hsub] at hq⟩
      · exact ⟨0, hy, by rwa [hzero]⟩
  · show q ∈ (levelStack κ σ).1.2 l ↔ _
    rw [mem_levelStack_ends, mem_union, mem_image_add_one, Prod.map_id, image_id,
      mem_levelStack_ends, mem_arcTangle_ends]
    constructor
    · rintro ⟨k, hk⟩
      induction k using Fin.cases with
      | zero =>
        rw [hzero] at hk
        exact Or.inr hk
      | succ k =>
        rw [← hsub] at hk
        exact Or.inl ⟨k, hk⟩
    · rintro (⟨k, hk⟩ | hk)
      · exact ⟨k.succ, by rwa [hsub] at hk⟩
      · exact ⟨0, by rwa [hzero]⟩

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- In the stated skein algebra, the class of a stack of `N + 1` arcs is the product of the
class of the stack of its `N` upper arcs and of the class of its lowest arc. -/
theorem mk_levelStack_succ (κ : Fin (N + 1) → Fin 2) (σ : Fin (N + 1) → Bool → ℤˣ) :
    StatedSkein.mk orientation R r (levelStack κ σ) =
      StatedSkein.mk orientation R r (levelStack (fun k => κ k.succ) fun k => σ k.succ) *
        StatedSkein.mk orientation R r (arcTangle (κ 0) (σ 0)) := by
  rw [StatedSkein.mk_mul_mk]
  exact (StatedSkein.mk_eq_of_isotopic (isotopic_stack_levelStack κ σ)).symm

/-- **A stack of arcs is the product of its arcs.**  In the stated skein algebra of the model
triangle, the class of a stack of arcs is the product of the classes of its arcs, the higher
arcs first. -/
theorem mk_levelStack (κ : Fin N → Fin 2) (σ : Fin N → Bool → ℤˣ) :
    StatedSkein.mk orientation R r (levelStack κ σ) =
      (List.ofFn fun k => StatedSkein.mk orientation R r (arcTangle (κ k) (σ k))).reverse.prod := by
  induction N with
  | zero =>
    rw [levelStack_zero, List.ofFn_zero, List.reverse_nil, List.prod_nil, StatedSkein.one_def]
  | succ N ih =>
    rw [mk_levelStack_succ, ih, List.ofFn_succ, List.reverse_cons, List.prod_append,
      List.prod_singleton]

/-! ### The states of a stack on the two right edges -/

/-- The right edge of the model triangle on which the arcs at the level `0` or `1` end: the
lower right edge for the level `0` and the upper right edge for the level `1`. -/
def rightEdge (i : Fin 2) : Set surface :=
  ![lowerEdge, upperEdge] i

/-- Each of the two right edges is a connected component of the boundary. -/
theorem rightEdge_boundaryComponent (i : Fin 2) : ∀ x ∈ rightEdge i,
    x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface ∧
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x = rightEdge i := by
  fin_cases i
  · exact lowerEdge_boundaryComponent
  · exact upperEdge_boundaryComponent

/-- The points of the two right edges have the first coordinate `1`. -/
theorem fst_eq_one_of_mem_rightEdge {i : Fin 2} {z : surface} (h : z ∈ rightEdge i) :
    ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := by
  fin_cases i
  · exact ((mem_lowerEdge_iff z).1 h).1
  · exact ((mem_upperEdge_iff z).1 h).1

/-- The point of the right edge of the strip at the level `0` or `1` lies on the right edge of
the arcs at this level, and not on the other one. -/
theorem mem_rightEdge_iff {z : surface} {k : Fin 2}
    (h1 : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1)
    (hk : (z : Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) k) (i : Fin 2) :
    z ∈ rightEdge i ↔ k = i := by
  have hl : z ∈ lowerEdge ↔ k = 0 := by
    rw [mem_lowerEdge_iff, hk]
    fin_cases k <;> norm_num [h1]
  have hu : z ∈ upperEdge ↔ k = 1 := by
    rw [mem_upperEdge_iff, hk]
    fin_cases k <;> norm_num [h1]
  fin_cases i
  · exact hl
  · exact hu

/-- An end of a stack of arcs lies over the right edge of the level `i` exactly when it is the
right end of an arc at the level `i`. -/
theorem isEdgeEnd_rightEdge_levelStack_iff (κ : Fin N → Fin 2) (i : Fin 2) (e : Fin N × Bool) :
    IsEdgeEnd (rightEdge i) (fun k => ribbonBand (fun t => t)
        (fun _ => (![0, 1] : Fin 2 → ℝ) (κ k)) fun _ => ((k : ℕ) : ℝ)) e ↔
      e.2 = true ∧ κ e.1 = i := by
  obtain ⟨k, b⟩ := e
  have hfam := isRibbonFamily_levelStack κ
  cases b
  · have hx : ((curve (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) (κ k)) 0 :
        Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 := hfam.curve_fst k (left_mem_Icc.2 zero_le_one)
    constructor
    · intro h
      have h' : ((curve (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) (κ k)) 0 :
          Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := fst_eq_one_of_mem_rightEdge h
      rw [hx] at h'
      exact absurd h' zero_ne_one
    · rintro ⟨h, -⟩
      exact absurd h Bool.false_ne_true
  · have hx : ((curve (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) (κ k)) 1 :
        Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := hfam.curve_fst k (right_mem_Icc.2 zero_le_one)
    have hy : (curve (fun t => t) (fun _ => (![0, 1] : Fin 2 → ℝ) (κ k)) 1 :
        Icc (0 : ℝ) 1 × ℝ).2 = (![0, 1] : Fin 2 → ℝ) (κ k) :=
      hfam.curve_snd k (right_mem_Icc.2 zero_le_one)
    exact (mem_rightEdge_iff hx hy i).trans ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

/-- The height of an end of the `k`-th arc of a stack is `k`. -/
theorem endHeight_levelStack (κ : Fin N → Fin 2) (e : Fin N × Bool) :
    endHeight (fun k => ribbonBand (fun t => t)
        (fun _ => (![0, 1] : Fin 2 → ℝ) (κ k)) fun _ => ((k : ℕ) : ℝ)) e = ((e.1 : ℕ) : ℝ) := by
  show ((e.1 : ℕ) : ℝ) + 1 / 4 * 0 = _
  ring

/-- **The ends of a stack on a right edge.**  If the arcs at the level `i` of a stack are the
arcs `g 0, …, g (p - 1)`, in increasing order, the ends of the stack over the right edge of the
level `i` are their right ends, in this order. -/
theorem edgeEndList_levelStack (κ : Fin N → Fin 2) (i : Fin 2) {p : ℕ} {g : Fin p → Fin N}
    (hg : StrictMono g) (hrange : ∀ k, κ k = i ↔ k ∈ Set.range g) :
    edgeEndList (rightEdge i) (fun k => ribbonBand (fun t => t)
        (fun _ => (![0, 1] : Fin 2 → ℝ) (κ k)) fun _ => ((k : ℕ) : ℝ)) =
      (List.finRange p).map fun j => (g j, true) := by
  refine (eq_edgeEndList (rightEdge_boundaryComponent i)
    ((isRibbonFamily_levelStack κ).isTangleParam fun i : Fin 0 => i.elim0) (fun e => ?_) ?_).symm
  · rw [isEdgeEnd_rightEdge_levelStack_iff, List.mem_map]
    constructor
    · rintro ⟨j, -, rfl⟩
      exact ⟨rfl, (hrange _).2 ⟨j, rfl⟩⟩
    · rintro ⟨hb, hk⟩
      obtain ⟨j, hj⟩ := (hrange _).1 hk
      exact ⟨j, List.mem_finRange _, Prod.ext hj hb.symm⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange p).imp fun {j j'} h => ?_
    rw [endHeight_levelStack, endHeight_levelStack]
    exact Nat.cast_lt.2 (Fin.lt_def.1 (hg h))

/-- **Relabelling a stack on a right edge.**  Let the arcs at the level `i` of a stack be the
arcs `g 0, …, g (p - 1)`, in increasing order.  Then the word of the states of the stack over
the right edge of the level `i` consists of the states of the right ends of these arcs, and
replacing it by the word `s` gives the stack of the same arcs in which the right end of the arc
`g j` has the state `s j` and the other ends keep their states. -/
theorem isRelabelAt_levelStack (κ : Fin N → Fin 2) (i : Fin 2) {p : ℕ} {g : Fin p → Fin N}
    (hg : StrictMono g) (hrange : ∀ k, κ k = i ↔ k ∈ Set.range g) (σ σ' : Fin N → Bool → ℤˣ)
    (s : Fin p → ℤˣ) (hfalse : ∀ k, σ' k false = σ k false) (hs : ∀ j, σ' (g j) true = s j)
    (hother : ∀ k, κ k ≠ i → σ' k true = σ k true) :
    StatedTangle.IsRelabelAt (rightEdge i) (levelStack κ σ) (levelStack κ σ')
      (List.ofFn fun j => σ (g j) true) (List.ofFn s) := by
  have hpar := (isRibbonFamily_levelStack κ).isTangleParam fun i : Fin 0 => i.elim0
  have hlist := edgeEndList_levelStack κ i hg hrange
  have hinj : Function.Injective fun j : Fin p => ((g j, true) : Fin N × Bool) :=
    fun j j' h => hg.injective (congrArg Prod.fst h)
  refine ⟨0, N, fun i => i.elim0, _, σ, hpar, rfl, ?_, ?_, ?_⟩
  · rw [edgeWord, hlist, List.map_map, List.ofFn_eq_map]
    rfl
  · rw [List.length_ofFn, List.length_ofFn]
  · have hrel : relabelAt (rightEdge i) (fun k => ribbonBand (fun t => t)
        (fun _ => (![0, 1] : Fin 2 → ℝ) (κ k)) fun _ => ((k : ℕ) : ℝ)) σ (List.ofFn s) = σ' := by
      funext k b
      by_cases he : IsEdgeEnd (rightEdge i) (fun k => ribbonBand (fun t => t)
          (fun _ => (![0, 1] : Fin 2 → ℝ) (κ k)) fun _ => ((k : ℕ) : ℝ)) (k, b)
      · obtain ⟨hb, hk⟩ := (isEdgeEnd_rightEdge_levelStack_iff κ i (k, b)).1 he
        obtain ⟨j, rfl⟩ := (hrange k).1 hk
        have hb' : b = true := hb
        subst hb'
        refine (relabelAt_of_isEdgeEnd σ _ (e := (g j, true)) he).trans ?_
        rw [hlist]
        change (List.ofFn s).getD (List.idxOf ((fun j : Fin p => ((g j, true) : Fin N × Bool)) j)
          (List.map (fun j => (g j, true)) (List.finRange p))) 1 = _
        rw [idxOf_map_of_injective hinj j (List.finRange p), List.idxOf_finRange,
          List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, hs]
      · refine (relabelAt_of_not_isEdgeEnd σ _ (e := (k, b)) he).trans ?_
        rw [isEdgeEnd_rightEdge_levelStack_iff] at he
        cases b
        · exact (hfalse k).symm
        · exact (hother k fun h => he ⟨rfl, h⟩).symm
    rw [hrel]
    rfl

section Stack

variable {n m : ℕ}

/-- The lower arcs of a stack of lower arcs below upper arcs are at the level `0`. -/
theorem stackLevel_castAdd (j : Fin n) : stackLevel n m (Fin.castAdd m j) = 0 :=
  Fin.append_left _ _ j

/-- The upper arcs of a stack of lower arcs below upper arcs are at the level `1`. -/
theorem stackLevel_natAdd (i : Fin m) : stackLevel n m (Fin.natAdd n i) = 1 :=
  Fin.append_right _ _ i

/-- **The states of a stack on the upper right edge.**  The word of the states of the stack of
upper arcs above lower arcs over the upper right edge, read upwards, consists of the states
`μU` of the upper arcs, and replacing it by `s` gives the stack with the states `s` there. -/
theorem isRelabelAt_upperEdge_stackTangle (ηD μD : Fin n → ℤˣ) (ηU μU s : Fin m → ℤˣ) :
    StatedTangle.IsRelabelAt upperEdge (stackTangle ηD μD ηU μU) (stackTangle ηD μD ηU s)
      (List.ofFn μU) (List.ofFn s) := by
  have h := isRelabelAt_levelStack (stackLevel n m) 1 (g := Fin.natAdd n)
    (Fin.strictMono_natAdd n) (fun k => ?_)
    (Bigon.endLabels (Fin.append ηD ηU) (Fin.append μD μU))
    (Bigon.endLabels (Fin.append ηD ηU) (Fin.append μD s)) s (fun _ => rfl)
    (fun j => Fin.append_right _ _ j) (fun k hk => ?_)
  · have e : (fun j : Fin m => Bigon.endLabels (Fin.append ηD ηU) (Fin.append μD μU)
        (Fin.natAdd n j) true) = μU := funext fun j => Fin.append_right _ _ j
    rwa [e] at h
  · induction k using Fin.addCases with
    | left j =>
      rw [stackLevel_castAdd]
      exact ⟨fun h => absurd h (by decide), fun ⟨i, hi⟩ => by
        have := congrArg Fin.val hi
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega⟩
    | right i => exact ⟨fun _ => ⟨i, rfl⟩, fun _ => stackLevel_natAdd i⟩
  · induction k using Fin.addCases with
    | left j =>
      show Fin.append μD s (Fin.castAdd m j) = Fin.append μD μU (Fin.castAdd m j)
      rw [Fin.append_left, Fin.append_left]
    | right i => exact absurd (stackLevel_natAdd i) hk

/-- **The states of a stack on the lower right edge.**  The word of the states of the stack of
upper arcs above lower arcs over the lower right edge, read upwards, consists of the states
`μD` of the lower arcs, and replacing it by `s` gives the stack with the states `s` there. -/
theorem isRelabelAt_lowerEdge_stackTangle (ηD μD s : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ) :
    StatedTangle.IsRelabelAt lowerEdge (stackTangle ηD μD ηU μU) (stackTangle ηD s ηU μU)
      (List.ofFn μD) (List.ofFn s) := by
  have h := isRelabelAt_levelStack (stackLevel n m) 0 (g := Fin.castAdd m)
    (Fin.strictMono_castAdd m) (fun k => ?_)
    (Bigon.endLabels (Fin.append ηD ηU) (Fin.append μD μU))
    (Bigon.endLabels (Fin.append ηD ηU) (Fin.append s μU)) s (fun _ => rfl)
    (fun j => Fin.append_left _ _ j) (fun k hk => ?_)
  · have e : (fun j : Fin n => Bigon.endLabels (Fin.append ηD ηU) (Fin.append μD μU)
        (Fin.castAdd m j) true) = μD := funext fun j => Fin.append_left _ _ j
    rwa [e] at h
  · induction k using Fin.addCases with
    | left j => exact ⟨fun _ => ⟨j, rfl⟩, fun _ => stackLevel_castAdd j⟩
    | right i =>
      rw [stackLevel_natAdd]
      exact ⟨fun h => absurd h (by decide), fun ⟨j, hj⟩ => by
        have := congrArg Fin.val hj
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega⟩
  · induction k using Fin.addCases with
    | left j => exact absurd (stackLevel_castAdd j) hk
    | right i =>
      show Fin.append s μU (Fin.natAdd n i) = Fin.append μD μU (Fin.natAdd n i)
      rw [Fin.append_right, Fin.append_right]

end Stack

end BigonTriangle

end Skein
