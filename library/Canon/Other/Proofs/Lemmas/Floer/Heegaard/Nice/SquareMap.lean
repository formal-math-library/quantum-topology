import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# The combinatorial map of a curve system whose regions are polygons

A dart is a crossing of an alpha and a beta circle together with one of its four quadrants. Four
involutions say which darts are joined along an edge and which are neighbours at their crossing.
The faces are the regions; the marked faces are the ones with base points.

Two operations on beta circles are given: a finger, pushed across a chain of alpha edges, and a
slide over the circle of which one side is a given orbit. `SquareMap.Step` is the relation of one
such operation, up to isomorphism.
-/

open Function

noncomputable section

namespace Canon.Floer.Heegaard

/-- Darts with the involutions `sA`, `sB` to the other end of the alpha and beta edge on the same
side, `fA`, `fB` across the alpha and beta axis at the same crossing, a parity flipped by all
four, and a set of marked faces. -/
structure SquareMap where
  /-- The darts. -/
  Dart : Type
  [finite : Finite Dart]
  /-- The other end of the alpha edge, on the same side. -/
  sA : Dart → Dart
  /-- The other end of the beta edge, on the same side. -/
  sB : Dart → Dart
  /-- The quadrant at the same crossing across the alpha axis. -/
  fA : Dart → Dart
  /-- The quadrant at the same crossing across the beta axis. -/
  fB : Dart → Dart
  /-- The parity of the quadrant. -/
  parity : Dart → Bool
  /-- The dart lies in a region with a base point. -/
  marked : Dart → Prop
  sA_sA : ∀ x, sA (sA x) = x
  sB_sB : ∀ x, sB (sB x) = x
  fA_fA : ∀ x, fA (fA x) = x
  fB_fB : ∀ x, fB (fB x) = x
  fA_fB : ∀ x, fA (fB x) = fB (fA x)
  sA_fA : ∀ x, sA (fA x) = fA (sA x)
  sB_fB : ∀ x, sB (fB x) = fB (sB x)
  parity_sA : ∀ x, parity (sA x) = !parity x
  parity_sB : ∀ x, parity (sB x) = !parity x
  parity_fA : ∀ x, parity (fA x) = !parity x
  parity_fB : ∀ x, parity (fB x) = !parity x
  sA_ne_fA : ∀ x, sA x ≠ fA x
  sB_ne_fB : ∀ x, sB x ≠ fB x
  fA_ne_fB : ∀ x, fA x ≠ fB x
  marked_sA : ∀ x, marked (sA x) ↔ marked x
  marked_sB : ∀ x, marked (sB x) ↔ marked x

namespace SquareMap

instance (M : SquareMap) : Finite M.Dart := M.finite

attribute [simp] sA_sA sB_sB fA_fA fB_fB parity_sA parity_sB parity_fA parity_fB marked_sA
  marked_sB

variable (M : SquareMap)

theorem sA_ne_self (x : M.Dart) : M.sA x ≠ x := fun h => by
  have := congrArg M.parity h
  simp at this

theorem sB_ne_self (x : M.Dart) : M.sB x ≠ x := fun h => by
  have := congrArg M.parity h
  simp at this

theorem ne_of_parity {x y : M.Dart} (h : M.parity x ≠ M.parity y) : x ≠ y :=
  fun e => h (e ▸ rfl)

theorem sA_injective : Injective M.sA := fun x y h => by simpa using congrArg M.sA h

theorem sB_injective : Injective M.sB := fun x y h => by simpa using congrArg M.sB h

theorem fA_injective : Injective M.fA := fun x y h => by simpa using congrArg M.fA h

/-! ### Faces -/

/-- Two darts are joined by an edge on the same side. -/
def FaceStep (x y : M.Dart) : Prop := y = M.sA x ∨ y = M.sB x

/-- Two darts lie in the same face. -/
def SameFace : M.Dart → M.Dart → Prop := Relation.ReflTransGen M.FaceStep

/-- The rotation of a face: along an alpha edge and then along a beta edge. -/
def rot (x : M.Dart) : M.Dart := M.sB (M.sA x)

/-- Half the number of darts of the face of `x`. -/
def half (x : M.Dart) : ℕ := minimalPeriod M.rot x

/-- The face of `x` is unmarked and has more than four darts. -/
def IsBad (x : M.Dart) : Prop := ¬ M.marked x ∧ 2 < M.half x

/-- The excess of a `2n`-gon over a square, `n - 2`. -/
def badness (x : M.Dart) : ℕ := M.half x - 2

/-- A face at distance `k` from the marked ones: `k` beta edges are to be crossed, without
crossing alpha edges. -/
inductive Reach : ℕ → M.Dart → Prop
  | marked {x} : M.marked x → Reach 0 x
  | face {k x y} : Reach k x → M.FaceStep x y → Reach k y
  | cross {k x} : Reach k x → Reach (k + 1) (M.fB x)

/-- Every dart is reached from a marked face without crossing alpha edges. -/
def IsCovered : Prop := ∀ x, ∃ k, M.Reach k x

/-- The number of beta edges between a face and the marked ones. -/
def dist (x : M.Dart) : ℕ := sInf {k | M.Reach k x}

/-- The side of a beta circle that contains the dart `e`. -/
def side (e : M.Dart) : Set M.Dart :=
  {x | Relation.ReflTransGen (fun x y => y = M.sB x ∨ y = M.fA x) e x}

/-- The parts off the beta circles are planar, in the form that is used: a set `z` of alpha edges
such that each face has none or two of them is the set of the edges between the two colours in
some colouring of the sides of the beta circles. In a face the edges are counted by their darts,
so two edges are four darts. -/
def IsPlanar : Prop :=
  ∀ z : Set M.Dart, (∀ x, M.sA x ∈ z ↔ x ∈ z) → (∀ x, M.fA x ∈ z ↔ x ∈ z) →
    (∀ x, {y | M.SameFace x y ∧ y ∈ z}.ncard = 0 ∨ {y | M.SameFace x y ∧ y ∈ z}.ncard = 4) →
    ∃ col : M.Dart → Bool, (∀ x, col (M.sB x) = col x) ∧ (∀ x, col (M.fA x) = col x) ∧
      ∀ x, x ∈ z ↔ col (M.sA x) ≠ col x

/-! ### Isomorphisms -/

/-- A bijection of the darts that respects the four involutions and the marking. -/
structure Iso (N : SquareMap) where
  /-- The bijection. -/
  toEquiv : M.Dart ≃ N.Dart
  map_sA : ∀ x, toEquiv (M.sA x) = N.sA (toEquiv x)
  map_sB : ∀ x, toEquiv (M.sB x) = N.sB (toEquiv x)
  map_fA : ∀ x, toEquiv (M.fA x) = N.fA (toEquiv x)
  map_fB : ∀ x, toEquiv (M.fB x) = N.fB (toEquiv x)
  map_marked : ∀ x, N.marked (toEquiv x) ↔ M.marked x

/-! ### Fingers

The beta edge `{t, sB t}` is pushed across the alpha edges `{a i, sA (a i)}` one after the other.
The new darts are `(i, second, far, inner)`: the finger crosses edge `i` at two points, `a i`
being next to the first; the far side of edge `i` is that of `fA (a i)`; inner is inside the
finger.
-/

/-- The conditions to push the beta edge of `t` across the edges of the `a i`. -/
structure CanPush {n : ℕ} (t : M.Dart) (a : Fin (n + 1) → M.Dart) : Prop where
  parity_eq : ∀ i, M.parity (a i) = !M.parity t
  separated : ∀ i j, i ≠ j → a j ≠ a i ∧ a j ≠ M.fA (M.sA (a i))
  not_marked : ¬ M.marked t
  not_marked_near : ∀ i, ¬ M.marked (a i)
  not_marked_far : ∀ i : Fin n, ¬ M.marked (M.fA (a i.castSucc))

section Push

variable {M} {n : ℕ} (t : M.Dart) (a : Fin (n + 1) → M.Dart)

/-- The darts of the map after pushing. -/
abbrev PushDart (_t : M.Dart) (_a : Fin (n + 1) → M.Dart) : Type :=
  M.Dart ⊕ Fin (n + 1) × Bool × Bool × Bool

/-- The four darts at the ends of the `i`-th crossed edge. -/
def alphaEnd : Fin (n + 1) × Bool × Bool → M.Dart
  | (i, false, false) => a i
  | (i, true, false) => M.sA (a i)
  | (i, false, true) => M.fA (a i)
  | (i, true, true) => M.fA (M.sA (a i))

/-- The four darts at the ends of the pushed edge, by end and by side. -/
def betaEnd : Bool × Bool → M.Dart
  | (false, false) => M.sB t
  | (true, false) => t
  | (false, true) => M.fB (M.sB t)
  | (true, true) => M.fB t

/-- The new `sA`. -/
def pushSA : PushDart t a → PushDart t a
  | .inl x => extend (alphaEnd a) (fun p => .inr (p.1, p.2.1, p.2.2, false))
      (fun x => .inl (M.sA x)) x
  | .inr (i, e, f, false) => .inl (alphaEnd a (i, e, f))
  | .inr (i, e, f, true) => .inr (i, !e, f, true)

/-- The new `sB`. -/
def pushSB : PushDart t a → PushDart t a
  | .inl x => extend (betaEnd t) (fun p => .inr (0, p.1, false, p.2)) (fun x => .inl (M.sB x)) x
  | .inr (i, e, false, k) =>
      Fin.cases (.inl (betaEnd t (e, k))) (fun j => .inr (j.castSucc, e, true, k)) i
  | .inr (i, e, true, k) =>
      Fin.lastCases (.inr (Fin.last n, !e, true, k)) (fun j => .inr (j.succ, e, false, k)) i

/-- The new marking. The strips of the finger have no base point. -/
def pushMarked : PushDart t a → Prop
  | .inl x => M.marked x
  | .inr (i, _, false, true) => i = 0 ∧ M.marked (M.fB t)
  | .inr (i, _, true, false) => M.marked (M.fA (a i))
  | .inr _ => False

theorem CanPush.alphaEnd_injective {t} {a : Fin (n + 1) → M.Dart} (h : M.CanPush t a) :
    Injective (alphaEnd a) := by
  have key : ∀ i j, (a i = a j → i = j) ∧ (a i = M.fA (M.sA (a j)) → False) := fun i j => by
    constructor
    · exact fun e => by_contra fun hij => (h.separated i j hij).1 e.symm
    · intro e
      by_cases hij : i = j
      · subst hij
        exact M.sA_ne_fA (a i) (by simpa using (congrArg M.fA e).symm)
      · exact (h.separated j i (Ne.symm hij)).2 e
  rintro ⟨i, e, f⟩ ⟨j, e', f'⟩ hij
  have hp := congrArg M.parity hij
  cases e <;> cases f <;> cases e' <;> cases f' <;> simp [alphaEnd, h.parity_eq] at hp hij ⊢
  all_goals first
    | exact (key i j).1 hij
    | exact (key i j).2 hij
    | exact (key j i).2 hij.symm
    | exact (key i j).1 (M.sA_injective hij)
    | exact (key i j).1 (M.fA_injective hij)
    | exact (key i j).1 (M.sA_injective (M.fA_injective hij))
    | exact (key i j).2 (by rw [← M.sA_fA]; exact M.sA_injective (by simpa using hij))
    | exact (key j i).2 (by rw [← M.sA_fA]; exact M.sA_injective (by simpa using hij.symm))

theorem betaEnd_injective : Injective (betaEnd t) := by
  rintro ⟨e, f⟩ ⟨e', f'⟩ h
  have hp := congrArg M.parity h
  cases e <;> cases f <;> cases e' <;> cases f' <;> simp [betaEnd] at hp h ⊢
  all_goals first
    | exact M.sB_ne_fB t (by simpa using congrArg M.fB h)
    | exact M.sB_ne_fB t (by simpa using (congrArg M.fB h).symm)
    | exact M.sB_ne_fB t h
    | exact M.sB_ne_fB t h.symm

end Push

/-- The map after pushing the beta edge of `t` across the edges of the `a i`. -/
def push {n : ℕ} (t : M.Dart) (a : Fin (n + 1) → M.Dart) (h : M.CanPush t a) : SquareMap where
  Dart := PushDart t a
  sA := pushSA t a
  sB := pushSB t a
  fA
    | .inl x => .inl (M.fA x)
    | .inr (i, e, f, k) => .inr (i, e, !f, k)
  fB
    | .inl x => .inl (M.fB x)
    | .inr (i, e, f, k) => .inr (i, e, f, !k)
  parity
    | .inl x => M.parity x
    | .inr (_, e, f, k) => xor (xor (xor (M.parity t) e) f) k
  marked := pushMarked t a
  sA_sA := by
    have hinj := h.alphaEnd_injective
    rintro (x | ⟨i, e, f, _ | _⟩)
    · by_cases hx : ∃ p, alphaEnd a p = x
      · obtain ⟨p, rfl⟩ := hx
        simp [pushSA, hinj.extend_apply]
      · have hx' : ¬ ∃ p, alphaEnd a p = M.sA x := by
          rintro ⟨⟨i, e, f⟩, hp⟩
          refine hx ⟨(i, !e, f), ?_⟩
          cases e <;> cases f <;> simp [alphaEnd] at hp ⊢ <;>
            (try simp [← M.sA_fA, M.sA_injective.eq_iff] at hp ⊢) <;>
            first | exact hp | simp [hp]
        simp [pushSA, extend_apply' _ _ _ hx, extend_apply' _ _ _ hx']
    · simp [pushSA, hinj.extend_apply]
    · simp [pushSA]
  sB_sB := by
    rintro (x | ⟨i, e, _ | _, k⟩)
    · by_cases hx : ∃ p, betaEnd t p = x
      · obtain ⟨p, rfl⟩ := hx
        simp [pushSB, (betaEnd_injective t).extend_apply]
      · have hx' : ¬ ∃ p, betaEnd t p = M.sB x := by
          rintro ⟨⟨e, k⟩, hp⟩
          refine hx ⟨(!e, k), ?_⟩
          cases e <;> cases k <;> simp [betaEnd] at hp ⊢ <;>
            (try simp [← M.sB_fB, M.sB_injective.eq_iff] at hp ⊢) <;>
            first | exact hp | simp [hp]
        simp [pushSB, extend_apply' _ _ _ hx, extend_apply' _ _ _ hx']
    · cases i using Fin.cases with
      | zero => simp [pushSB, (betaEnd_injective t).extend_apply]
      | succ j => simp [pushSB]
    · cases i using Fin.lastCases with
      | last => simp [pushSB]
      | cast j => simp [pushSB]
  fA_fA := by rintro (x | ⟨i, e, f, k⟩) <;> simp
  fB_fB := by rintro (x | ⟨i, e, f, k⟩) <;> simp
  fA_fB := by rintro (x | ⟨i, e, f, k⟩) <;> simp [M.fA_fB]
  sA_fA := by
    have hinj := h.alphaEnd_injective
    have he : ∀ i e f, M.fA (alphaEnd a (i, e, f)) = alphaEnd a (i, e, !f) := by
      intro i e f; cases e <;> cases f <;> simp [alphaEnd]
    rintro (x | ⟨i, e, f, _ | _⟩)
    · by_cases hx : ∃ p, alphaEnd a p = x
      · obtain ⟨⟨i, e, f⟩, rfl⟩ := hx
        simp [pushSA, he, hinj.extend_apply]
      · have hx' : ¬ ∃ p, alphaEnd a p = M.fA x := by
          rintro ⟨⟨i, e, f⟩, hp⟩
          exact hx ⟨(i, e, !f), by rw [← he, hp, M.fA_fA]⟩
        simp [pushSA, extend_apply' _ _ _ hx, extend_apply' _ _ _ hx', M.sA_fA]
    · simp [pushSA, he]
    · simp [pushSA]
  sB_fB := by
    have he : ∀ e k, M.fB (betaEnd t (e, k)) = betaEnd t (e, !k) := by
      intro e k; cases e <;> cases k <;> simp [betaEnd]
    rintro (x | ⟨i, e, _ | _, k⟩)
    · by_cases hx : ∃ p, betaEnd t p = x
      · obtain ⟨⟨e, k⟩, rfl⟩ := hx
        simp [pushSB, he, (betaEnd_injective t).extend_apply]
      · have hx' : ¬ ∃ p, betaEnd t p = M.fB x := by
          rintro ⟨⟨e, k⟩, hp⟩
          exact hx ⟨(e, !k), by rw [← he, hp, M.fB_fB]⟩
        simp [pushSB, extend_apply' _ _ _ hx, extend_apply' _ _ _ hx', M.sB_fB]
    · cases i using Fin.cases with
      | zero => simp [pushSB, he]
      | succ j => simp [pushSB]
    · cases i using Fin.lastCases with
      | last => simp [pushSB]
      | cast j => simp [pushSB]
  parity_sA := by
    rintro (x | ⟨i, e, f, _ | _⟩)
    · by_cases hx : ∃ p, alphaEnd a p = x
      · obtain ⟨⟨i, e, f⟩, rfl⟩ := hx
        simp only [pushSA, h.alphaEnd_injective.extend_apply]
        cases e <;> cases f <;> simp [alphaEnd, h.parity_eq]
      · simp [pushSA, extend_apply' _ _ _ hx]
    · cases e <;> cases f <;> simp [pushSA, alphaEnd, h.parity_eq]
    · cases e <;> cases f <;> simp [pushSA]
  parity_sB := by
    rintro (x | ⟨i, e, _ | _, k⟩)
    · by_cases hx : ∃ p, betaEnd t p = x
      · obtain ⟨⟨e, k⟩, rfl⟩ := hx
        simp only [pushSB, (betaEnd_injective t).extend_apply]
        cases e <;> cases k <;> simp [betaEnd]
      · simp [pushSB, extend_apply' _ _ _ hx]
    · cases i using Fin.cases with
      | zero => cases e <;> cases k <;> simp [pushSB, betaEnd]
      | succ j => cases e <;> cases k <;> simp [pushSB]
    · cases i using Fin.lastCases with
      | last => cases e <;> cases k <;> simp [pushSB]
      | cast j => cases e <;> cases k <;> simp [pushSB]
  parity_fA := by rintro (x | ⟨i, e, f, k⟩) <;> simp
  parity_fB := by rintro (x | ⟨i, e, f, k⟩) <;> simp
  sA_ne_fA := by
    rintro (x | ⟨i, e, f, _ | _⟩)
    · by_cases hx : ∃ p, alphaEnd a p = x
      · obtain ⟨p, rfl⟩ := hx
        simp [pushSA, h.alphaEnd_injective.extend_apply]
      · simp [pushSA, extend_apply' _ _ _ hx, M.sA_ne_fA]
    · simp [pushSA]
    · simp [pushSA]
  sB_ne_fB := by
    rintro (x | ⟨i, e, _ | _, k⟩)
    · by_cases hx : ∃ p, betaEnd t p = x
      · obtain ⟨p, rfl⟩ := hx
        simp [pushSB, (betaEnd_injective t).extend_apply]
      · simp [pushSB, extend_apply' _ _ _ hx, M.sB_ne_fB]
    · cases i using Fin.cases with
      | zero => simp [pushSB]
      | succ j => simp [pushSB]
    · cases i using Fin.lastCases with
      | last => simp [pushSB]
      | cast j => simp [pushSB]
  fA_ne_fB := by rintro (x | ⟨i, e, f, k⟩) <;> simp [M.fA_ne_fB]
  marked_sA := by
    rintro (x | ⟨i, e, f, _ | _⟩)
    · by_cases hx : ∃ p, alphaEnd a p = x
      · obtain ⟨⟨i, e, f⟩, rfl⟩ := hx
        simp only [pushSA, h.alphaEnd_injective.extend_apply]
        cases e <;> cases f <;>
          simp [pushMarked, alphaEnd, h.not_marked_near, ← M.sA_fA]
      · simp [pushSA, extend_apply' _ _ _ hx, pushMarked]
    · cases e <;> cases f <;> simp [pushSA, pushMarked, alphaEnd, h.not_marked_near, ← M.sA_fA]
    · cases e <;> cases f <;> simp [pushSA, pushMarked]
  marked_sB := by
    rintro (x | ⟨i, e, _ | _, k⟩)
    · by_cases hx : ∃ p, betaEnd t p = x
      · obtain ⟨⟨e, k⟩, rfl⟩ := hx
        simp only [pushSB, (betaEnd_injective t).extend_apply]
        cases e <;> cases k <;> simp [pushMarked, betaEnd, h.not_marked, ← M.sB_fB]
      · simp [pushSB, extend_apply' _ _ _ hx, pushMarked]
    · cases i using Fin.cases with
      | zero => cases e <;> cases k <;> simp [pushSB, pushMarked, betaEnd, h.not_marked, ← M.sB_fB]
      | succ j => cases k <;> simp [pushSB, pushMarked, h.not_marked_far, Fin.succ_ne_zero]
    · cases i using Fin.lastCases with
      | last => cases k <;> simp [pushSB, pushMarked]
      | cast j => cases k <;> simp [pushSB, pushMarked, h.not_marked_far, Fin.succ_ne_zero]

/-- The conditions of a single finger: the edge of `t` is pushed across that of `a`, both in one
unmarked face, which differs from the faces on the other sides of the two edges. -/
structure CanFinger (t a : M.Dart) : Prop where
  parity_eq : M.parity a = !M.parity t
  sameFace : M.SameFace t a
  not_marked : ¬ M.marked t
  ne_beyond_beta : ¬ M.SameFace t (M.fB t)
  ne_beyond_alpha : ¬ M.SameFace t (M.fA a)

variable {M} in
theorem SameFace.marked_iff {x y : M.Dart} (h : M.SameFace x y) : M.marked x ↔ M.marked y := by
  induction h with
  | refl => rfl
  | tail _ h ih => rcases h with rfl | rfl <;> simpa using ih

variable {M} in
theorem CanFinger.canPush {t a : M.Dart} (h : M.CanFinger t a) :
    M.CanPush t (fun _ : Fin 1 => a) where
  parity_eq _ := h.parity_eq
  separated i j hij := absurd (Fin.ext (by omega)) hij
  not_marked := h.not_marked
  not_marked_near _ := fun e => h.not_marked (h.sameFace.marked_iff.2 e)
  not_marked_far i := i.elim0

/-- The map after one finger. -/
def finger (t a : M.Dart) (h : M.CanFinger t a) : SquareMap := M.push t _ h.canPush

/-! ### Slides

The circle of `t` is banded, inside the face of `t` and `e`, to a parallel of the circle of `e`
on the side of `e`. A new dart `(x, inner)` lies next to the dart `x` of that side; inner is the
strip between the circle and its parallel.
-/

/-- The conditions to slide the edge of `t` over the circle with the side `M.side e`. -/
structure CanSlide (t e : M.Dart) : Prop where
  parity_eq : M.parity e = M.parity t
  sameFace : M.SameFace t e
  not_marked : ¬ M.marked t
  not_marked_side : ∀ x ∈ M.side e, ¬ M.marked x
  ne_beyond_beta : ¬ M.SameFace t (M.fB t)
  notMem_side : ∀ p, betaEnd t p ∉ M.side e

section Slide

variable {M} (t e : M.Dart)

theorem self_mem_side : e ∈ M.side e := Relation.ReflTransGen.refl

theorem sB_mem_side {x : M.Dart} : M.sB x ∈ M.side e ↔ x ∈ M.side e :=
  ⟨fun h => h.tail (Or.inl (M.sB_sB x).symm), fun h => h.tail (Or.inl rfl)⟩

theorem fA_mem_side {x : M.Dart} : M.fA x ∈ M.side e ↔ x ∈ M.side e :=
  ⟨fun h => h.tail (Or.inr (M.fA_fA x).symm), fun h => h.tail (Or.inr rfl)⟩

/-- The darts of the map after sliding. -/
abbrev SlideDart (_t e : M.Dart) : Type := M.Dart ⊕ M.side e × Bool

open scoped Classical in
/-- The new `sA`. -/
def slideSA : SlideDart t e → SlideDart t e
  | .inl x =>
      if h : x ∈ M.side e then .inr (⟨x, h⟩, true)
      else if h' : M.sA x ∈ M.side e then .inr (⟨M.sA x, h'⟩, false) else .inl (M.sA x)
  | .inr (x, true) => .inl x
  | .inr (x, false) =>
      if h : M.sA x ∈ M.side e then .inr (⟨M.sA x, h⟩, false) else .inl (M.sA x)

/-- The two ends of the edge of `e`, by end. -/
def slideEnd (b : Bool) : M.side e :=
  if b then ⟨M.sB e, (sB_mem_side e).2 (self_mem_side e)⟩ else ⟨e, self_mem_side e⟩

open scoped Classical in
/-- The new `sB`. -/
def slideSB : SlideDart t e → SlideDart t e
  | .inl x => extend (betaEnd t) (fun p => .inr (slideEnd e p.1, p.2)) (fun x => .inl (M.sB x)) x
  | .inr (x, k) =>
      if (x : M.Dart) = e then .inl (betaEnd t (false, k))
      else if (x : M.Dart) = M.sB e then .inl (betaEnd t (true, k))
      else .inr (⟨M.sB x, (sB_mem_side e).2 x.2⟩, k)

/-- The new marking. The strip along the circle has no base point, except where the band joins
it to the face beyond the edge of `t`. -/
def slideMarked : SlideDart t e → Prop
  | .inl x => ((x = e ∨ x = M.sB e) ∧ M.marked (M.fB t)) ∨ M.marked x
  | .inr (x, true) => ((x : M.Dart) = e ∨ (x : M.Dart) = M.sB e) ∧ M.marked (M.fB t)
  | .inr (_, false) => False

end Slide

/-- The map after sliding the edge of `t` over the circle with the side `M.side e`. -/
def slide (t e : M.Dart) (h : M.CanSlide t e) : SquareMap where
  Dart := SlideDart t e
  sA := slideSA t e
  sB := slideSB t e
  fA
    | .inl x => .inl (M.fA x)
    | .inr (x, k) => .inr (⟨M.fA x, (fA_mem_side e).2 x.2⟩, k)
  fB
    | .inl x => .inl (M.fB x)
    | .inr (x, k) => .inr (x, !k)
  parity
    | .inl x => M.parity x
    | .inr (x, k) => xor (M.parity x) k
  marked := slideMarked t e
  sA_sA := by
    rintro (x | ⟨⟨x, hx⟩, _ | _⟩)
    · by_cases hx : x ∈ M.side e
      · simp [slideSA, hx]
      · by_cases hx' : M.sA x ∈ M.side e
        · simp [slideSA, hx, hx']
        · simp [slideSA, hx, hx']
    · by_cases hx' : M.sA x ∈ M.side e <;> simp [slideSA, hx, hx']
    · simp [slideSA, hx]
  sB_sB := by
    rintro (x | ⟨⟨x, hx⟩, k⟩)
    · by_cases hx : ∃ p, betaEnd t p = x
      · obtain ⟨⟨b, k⟩, rfl⟩ := hx
        cases b <;>
          simp [slideSB, (betaEnd_injective t).extend_apply, slideEnd, M.sB_ne_self]
      · have hx' : ¬ ∃ p, betaEnd t p = M.sB x := by
          rintro ⟨⟨b, k⟩, hp⟩
          refine hx ⟨(!b, k), ?_⟩
          cases b <;> cases k <;> simp [betaEnd] at hp ⊢ <;>
            (try simp [← M.sB_fB, M.sB_injective.eq_iff] at hp ⊢) <;>
            first | exact hp | simp [hp]
        simp [slideSB, extend_apply' _ _ _ hx, extend_apply' _ _ _ hx']
    · by_cases h₁ : x = e
      · subst h₁
        simp [slideSB, (betaEnd_injective t).extend_apply, slideEnd]
      by_cases h₂ : x = M.sB e
      · subst h₂
        simp [slideSB, (betaEnd_injective t).extend_apply, slideEnd, M.sB_ne_self]
      · have h₃ : M.sB x ≠ e := fun hc => h₂ (by simp [← hc])
        have h₄ : M.sB x ≠ M.sB e := fun hc => h₁ (M.sB_injective hc)
        simp [slideSB, h₁, h₂, h₃, h₄]
  fA_fA := by rintro (x | ⟨x, k⟩) <;> simp
  fB_fB := by rintro (x | ⟨x, k⟩) <;> simp
  fA_fB := by rintro (x | ⟨x, k⟩) <;> simp [M.fA_fB]
  sA_fA := by
    rintro (x | ⟨⟨x, hx⟩, _ | _⟩)
    · by_cases hx : x ∈ M.side e <;> by_cases hx' : M.sA x ∈ M.side e <;>
        simp [slideSA, hx, hx', fA_mem_side, M.sA_fA]
    · by_cases hx' : M.sA x ∈ M.side e <;> simp [slideSA, hx', fA_mem_side, M.sA_fA]
    · simp [slideSA]
  sB_fB := by
    have he : ∀ b k, M.fB (betaEnd t (b, k)) = betaEnd t (b, !k) := by
      intro b k; cases b <;> cases k <;> simp [betaEnd]
    rintro (x | ⟨⟨x, hx⟩, k⟩)
    · by_cases hx : ∃ p, betaEnd t p = x
      · obtain ⟨⟨b, k⟩, rfl⟩ := hx
        simp [slideSB, he, (betaEnd_injective t).extend_apply]
      · have hx' : ¬ ∃ p, betaEnd t p = M.fB x := by
          rintro ⟨⟨b, k⟩, hp⟩
          exact hx ⟨(b, !k), by rw [← he, hp, M.fB_fB]⟩
        simp [slideSB, extend_apply' _ _ _ hx, extend_apply' _ _ _ hx', M.sB_fB]
    · by_cases h₁ : x = e
      · subst h₁
        simp [slideSB, he]
      by_cases h₂ : x = M.sB e
      · subst h₂
        simp [slideSB, he, M.sB_ne_self]
      · simp [slideSB, h₁, h₂]
  parity_sA := by
    rintro (x | ⟨⟨x, hx⟩, _ | _⟩)
    · by_cases hx : x ∈ M.side e <;> by_cases hx' : M.sA x ∈ M.side e <;> simp [slideSA, hx, hx']
    · by_cases hx' : M.sA x ∈ M.side e <;> simp [slideSA, hx']
    · simp [slideSA]
  parity_sB := by
    rintro (x | ⟨⟨x, hx⟩, k⟩)
    · by_cases hx : ∃ p, betaEnd t p = x
      · obtain ⟨⟨b, k⟩, rfl⟩ := hx
        simp only [slideSB]
        rw [(betaEnd_injective t).extend_apply]
        cases b <;> cases k <;> simp [slideEnd, betaEnd, h.parity_eq]
      · simp [slideSB, extend_apply' _ _ _ hx]
    · by_cases h₁ : x = e
      · subst h₁
        cases k <;> simp [slideSB, betaEnd, h.parity_eq]
      by_cases h₂ : x = M.sB e
      · subst h₂
        cases k <;> simp [slideSB, betaEnd, h.parity_eq, M.sB_ne_self]
      · simp [slideSB, h₁, h₂]
  parity_fA := by rintro (x | ⟨x, k⟩) <;> simp
  parity_fB := by rintro (x | ⟨x, k⟩) <;> simp
  sA_ne_fA := by
    rintro (x | ⟨⟨x, hx⟩, _ | _⟩)
    · by_cases hx : x ∈ M.side e <;> by_cases hx' : M.sA x ∈ M.side e <;>
        simp [slideSA, hx, hx', M.sA_ne_fA]
    · by_cases hx' : M.sA x ∈ M.side e <;> simp [slideSA, hx', M.sA_ne_fA]
    · simp [slideSA]
  sB_ne_fB := by
    rintro (x | ⟨⟨x, hx⟩, k⟩)
    · by_cases hx : ∃ p, betaEnd t p = x
      · obtain ⟨p, rfl⟩ := hx
        simp [slideSB, (betaEnd_injective t).extend_apply]
      · simp [slideSB, extend_apply' _ _ _ hx, M.sB_ne_fB]
    · by_cases h₁ : x = e <;> by_cases h₂ : x = M.sB e <;>
        simp [slideSB, h₁, h₂, M.sB_ne_self]
  fA_ne_fB := by rintro (x | ⟨x, k⟩) <;> simp [M.fA_ne_fB]
  marked_sA := by
    have hne : ∀ x, M.sA x ∈ M.side e → ¬ M.marked x := fun x hx hm =>
      h.not_marked_side _ hx ((M.marked_sA x).2 hm)
    rintro (x | ⟨⟨x, hx⟩, _ | _⟩)
    · by_cases hx : x ∈ M.side e
      · simp [slideSA, hx, slideMarked, h.not_marked_side _ hx]
      · have h₁ : x ≠ e := fun hc => hx (hc ▸ self_mem_side e)
        have h₂ : x ≠ M.sB e := fun hc => hx (hc ▸ (sB_mem_side e).2 (self_mem_side e))
        by_cases hx' : M.sA x ∈ M.side e
        · simp [slideSA, hx, hx', slideMarked, h₁, h₂, hne _ hx']
        · have h₃ : M.sA x ≠ e := fun hc => hx' (hc ▸ self_mem_side e)
          have h₄ : M.sA x ≠ M.sB e := fun hc => hx' (hc ▸ (sB_mem_side e).2 (self_mem_side e))
          simp [slideSA, hx, hx', slideMarked, h₁, h₂, h₃, h₄]
    · by_cases hx' : M.sA x ∈ M.side e
      · simp [slideSA, hx', slideMarked]
      · have h₃ : M.sA x ≠ e := fun hc => hx' (hc ▸ self_mem_side e)
        have h₄ : M.sA x ≠ M.sB e := fun hc => hx' (hc ▸ (sB_mem_side e).2 (self_mem_side e))
        simp [slideSA, hx', slideMarked, h₃, h₄, h.not_marked_side _ hx]
    · simp [slideSA, slideMarked, h.not_marked_side _ hx]
  marked_sB := by
    have hend : ∀ p x, x ∈ M.side e → betaEnd t p ≠ x := fun p x hx hc =>
      h.notMem_side p (hc ▸ hx)
    rintro (x | ⟨⟨x, hx⟩, k⟩)
    · by_cases hx : ∃ p, betaEnd t p = x
      · obtain ⟨⟨b, k⟩, rfl⟩ := hx
        have h₁ := hend (b, k) e (self_mem_side e)
        have h₂ := hend (b, k) (M.sB e) ((sB_mem_side e).2 (self_mem_side e))
        simp only [slideSB, (betaEnd_injective t).extend_apply]
        cases b <;> cases k <;>
          simp [slideMarked, slideEnd, betaEnd, h.not_marked, ← M.sB_fB] at h₁ h₂ ⊢ <;>
          simp [h₁, h₂]
      · simp [slideSB, extend_apply' _ _ _ hx, slideMarked, M.sB_injective.eq_iff]
        have h₃ : M.sB x = e ↔ x = M.sB e := ⟨fun hc => by simp [← hc], fun hc => by simp [hc]⟩
        simp [h₃, or_comm]
    · by_cases h₁ : x = e
      · subst h₁
        have h₃ := hend (false, k) x hx
        have h₄ := hend (false, k) (M.sB x) ((sB_mem_side x).2 hx)
        cases k <;> simp [slideSB, slideMarked, betaEnd, h.not_marked, ← M.sB_fB] at h₃ h₄ ⊢
        all_goals simp [h₃, h₄]
      by_cases h₂ : x = M.sB e
      · subst h₂
        have h₃ := hend (true, k) e (self_mem_side e)
        have h₄ := hend (true, k) (M.sB e) hx
        cases k <;>
          simp [slideSB, slideMarked, betaEnd, h.not_marked, M.sB_ne_self] at h₃ h₄ ⊢
        all_goals simp [h₃, h₄]
      · have h₃ : M.sB x ≠ e := fun hc => h₂ (by simp [← hc])
        have h₄ : M.sB x ≠ M.sB e := fun hc => h₁ (M.sB_injective hc)
        cases k <;> simp [slideSB, h₁, h₂, h₃, h₄, slideMarked]

/-- One finger or one slide, up to isomorphism. -/
def Step (N : SquareMap) : Prop :=
  (∃ (t a : M.Dart) (h : M.CanFinger t a), Nonempty ((M.finger t a h).Iso N)) ∨
    ∃ (t e : M.Dart) (h : M.CanSlide t e), Nonempty ((M.slide t e h).Iso N)

end SquareMap

end Canon.Floer.Heegaard

end
