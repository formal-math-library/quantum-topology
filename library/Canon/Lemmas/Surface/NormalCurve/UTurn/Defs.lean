/-
The U-turn move on a curve system of a triangulated surface: vocabulary.
-/
import Canon.Lemmas.Surface.NormalCurve

/-!
# The U-turn move: vocabulary

A closed curve of a triangulated surface which crosses the edges transversally may have a
*returning piece*: a piece inside a face which comes back to the side through which it entered.
The U-turn move pushes such a piece across the edge.  This file holds the vocabulary of the
move and the first facts about the two pieces next to a returning piece.

## Main definitions

* `Surface.IdealTriangulation.faceTrace lam g C`: the points of the triangle of the face `g`
  over the subset `C` of the surface.
* `Surface.IdealTriangulation.IsInnermostReturn lam γ i m t f a b y j`: the piece `j` of the cut
  structure of the curve `γ i` returns to its side, and no point of the curves lies on this side
  between its two ends.
* `Surface.IsUTurnData l c₁ t₁ t₂ c₂ P Q K`: the two strands of a U-turn near the side `l` of a
  triangle, and a set `K` which near the segment between their ends contains the strands only.

## Main statements

* `Surface.IdealTriangulation.IsCutStructure.far_eq`: the pieces before and after a returning
  piece lie in one face and end, respectively start, on one side of it, which is the other side
  of the edge.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

namespace IdealTriangulation

/-- The *trace* of a subset `C` of the surface in the triangle of the face `g`: the points of
the ideal triangle which the face map of `g` sends into `C`. -/
def faceTrace (lam : IdealTriangulation S F E) (g : F) (C : Set S) : Set (Fin 3 → ℝ) :=
  {x | ∃ h : x ∈ idealTriangle, lam.faceMap g ⟨x, h⟩ ∈ C}

/-- The piece `j` of the cut structure `m t f a b y` of the curve `γ i` of the family `γ` is an
*innermost returning piece*: it starts and ends on the same side `a j = b j` of its face, and no
point of the curves of the family lies on this side strictly between the two ends of the piece
(the position along the side `k` is the barycentric coordinate `x (k + 1)`). -/
structure IsInnermostReturn (lam : IdealTriangulation S F E) {n : ℕ} (γ : Fin n → ℝ → S)
    (i : Fin n) (m : ℕ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ)
    (j : ℤ) : Prop where
  cut : lam.IsCutStructure (γ i) m t f a b y
  side_eq : a j = b j
  notMem : ∀ x : idealTriangle, (x : Fin 3 → ℝ) (a j + 2) = 0 →
    min (y j (t j) (a j + 1)) (y j (t (j + 1)) (a j + 1)) < (x : Fin 3 → ℝ) (a j + 1) →
    (x : Fin 3 → ℝ) (a j + 1) < max (y j (t j) (a j + 1)) (y j (t (j + 1)) (a j + 1)) →
    lam.faceMap (f j) x ∉ ⋃ i', range (γ i')

end IdealTriangulation

/-- *The two strands of a U-turn* in a triangle, near its side `l` (the height above this side
is the barycentric coordinate `x (l + 2)`, the position along it is `x (l + 1)`): the path `P`
on `[c₁, t₁]` runs in the open triangle and ends on the side `l` at the time `t₁`, the path `Q`
on `[t₂, c₂]` starts on the side `l` at the time `t₂` and then runs in the open triangle; both
are smooth up to their ends and the height has a nonzero derivative at the end on the side; the
two paths are disjoint.  `K` is a set to be avoided, which contains no point of the open
triangle other than those of the two strands in a neighbourhood of the closed segment of the
side between `P t₁` and `Q t₂`: the points of height less than `η` whose position along the
side is within `η` of that segment. -/
structure IsUTurnData (l : Fin 3) (c₁ t₁ t₂ c₂ : ℝ) (P Q : ℝ → Fin 3 → ℝ)
    (K : Set (Fin 3 → ℝ)) : Prop where
  lt_left : c₁ < t₁
  lt : t₁ < t₂
  lt_right : t₂ < c₂
  contDiffOn_left : ContDiffOn ℝ ∞ P (Icc c₁ t₁)
  contDiffOn_right : ContDiffOn ℝ ∞ Q (Icc t₂ c₂)
  mem_left : ∀ s ∈ Icc c₁ t₁, P s ∈ idealTriangle
  mem_right : ∀ s ∈ Icc t₂ c₂, Q s ∈ idealTriangle
  pos_left : ∀ s ∈ Ico c₁ t₁, ∀ i, 0 < P s i
  pos_right : ∀ s ∈ Ioc t₂ c₂, ∀ i, 0 < Q s i
  left_zero : P t₁ (l + 2) = 0
  right_zero : Q t₂ (l + 2) = 0
  deriv_left : derivWithin (fun s => P s (l + 2)) (Icc c₁ t₁) t₁ ≠ 0
  deriv_right : derivWithin (fun s => Q s (l + 2)) (Icc t₂ c₂) t₂ ≠ 0
  ne : ∀ s ∈ Icc c₁ t₁, ∀ s' ∈ Icc t₂ c₂, P s ≠ Q s'
  free : ∃ η > 0, ∀ x ∈ K, (∀ i, 0 < x i) → x (l + 2) < η →
    min (P t₁ (l + 1)) (Q t₂ (l + 1)) - η < x (l + 1) →
    x (l + 1) < max (P t₁ (l + 1)) (Q t₂ (l + 1)) + η →
    x ∈ P '' Icc c₁ t₁ ∪ Q '' Icc t₂ c₂

namespace IdealTriangulation

variable {lam : IdealTriangulation S F E}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The pieces before and after a returning piece lie in the same face and end, respectively
start, on the same side of it; this side of this face is not the side of the returning piece,
it lies on the same edge, and there are at least two cut points in a period. -/
theorem IsCutStructure.far_eq {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
    {y : ℤ → ℝ → Fin 3 → ℝ} (hc : lam.IsCutStructure γ m t f a b y) {j : ℤ}
    (hj : a j = b j) :
    f (j + 1) = f (j - 1) ∧ a (j + 1) = b (j - 1) ∧ (f (j - 1), b (j - 1)) ≠ (f j, a j) ∧
      lam.side (f (j - 1)) (b (j - 1)) = lam.side (f j) (a j) ∧ t (j + 1) < t j + 1 := by
  have e1 : lam.side (f (j - 1)) (b (j - 1)) = lam.side (f j) (a j) := by
    have := hc.side_eq (j - 1)
    rwa [sub_add_cancel] at this
  have n1 : (f (j - 1), b (j - 1)) ≠ (f j, a j) := by
    have := hc.side_ne (j - 1)
    rwa [sub_add_cancel] at this
  have e2 : lam.side (f j) (a j) = lam.side (f (j + 1)) (a (j + 1)) := by
    rw [hj]
    exact hc.side_eq j
  have n2 : (f j, a j) ≠ (f (j + 1), a (j + 1)) := by
    rw [hj]
    exact hc.side_ne j
  have key : (f (j - 1), b (j - 1)) = (f (j + 1), a (j + 1)) := by
    rcases lam.side_le_two (f (j - 1), b (j - 1)) (f j, a j) (f (j + 1), a (j + 1)) e1 e2
      with h | h | h
    · exact absurd h n1
    · exact absurd h n2
    · exact h
  have hm : 2 ≤ m := by
    by_contra hlt
    have h1 : m = 1 := by have := hc.pos; omega
    have hf := hc.f_add j
    have ha := hc.a_add j
    rw [h1] at hf ha
    push_cast at hf ha
    exact n2 (by rw [hf, ha])
  refine ⟨(Prod.mk.inj key).1.symm, (Prod.mk.inj key).2.symm, n1, e1, ?_⟩
  have h2 : t (j + 1) < t (j + m) :=
    hc.strictMono (by have : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
                      omega)
  rwa [hc.t_add] at h2

end IdealTriangulation

end Surface
