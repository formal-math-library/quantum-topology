import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Rotation
import Canon.Other.Proofs.DiagramAlgebra.KLR.Reflection
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Homogeneity
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.GradedMaps
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.KLRStrands

/-!
# The KLR algebra acts on sequences of upward strands

A KLR diagram is a diagram of upward strands, and the KLR relations hold among these in the
categorified quantum group. This gives a degree preserving algebra map from `R(ν)` to the
2-morphisms between the upward sequences of weight `ν`.

## Main definitions

* `Canon.CategorifiedQuantumGroup.upwardKLR`: the algebra map.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam : X}
  {ν : I →₀ ℕ}

namespace CategorifiedQuantumGroup

open Generator SignedIndex TwoPresentation KLR
open GradedTwoQuiver hiding degree source target

/-- The upward strands of a colour sequence. -/
def upwardSequence (s : Seq ν) : SignedSequence I := s.1.map pos

variable (k R) in
/-- The dot in position `a` on upward strands with the colours `l`, zero if there is none. -/
def upwardDot (l : List I) (a : ℕ) : (quiver R).DiagramAlgebra k :=
  match l[a]? with
  | some i => (quiver R).slice k ((l.take a).map pos) (dot (pos i)) ((l.drop (a + 1)).map pos)
  | none => 0

variable (k R) in
/-- The crossing in positions `a`, `a + 1` on upward strands with the colours `l` at the bottom,
zero if there is none. -/
def upwardCrossing (l : List I) (a : ℕ) : (quiver R).DiagramAlgebra k :=
  match l[a]?, l[a + 1]? with
  | some i, some j =>
    (quiver R).slice k ((l.take a).map pos) (crossUp i j) ((l.drop (a + 2)).map pos)
  | _, _ => 0

lemma upwardDot_append (l₁ l₂ : List I) (i : I) {a : ℕ} (ha : a = l₁.length) :
    upwardDot k R (l₁ ++ i :: l₂) a =
      (quiver R).slice k (l₁.map pos) (dot (pos i)) (l₂.map pos) := by
  subst ha
  simp [upwardDot, List.drop_append, List.drop_eq_nil_of_le]

lemma upwardCrossing_append (l₁ l₂ : List I) (i j : I) {a : ℕ} (ha : a = l₁.length) :
    upwardCrossing k R (l₁ ++ i :: j :: l₂) a =
      (quiver R).slice k (l₁.map pos) (crossUp i j) (l₂.map pos) := by
  subst ha
  simp [upwardCrossing, List.drop_append, List.drop_eq_nil_of_le]

lemma upwardDot_of_le (l : List I) {a : ℕ} (h : l.length ≤ a) : upwardDot k R l a = 0 := by
  rw [upwardDot, List.getElem?_eq_none h]

lemma upwardCrossing_of_le (l : List I) {a : ℕ} (h : l.length ≤ a + 1) :
    upwardCrossing k R l a = 0 := by
  rw [upwardCrossing, List.getElem?_eq_none h]
  cases l[a]? <;> rfl

lemma upwardDot_mem (lam : X) (l : List I) (a : ℕ) :
    upwardDot k R l a ∈
      (quiver R).homogeneousDiagrams k lam (l.map pos) (l.map pos) (dotDegree D l a) := by
  rcases lt_or_ge a l.length with h | h
  · obtain ⟨l₁, i, l₂, rfl, ha⟩ := KLRStrands.exists_eq_append l h
    rw [upwardDot_append l₁ l₂ i ha]
    refine slice_mem_homogeneous _ _ _ (by simp [Generator.source]) (by simp [Generator.target]) ?_
    simp [Generator.degree, dotDegree, ha, SignedIndex.index]
  · rw [upwardDot_of_le l h]
    exact Submodule.zero_mem _

lemma upwardCrossing_mem (lam : X) (l : List I) (a : ℕ) :
    upwardCrossing k R l a ∈ (quiver R).homogeneousDiagrams k lam (l.map pos)
      ((swapAt l a).map pos) (crossingDegree D l a) := by
  rcases lt_or_ge (a + 1) l.length with h | h
  · obtain ⟨l₁, i, j, l₂, rfl, ha⟩ := KLRStrands.exists_eq_append_pair l h
    rw [upwardCrossing_append l₁ l₂ i j ha]
    subst ha
    rw [swapAt_append]
    refine slice_mem_homogeneous _ _ _ (by simp [Generator.source]) (by simp [Generator.target]) ?_
    simp [Generator.degree, crossingDegree]
  · rw [upwardCrossing_of_le l h]
    exact Submodule.zero_mem _

variable (R P) in
/-- The upward strands satisfy the KLR relations. -/
def upwardStrands : (presentation R P).KLRStrands P where
  letter := pos
  dot i := .dot (pos i)
  cross := .crossUp
  source_dot _ := rfl
  target_dot _ := rfl
  source_cross _ _ := rfl
  target_cross _ _ := rfl
  degree_dot _ _ := rfl
  degree_cross _ _ _ := rfl
  nilHeckeLeft x i := congr_of_localRelation (LocalRelation.nilHeckeLeft x i)
  nilHeckeRight x i := congr_of_localRelation (LocalRelation.nilHeckeRight x i)
  dotSlideLeft x _ _ h := congr_of_localRelation (LocalRelation.dotSlideLeft x h)
  dotSlideRight x _ _ h := congr_of_localRelation (LocalRelation.dotSlideRight x h)
  crossSquare x i j := congr_of_localRelation (LocalRelation.crossSquare x i j)
  braid x i j l h := congr_of_localRelation (LocalRelation.braid x i j l h)
  braidDifference x _ _ h := congr_of_localRelation (LocalRelation.braidDifference x h)

lemma strandDot_upwardStrands (l : List I) (a : ℕ) :
    (upwardStrands R P).strandDot l a = upwardDot k R l a := by
  unfold TwoPresentation.KLRStrands.strandDot upwardDot
  cases l[a]? <;> rfl

lemma strandCrossing_upwardStrands (l : List I) (a : ℕ) :
    (upwardStrands R P).strandCrossing l a = upwardCrossing k R l a := by
  unfold TwoPresentation.KLRStrands.strandCrossing upwardCrossing
  cases l[a]? <;> cases l[a + 1]? <;> rfl

section map

variable (R P lam ν)

/-- The 2-morphisms of all degrees between the upward sequences of weight `ν`. -/
abbrev UpwardRing :=
  open scoped Classical in (presentation R P).PathRing lam (upwardSequence (I := I) (ν := ν))

variable {R P lam ν}

/-- The class of a single combination of diagrams between two upward sequences. -/
def upwardHom (s t : Seq ν) (a : (quiver R).DiagramAlgebra k)
    (ha : a ∈ (quiver R).diagrams k (upwardSequence s) (upwardSequence t)) : UpwardRing R P lam ν :=
  open scoped Classical in PathRing.mk (PathRing.single s t a ha)

variable (R P lam) in
/-- The algebra map from `R(ν)` to the 2-morphisms between upward sequences: an idempotent goes to
the identity of its sequence, a dot to a dot and a crossing to a crossing. -/
def upwardKLR (ν : I →₀ ℕ) : KLRAlgebra P ν →ₐ[k] UpwardRing R P lam ν :=
  (upwardStrands R P).toPathRing lam ν

variable (R P lam)

lemma upwardKLR_e (s : Seq ν) :
    upwardKLR R P lam ν (e P s) = upwardHom s s 1 (one_mem_diagrams _) :=
  (upwardStrands R P).toPathRing_e lam s

lemma upwardKLR_x_mul_e (a : ℕ) (s : Seq ν) :
    upwardKLR R P lam ν (x P ν a * e P s) = upwardHom s s (upwardDot k R s.1 a)
      (homogeneousDiagrams_le _ _ _ _ (upwardDot_mem lam s.1 a)) := by
  refine ((upwardStrands R P).toPathRing_x_mul_e lam a s).trans ?_
  simp only [strandDot_upwardStrands]
  rfl

lemma upwardKLR_tau_mul_e (a : ℕ) (s : Seq ν) :
    upwardKLR R P lam ν (tau P ν a * e P s) = upwardHom (s.swap a) s
      (upwardCrossing k R (s.swap a).1 a) (by
        have := homogeneousDiagrams_le _ _ _ _ (upwardCrossing_mem (k := k) (R := R) lam
          (s.swap a).1 a)
        rwa [show swapAt (s.swap a).1 a = s.1 from swapAt_swapAt _ _] at this) := by
  refine ((upwardStrands R P).toPathRing_tau_mul_e lam a s).trans ?_
  simp only [strandCrossing_upwardStrands]
  rfl

open scoped Classical in
/-- The map preserves degrees. -/
theorem upwardKLR_mem_homogeneous {n : ℤ} {r : KLRAlgebra P ν} (hr : r ∈ degreePiece P ν n) :
    upwardKLR R P lam ν r ∈ PathRing.homogeneous (S := presentation R P) n :=
  (upwardStrands R P).toPathRing_mem_homogeneous lam hr

end map

end CategorifiedQuantumGroup

end Canon
