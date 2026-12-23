/-
The pieces of the standard one-manifolds of words.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.Basic
import Canon.Bordism.OpenClosed.Curve
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The pieces of the one-manifold of a word

The standard one-manifold of a word in circles and intervals is cut into its letters.  Against
the orientation the pieces are the same, read backwards.

## Main definitions

* `OpenClosedTFT.CurvePieces.sum`, `OpenClosedTFT.CurvePieces.reverse`.
* `OpenClosedTFT.Circles l`, `OpenClosedTFT.Intervals l`: the places of the two letters in `l`.
* `OpenClosedTFT.CurvePieces.ofSeq l`: the pieces of `CompactOrientedCurve.ofSeq l`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT

/-- The reflection of the circle over the half line. -/
def circleFlip :
    Manifold.OverHalfSpace 1 Circle ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Manifold.OverHalfSpace 1 Circle :=
  (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.trans
    (({ toEquiv := _root_.Equiv.inv Circle
        contMDiff_toFun := contMDiff_id.inv
        contMDiff_invFun := contMDiff_id.inv } : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle).trans
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞))

/-- The reflection of the circle is an involution. -/
theorem circleFlip_circleFlip (z : Manifold.OverHalfSpace 1 Circle) :
    circleFlip (circleFlip z) = z :=
  inv_inv (show Circle from z)

/-- The reflection of the circle reverses its orientation. -/
theorem reverses_circleFlip :
    (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation).Reverses
      (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation) circleFlip := by
  have hinv : MDifferentiable (𝓡 1) (𝓡 1) fun z : Circle => z⁻¹ :=
    (contMDiff_id (n := ∞)).inv.mdifferentiable (by simp)
  have h1 : Surface.circleOrientation.Reverses
      (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation)
      (fun z : Circle => Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ z⁻¹) :=
    (Manifold.ModelChange.reverses_equiv_comp_iff _ _ hinv).2
      Surface.reverses_circleOrientation_inv
  refine (Manifold.ModelChange.preserves_comp_equiv_symm_iff _ _ ?_).2 h1
  exact ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).mdifferentiable (by simp)).comp hinv

namespace CurvePieces

variable {X X' : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 1) X]
  [IsManifold (𝓡∂ 1) ∞ X] [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 1) X']
  [IsManifold (𝓡∂ 1) ∞ X'] {o : Manifold.Orientation (𝓡∂ 1) X}
  {o' : Manifold.Orientation (𝓡∂ 1) X'} {γ γ' α α' : Type}

/-- The pieces of a disjoint union. -/
def sum (P : CurvePieces o γ α) (Q : CurvePieces o' γ' α') :
    CurvePieces (o.sum o') (γ ⊕ γ') (α ⊕ α') where
  circle := Sum.elim (fun c => Sum.inl ∘ P.circle c) fun c => Sum.inr ∘ Q.circle c
  interval := Sum.elim (fun a => Sum.inl ∘ P.interval a) fun a => Sum.inr ∘ Q.interval a
  isLocalDiffeomorph_circle := by
    rintro (c | c)
    · exact fun z => (P.isLocalDiffeomorph_circle c z).comp _ _ (isLocalDiffeomorphAt_inl _)
    · exact fun z => (Q.isLocalDiffeomorph_circle c z).comp _ _ (isLocalDiffeomorphAt_inr _)
  isLocalDiffeomorph_interval := by
    rintro (a | a)
    · exact fun z => (P.isLocalDiffeomorph_interval a z).comp _ _ (isLocalDiffeomorphAt_inl _)
    · exact fun z => (Q.isLocalDiffeomorph_interval a z).comp _ _ (isLocalDiffeomorphAt_inr _)
  injective_circle := by
    rintro (c | c)
    · exact Sum.inl_injective.comp (P.injective_circle c)
    · exact Sum.inr_injective.comp (Q.injective_circle c)
  injective_interval := by
    rintro (a | a)
    · exact Sum.inl_injective.comp (P.injective_interval a)
    · exact Sum.inr_injective.comp (Q.injective_interval a)
  preserves_circle := by
    rintro (c | c)
    · exact (Manifold.Orientation.preserves_inl o o').comp (P.preserves_circle c)
        (ContMDiff.inl.mdifferentiable one_ne_zero)
        ((P.isLocalDiffeomorph_circle c).mdifferentiable (by simp))
    · exact (Manifold.Orientation.preserves_inr o o').comp (Q.preserves_circle c)
        (ContMDiff.inr.mdifferentiable one_ne_zero)
        ((Q.isLocalDiffeomorph_circle c).mdifferentiable (by simp))
  preserves_interval := by
    rintro (a | a)
    · exact (Manifold.Orientation.preserves_inl o o').comp (P.preserves_interval a)
        (ContMDiff.inl.mdifferentiable one_ne_zero)
        ((P.isLocalDiffeomorph_interval a).mdifferentiable (by simp))
    · exact (Manifold.Orientation.preserves_inr o o').comp (Q.preserves_interval a)
        (ContMDiff.inr.mdifferentiable one_ne_zero)
        ((Q.isLocalDiffeomorph_interval a).mdifferentiable (by simp))
  disjoint_circle := by
    rintro (c | c) (c' | c') h
    · exact disjoint_range_inl (P.disjoint_circle fun e => h (congrArg _ e))
    · exact disjoint_range_inl_inr _ _
    · exact (disjoint_range_inl_inr _ _).symm
    · exact disjoint_range_inr (Q.disjoint_circle fun e => h (congrArg _ e))
  disjoint_interval := by
    rintro (a | a) (a' | a') h
    · exact disjoint_range_inl (P.disjoint_interval fun e => h (congrArg _ e))
    · exact disjoint_range_inl_inr _ _
    · exact (disjoint_range_inl_inr _ _).symm
    · exact disjoint_range_inr (Q.disjoint_interval fun e => h (congrArg _ e))
  disjoint_circle_interval := by
    rintro (c | c) (a | a)
    · exact disjoint_range_inl (P.disjoint_circle_interval c a)
    · exact disjoint_range_inl_inr _ _
    · exact (disjoint_range_inl_inr _ _).symm
    · exact disjoint_range_inr (Q.disjoint_circle_interval c a)
  cover := by
    rintro (x | x)
    · rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, z, rfl⟩
      · exact Or.inl ⟨Sum.inl c, z, rfl⟩
      · exact Or.inr ⟨Sum.inl a, z, rfl⟩
    · rcases Q.cover x with ⟨c, z, rfl⟩ | ⟨a, z, rfl⟩
      · exact Or.inl ⟨Sum.inr c, z, rfl⟩
      · exact Or.inr ⟨Sum.inr a, z, rfl⟩
where
  /-- Disjoint ranges stay disjoint in the left summand. -/
  disjoint_range_inl {A B : Type} {f : A → X} {g : B → X} (h : Disjoint (range f) (range g)) :
      Disjoint (range (Sum.inl ∘ f : A → X ⊕ X')) (range (Sum.inl ∘ g)) := by
    rw [range_comp, range_comp]
    exact (disjoint_image_iff Sum.inl_injective).2 h
  /-- Disjoint ranges stay disjoint in the right summand. -/
  disjoint_range_inr {A B : Type} {f : A → X'} {g : B → X'} (h : Disjoint (range f) (range g)) :
      Disjoint (range (Sum.inr ∘ f : A → X ⊕ X')) (range (Sum.inr ∘ g)) := by
    rw [range_comp, range_comp]
    exact (disjoint_image_iff Sum.inr_injective).2 h
  /-- Ranges in different summands are disjoint. -/
  disjoint_range_inl_inr {A B : Type} (f : A → X) (g : B → X') :
      Disjoint (range (Sum.inl ∘ f)) (range (Sum.inr ∘ g)) :=
    isCompl_range_inl_range_inr.disjoint.mono (range_comp_subset_range _ _)
      (range_comp_subset_range _ _)

/-- The same pieces read backwards, for the opposite orientation. -/
def reverse (P : CurvePieces o γ α) : CurvePieces (-o) γ α where
  circle c := P.circle c ∘ circleFlip
  interval a := P.interval a ∘ BordismB.intervalFlip
  isLocalDiffeomorph_circle c z :=
    (circleFlip.isLocalDiffeomorph z).comp _ _ (P.isLocalDiffeomorph_circle c _)
  isLocalDiffeomorph_interval a z :=
    (BordismB.intervalFlip.isLocalDiffeomorph z).comp _ _ (P.isLocalDiffeomorph_interval a _)
  injective_circle c := (P.injective_circle c).comp circleFlip.injective
  injective_interval a := (P.injective_interval a).comp BordismB.intervalFlip.injective
  preserves_circle c := (Manifold.Orientation.preserves_neg_neg_iff.2 (P.preserves_circle c)).comp
    reverses_circleFlip ((P.isLocalDiffeomorph_circle c).mdifferentiable (by simp))
    (circleFlip.mdifferentiable (by simp))
  preserves_interval a :=
    (Manifold.Orientation.preserves_neg_neg_iff.2 (P.preserves_interval a)).comp
      BordismB.reverses_intervalFlip ((P.isLocalDiffeomorph_interval a).mdifferentiable (by simp))
      (BordismB.intervalFlip.mdifferentiable (by simp))
  disjoint_circle c c' h :=
    (P.disjoint_circle h).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  disjoint_interval a a' h :=
    (P.disjoint_interval h).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  disjoint_circle_interval c a :=
    (P.disjoint_circle_interval c a).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  cover x := by
    rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, z, rfl⟩
    · obtain ⟨w, rfl⟩ := circleFlip.surjective z
      exact Or.inl ⟨c, w, rfl⟩
    · obtain ⟨w, rfl⟩ := BordismB.intervalFlip.surjective z
      exact Or.inr ⟨a, w, rfl⟩

/-- The empty one-manifold has no pieces. -/
def ofIsEmpty [IsEmpty X] [IsEmpty γ] [IsEmpty α] : CurvePieces o γ α where
  circle := isEmptyElim
  interval := isEmptyElim
  isLocalDiffeomorph_circle := isEmptyElim
  isLocalDiffeomorph_interval := isEmptyElim
  injective_circle := isEmptyElim
  injective_interval := isEmptyElim
  preserves_circle := isEmptyElim
  preserves_interval := isEmptyElim
  disjoint_circle := isEmptyElim
  disjoint_interval := isEmptyElim
  disjoint_circle_interval := isEmptyElim
  cover := isEmptyElim

end CurvePieces

/-- The places of the circles in a word. -/
def Circles : List (Fin 2) → Type
  | [] => Empty
  | a :: l => PLift (a = 0) ⊕ Circles l

/-- The places of the intervals in a word. -/
def Intervals : List (Fin 2) → Type
  | [] => Empty
  | a :: l => PLift (a = 1) ⊕ Intervals l

/-- A word has finitely many circles. -/
instance Circles.finite : ∀ l, Finite (Circles l)
  | [] => inferInstanceAs (Finite Empty)
  | a :: l =>
    have := Circles.finite l
    inferInstanceAs (Finite (PLift (a = 0) ⊕ Circles l))

/-- A word has finitely many intervals. -/
instance Intervals.finite : ∀ l, Finite (Intervals l)
  | [] => inferInstanceAs (Finite Empty)
  | a :: l =>
    have := Intervals.finite l
    inferInstanceAs (Finite (PLift (a = 1) ⊕ Intervals l))

namespace CurvePieces

/-- The only piece of the circle. -/
def ofCircle : CurvePieces CompactOrientedCurve.circle.orientation (PLift ((0 : Fin 2) = 0))
    (PLift ((0 : Fin 2) = 1)) where
  circle _ := id
  interval a := absurd a.down (by decide)
  isLocalDiffeomorph_circle _ := (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph
  isLocalDiffeomorph_interval a := absurd a.down (by decide)
  injective_circle _ := injective_id
  injective_interval a := absurd a.down (by decide)
  preserves_circle _ := Manifold.Orientation.Preserves.id _
  preserves_interval a := absurd a.down (by decide)
  disjoint_circle c c' h := absurd (Subsingleton.elim c c') h
  disjoint_interval a := absurd a.down (by decide)
  disjoint_circle_interval _ a := absurd a.down (by decide)
  cover x := Or.inl ⟨⟨rfl⟩, x, rfl⟩

/-- The only piece of the interval. -/
def ofInterval : CurvePieces CompactOrientedCurve.interval.orientation (PLift ((1 : Fin 2) = 0))
    (PLift ((1 : Fin 2) = 1)) where
  circle a := absurd a.down (by decide)
  interval _ := id
  isLocalDiffeomorph_circle a := absurd a.down (by decide)
  isLocalDiffeomorph_interval _ := (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph
  injective_circle a := absurd a.down (by decide)
  injective_interval _ := injective_id
  preserves_circle a := absurd a.down (by decide)
  preserves_interval _ := Manifold.Orientation.Preserves.id _
  disjoint_circle a := absurd a.down (by decide)
  disjoint_interval c c' h := absurd (Subsingleton.elim c c') h
  disjoint_circle_interval a := absurd a.down (by decide)
  cover x := Or.inr ⟨⟨rfl⟩, x, rfl⟩

/-- The piece of a letter. -/
def ofFin : ∀ a : Fin 2, CurvePieces (CompactOrientedCurve.ofFin a).orientation
    (PLift (a = 0)) (PLift (a = 1))
  | 0 => ofCircle
  | 1 => ofInterval

/-- The pieces of the one-manifold of a word: its letters. -/
def ofSeq : ∀ l, CurvePieces (CompactOrientedCurve.ofSeq l).orientation (Circles l) (Intervals l)
  | [] =>
    haveI : IsEmpty (Circles []) := inferInstanceAs (IsEmpty Empty)
    haveI : IsEmpty (Intervals []) := inferInstanceAs (IsEmpty Empty)
    haveI : IsEmpty (CompactOrientedCurve.ofSeq []).carrier := inferInstanceAs (IsEmpty Empty)
    ofIsEmpty
  | a :: l => (ofFin a).sum (ofSeq l)

end CurvePieces

end OpenClosedTFT
