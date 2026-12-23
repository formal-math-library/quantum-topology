import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.LeftAction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RightAction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageBundled
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageEdge

/-!
# Collages of tensor and bimodule categories are diagrams of the Morita 3-category

In every collage composition with a diagonal category is an action, hence universal. So a collage
is a diagram of the Morita 3-category as soon as its diagonal categories are rigid and composition
is universal over triples of distinct points; in particular the collage of a rigid tensor category
and that of a bimodule category between rigid tensor categories are.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

namespace Collage

variable {k : Type w} [Field k] {P : Type} [Preorder P] (B : Collage k P)

attribute [local instance] monoidal leftAction rightAction bimoduleCategory

/-- Composition with a diagonal category on the left is universal. -/
theorem isRelativeTensor_balanced_left {i j : P} (h : i ≤ j) :
    (B.balanced (le_refl i) h).IsRelativeTensor :=
  letI := B.monoidalPreadditive i
  letI := B.monoidalLinear i
  isRelativeTensor_leftActionBalanced
    (fun c ↦ B.rightExactLinear_left le_rfl h c) fun n ↦ B.rightExactLinear_right le_rfl h n

/-- Composition with a diagonal category on the right is universal. -/
theorem isRelativeTensor_balanced_right {i j : P} (h : i ≤ j) :
    (B.balanced h (le_refl j)).IsRelativeTensor :=
  letI := B.monoidalPreadditive i
  letI := B.monoidalLinear i
  letI := B.monoidalPreadditive j
  letI := B.monoidalLinear j
  isRelativeTensor_rightActionBalanced (k := k) (C := B.Cell i i le_rfl) (D := B.Cell j j le_rfl)
    (B.Cell i j h)

/-- A collage with rigid diagonal categories is a diagram of the Morita 3-category as soon as
composition over distinct points is universal. -/
theorem isMoritaDiagram_of_ne
    (hr : ∀ i, letI := B.monoidal i; Nonempty (RigidCategory (B.Cell i i le_rfl)))
    (hu : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l), i ≠ j → j ≠ l →
      (B.balanced h h').IsRelativeTensor) :
    B.IsMoritaDiagram where
  rigid := hr
  universal {i j l} h h' := by
    rcases eq_or_ne i j with rfl | hij
    · exact B.isRelativeTensor_balanced_left h'
    · rcases eq_or_ne j l with rfl | hjl
      · exact B.isRelativeTensor_balanced_right h
      · exact hu h h' hij hjl

end Collage

namespace Collage

variable {k : Type w} [Field k] (A B : FiniteCode k)
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : A.Obj, PreservesFiniteColimits (tensorRight X)] [RigidCategory A.Obj]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : B.Obj, PreservesFiniteColimits (tensorRight X)] [RigidCategory B.Obj]

/-- The collage of a rigid coded tensor category is a diagram of the Morita 3-category. -/
theorem isMoritaDiagram_point : (point A).IsMoritaDiagram :=
  Collage.isMoritaDiagram_of_ne _
    (fun i ↦ by rw [point_monoidal A i]; exact ⟨‹RigidCategory A.Obj›⟩)
    fun {i j l} h h' hij _ ↦ absurd (Subsingleton.elim (α := Fin 1) i j) hij

variable (M : FiniteCode k) [MonoidalLeftAction A.Obj M.Obj] [MonoidalRightAction B.Obj M.Obj]
  [BimoduleCategory k A.Obj B.Obj M.Obj]

/-- The collage of a coded bimodule category between rigid coded tensor categories is a diagram of
the Morita 3-category. -/
theorem isMoritaDiagram_edge : (edge A B M).IsMoritaDiagram := by
  refine Collage.isMoritaDiagram_of_ne _ (fun i ↦ ?_) fun {i j l} h h' hij hjl ↦ ?_
  · match i with
    | 0 => exact (isMoritaDiagram_point A).rigid 0
    | 1 => exact (isMoritaDiagram_point B).rigid 0
  · exfalso
    have hij' : i.val < j.val := lt_of_le_of_ne h fun e ↦ hij (Fin.ext e)
    have hjl' : j.val < l.val := lt_of_le_of_ne h' fun e ↦ hjl (Fin.ext e)
    have := l.isLt
    simp only [SimplexCategory.len_mk] at this
    omega

end Collage

end Canon

end
