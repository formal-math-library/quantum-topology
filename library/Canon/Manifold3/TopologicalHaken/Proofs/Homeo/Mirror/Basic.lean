/-
Doubles along a seam: the flip, path classes and crossings.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LabellingOps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Crossings of a double

A double of a space along a seam consists of two copies that meet in the seam, with the fold onto
the space and the flip that exchanges the copies.  At a base point on the seam the flip acts on
the fundamental group.  A path from the base point to the seam followed by the flipped path back is
a crossing; with the flip it stands for a reflection in the group of the mirrored space.

## Main definitions

* `LowDimensionalTopology.Doubling`: the copies, the fold and the flip.
* `LowDimensionalTopology.Doubling.flipHom`: the flip on the fundamental group.
* `LowDimensionalTopology.Doubling.crossing`: the crossing of a path class to the seam.
-/

noncomputable section

open Set Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology

/-- Two copies of `X` in `M` that meet in the seam, with the fold and the flip. -/
structure Doubling (X M : Type*) [TopologicalSpace X] [TopologicalSpace M] where
  /-- The fold onto `X`. -/
  fold : C(M, X)
  /-- The two copies. -/
  copy : Bool → C(X, M)
  /-- The exchange of the copies. -/
  flip : C(M, M)
  /-- The set along which they meet. -/
  seam : Set X
  /-- The fold inverts both copies. -/
  fold_copy : ∀ b x, fold (copy b x) = x
  /-- The flip exchanges them. -/
  flip_copy : ∀ b x, flip (copy b x) = copy (!b) x
  /-- They cover. -/
  exists_copy : ∀ y, ∃ b x, copy b x = y
  /-- A point lies in both exactly on the seam. -/
  copy_eq_iff : ∀ x, copy false x = copy true x ↔ x ∈ seam

namespace Doubling

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] (D : Doubling X M)

/-- The flip does not change the fold. -/
theorem fold_flip (y : M) : D.fold (D.flip y) = D.fold y := by
  obtain ⟨b, x, rfl⟩ := D.exists_copy y
  rw [D.flip_copy, D.fold_copy, D.fold_copy]

/-- The flip is an involution. -/
theorem flip_flip (y : M) : D.flip (D.flip y) = y := by
  obtain ⟨b, x, rfl⟩ := D.exists_copy y
  rw [D.flip_copy, D.flip_copy, Bool.not_not]

/-- The image of the seam is the same in both copies. -/
theorem copy_seam {x : X} (hx : x ∈ D.seam) (b b' : Bool) : D.copy b x = D.copy b' x := by
  cases b <;> cases b' <;> simp [(D.copy_eq_iff x).2 hx]

/-- The flip fixes exactly the seam. -/
theorem flip_eq_self_iff {y : M} : D.flip y = y ↔ y ∈ D.copy false '' D.seam := by
  obtain ⟨b, x, rfl⟩ := D.exists_copy y
  rw [D.flip_copy]
  refine ⟨fun h => ⟨x, (D.copy_eq_iff x).1 (by cases b; exacts [h.symm, h]), ?_⟩, ?_⟩
  · cases b
    · rfl
    · exact h
  · rintro ⟨z, hz, h⟩
    obtain rfl : z = x := by simpa [D.fold_copy] using congrArg D.fold h
    exact D.copy_seam hz _ _

/-- A copy of a seam point is fixed. -/
theorem flip_seam (a : D.seam) : D.flip (D.copy false a) = D.copy false a :=
  D.flip_eq_self_iff.2 (mem_image_of_mem _ a.2)

/-- Points off the seam lie in one copy only. -/
theorem eq_of_copy_eq {b b' : Bool} {x x' : X} (h : D.copy b x = D.copy b' x')
    (hx : x ∉ D.seam) : b = b' := by
  obtain rfl : x = x' := by simpa [D.fold_copy] using congrArg D.fold h
  cases b <;> cases b' <;> first | rfl | exact absurd ((D.copy_eq_iff x).1 (by simp [h])) hx

/-- The range of a copy is where it inverts the fold. -/
theorem range_copy (b : Bool) : range (D.copy b) = {y | D.copy b (D.fold y) = y} := by
  refine Set.ext fun y => ⟨?_, fun h => ⟨_, h⟩⟩
  rintro ⟨x, rfl⟩
  exact congrArg (D.copy b) (D.fold_copy b x)

/-- The copies are closed. -/
theorem isClosed_range_copy [T2Space M] (b : Bool) : IsClosed (range (D.copy b)) := by
  rw [D.range_copy]
  exact isClosed_eq ((D.copy b).continuous.comp D.fold.continuous) continuous_id

variable (a₀ : D.seam)

/-- The base point on the seam. -/
abbrev base : M := D.copy false a₀

/-- The flip of a path class from the base point. -/
def flipPath {z : M} (p : Quotient (D.base a₀) z) : Quotient (D.base a₀) (D.flip z) :=
  (p.map D.flip).cast (D.flip_seam a₀).symm rfl

/-- The flip of a path class from the base point to the seam. -/
def flipTo {a : D.seam} (p : Quotient (D.base a₀) (D.copy false a)) :
    Quotient (D.base a₀) (D.copy false a) :=
  (p.map D.flip).cast (D.flip_seam a₀).symm (D.flip_seam a).symm

/-- The flip on the fundamental group at the base point. -/
def flipHom : FundamentalGroup M (D.base a₀) →* FundamentalGroup M (D.base a₀) :=
  FundamentalGroup.mapOfEq D.flip (D.flip_seam a₀)

/-- The flip of a loop is the flipped path class. -/
theorem toPath_flipHom (g : FundamentalGroup M (D.base a₀)) :
    (D.flipHom a₀ g).toPath = D.flipTo a₀ (a := a₀) g.toPath := by
  rw [flipHom, FundamentalGroup.mapOfEq_apply]
  rfl

end Doubling

/-- A change of the ends of a product of path classes. -/
theorem trans_cast {Y : Type*} [TopologicalSpace Y] {x x' y y' z z' : Y} (hx : x' = x)
    (hy : y' = y) (hz : z' = z) (p : Quotient x y) (q : Quotient y z) :
    (p.trans q).cast hx hz = (p.cast hx hy).trans (q.cast hy hz) := by
  subst hx hy hz
  simp

/-- A change of the ends of a reversed path class. -/
theorem symm_cast {Y : Type*} [TopologicalSpace Y] {x x' y y' : Y} (hx : x' = x) (hy : y' = y)
    (p : Quotient x y) : (p.cast hx hy).symm = p.symm.cast hy hx := by
  subst hx hy
  simp

/-- Continuous maps respect products of path classes. -/
theorem map_trans_quotient {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    {x y z : Y} (p : Quotient x y) (q : Quotient y z) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  simp [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map]

/-- Continuous maps respect reversed path classes. -/
theorem map_symm_quotient {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    {x y : Y} (p : Quotient x y) : p.symm.map f = (p.map f).symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map]

namespace Doubling

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] (D : Doubling X M) (a₀ : D.seam)

/-- The flip of a product with a path. -/
theorem flipPath_trans {y z : M} (p : Quotient (D.base a₀) y) (q : Quotient y z) :
    D.flipPath a₀ (p.trans q) = (D.flipPath a₀ p).trans (q.map D.flip) := by
  rw [flipPath, map_trans_quotient, trans_cast (D.flip_seam a₀).symm rfl rfl,
    Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- The flip of a product with a loop in front. -/
theorem flipPath_trans_loop {z : M} (g : Quotient (D.base a₀) (D.base a₀))
    (q : Quotient (D.base a₀) z) :
    D.flipPath a₀ (g.trans q) = (D.flipTo a₀ (a := a₀) g).trans (D.flipPath a₀ q) := by
  rw [flipPath, map_trans_quotient,
    trans_cast (D.flip_seam a₀).symm (D.flip_seam a₀).symm rfl]
  rfl

/-- The flip of a class to the seam after a loop. -/
theorem flipTo_trans_loop {a : D.seam} (g : Quotient (D.base a₀) (D.base a₀))
    (q : Quotient (D.base a₀) (D.copy false a)) :
    D.flipTo a₀ (g.trans q) = (D.flipTo a₀ (a := a₀) g).trans (D.flipTo a₀ q) := by
  rw [flipTo, map_trans_quotient,
    trans_cast (D.flip_seam a₀).symm (D.flip_seam a₀).symm (D.flip_seam a).symm]
  rfl

/-- Flipping twice changes nothing. -/
theorem flipTo_flipTo {a : D.seam} (p : Quotient (D.base a₀) (D.copy false a)) :
    D.flipTo a₀ (D.flipTo a₀ p) = p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  simp only [flipTo, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg qmk (Path.ext (funext fun t => D.flip_flip (p t)))

/-- The flip on the group is an involution. -/
theorem flipHom_flipHom (g : FundamentalGroup M (D.base a₀)) :
    D.flipHom a₀ (D.flipHom a₀ g) = g := by
  have h := D.flipTo_flipTo a₀ (a := a₀) g.toPath
  rw [← D.toPath_flipHom, ← D.toPath_flipHom] at h
  exact h

/-- The flipped path followed by the path back. -/
def crossing {a : D.seam} (p : Quotient (D.base a₀) (D.copy false a)) :
    FundamentalGroup M (D.base a₀) :=
  FundamentalGroup.fromPath ((D.flipTo a₀ p).trans p.symm)

/-- A crossing times its flip is trivial. -/
theorem crossing_mul_flipHom {a : D.seam} (p : Quotient (D.base a₀) (D.copy false a)) :
    D.crossing a₀ p * D.flipHom a₀ (D.crossing a₀ p) = 1 := by
  apply congrArg FundamentalGroup.fromPath
    (a₁ := ((D.flipHom a₀ (D.crossing a₀ p)).toPath).trans (D.crossing a₀ p).toPath)
    (a₂ := Path.Homotopic.Quotient.refl _)
  rw [D.toPath_flipHom]
  show (D.flipTo a₀ (a := a₀) ((D.flipTo a₀ p).trans p.symm)).trans
    ((D.flipTo a₀ p).trans p.symm) = _
  have h : D.flipTo a₀ (a := a₀) ((D.flipTo a₀ p).trans p.symm) =
      p.trans (D.flipTo a₀ p).symm := by
    rw [flipTo, map_trans_quotient, map_symm_quotient,
      trans_cast (D.flip_seam a₀).symm (D.flip_seam a).symm (D.flip_seam a₀).symm, ← symm_cast]
    exact congrArg (fun q => q.trans (D.flipTo a₀ p).symm) (D.flipTo_flipTo a₀ p)
  rw [h, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (D.flipTo a₀ p).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_symm]

/-- The fold kills every crossing. -/
theorem map_fold_crossing {a : D.seam} (p : Quotient (D.base a₀) (D.copy false a)) :
    FundamentalGroup.map D.fold (D.base a₀) (D.crossing a₀ p) = 1 := by
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  have h : (D.flipTo a₀ (qmk p)).map D.fold = (qmk p).map D.fold := by
    simp only [flipTo, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun t => D.fold_flip (p t)))
  show FundamentalGroup.fromPath (((D.flipTo a₀ (qmk p)).trans (qmk p).symm).map D.fold) = 1
  rw [map_trans_quotient, map_symm_quotient, h, Path.Homotopic.Quotient.trans_symm]
  rfl

end Doubling

end LowDimensionalTopology

end
