/-
Classes of paths between any two points in the fundamental group at a base point.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic.Group

/-!
# Based classes of paths

A chosen path from the base point to each point closes a path up to a loop.  The classes compose
along composite paths, they tell homotopic paths apart from the others, and between any two points
every class occurs.

* `LowDimensionalTopology.Tower.basedClass`: the class of a path.
* `LowDimensionalTopology.Tower.basedClass_trans`, `LowDimensionalTopology.Tower.homotopic_of_basedClass_eq`,
  `LowDimensionalTopology.Tower.exists_basedClass_eq`: the three properties.
-/


noncomputable section

namespace LowDimensionalTopology.Tower

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X) {x y z : X}

/-- The class of a path, closed up by the chosen paths from the base point and reversed, so that a
composite has the product of the classes. -/
def basedClass (γ : Path x y) : FundamentalGroup X x₀ :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((PathConnectedSpace.somePath x₀ y).trans
      (γ.symm.trans (PathConnectedSpace.somePath x₀ x).symm)))

/-- The class of a composite is the product. -/
theorem basedClass_trans (γ : Path x y) (γ' : Path y z) :
    basedClass x₀ (γ.trans γ') = basedClass x₀ γ * basedClass x₀ γ' := by
  rw [FundamentalGroup.mul_def]
  simp only [basedClass, FundamentalGroup.fromPath, FundamentalGroup.fromArrow, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Homotopic paths have one class. -/
theorem basedClass_homotopic {γ γ' : Path x y} (h : γ.Homotopic γ') :
    basedClass x₀ γ = basedClass x₀ γ' := by
  unfold basedClass
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.eq.mpr h]

/-- The constant path has the trivial class. -/
theorem basedClass_refl (x : X) : basedClass x₀ (Path.refl x) = 1 :=
  mul_eq_left.1 ((basedClass_trans x₀ _ _).symm.trans
    (basedClass_homotopic x₀ ⟨Path.Homotopy.transRefl (Path.refl x)⟩))

/-- A path renamed at its ends has the same class. -/
theorem basedClass_cast {x' y' : X} (hx : x' = x) (hy : y' = y) (γ : Path x y) :
    basedClass x₀ (γ.cast hx hy) = basedClass x₀ γ := by
  subst hx hy
  rw [Path.cast_rfl_rfl]

/-- Paths with one class are homotopic. -/
theorem homotopic_of_basedClass_eq {γ γ' : Path x y}
    (h : basedClass x₀ γ = basedClass x₀ γ') : γ.Homotopic γ' := by
  refine Path.Homotopic.Quotient.eq.mp ?_
  simp only [basedClass, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h
  generalize Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y) = B at h
  generalize Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x) = A at h
  generalize Path.Homotopic.Quotient.mk γ = P at h ⊢
  generalize Path.Homotopic.Quotient.mk γ' = Q at h ⊢
  have h' := congrArg (fun R => (B.symm.trans (R.trans A)).symm) h
  simp only [Path.Homotopic.Quotient.trans_assoc] at h'
  rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_refl,
    ← Path.Homotopic.Quotient.trans_assoc B.symm, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc B.symm, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] at h'
  have hsymm : ∀ R : Path.Homotopic.Quotient x y, R.symm.symm = R := fun R => by
    induction R using Path.Homotopic.Quotient.ind with
    | mk r => rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  rwa [hsymm, hsymm] at h'

/-- Between any two points every class occurs. -/
theorem exists_basedClass_eq (x y : X) (g : FundamentalGroup X x₀) :
    ∃ γ : Path x y, basedClass x₀ γ = g := by
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  refine ⟨(PathConnectedSpace.somePath x₀ x).symm.trans
    (l.symm.trans (PathConnectedSpace.somePath x₀ y)), ?_⟩
  simp only [basedClass, FundamentalGroup.fromPath, FundamentalGroup.fromArrow, Path.trans_symm,
    Path.symm_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hl]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

end LowDimensionalTopology.Tower
