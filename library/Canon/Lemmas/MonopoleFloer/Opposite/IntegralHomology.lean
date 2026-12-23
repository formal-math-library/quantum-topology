/-
The transpose of the “from” complex is the “to” complex for the opposite orientation, with signs.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.SignedCounts
import Canon.Lemmas.MonopoleFloer.Opposite.SignedMatrix

/-!
# Monopole homology for the opposite orientation

The transpose of the “from” matrix of a slice is the “to” matrix for the opposite orientation, up to
signs of the classes.  So they have the same homology.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.nonempty_hatHomology_equiv`
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}
  (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  (d : D.OrientationData) (d' : D.opposite.OrientationData)

include hD in
/-- **The two complexes**: the transpose of the “from” matrix has the homology of the “to” matrix
for the opposite orientation. -/
theorem nonempty_hatHomology_equiv (R : Type*) [CommRing R] : Nonempty
    (matrixHomology (fun x y => hatMatrix
        (irreducibleClasses D.isLocalFrameOn D.field D.perturbation) (stableClasses _ _ _)
        (unstableClasses _ _ _) (fun a b => (integralRigid d a b : R))
        (fun a b => (integralRigidReducible d a b : R)) y x) ≃ₗ[R]
      matrixHomology (checkMatrix
        (irreducibleClasses D.opposite.isLocalFrameOn D.opposite.field D.opposite.perturbation)
        (stableClasses _ _ _) (unstableClasses _ _ _) (fun a b => (integralRigid d' a b : R))
        fun a b => (integralRigidReducible d' a b : R))) := by
  obtain ⟨ε, p, hε, hp, h₁, h₂, h₃⟩ := exists_integralRigid_eq hD d d'
  obtain ⟨hOS, hOU, hSU⟩ := disjoint_classes D
  let ε' (a : D.BlownUpClass) : ℤˣ := ⟨ε a, ε a, hε a, hε a⟩
  let p' (a : D.BlownUpClass) : ℤˣ := ⟨p a, p a, hp a, hp a⟩
  have hc (a) : D.areOpposite.symm.classMap D.opposite.isLocalFrameOn D.isLocalFrameOn
      (D.oppositeClass a) = a :=
    D.areOpposite.classMap_classMap D.isLocalFrameOn D.opposite.isLocalFrameOn a
  have hO (a) : D.oppositeClass a ∈ irreducibleClasses _ _ _ ↔ a ∈ irreducibleClasses _ _ _ :=
    ⟨fun ha => hc a ▸ D.areOpposite.symm.mem_irreducibleClasses D.opposite.isLocalFrameOn
      D.isLocalFrameOn ha,
      D.areOpposite.mem_irreducibleClasses D.isLocalFrameOn D.opposite.isLocalFrameOn⟩
  have hS (a) : D.oppositeClass a ∈ stableClasses _ _ _ ↔ a ∈ unstableClasses _ _ _ :=
    ⟨fun ha => hc a ▸ D.areOpposite.symm.mem_unstableClasses D.opposite.isLocalFrameOn
      D.isLocalFrameOn ha,
      D.areOpposite.mem_stableClasses D.isLocalFrameOn D.opposite.isLocalFrameOn⟩
  have hU (a) : D.oppositeClass a ∈ unstableClasses _ _ _ ↔ a ∈ stableClasses _ _ _ :=
    ⟨fun ha => hc a ▸ D.areOpposite.symm.mem_stableClasses D.opposite.isLocalFrameOn
      D.isLocalFrameOn ha,
      D.areOpposite.mem_unstableClasses D.isLocalFrameOn D.opposite.isLocalFrameOn⟩
  have hu (u : ℤˣ) (r : R) : u • r = (u : ℤ) * r := by
    rw [Units.smul_def, zsmul_eq_mul]
  have k₁ (a b) (ha : a ∉ stableClasses _ _ _) (hb : b ∉ unstableClasses _ _ _) :
      (integralRigid d' (D.oppositeClass b) (D.oppositeClass a) : R) =
        -((ε' a * ε' b * p' b) • (integralRigid d a b : R)) ∧
      p' a • (integralRigid d a b : R) = -(p' b • (integralRigid d a b : R)) := by
    obtain ⟨h, h'⟩ := h₁ a b ha hb
    rw [h, hu, hu, hu]
    refine ⟨?_, by exact_mod_cast congrArg (Int.cast (R := R)) h'⟩
    simp only [ε', p', Units.val_mul]
    push_cast
    ring
  have k₂ (a) (ha : a ∈ unstableClasses _ _ _) (b) (hb : b ∈ unstableClasses _ _ _) :
      (integralRigidReducible d' (D.oppositeClass b) (D.oppositeClass a) : R) =
        (ε' a * ε' b * p' b) • (integralRigidReducible d a b : R) ∧
      p' a • (integralRigidReducible d a b : R) =
        -(p' b • (integralRigidReducible d a b : R)) := by
    obtain ⟨h, h'⟩ := h₂ a ha b hb
    rw [h, hu, hu, hu]
    refine ⟨?_, by exact_mod_cast congrArg (Int.cast (R := R)) h'⟩
    simp only [ε', p', Units.val_mul]
    push_cast
    ring
  have k₃ (a) (ha : a ∈ stableClasses _ _ _) (b) (hb : b ∈ unstableClasses _ _ _) :
      (integralRigidReducible d' (D.oppositeClass b) (D.oppositeClass a) : R) =
        (ε' a * ε' b) • (integralRigidReducible d a b : R) ∧
      p' a • (integralRigidReducible d a b : R) = p' b • (integralRigidReducible d a b : R) := by
    obtain ⟨h, h'⟩ := h₃ a ha b hb
    rw [h, hu, hu, hu]
    refine ⟨?_, by exact_mod_cast congrArg (Int.cast (R := R)) h'⟩
    simp only [ε', Units.val_mul]
    push_cast
    ring
  let φ := D.oppositeClass.subtypeEquiv
    (p := (· ∈ irreducibleClasses D.isLocalFrameOn D.field D.perturbation ∪ unstableClasses _ _ _))
    (q := (· ∈ irreducibleClasses D.opposite.isLocalFrameOn D.opposite.field
      D.opposite.perturbation ∪ stableClasses _ _ _)) fun a => (or_congr (hO a) (hS a)).symm
  have h (x y) := checkMatrix_eq_neg_smul_hatMatrix (R := R) (x := x) (y := y) (x' := φ x)
    (y' := φ y) (n := fun a b => (integralRigid d a b : R))
    (nb := fun a b => (integralRigidReducible d a b : R))
    (n' := fun a b => (integralRigid d' a b : R))
    (nb' := fun a b => (integralRigidReducible d' a b : R)) (ε := ε') (p := p') D.oppositeClass
    hO hS hU hOS hOU hSU k₁ k₂ k₃ rfl rfl
  refine nonempty_matrixHomology_equiv_of_signs φ (fun x => ε' x) (fun x => p' x) (fun x y => ?_)
    fun x y => ?_
  · rw [mul_comm (ε' x)]
    exact (h y x).1
  · rw [(h y x).2, neg_neg]

end FurtherProofs.MonopoleKnot.SliceDatum
