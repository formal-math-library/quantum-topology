/-
The “to” complex of a torsion class.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Coefficients
import Canon.Lemmas.MonopoleFloer.GradedCounts
import Canon.Lemmas.MonopoleFloer.ModTwo.Matrix

/-!
# The “to” complex

The “to” complex of a datum is the free module on the critical classes which are irreducible or
boundary stable.  The degree is a grading of it once the square of the differential is zero and the
action commutes with the differential.  Its entries in another ring give the complex over that ring.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.CheckClass`: its generators.
* `FurtherProofs.MonopoleKnot.SliceDatum.checkDifferential`: its differential.
* `FurtherProofs.MonopoleKnot.SliceDatum.checkAction`: the action of a section on it.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isGradedComplex_check`
* `FurtherProofs.MonopoleKnot.SliceDatum.mapEntries_checkDifferential`,
  `FurtherProofs.MonopoleKnot.SliceDatum.mapEntries_checkAction`: the complex over another ring.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer Finsupp

noncomputable section

namespace MonopoleFloer

/-- The endomorphism with a matrix changes degrees by `j` if the nonzero entries do. -/
theorem hasDegree_matrixEndomorphism {R G : Type*} [CommRing R] {deg : G → ℤ} {k : G → G → R}
    {j : ℤ} (hfin : ∀ n, {x | deg x ≤ n}.Finite) (h : ∀ x y, k x y ≠ 0 → deg y = deg x + j) :
    HasDegree deg deg j (matrixEndomorphism k) := by
  refine fun x => (mem_supported' R _).2 fun y hy => ?_
  rw [matrixEndomorphism_single_apply ((hfin (deg x + j)).subset fun z hz => (h x z hz).le)]
  exact not_not.1 fun h0 => hy (h x y h0)

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum)

/-- The generators of the “to” complex of `D`. -/
abbrev CheckClass : Type :=
  ↥(irreducibleClasses D.isLocalFrameOn D.field D.perturbation ∪ stableClasses _ _ _)

/-- The differential of the “to” complex of `D`. -/
def checkDifferential (d : D.OrientationData) : Module.End ℤ (D.CheckClass →₀ ℤ) :=
  matrixEndomorphism (checkMatrix _ _ (unstableClasses _ _ _) (integralRigid d)
    (integralRigidReducible d))

/-- The action of the section `σ` on the “to” complex of `D`. -/
def checkAction (d : D.OrientationData) {p : D.Slice}
    (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ}) :
    Module.End ℤ (D.CheckClass →₀ ℤ) :=
  matrixEndomorphism (checkMapMatrix _ _ (unstableClasses _ _ _) (integralRigid d)
    (integralRigidReducible d) (integralCut d σ) (integralCutReducible d σ))

variable {D}

/-- There are finitely many generators below each degree. -/
theorem finite_checkClass {deg : D.BlownUpClass → ℤ}
    (hdeg : IsDegree D.isLocalFrameOn D.field D.perturbation deg) (n : ℤ) :
    {x : D.CheckClass | deg x ≤ n}.Finite := by
  obtain ⟨-, hOU, hSU⟩ := disjoint_classes D
  exact ((hdeg.finite n).preimage Subtype.val_injective.injOn).subset fun x hx =>
    ⟨fun h => x.2.elim (hOU.le_bot ⟨·, h⟩) (hSU.le_bot ⟨·, h⟩), hx⟩

/-- **The “to” complex has a grading** if it is a complex with an action. -/
theorem isGradedComplex_check {deg : D.BlownUpClass → ℤ}
    (hdeg : IsDegree D.isLocalFrameOn D.field D.perturbation deg) (d : D.OrientationData)
    {p : D.Slice} (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})
    (h₁ : ∀ x, D.checkDifferential d (D.checkDifferential d x) = 0)
    (h₂ : ∀ x, D.checkAction d σ (D.checkDifferential d x) =
      D.checkDifferential d (D.checkAction d σ x)) :
    IsGradedComplex (fun x : D.CheckClass => deg x) (D.checkDifferential d)
      (D.checkAction d σ) := by
  obtain ⟨hn, hm⟩ := isGradedCount hdeg d σ
  exact
  { finite := finite_checkClass hdeg
    hasDegree_differential := hasDegree_matrixEndomorphism (finite_checkClass hdeg) fun x y hxy =>
      hn.degree_of_checkMatrix_ne_zero hxy
    hasDegree_action := hasDegree_matrixEndomorphism (finite_checkClass hdeg) fun x y hxy =>
      hn.degree_of_checkMapMatrix_ne_zero hm hxy
    differential_apply_differential := h₁
    commute := LinearMap.ext h₂ }

variable {deg : D.BlownUpClass → ℤ}
  (hdeg : IsDegree D.isLocalFrameOn D.field D.perturbation deg) (d : D.OrientationData)

include hdeg

/-- Moduli spaces of reducible trajectories have finitely many late ends, in each dimension. -/
private theorem finite_setOf_reducible (a : D.BlownUpClass) (n : ℕ) :
    {b | ∃ γ, IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ ∧
      (∀ t, (γ t).radius = 0) ∧
        HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ n}.Finite := by
  refine ((hdeg.finite (deg a + 1)).union (hdeg.finite_unstable (deg a - n - 1))).subset ?_
  rintro b ⟨γ, hγ, h0, hn⟩
  have h1 := hdeg.sub_eq_of_radius_eq_zero hγ h0 hn
  have h2 (c : D.BlownUpClass) : 0 ≤ boundaryShift D.isLocalFrameOn D.field D.perturbation c ∧
      boundaryShift D.isLocalFrameOn D.field D.perturbation c ≤ 1 := by
    unfold boundaryShift
    split_ifs <;> simp
  have h3 := h2 a
  have h4 := h2 b
  by_cases hb : b ∈ unstableClasses D.isLocalFrameOn D.field D.perturbation
  · exact .inr ⟨hb, by omega⟩
  · exact .inl ⟨hb, by omega⟩

/-- The rows of the matrix of rigid reducible trajectories are finite. -/
theorem finite_setOf_integralRigidReducible_ne_zero (a : D.BlownUpClass) :
    {b | integralRigidReducible d a b ≠ 0}.Finite :=
  (finite_setOf_reducible hdeg a 1).subset fun b hb => by
    obtain ⟨-, γ, hγ, -, h0, h1, -⟩ := nonempty_of_integralRigidReducible_ne_zero d hb
    exact ⟨γ, hγ, h0, h1⟩

/-- The rows of the matrix of reducible trajectories at zeros of a section are finite. -/
theorem finite_setOf_integralCutReducible_ne_zero {p : D.Slice}
    (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})
    (a : D.BlownUpClass) : {b | integralCutReducible d σ a b ≠ 0}.Finite :=
  (finite_setOf_reducible hdeg a 2).subset fun b hb => by
    obtain ⟨-, γ, hγ, h0, h1, -⟩ := nonempty_of_integralCutReducible_ne_zero d hb
    exact ⟨γ, hγ, h0, h1⟩

variable {p : D.Slice} (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})
  {R : Type*} [CommRing R] (φ : ℤ →+* R)

include σ

/-- **The “to” differential** over another ring. -/
theorem mapEntries_checkDifferential : LevelComplex.mapEntries φ (D.checkDifferential d) =
    matrixEndomorphism (checkMatrix _ _ (unstableClasses _ _ _)
      (fun a b => φ (integralRigid d a b)) fun a b => φ (integralRigidReducible d a b)) := by
  obtain ⟨hn, -⟩ := isGradedCount hdeg d σ
  rw [checkDifferential, mapEntries_matrixEndomorphism φ fun x : D.CheckClass =>
    (finite_checkClass hdeg (deg x - 1)).subset fun y hy =>
      (hn.degree_of_checkMatrix_ne_zero hy).le]
  refine congrArg _ (funext₂ fun x y => map_checkMatrix φ (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) x y ?_)
  exact (finite_setOf_integralRigidReducible_ne_zero hdeg d x).subset
    fun c hc => left_ne_zero_of_mul hc.2

/-- **The action on the “to” complex** over another ring. -/
theorem mapEntries_checkAction : LevelComplex.mapEntries φ (D.checkAction d σ) =
    matrixEndomorphism (checkMapMatrix _ _ (unstableClasses _ _ _)
      (fun a b => φ (integralRigid d a b)) (fun a b => φ (integralRigidReducible d a b))
      (fun a b => φ (integralCut d σ a b)) fun a b => φ (integralCutReducible d σ a b)) := by
  obtain ⟨hn, hm⟩ := isGradedCount hdeg d σ
  rw [checkAction, mapEntries_matrixEndomorphism φ fun x : D.CheckClass =>
    (finite_checkClass hdeg (deg x - 2)).subset fun y hy =>
      (hn.degree_of_checkMapMatrix_ne_zero hm hy).le]
  refine congrArg _ (funext₂ fun x y => map_checkMapMatrix φ (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) x y ?_)
  refine ((finite_setOf_integralRigidReducible_ne_zero hdeg d x).union
    (finite_setOf_integralCutReducible_ne_zero hdeg d σ x)).subset fun c hc => ?_
  by_contra h0
  have h1 : integralRigidReducible d x.1 c = 0 := not_not.1 (not_or.1 h0).1
  have h2 : integralCutReducible d σ x.1 c = 0 := not_not.1 (not_or.1 h0).2
  exact hc.2 (by rw [h1, h2, zero_mul, zero_mul, add_zero])

end FurtherProofs.MonopoleKnot.SliceDatum
