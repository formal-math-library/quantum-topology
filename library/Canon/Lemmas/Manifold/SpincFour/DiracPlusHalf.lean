/-
The Dirac operator on positive spinors as the first half of the graded spinor bundle operator.
-/
import Canon.Lemmas.Manifold.SpincFour.DiracBundleGraded
import Canon.Lemmas.Manifold.SpincFour.DiracExistence
import Canon.Lemmas.Manifold.SpincFour.TwistedSpinors

/-!
# The Dirac operator is the first half of the graded operator

Positive and negative spinor fields are the two halves of the sections of the spinor bundle for
the chirality, so the Dirac operator of a connection has finite dimensional kernel and cokernel
on a closed manifold, and its index is that of the first half.

## Main definitions

* `DeterminantConnection.plusEquiv`, `DeterminantConnection.minusEquiv`.

## Main results

* `DeterminantConnection.diracPlusHalf_plusEquiv`.
* `DeterminantConnection.IsDiracOperator.finite_index_eq`.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour.DeterminantConnection

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)

/-- A vector of `ℂ²` in the right half. -/
def rightInto : (Fin 2 → ℂ) →L[ℝ] (Fin 2 ⊕ Fin 2 → ℂ) :=
  ContinuousLinearMap.pi fun s => s.elim (fun _ => (0 : (Fin 2 → ℂ) →L[ℝ] ℂ)) fun a => ContinuousLinearMap.proj a

/-- The value of a vector in the right half. -/
theorem rightInto_apply (u : Fin 2 → ℂ) : rightInto u = Sum.elim (0 : Fin 2 → ℂ) u := by
  funext s; cases s <;> rfl

/-- The inclusion of negative spinors in the spinors. -/
def minusToSpinor : S.minusSections →ₗ[ℂ] A.spinorBundle.sections where
  toFun ψ := ⟨fun x => Sum.elim 0 (ψ.1 x), fun i =>
    (rightInto.contMDiff.comp_contMDiffOn (ψ.2 i)).congr fun x _ => by
      show fromBlocks _ _ _ _ *ᵥ Sum.elim 0 (ψ.1 x) = rightInto (S.minusCoord i ψ.1 x)
      simp [fromBlocks_mulVec, rightInto_apply, minusCoord, Function.comp_def, ← Pi.zero_def]⟩
  map_add' ψ φ := Subtype.ext <| funext fun x => by
    funext s; cases s <;> simp
  map_smul' c ψ := Subtype.ext <| funext fun x => by
    funext s; cases s <;> simp

/-- The projection of spinors to positive spinors. -/
def spinorToPlus : A.spinorBundle.sections →ₗ[ℂ] S.plusSections where
  toFun φ := ⟨fun x => φ.1 x ∘ Sum.inl, fun i =>
    (leftHalf.contMDiff.comp_contMDiffOn (φ.2 i)).congr fun x _ => by
      funext a
      show (S.coordPlus i (S.indexAt x) x *ᵥ (φ.1 x ∘ Sum.inl)) a =
        (fromBlocks _ _ _ _ *ᵥ φ.1 x) (Sum.inl a)
      simp [fromBlocks_mulVec]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The chirality on spinors keeps the first half and reverses the second. -/
theorem grading_mulVec (w : Fin 2 ⊕ Fin 2 → ℂ) :
    CliffordFour.grading *ᵥ w = Sum.elim (w ∘ Sum.inl) (-(w ∘ Sum.inr)) := by
  simp [CliffordFour.grading, fromBlocks_mulVec, neg_mulVec]

/-- **Positive spinor fields are the positive half.** -/
def plusEquiv : S.plusSections ≃ₗ[ℂ] plusHalf A.isGrading_spinorBundle where
  toLinearMap := A.plusToSpinor.codRestrict _ fun ψ => (mem_plusHalf _).2 <| Subtype.ext <|
    funext fun x => (grading_mulVec _).trans <| by
      funext s; cases s <;> simp [plusToSpinor]
  invFun φ := A.spinorToPlus φ.1
  left_inv _ := rfl
  right_inv φ := Subtype.ext <| Subtype.ext <| funext fun x => by
    have h := congrFun (congrArg Subtype.val ((mem_plusHalf _).1 φ.2)) x
    funext s
    cases s with
    | inl a => rfl
    | inr a =>
      have h' := congrFun ((grading_mulVec (φ.1.1 x)).symm.trans h) (Sum.inr a)
      simp only [Sum.elim_inr, Pi.neg_apply, Function.comp_apply, neg_eq_self] at h'
      exact h'.symm

/-- **Negative spinor fields are the negative half.** -/
def minusEquiv : S.minusSections ≃ₗ[ℂ] minusHalf A.isGrading_spinorBundle where
  toLinearMap := A.minusToSpinor.codRestrict _ fun ψ => (mem_minusHalf _).2 <| Subtype.ext <|
    funext fun x => (grading_mulVec _).trans <| by
      funext s; cases s <;> simp [minusToSpinor]
  invFun φ := A.spinorToMinus φ.1
  left_inv _ := rfl
  right_inv φ := Subtype.ext <| Subtype.ext <| funext fun x => by
    have h := congrFun (congrArg Subtype.val ((mem_minusHalf _).1 φ.2)) x
    funext s
    cases s with
    | inl a =>
      have h' := congrFun ((grading_mulVec (φ.1.1 x)).symm.trans h) (Sum.inl a)
      simp only [Sum.elim_inl, Function.comp_apply, NegMemClass.coe_neg, Pi.neg_apply,
        self_eq_neg] at h'
      exact h'.symm
    | inr a => rfl

/-- The Dirac operator is the first half of the graded operator. -/
theorem diracPlusHalf_plusEquiv (ψ : S.plusSections) :
    diracPlusHalf A.isGrading_spinorBundle (A.plusEquiv ψ) = A.minusEquiv (A.diracPlus ψ) := by
  refine A.minusEquiv.symm.injective ?_
  rw [LinearEquiv.symm_apply_apply]
  rfl

variable [T2Space M] [CompactSpace M]

/-- **The Dirac operator has finite dimensional kernel and cokernel and the index of the first
half.** -/
theorem IsDiracOperator.finite_index_eq {D : S.plusSections →ₗ[ℂ] S.minusSections}
    {A : DeterminantConnection S} (hD : A.IsDiracOperator D) :
    Module.Finite ℂ (LinearMap.ker D) ∧
      Module.Finite ℂ (S.minusSections ⧸ LinearMap.range D) ∧
        D.index = (diracPlusHalf A.isGrading_spinorBundle).index := by
  obtain rfl := hD.eq_diracPlus
  obtain ⟨hk, hc, -⟩ := index_diracPlusHalf A.isGrading_spinorBundle
  set T := diracPlusHalf A.isGrading_spinorBundle
  have hker : Submodule.map A.plusEquiv.toLinearMap (LinearMap.ker A.diracPlus) =
      LinearMap.ker T := by
    ext φ
    obtain ⟨ψ, rfl⟩ := A.plusEquiv.surjective φ
    rw [LinearMap.mem_ker, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
      LinearMap.mem_ker, show T (A.plusEquiv ψ) = _ from A.diracPlusHalf_plusEquiv ψ]
    exact (A.minusEquiv.map_eq_zero_iff).symm
  have hran : Submodule.map A.minusEquiv.toLinearMap (LinearMap.range A.diracPlus) =
      LinearMap.range T := by
    ext φ
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨ψ, rfl⟩, rfl⟩
      exact ⟨A.plusEquiv ψ, A.diracPlusHalf_plusEquiv ψ⟩
    · rintro ⟨φ, rfl⟩
      obtain ⟨ψ, rfl⟩ := A.plusEquiv.surjective φ
      exact ⟨_, ⟨ψ, rfl⟩, (A.diracPlusHalf_plusEquiv ψ).symm⟩
  let ek : LinearMap.ker A.diracPlus ≃ₗ[ℂ] LinearMap.ker T :=
    (A.plusEquiv.submoduleMap _).trans (LinearEquiv.ofEq _ _ hker)
  let ec : (S.minusSections ⧸ LinearMap.range A.diracPlus) ≃ₗ[ℂ]
      (minusHalf A.isGrading_spinorBundle ⧸ LinearMap.range T) :=
    Submodule.Quotient.equiv _ _ A.minusEquiv hran
  exact ⟨Module.Finite.equiv ek.symm, Module.Finite.equiv ec.symm,
    by rw [LinearMap.index, LinearMap.index, ek.finrank_eq, ec.finrank_eq]⟩

end Manifold.SpincStructureFour.DeterminantConnection
