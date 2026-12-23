/-
Smooth fields of endomorphisms of tangent spaces.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Fields of endomorphisms of tangent spaces

Smooth fields of endomorphisms of the tangent spaces of a manifold are pulled back along local
diffeomorphisms, and operations on endomorphisms that commute with conjugation keep them smooth.

## Main results

* `StatementNotions.OpenModuli.contMDiffAt_conj_mfderiv`: conjugates by differentials.
* `StatementNotions.OpenModuli.contMDiffAt_of_conj`: operations that commute with conjugation.
* `StatementNotions.OpenModuli.exists_pullback_structure`: pullbacks of almost complex structures.
-/

open Set Filter Topology Function Manifold Bundle ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H'' Q] [IsManifold I'' ∞ Q]

/-- The conjugates of a smooth family of endomorphisms of tangent spaces by the derivatives of a
smooth family of local diffeomorphisms are a smooth family. -/
theorem contMDiffAt_conj_mfderiv {f : Q → M → N} {g : Q → M} {q₀ : Q}
    {σ : ∀ q, TangentSpace I' (f q (g q)) →L[ℝ] TangentSpace I' (f q (g q))}
    (hf : ContMDiffAt (I''.prod I) I' ∞ (uncurry f) (q₀, g q₀)) (hg : ContMDiffAt I'' I ∞ g q₀)
    (hinv : (mfderiv I I' (f q₀) (g q₀)).IsInvertible)
    (hσ : ContMDiffAt I'' (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞ (fun q => TotalSpace.mk'
      (E := fun y : N => TangentSpace I' y →L[ℝ] TangentSpace I' y) (E' →L[ℝ] E') (f q (g q))
        (σ q)) q₀) :
    ContMDiffAt I'' (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q => TotalSpace.mk'
      (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) (E →L[ℝ] E) (g q)
        ((mfderiv I I' (f q) (g q)).inverse ∘L σ q ∘L mfderiv I I' (f q) (g q))) q₀ := by
  rw [contMDiffAt_hom_bundle] at hσ ⊢
  refine ⟨hg, ?_⟩
  obtain ⟨hfg, hσ⟩ := hσ
  have hD : ContMDiffAt I'' 𝓘(ℝ, E →L[ℝ] E') ∞ (inTangentCoordinates I I' g
      (fun q => f q (g q)) (fun q => mfderiv I I' (f q) (g q)) q₀) q₀ :=
    ContMDiffAt.mfderiv f g hf hg le_rfl
  have hD0 : (inTangentCoordinates I I' g (fun q => f q (g q))
      (fun q => mfderiv I I' (f q) (g q)) q₀ q₀).IsInvertible := by
    change (inCoordinates _ _ _ _ _ _ _ _ _).IsInvertible
    rw [inCoordinates_eq (FiberBundle.mem_baseSet_trivializationAt' _)
      (FiberBundle.mem_baseSet_trivializationAt' _)]
    exact isInvertible_equiv.comp (hinv.comp isInvertible_equiv)
  refine (((hD0.contDiffAt_map_inverse.contMDiffAt.comp q₀ hD).clm_comp
    (hσ.clm_comp hD))).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (g q₀)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' _)),
    hfg.continuousAt.preimage_mem_nhds
      ((trivializationAt E' (TangentSpace I') (f q₀ (g q₀))).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' _))] with q hq hq'
  rw [mem_preimage] at hq hq'
  simp only [Function.comp_apply, inTangentCoordinates]
  rw [inCoordinates_eq hq hq, inCoordinates_eq hq' hq', inCoordinates_eq hq hq',
    inverse_equiv_comp, inverse_comp_equiv]
  ext v
  simp only [coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.symm_apply_apply]

omit [CompleteSpace E] [IsManifold I'' ∞ Q] in
/-- A map of endomorphisms that commutes with conjugation carries smooth families to smooth
families. -/
theorem contMDiffAt_of_conj {g : Q → M} {q₀ : Q}
    {A B : ∀ q, TangentSpace I (g q) →L[ℝ] TangentSpace I (g q)}
    {Φ : (E →L[ℝ] E) → (E →L[ℝ] E) → E →L[ℝ] E}
    (hΦ : ∀ (T : E ≃L[ℝ] E) a b, Φ ((T : E →L[ℝ] E) ∘L a ∘L (T.symm : E →L[ℝ] E))
      ((T : E →L[ℝ] E) ∘L b ∘L (T.symm : E →L[ℝ] E)) =
        (T : E →L[ℝ] E) ∘L Φ a b ∘L (T.symm : E →L[ℝ] E))
    (hsm : ∀ T : E ≃L[ℝ] E, ContDiffAt ℝ ∞ (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => Φ p.1 p.2)
      ((T : E →L[ℝ] E) ∘L A q₀ ∘L (T.symm : E →L[ℝ] E),
        (T : E →L[ℝ] E) ∘L B q₀ ∘L (T.symm : E →L[ℝ] E)))
    (hA : ContMDiffAt I'' (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q => TotalSpace.mk'
      (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) (E →L[ℝ] E) (g q) (A q)) q₀)
    (hB : ContMDiffAt I'' (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q => TotalSpace.mk'
      (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) (E →L[ℝ] E) (g q) (B q)) q₀) :
    ContMDiffAt I'' (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q => TotalSpace.mk'
      (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) (E →L[ℝ] E) (g q)
        (Φ (A q) (B q))) q₀ := by
  rw [contMDiffAt_hom_bundle] at hA hB ⊢
  obtain ⟨hg, hA⟩ := hA
  refine ⟨hg, ?_⟩
  have hbase := FiberBundle.mem_baseSet_trivializationAt' (F := E)
    (E := (TangentSpace I : M → Type _)) (g q₀)
  have h1 := hsm ((trivializationAt E (TangentSpace I) (g q₀)).continuousLinearEquivAt ℝ _ hbase)
  refine (h1.contMDiffAt.comp_of_eq (hA.prodMk_space hB.2) (Prod.ext (inCoordinates_eq hbase hbase)
    (inCoordinates_eq hbase hbase))).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds
    ((trivializationAt E (TangentSpace I) (g q₀)).open_baseSet.mem_nhds hbase)] with q hq
  exact (inCoordinates_eq hq hq).trans ((hΦ ((trivializationAt E (TangentSpace I)
    (g q₀)).continuousLinearEquivAt ℝ _ hq) (A q) (B q)).symm.trans (congrArg₂ Φ
      (inCoordinates_eq hq hq).symm (inCoordinates_eq hq hq).symm))

/-- An almost complex structure is pulled back along a local diffeomorphism. -/
theorem exists_pullback_structure {j : M → N} (hj : IsLocalDiffeomorph I I' ∞ j)
    {J : ∀ y : N, TangentSpace I' y →L[ℝ] TangentSpace I' y} (hJ2 : ∀ y v, J y (J y v) = -v)
    (hJ : ContMDiff I' (I'.prod 𝓘(ℝ, E' →L[ℝ] E')) ∞ fun y => TotalSpace.mk'
      (E := fun y : N => TangentSpace I' y →L[ℝ] TangentSpace I' y) (E' →L[ℝ] E') y (J y)) :
    ∃ J' : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x, (∀ x v, J' x (J' x v) = -v) ∧
      (ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun x => TotalSpace.mk'
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) (E →L[ℝ] E) x (J' x)) ∧
      ∀ x v, mfderiv I I' j x (J' x v) = J (j x) (mfderiv I I' j x v) := by
  have hinv : ∀ x, (mfderiv I I' j x).IsInvertible := fun x =>
    ⟨(hj x).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have h : ∀ x v, mfderiv I I' j x (((mfderiv I I' j x).inverse ∘L J (j x) ∘L mfderiv I I' j x) v) =
      J (j x) (mfderiv I I' j x v) := fun x v => (hinv x).self_apply_inverse _
  refine ⟨fun x => (mfderiv I I' j x).inverse ∘L J (j x) ∘L mfderiv I I' j x, fun x v =>
    (hinv x).injective ?_, fun x => ?_, h⟩
  · rw [h, h, hJ2, map_neg]
  · exact contMDiffAt_conj_mfderiv (f := fun _ : M => j) (g := id) (σ := fun x => J (j x))
      (hj.contMDiff.comp contMDiff_snd).contMDiffAt contMDiffAt_id (hinv x)
      (hJ.comp hj.contMDiff).contMDiffAt

end StatementNotions.OpenModuli
