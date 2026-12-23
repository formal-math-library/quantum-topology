/-
Constant solutions on regions which are flat up to rotation.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.RotatedFlat

/-!
# The constant solution on a rotated flat region

On a region which is flat up to rotation a configuration with a real constant spinor `s ≠ 0`
solves the Dirac equation only with one-form zero, and then it solves the equations exactly when
the perturbation has, in the turned fields, the components of `(1/2) q (s)`.  So the solution and
the condition on the perturbation do not refer to the derivatives of the direction, and pass
unchanged to a second frame for which the region is flat as well.

## Main results

* `SeibergWitten.Cylinder.IsRotatedFlatRegion.snd_eq_zero_of_dirac_eq_zero`: the one-form.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.seibergWittenAt_constant_eq_zero_iff`: the
  perturbation.
-/

open scoped Manifold ContDiff Matrix Quaternion
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- A rotation fixes real quaternions. -/
theorem rotQ_coe (A : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) : rotQ A (s : ℍ[ℝ]) = (s : ℍ[ℝ]) := by
  ext <;> simp [rotQ, imVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

namespace IsRotatedFlatRegion

variable (h : IsRotatedFlatRegion he u U)
  (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
  (hu0 : ∀ x, u x ≠ 0)
include h hu hu0

/-- The Dirac operator and the second row in the turned frame at a jet with constant real
spinor. -/
private theorem seibergWittenAt_turned (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (x : h.opens) (s : ℝ) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) :
    rotQ (axisTurn (direction he u x))
        (seibergWittenAt he u η x (((s : ℍ[ℝ]), a), fun i => (0, da i))).1 =
      -(s / 2) • (imQ (axisTurn (direction he u x) *ᵥ a) * imQ (Pi.single 0 1)) ∧
    (a = 0 → da = 0 → ∀ k,
      (axisTurn (direction he u x) *ᵥ
        (seibergWittenAt he u η x (((s : ℍ[ℝ]), a), fun i => (0, da i))).2) k =
      (1 / 2) * (quadratic (Pi.single 0 1) (s : ℍ[ℝ]) (Pi.single k 1)).im -
        η x ![flatField he u (k + 1) x, flatField he u (k + 2) x]) := by
  set T := axisTurn (direction he u (x : M))
  have hflat := h.seibergWittenAt_flat hu hu0 η x (((s : ℍ[ℝ]), a), fun i => (0, da i))
  have hA := h.frameMatrix_opensFlatFrame x
  have hω : ∀ k, frameRotationForm (isLocalFrameOn_opensFrame he h.opens)
      (opensFlatFrame h.opens he u) (opensField h.opens u) k =
        fun _ => 0 := fun k => funext fun y => h.frameRotationForm_opensFlatFrame k y
  have hcomm : ∀ v : Fin 3 → ℝ, imQ v * (s : ℍ[ℝ]) - (s : ℍ[ℝ]) * imQ v = 0 := fun v => by
    rw [coe_commutes, sub_self]
  have hdir : direction h.isLocalFrameOn_opensFlatFrame (opensField h.opens u) =
      fun _ => Pi.single 0 1 := funext h.direction_opensFlatFrame
  have hsc : ∀ i, spinCoeff h.isLocalFrameOn_opensFlatFrame i x = 0 := fun i => by
    ext <;> simp [spinCoeff, frameLeviCivitaCoeff, h.structureFunction_opensFlatFrame]
  constructor
  · have h1 := congrArg Prod.fst hflat
    simp only [seibergWittenAt, dirac, spinorDeriv, rotatedJet, hA, hω, rotQ_coe, hsc, hdir,
      hcomm, frameDeriv_fun_const, smul_zero, add_zero, rotQ_zero, zero_mul, mul_zero, sub_zero,
      Finset.sum_const_zero, zero_sub, clifford, Fin.sum_univ_three] at h1 ⊢
    rw [← h1]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, T] <;> ring
  · rintro rfl rfl k
    have h2 := congrFun (congrArg Prod.snd hflat) k
    simp only [seibergWittenAt, curvature, rotatedJet, hA, hω, rotQ_coe, hdir,
      h.structureFunction_opensFlatFrame, hcomm, frameDeriv_fun_const, smul_zero, sub_zero,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, add_zero,
      map_zero, dotProduct_zero] at h2 ⊢
    rw [← h2]
    simp only [zero_add]
    rfl

/-- **The one-form of a solution with real constant spinor vanishes.** -/
theorem snd_eq_zero_of_dirac_eq_zero {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {x : M}
    (hx : x ∈ U) {s : ℝ} (hs : s ≠ 0) {a : Fin 3 → ℝ} {da : Fin 3 → Fin 3 → ℝ}
    (heq : (seibergWittenAt he u η x (((s : ℍ[ℝ]), a), fun i => (0, da i))).1 = 0) : a = 0 := by
  have h1 := (h.seibergWittenAt_turned hu hu0 η ⟨x, hx⟩ s a da).1
  rw [show ((⟨x, hx⟩ : h.opens) : M) = x from rfl, heq, rotQ_zero] at h1
  have h2 : imQ (axisTurn (direction he u x) *ᵥ a) = 0 := by
    have h3 := (smul_eq_zero.1 h1.symm).resolve_left (by simpa using hs)
    have hne : imQ (Pi.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := fun h => by
      simpa [imQ] using congrArg (fun q : ℍ[ℝ] => q.imI) h
    exact (mul_eq_zero.1 h3).resolve_right hne
  have h4 : axisTurn (direction he u x) *ᵥ a = 0 := by
    have := congrArg imVec h2
    rw [imVec_imQ] at this
    rw [this]
    ext i
    fin_cases i <;> simp [imVec]
  have ho := mul_eq_one_comm.1
    (axisTurn_orthogonal (h.direction_two x hx) (h.sum_direction_sq x hx)).1
  rw [← Matrix.one_mulVec a, ← ho, ← Matrix.mulVec_mulVec, h4, Matrix.mulVec_zero]

/-- **The constant configuration solves the equations** exactly when the perturbation has the
components of `(1/2) q (s)` in the turned fields. -/
theorem seibergWittenAt_constant_eq_zero_iff
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {x : M} (hx : x ∈ U) {s : ℝ} :
    seibergWittenAt he u η x (((s : ℍ[ℝ]), 0), 0) = 0 ↔
      ∀ k, η x ![flatField he u (k + 1) x, flatField he u (k + 2) x] =
        (1 / 2) * (quadratic (Pi.single 0 1) (s : ℍ[ℝ]) (Pi.single k 1)).im := by
  have h' := h.seibergWittenAt_turned hu hu0 η ⟨x, hx⟩ s 0 0
  have hJ : ((((s : ℍ[ℝ]), (0 : Fin 3 → ℝ)), fun i => ((0 : ℍ[ℝ]), (0 : Fin 3 → Fin 3 → ℝ) i)) :
      C₇ × (Fin 3 → C₇)) = (((s : ℍ[ℝ]), 0), 0) := rfl
  rw [hJ] at h'
  obtain ⟨h1, h2⟩ := h'
  replace h2 := h2 rfl rfl
  have ho := axisTurn_orthogonal (h.direction_two x hx) (h.sum_direction_sq x hx)
  refine ⟨fun h0 k => ?_, fun h0 => Prod.ext ?_ ?_⟩
  · have h3 := h2 k
    rw [show ((⟨x, hx⟩ : h.opens) : M) = x from rfl, h0, Prod.snd_zero, Matrix.mulVec_zero] at h3
    exact (sub_eq_zero.1 h3.symm).symm
  · refine rotQ_injective ho.1 ?_
    rw [Prod.fst_zero, rotQ_zero, h1, Matrix.mulVec_zero]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · have h3 : axisTurn (direction he u x) *ᵥ
        (seibergWittenAt he u η x (((s : ℍ[ℝ]), 0), 0)).2 = 0 :=
      funext fun k => (h2 k).trans (sub_eq_zero.2 (h0 k).symm)
    rw [Prod.snd_zero, ← Matrix.one_mulVec (seibergWittenAt he u η x (((s : ℍ[ℝ]), 0), 0)).2,
      ← mul_eq_one_comm.1 ho.1, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_zero]

end IsRotatedFlatRegion

end SeibergWitten.Cylinder

end
