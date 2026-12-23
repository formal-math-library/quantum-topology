/-
The constant solution on a region flat up to rotation.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.Reference
import Canon.Lemmas.SeibergWitten.FrameForm

/-!
# The constant configuration as a solution

On a region flat up to rotation let the perturbation be `r` times the two-form dual to the
direction.  Then the constant configuration of spinor `2 √r` and one-form zero solves the
equations there: read in the turned frame it is the constant solution of flat space.

## Main results

* `SeibergWitten.Cylinder.IsRotatedFlatRegion.seibergWittenAt_reference`: the solution.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Quaternion Manifold TopologicalSpace

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

omit [BoundarylessManifold I M] in
/-- The values on the turned fields of the two-form dual to a multiple of the direction. -/
theorem IsRotatedFlatRegion.frameTwoForm_flatField (h : IsRotatedFlatRegion he u U) {x : M}
    (hx : x ∈ U) (r : ℝ) (k : Fin 3) :
    frameTwoForm he (fun y i => r * direction he u y i) x
        ![flatField he u (k + 1) x, flatField he u (k + 2) x] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k := by
  set n := direction he u x with hn
  have hc : ∀ i j, he.coeff i x (flatField he u j x) = axisTurn n j i := fun i j =>
    he.coeff_sum_smul (mem_univ x) _ i
  have h2 : n 2 = 0 := h.direction_two x hx
  have h1 : n 0 * n 0 + n 1 * n 1 = 1 := by
    have := h.sum_direction_sq x hx
    rw [Fin.sum_univ_three, ← hn, h2] at this
    linarith
  change (∑ i : Fin 3, (r * n i) • wedgeLinear
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 1) x))
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from he.coeff (i + 2) x)))
        ![(show E from flatField he u (k + 1) x), (show E from flatField he u (k + 2) x)] = _
  rw [ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine (Finset.sum_congr rfl fun i _ => congrArg (r * n i * ·)
    ((wedgeLinear_apply _ _ _ _).trans (congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (hc (i + 1) (k + 1)) (hc (i + 2) (k + 2)))
    (congrArg₂ (· * ·) (hc (i + 1) (k + 2)) (hc (i + 2) (k + 1)))))).trans ?_
  fin_cases k <;> simp [Fin.sum_univ_three, axisTurn, h2] <;>
    first | linear_combination r * h1 | linear_combination -r * h1 | ring

/-- **The constant configuration of spinor `2 √r` solves the equations** for the perturbation
`r` times the form dual to the direction. -/
theorem IsRotatedFlatRegion.seibergWittenAt_reference (h : IsRotatedFlatRegion he u U)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {x : M} (hx : x ∈ U)
    (hη : η x = frameTwoForm he (fun y i => r * direction he u y i) x) :
    seibergWittenAt he u η x
      ((((2 * √r : ℝ) : ℍ[ℝ]), 0), fun i =>
        frameDeriv e i (fun _ => (((2 * √r : ℝ) : ℍ[ℝ]), (0 : Fin 3 → ℝ))) x) = 0 := by
  set c : ℍ[ℝ] := ((2 * √r : ℝ) : ℍ[ℝ])
  set w : M → ℍ[ℝ] × (Fin 3 → ℝ) := fun _ => (c, 0)
  set z : h.opens := ⟨x, hx⟩
  have hread : (fun y : h.opens => flatReading he u w y) = fun _ => (c, 0) := funext fun y =>
    Prod.ext (rotQ_coe _ _)
      (by simp [flatReading, w, Matrix.mulVec_zero])
  have hjet : rotatedJet (isLocalFrameOn_opensFrame he h.opens) (opensFlatFrame h.opens he u)
      (opensField h.opens u) z (w x, fun i => frameDeriv e i w x) = ((c, 0), fun _ => 0) := by
    refine Prod.ext ((h.flatReading_eq w z).trans (congrFun hread z)) (funext fun i => ?_)
    have hw : (fun i => frameDeriv e i w x) =
        fun i => frameDeriv (opensFrame h.opens e) i (fun y : h.opens => w y) z := funext fun i => by
      simp [w, frameDeriv_fun_const]
    rw [hw]
    refine (frameDeriv_rotatedConfiguration (isLocalFrameOn_opensFrame he h.opens)
        h.isLocalFrameOn_opensFlatFrame h.rotation_opensFlatFrame.1 (u := opensField h.opens u)
        (Manifold.contMDiff_opens_vectorField hu) (fun y => hu0 y)
        (w := fun y : h.opens => w y) contMDiffAt_const i).symm.trans ?_
    rw [funext fun y => h.flatReading_eq w y, hread, frameDeriv_fun_const]
  have hflat := h.seibergWittenAt_flat hu hu0 η z (w x, fun i => frameDeriv e i w x)
  rw [hjet] at hflat
  have hk : ∀ k, frameTwoForm isLocalFrameOn_stdFrame (fun _ => Pi.single 0 r) (0 : Fin 3 → ℝ)
      ![stdFrame (k + 1) 0, stdFrame (k + 2) 0] = r * (Pi.single 0 1 : Fin 3 → ℝ) k := fun k => by
    rw [frameTwoForm_apply_succ]
    fin_cases k <;> simp
  replace hflat := ((Cylinder.seibergWittenAt_flat (r := r) 0 hk c 0 (fun _ => 0)
    fun _ => 0).symm.trans (seibergWittenAt_of_isFlatRegion h.isFlatRegion_opensFlatFrame
      (mem_univ z) (η := fun y : h.opens => η y) (fun k => (hk k).trans
        ((congrArg (fun T : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ =>
          T ![flatField he u (k + 1) x, flatField he u (k + 2) x]) hη).trans
            (h.frameTwoForm_flatField hx r k)).symm) ((c, 0), fun _ => 0)).symm).trans hflat
  have hs : √r * √r = r := Real.mul_self_sqrt hr
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hflat
  set L := seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x)
  obtain ⟨hA, hdet⟩ := axisTurn_orthogonal (h.direction_two x hx) (h.sum_direction_sq x hx)
  have e1 : rotQ (axisTurn (direction he u x)) L.1 = 0 := by
    refine h1.symm.trans ?_
    ext <;> simp [c, covDeriv]
  have e2 : axisTurn (direction he u x) *ᵥ L.2 = 0 := by
    refine h2.symm.trans ?_
    funext k
    fin_cases k <;> simp [c]
    linear_combination hs
  refine Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)) ?_
  · rw [← norm_sq_rotQ hA, e1, norm_zero, zero_pow two_ne_zero]
  · have := congrArg ((axisTurn (direction he u x))ᵀ *ᵥ ·) e2
    simpa [Matrix.mulVec_mulVec, mul_eq_one_comm.1 hA] using this

end SeibergWitten.Cylinder
