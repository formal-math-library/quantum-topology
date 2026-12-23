/-
The end of the twisted solid torus is flat up to a rotation about the normal.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Frame

/-!
# The end is a rotated flat region

On the end the end frame turned to the core field is made of three commuting fields, linear in
the point: the core field, the rotation of the disc and the dilation of the disc.

## Main results

* `SeibergWitten.SolidTorus.flatField_endFrame`: the turned fields.
* `SeibergWitten.SolidTorus.isRotatedFlatRegion_endFrame`: the region.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Real Filter Manifold

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s : ℝ}

/-- The commuting fields of the end: the core field, the rotation and the dilation of the disc. -/
def endLinear (s : ℝ) (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  ContinuousLinearMap.pi
    (![![0, s • ContinuousLinearMap.proj 2, -(s • ContinuousLinearMap.proj 1)],
      ![0, ContinuousLinearMap.proj 2, -ContinuousLinearMap.proj 1],
      ![0, ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 2]] i)

/-- The fields, the core field with its constant part. -/
def endField (s : ℝ) (i : Fin 3) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (if i = 0 then Pi.single 0 1 else 0) + endLinear s i y

/-- The fields as vector fields. -/
def endVectorField (s : ℝ) (i : Fin 3) (y : Fin 3 → ℝ) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y :=
  endField s i y

theorem fderiv_endMap_eq_endField (u : Fin 3 → ℝ) (i : Fin 3) :
    fderiv ℝ (endMap s) u (Pi.single i 1) = endField s i (endMap s u) := by
  rw [fderiv_endMap]
  show _ = (if i = 0 then Pi.single 0 1 else 0) + endLinear s i (endMap s u)
  funext j
  fin_cases i <;> fin_cases j <;> simp [endLinear, endMap] <;> ring

/-- The fields commute. -/
theorem mlieBracket_endField (i j : Fin 3) (y : Fin 3 → ℝ) :
    VectorField.mlieBracket 𝓘(ℝ, Fin 3 → ℝ) (endVectorField s i) (endVectorField s j) y = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  show VectorField.lieBracketWithin ℝ (endField s i) (endField s j) univ y = 0
  rw [VectorField.lieBracketWithin_univ]
  have hd : ∀ m, fderiv ℝ (endField s m) y = endLinear s m := fun m =>
    ((endLinear s m).hasFDerivAt.const_add _).fderiv
  simp only [VectorField.lieBracket]
  rw [hd, hd]
  show endLinear s j ((if i = 0 then Pi.single 0 1 else 0) + endLinear s i y) -
    endLinear s i ((if j = 0 then Pi.single 0 1 else 0) + endLinear s j y) = (0 : Fin 3 → ℝ)
  funext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [endLinear]

/-- On the end the turned fields are the coordinate fields. -/
theorem flatField_endFrame (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹) {y : Fin 3 → ℝ} (hy : 2 < coreDistSq y) (i : Fin 3) :
    Cylinder.flatField (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0) i y =
      endVectorField s i y := by
  obtain ⟨u, rfl, hu⟩ := exists_endMap_eq (s := s) (show 0 < coreDistSq y by linarith)
  have hu2 : 2 ≤ exp (2 * u 2) := by linarith
  have hk : ∀ k, (endFrame q s k (endMap s u) : Fin 3 → ℝ) =
      ∑ m, normalTurn s u k m • endField s m (endMap s u) := fun k => by
    rw [endFrame_endMap hu2 (hA _ hu2) k]
    exact Finset.sum_congr rfl fun m _ => by rw [fderiv_endMap_eq_endField]
  have hsc := sin_sq_add_cos_sq (endAngle s u)
  show ∑ k, Cylinder.axisTurn _ i k • (endFrame q s k (endMap s u) : Fin 3 → ℝ) =
    endField s i (endMap s u)
  rw [direction_endFrame_endMap hqs hq hu2]
  have key : ∀ (a : Fin 3 → Fin 3 → ℝ) (i : Fin 3),
      ∑ k, Cylinder.axisTurn ![sin (endAngle s u), -cos (endAngle s u), 0] i k •
        (∑ m, normalTurn s u k m • a m) = a i := fun a i => by
    funext j
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [Cylinder.axisTurn, normalTurn]
    · linear_combination a 0 j * hsc
    · linear_combination a 1 j * hsc
  simp only [hk]
  exact key (fun m => endField s m (endMap s u)) i

/-- **The end is flat up to a rotation about the normal.** -/
theorem isRotatedFlatRegion_endFrame (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    (hA : ∀ σ, 2 ≤ σ → q σ = σ⁻¹) :
    Cylinder.IsRotatedFlatRegion (isLocalFrameOn_endFrame (s := s) hqs hq) (torusFrame q s 0)
      {y | 0 < endExhaustion y} := by
  set he := isLocalFrameOn_endFrame (s := s) hqs hq
  have hopen : IsOpen {y : Fin 3 → ℝ | 0 < endExhaustion y} :=
    isOpen_lt continuous_const contDiff_endExhaustion.continuous
  have hdir : ∀ y : Fin 3 → ℝ, 4 < coreDistSq y → ∃ u : Fin 3 → ℝ, endMap s u = y ∧
      direction he (torusFrame q s 0) y = ![sin (endAngle s u), -cos (endAngle s u), 0] ∧
      2 < exp (2 * u 2) := fun y hy => by
    obtain ⟨u, rfl, hu⟩ := exists_endMap_eq (s := s) (show 0 < coreDistSq y by linarith)
    exact ⟨u, rfl, direction_endFrame_endMap hqs hq (by linarith), by linarith⟩
  have h4 : ∀ y, 0 < endExhaustion y → 4 < coreDistSq y := fun y =>
    four_lt_coreDistSq_of_endExhaustion_pos
  have hne : ∀ y, (torusFrame q s 0 y : Fin 3 → ℝ) ≠ 0 := fun y h0 => by
    have h1 : frameField q s 0 y 0 = (0 : Fin 3 → ℝ) 0 := congrFun h0 0
    simp [frameField] at h1
  have hu : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, Fin 3 → ℝ)) ∞
      (fun y => (⟨y, torusFrame q s 0 y⟩ : TangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ))) :=
    contMDiffOn_univ.1 ((isLocalFrameOn_torusFrame hqs hq).contMDiffOn 0)
  have hds := contMDiff_direction he (torusFrame q s 0) hu hne
  refine ⟨hopen, hds.contMDiffOn, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
    fun y hy i j => ?_⟩
  · obtain ⟨u, -, hd, -⟩ := hdir y (h4 y hy)
    simp [hd]
  · obtain ⟨u, -, hd, -⟩ := hdir y (h4 y hy)
    simp [hd, Fin.sum_univ_three]
  · obtain ⟨u, rfl, -, hu2⟩ := hdir y (h4 y hy)
    rw [frameDeriv, mfderiv_eq_fderiv]
    show fderiv ℝ (direction he (torusFrame q s 0)) (endMap s u) (endFrame q s 2 (endMap s u)) = 0
    rw [show (endFrame q s 2 (endMap s u) : Fin 3 → ℝ) = fderiv ℝ (endMap s) u (Pi.single 2 1) from
      endFrame_two_endMap hu2.le (hA _ hu2.le), ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp u ((hds.contDiff.differentiable (by simp)) _)
        ((contDiff_endMap (n := 1)).differentiable one_ne_zero u)]
    have hev : (direction he (torusFrame q s 0) ∘ endMap s) =ᶠ[𝓝 u]
        fun z => ![sin (endAngle s z), -cos (endAngle s z), 0] := by
      filter_upwards [((continuous_apply 2).const_mul (2 : ℝ)).rexp.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds hu2)] with z hz
      exact direction_endFrame_endMap hqs hq (le_of_lt hz)
    have hc : (fun z : Fin 3 → ℝ => ![sin (endAngle s z), -cos (endAngle s z), 0]) =
        (fun θ : ℝ => (![sin θ, -cos θ, 0] : Fin 3 → ℝ)) ∘ endAngle s := rfl
    rw [hev.fderiv_eq, hc, fderiv_comp u
      (differentiable_pi.2 (fun k => by fin_cases k <;> simp) _)
      (contDiff_endAngle.differentiable (n := 1) one_ne_zero u),
      ContinuousLinearMap.comp_apply,
      show fderiv ℝ (endAngle s) u (Pi.single 2 1) = 0 by
        have h1 : HasFDerivAt (endAngle s)
            (-(ContinuousLinearMap.proj 1 + s • ContinuousLinearMap.proj 0 :
              (Fin 3 → ℝ) →L[ℝ] ℝ)) u :=
          ((hasFDerivAt_apply 1 u).add ((hasFDerivAt_apply 0 u).const_mul s)).neg
        rw [h1.fderiv]
        simp,
      map_zero]
  · have hev : ∀ m, Cylinder.flatField he (torusFrame q s 0) m =ᶠ[𝓝 y] endVectorField s m := fun m => by
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact flatField_endFrame hqs hq hA (by linarith [h4 z hz]) m
    rw [(hev i).mlieBracket_vectorField_eq (hev j), mlieBracket_endField]

end SeibergWitten.SolidTorus

end
