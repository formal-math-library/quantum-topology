/-
The local sign of a map of a tetrahedron into the 3-sphere from its radial extension.
-/
import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalSign
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Topology.SphereSmoothOrientation
import Canon.Manifold.Orientation.LocalSign

/-!
# Local signs from cones

A map of a tetrahedron into the 3-sphere is a map of three barycentric coordinates.  When it is
the restriction of a map `G` of `ℝ⁴` that is homogeneous along the ray of the barycentre and has an
invertible derivative there, its local sign is the sign of the determinant of that derivative.

## Main results

* `QuantumTeichmuller.ConeSign.hasLocalSign_of_det_pos`,
  `QuantumTeichmuller.ConeSign.hasLocalSign_of_det_neg`.
-/

noncomputable section

open Filter Metric Module
open scoped Manifold Topology ContDiff

namespace QuantumTeichmuller.ConeSign

/-- The point with three numbers as barycentric coordinates at the vertices `1`, `2`, `3`. -/
def bary (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1 - (y 0 + y 1 + y 2), y 0, y 1, y 2]

/-- The linear part of `bary`. -/
def baryLinear : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![-(v 0 + v 1 + v 2), v 0, v 1, v 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r a => by ext i; fin_cases i <;> simp; ring }

theorem bary_eq (y : EuclideanSpace ℝ (Fin 3)) :
    bary y = EuclideanSpace.single 0 (1 : ℝ) + baryLinear y := by
  ext i; fin_cases i <;> simp [bary, baryLinear, sub_eq_add_neg]

theorem hasFDerivAt_bary (y : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt bary baryLinear y := by
  rw [show bary = fun v => EuclideanSpace.single 0 (1 : ℝ) + baryLinear v from funext bary_eq]
  exact baryLinear.hasFDerivAt.const_add _

theorem continuous_bary : Continuous bary := by
  rw [show bary = fun v => EuclideanSpace.single 0 (1 : ℝ) + baryLinear v from funext bary_eq]
  exact continuous_const.add baryLinear.continuous

/-- The barycentre of the tetrahedron in the coordinates `1`, `2`, `3`. -/
theorem bary_centre :
    bary (WithLp.toLp 2 fun _ => 1 / 4) = WithLp.toLp 2 fun _ : Fin 4 => (1 / 4 : ℝ) := by
  ext i; fin_cases i <;> simp [bary]; norm_num

/-- The barycentre followed by the three edge directions is a positive basis of `ℝ⁴`. -/
theorem det_cons_centre :
    0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (WithLp.toLp 2 fun _ => (1 / 4 : ℝ)) fun j : Fin 3 =>
        baryLinear (EuclideanSpace.single j (1 : ℝ))) := by
  have e : ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.toMatrix
      (Fin.cons (WithLp.toLp 2 fun _ => (1 / 4 : ℝ)) fun j : Fin 3 =>
        baryLinear (EuclideanSpace.single j (1 : ℝ)))) =
      !![1 / 4, -1, -1, -1; 1 / 4, 1, 0, 0; 1 / 4, 0, 1, 0; 1 / 4, 0, 0, 1] := by
    have h4 : (Fin.cons (WithLp.toLp 2 fun _ => (1 / 4 : ℝ)) fun j : Fin 3 =>
        baryLinear (EuclideanSpace.single j (1 : ℝ))) =
        (![WithLp.toLp 2 fun _ => (1 / 4 : ℝ), WithLp.toLp 2 ![-1, 1, 0, 0],
          WithLp.toLp 2 ![-1, 0, 1, 0], WithLp.toLp 2 ![-1, 0, 0, 1]] :
            Fin 4 → EuclideanSpace ℝ (Fin 4)) := by
      funext k
      fin_cases k
      · rfl
      · show baryLinear (EuclideanSpace.single 0 (1 : ℝ)) = _
        ext i; fin_cases i <;> simp [baryLinear]
      · show baryLinear (EuclideanSpace.single 1 (1 : ℝ)) = _
        ext i; fin_cases i <;> simp [baryLinear]
      · show baryLinear (EuclideanSpace.single 2 (1 : ℝ)) = _
        ext i; fin_cases i <;> simp [baryLinear]
    rw [h4]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Basis.toMatrix_apply, EuclideanSpace.basisFun]
  rw [Basis.det_apply, e, Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_four, Fin.succAbove]
  norm_num

variable {g : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  {L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}

/-- Positive determinant, sign one. -/
theorem hasLocalSign_of_det_pos (hG : HasFDerivAt G L (WithLp.toLp 2 fun _ => 1 / 4))
    (hc : ∀ᶠ z in 𝓝 (WithLp.toLp 2 fun _ : Fin 4 => (1 / 4 : ℝ)), ContinuousAt G z)
    (hhom : ∀ᶠ s : ℝ in 𝓝 1, G (s • WithLp.toLp 2 fun _ => 1 / 4) =
      s • G (WithLp.toLp 2 fun _ => 1 / 4))
    (hg : ∀ᶠ y in 𝓝 (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ)),
      (g y : EuclideanSpace ℝ (Fin 4)) = G (bary y))
    (hL : 0 < L.det) :
    (Manifold.sphereOrientation 3).HasLocalSign g (WithLp.toLp 2 fun _ => 1 / 4) 1 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ => 1 / 4
  set C : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ => 1 / 4
  have hbc : bary c = C := bary_centre
  have hb := continuous_bary
  have hd : HasFDerivAt (fun y => (g y : EuclideanSpace ℝ (Fin 4))) (L.comp baryLinear) c :=
    (HasFDerivAt.comp c (by rwa [hbc]) (hasFDerivAt_bary c)).congr_of_eventuallyEq hg
  have hcont : ∀ᶠ z in 𝓝 c, ContinuousAt g z := by
    filter_upwards [eventually_eventually_nhds.2 hg,
      (hb.tendsto' c C hbc).eventually hc] with z hz hzc
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.2
      ((hzc.comp hb.continuousAt).congr (hz.mono fun y hy => hy.symm))
  have hmd : MDifferentiableAt (𝓡 3) (𝓡 3) g c := by
    have h := (Sphere.mdifferentiableAt_radial (n := 3) (g c) (g c)).comp c
      (mdifferentiableAt_iff_differentiableAt.2 hd.differentiableAt)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y =>
      (Manifold.SphereCone.radial_coe (g c) (g y)).symm)
  refine FiniteTypeFoundations.hasLocalSign_of_preservesAt ?_ hmd hcont
  refine (Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hmd).2 ?_
  have hLC : L C = G C := by
    have h1 : HasDerivAt (fun s : ℝ => G (s • C)) (L C) 1 := by
      have hs : HasDerivAt (fun s : ℝ => s • C) C 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const C
      exact HasFDerivAt.comp_hasDerivAt (x := (1 : ℝ)) (by rwa [one_smul]) hs
    have h2 : HasDerivAt (fun s : ℝ => G (s • C)) (G C) 1 := by
      have := ((hasDerivAt_id (1 : ℝ)).smul_const (G C)).congr_of_eventuallyEq hhom
      simpa using this
    exact h1.unique h2
  have hfam : (Fin.cons (g c : EuclideanSpace ℝ (Fin 4)) fun j : Fin 3 =>
      fderiv ℝ (fun y => (g y : EuclideanSpace ℝ (Fin 4))) c (EuclideanSpace.single j (1 : ℝ))) =
      ⇑L.toLinearMap ∘ Fin.cons C fun j : Fin 3 =>
        baryLinear (EuclideanSpace.single j (1 : ℝ)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hg.self_of_nhds, hbc, hLC]
    · simp [hd.fderiv]
  rw [hfam, Basis.det_comp]
  exact mul_pos hL det_cons_centre

/-- The exchange of the coordinates `1` and `2` of `ℝ⁴`. -/
def swap12 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 4) 2)).toContinuousLinearEquiv

theorem swap12_apply (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    swap12 y i = y (Equiv.swap 1 2 i) := by
  simp [swap12, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem det_swap12 : swap12.det = -1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_conj _ (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)),
    ← LinearMap.det_toMatrix', Matrix.det_succ_row_zero]
  simp +decide [Matrix.det_fin_three, LinearMap.toMatrix'_apply, swap12_apply, Fin.succAbove,
    Equiv.swap_apply_def]

/-- The exchange of the first two coordinates of `ℝ³`. -/
def swap01 : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).toContinuousLinearEquiv

theorem swap01_apply (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    swap01 y i = y (Equiv.swap 0 1 i) := by
  simp [swap01, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem det_swap01 : LinearMap.det swap01.toLinearEquiv.toLinearMap < 0 := by
  rw [← LinearMap.det_conj _ (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)), ← LinearMap.det_toMatrix',
    Matrix.det_fin_three]
  simp +decide [LinearMap.toMatrix'_apply, swap01_apply, Equiv.swap_apply_def]

theorem bary_swap01 (y : EuclideanSpace ℝ (Fin 3)) : bary (swap01 y) = swap12 (bary y) := by
  ext i
  fin_cases i <;> simp +decide [bary, swap12_apply, swap01_apply, Equiv.swap_apply_def]
  ring

/-- Negative determinant, sign minus one. -/
theorem hasLocalSign_of_det_neg (hG : HasFDerivAt G L (WithLp.toLp 2 fun _ => 1 / 4))
    (hc : ∀ᶠ z in 𝓝 (WithLp.toLp 2 fun _ : Fin 4 => (1 / 4 : ℝ)), ContinuousAt G z)
    (hhom : ∀ᶠ s : ℝ in 𝓝 1, G (s • WithLp.toLp 2 fun _ => 1 / 4) =
      s • G (WithLp.toLp 2 fun _ => 1 / 4))
    (hg : ∀ᶠ y in 𝓝 (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ)),
      (g y : EuclideanSpace ℝ (Fin 4)) = G (bary y))
    (hL : L.det < 0) :
    (Manifold.sphereOrientation 3).HasLocalSign g (WithLp.toLp 2 fun _ => 1 / 4) (-1) := by
  set c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ => 1 / 4
  set C : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ => 1 / 4
  have hR : swap01 c = c := by ext i; simp [swap01_apply, c]
  have hP : swap12 C = C := by ext i; simp [swap12_apply, C]
  have h : (Manifold.sphereOrientation 3).HasLocalSign (fun y => g (swap01 y)) c 1 := by
    refine hasLocalSign_of_det_pos (G := G ∘ swap12) (L := L.comp swap12)
      (HasFDerivAt.comp C (by rwa [hP]) swap12.hasFDerivAt) ?_ ?_ ?_ ?_
    · filter_upwards [(swap12.continuous.tendsto' C C hP).eventually hc] with z hz
      exact hz.comp swap12.continuous.continuousAt
    · filter_upwards [hhom] with s hs
      show G (swap12 (s • C)) = s • G (swap12 C)
      rw [map_smul, hP, hs]
    · filter_upwards [(swap01.continuous.tendsto' c c hR).eventually hg] with y hy
      simpa [bary_swap01] using hy
    · rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, det_swap12]
      linarith
  have h' : (Manifold.sphereOrientation 3).HasLocalSign
      (fun w => g (swap01 (swap01 w + 0))) c (-1 * 1) :=
    Manifold.Orientation.HasLocalSign.comp_linear_add swap01 0 (Or.inr ⟨rfl, det_swap01⟩)
      (by rwa [hR, add_zero])
  rw [mul_one] at h'
  refine h'.congr (Eventually.of_forall fun w => congrArg g ?_)
  ext i
  simp [swap01_apply]

end QuantumTeichmuller.ConeSign

end
