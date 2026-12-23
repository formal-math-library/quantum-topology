/-
Derivatives of functions on a product that an isometry carries to other frames.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FrameTurns

/-!
# Derivatives of carried functions

A map `j` between two three-manifolds carries the functions on a product back. In two frames which
are related by matrices, the derivatives are those of the function, turned by the transposed matrix.
If the values are multiplied by linear maps, the derivatives stay bounded. For isometries, this
gives the derivatives of spinors and one-forms and the Dirac operator in the other frame.

## Main results

* `SeibergWitten.VortexSurface.HasBoundedDerivs.clm_comp_map`
* `SeibergWitten.VortexSurface.FrameTurn.Carries.pathDeriv_spinor`
* `SeibergWitten.VortexSurface.FrameTurn.Carries.pathDirac_eq`
* `SeibergWitten.VortexSurface.FrameTurn.Carries.measurePreserving_map`
-/

open Manifold MeasureTheory Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

universe v

section Map

variable {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {e' : Fin 3 → (y : Y') → TangentSpace (𝓡 3) y} {j : Y' → Y}
  {R : Y' → Matrix (Fin 3) (Fin 3) ℝ} {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
/-- **Derivatives of a carried function** in the frame `e'`, which the map `j` turns to the frame
`e` by the matrices `R`. -/
theorem pathDeriv_comp_map {y : Y'} (hj : MDifferentiableAt (𝓡 3) (𝓡 3) j y)
    (hR : ∀ i, mfderiv (𝓡 3) (𝓡 3) j y (e' i y) = ∑ k, R y i k • e k (j y)) {f : ℝ → Y → W} {t : ℝ}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) (f t) (j y)) (h : ℍ[ℝ]) :
    pathDeriv e' (fun t y => f t (j y)) t y h = pathDeriv e f t (j y) (rotQ (R y)ᵀ h) := by
  have h1 (i : Fin 3) : frameDeriv e' i (fun y => f t (j y)) y =
      ∑ k, R y i k • frameDeriv e k (f t) (j y) := by
    unfold frameDeriv
    rw [show (fun y => f t (j y)) = f t ∘ j from rfl, mfderiv_comp y hf hj]
    refine (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, W) (f t) (j y)) (hR i)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  simp only [pathDeriv, h1, Fin.sum_univ_three, rotQ, imVec, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, smul_add, smul_smul, add_smul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_comm h.imI, mul_comm h.imJ, mul_comm h.imK]
  abel

/-- **Functions with bounded derivatives** keep this property, if they are carried by a map between
closed manifolds and multiplied by linear maps. -/
theorem HasBoundedDerivs.clm_comp_map [CompactSpace Y']
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j) (hR : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => R y i k)
    (hjR : ∀ y i, mfderiv (𝓡 3) (𝓡 3) j y (e' i y) = ∑ k, R y i k • e k (j y)) {f : ℝ → Y → V}
    (hf : HasBoundedDerivs e f) {c : Y' → V →L[ℝ] W}
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ, V →L[ℝ] W) ∞ c) :
    HasBoundedDerivs e' fun t y => c y (f t (j y)) := by
  have hjt : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × Y' => (p.1, j p.2) := contMDiff_fst.prodMk (hj.comp contMDiff_snd)
  refine ⟨(hc.comp contMDiff_snd).clm_apply (hf.contMDiff.comp hjt), fun l => ?_⟩
  induction l using List.reverseRecOn generalizing V with
  | nil =>
    obtain ⟨C, hC⟩ := hf.exists_norm_le []
    obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuous.continuousOn
    exact ⟨D * C, fun t y => ((c y).le_opNorm _).trans (mul_le_mul (hD y (mem_univ y)) (hC t (j y))
      (norm_nonneg _) ((norm_nonneg _).trans (hD y (mem_univ y))))⟩
  | append_singleton l k ih =>
    -- the derivative along `k` is of the same form
    let r (y : Y') (m : Fin 4) : ℝ := ⟪unit m, rotQ (R y)ᵀ (unit k)⟫
    have hr (m : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => r y m := by
      have h0 (y : Y') := inner_unit_left (rotQ (R y)ᵀ (unit k))
      have h1 (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => ((R y)ᵀ *ᵥ imVec (unit k)) i :=
        contMDiff_finsetSum (t := .univ) (f := fun l y => R y l i * imVec (unit k) l)
          fun l _ => (hR l i).mul contMDiff_const
      fin_cases m
      exacts [contMDiff_const.congr fun y => (h0 y).1, (h1 0).congr fun y => (h0 y).2.1,
        (h1 1).congr fun y => (h0 y).2.2.1, (h1 2).congr fun y => (h0 y).2.2.2]
    have hD : ContMDiff (𝓡 3) 𝓘(ℝ, V →L[ℝ] W) ∞
        fun y => VortexSurface.pathDeriv e' (fun _ => c) 0 y (unit k) := by
      have h0 := contMDiff_pathDeriv he' (f := fun _ : ℝ => c) (hc.comp contMDiff_snd) (unit k)
      exact h0.comp (f := fun y : Y' => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
    have h1 : pathDerivs e' (fun t y => c y (f t (j y))) [k] = fun t y =>
        ((VortexSurface.pathDeriv e' (fun _ => c) 0 y (unit k)).comp (.fst ℝ V (Fin 4 → V)) +
          ∑ m, r y m • (c y).comp ((ContinuousLinearMap.proj m).comp (.snd ℝ V (Fin 4 → V))))
          (f t (j y), fun m => VortexSurface.pathDeriv e f t (j y) (unit m)) := by
      funext t y
      have h2 := VortexSurface.pathDeriv_bilin (e := e') (.id ℝ (V →L[ℝ] W)) (t := t) (y := y)
        (f := fun _ => c) (g := fun t y => f t (j y))
        ((hc.comp contMDiff_snd).mdifferentiableAt (by simp))
        ((hf.contMDiff.comp hjt).mdifferentiableAt (by simp)) (unit k)
      have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) (f t) (j y) :=
        (hf.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
      have h4 := (pathDeriv_comp_map (hj.mdifferentiableAt (by simp)) (hjR y) h3 (unit k)).trans
        (pathDeriv_eq_sum _ _ _ _)
      have h5 : VortexSurface.pathDeriv e' (fun _ => c) t y (unit k) =
          VortexSurface.pathDeriv e' (fun _ => c) 0 y (unit k) := by simp [VortexSurface.pathDeriv]
      rw [h4, h5] at h2
      exact h2.trans (by simp [r])
    rw [pathDerivs_append, h1]
    exact ih (f := fun t y => (f t y, fun m => VortexSurface.pathDeriv e f t y (unit m)))
      (hf.prodMk he (.pi he fun m => hf.pathDeriv he m)) ((hD.clm_comp contMDiff_const).add
        (contMDiff_finsetSum fun m _ => (hr m).smul (hc.clm_comp contMDiff_const)))

end Map

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {σ P : ℝ → Y → ℍ[ℝ]} {T : FrameTurn Y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Turned spinors depend smoothly on the matrix and the quaternion. -/
theorem contMDiff_turnSpinor {A : Y → Matrix (Fin 3) (Fin 3) ℝ} {q : Y → ℍ[ℝ]}
    (hA : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k)
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun y => turnSpinor (A y) (q y) := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ fun y i k => A y i k :=
    contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 (hA i)
  refine (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp hq).clm_comp
    ((contMDiff_const (c := reQL)).add (rotImL.contMDiff.comp h1))).congr fun y =>
      ContinuousLinearMap.ext fun p => ?_
  exact congrArg (· * q y) (rotQ_eq_reQL_add_rotImL (A y) p)

namespace FrameTurn.Carries

/-- The spinors keep their norms. -/
theorem norm_turn (hT : T.Carries he u he' u') (y : Y) (p : ℍ[ℝ]) : ‖T.turn y p‖ = ‖p‖ := by
  change ‖rotQ (T.matrix y) p * T.unit y‖ = ‖p‖
  rw [norm_mul, hT.norm_unit, mul_one, norm_rotQ (hT.mul_transpose y)]

/-- The spinors keep their inner products. -/
theorem inner_turn (hT : T.Carries he u he' u') (y : Y) (p q : ℍ[ℝ]) :
    ⟪T.turn y p, T.turn y q⟫ = ⟪p, q⟫ :=
  LinearIsometry.inner_map_map ⟨(T.turn y).toLinearMap, hT.norm_turn y⟩ p q

/-- Products from the left. -/
theorem turn_mul (hT : T.Carries he u he' u') (y : Y) (c p : ℍ[ℝ]) :
    T.turn y (c * p) = rotQ (T.matrix y) c * T.turn y p := by
  change rotQ (T.matrix y) (c * p) * T.unit y = _ * (rotQ (T.matrix y) p * T.unit y)
  rw [rotQ_mul (hT.mul_transpose y) (hT.det_eq_one y), mul_assoc]

/-- The complex structure of the spinors. -/
theorem turn_mul_direction (hT : T.Carries he u he' u') (y : Y) (p : ℍ[ℝ]) :
    T.turn y (p * imQ (direction he u (T.map y))) = T.turn y p * imQ (direction he' u' y) := by
  have h1 : T.unit y * star (T.unit y) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hT.norm_unit]
    simp
  change rotQ (T.matrix y) _ * T.unit y = rotQ (T.matrix y) p * T.unit y * _
  rw [hT.imQ_direction, rotQ_mul (hT.mul_transpose y) (hT.det_eq_one y), rotQ_imQ, mul_assoc,
    mul_assoc, ← mul_assoc (T.unit y), ← mul_assoc (T.unit y), h1, one_mul]

/-- The spinors depend smoothly on the point. -/
theorem contMDiff_turn (hT : T.Carries he u he' u') :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ T.turn :=
  contMDiff_turnSpinor hT.contMDiff_matrix hT.contMDiff_unit

/-- The derivatives of a carried function. -/
theorem pathDeriv_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hT : T.Carries he u he' u') {f : ℝ → Y → W} {t : ℝ} {y : Y}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => f p.1 p.2) (t, T.map y))
    (h : ℍ[ℝ]) : pathDeriv e' (fun t y => f t (T.map y)) t y h =
      pathDeriv e f t (T.map y) (rotQ (T.matrix y)ᵀ h) :=
  pathDeriv_comp_map (T.map.contMDiff.mdifferentiableAt (by simp)) (hT.mfderiv_frame y)
    (hf.comp (T.map y) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) h

/-- **The derivatives of a carried spinor.** -/
theorem pathDeriv_spinor (hT : T.Carries he u he' u') {t : ℝ} {y : Y}
    (hσ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => σ p.1 p.2)
      (t, T.map y)) (h : ℍ[ℝ]) : pathDeriv e' (T.spinor σ) t y h =
      T.turn y (pathDeriv e σ t (T.map y) (rotQ (T.matrix y)ᵀ h)) +
        pathDeriv e' (fun _ => T.turn) t y h (σ t (T.map y)) := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ])
      (fun p : ℝ × Y => σ p.1 (T.map p.2)) (t, y) :=
    hσ.comp (t, y) (mdifferentiableAt_fst.prodMk
      ((T.map.contMDiff.mdifferentiableAt (by simp)).comp (t, y) mdifferentiableAt_snd))
  have h2 := VortexSurface.pathDeriv_bilin (e := e') (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (t := t) (y := y)
    (f := fun _ => T.turn) (g := fun t y => σ t (T.map y))
    ((hT.contMDiff_turn.comp contMDiff_snd).mdifferentiableAt (by simp)) h1 h
  rw [hT.pathDeriv_comp hσ] at h2
  exact h2.trans (add_comm _ _)

/-- The gradient of a carried function. -/
theorem pathGradient_comp (hT : T.Carries he u he' u') {f : ℝ → Y → ℝ} {t : ℝ} {y : Y}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => f p.1 p.2)
      (t, T.map y)) : pathGradient e' (fun t y => f t (T.map y)) t y =
        rotQ (T.matrix y) (pathGradient e f t (T.map y)) := by
  simp only [pathGradient, hT.pathDeriv_comp hf, Fin.sum_univ_four]
  ext <;> simp [pathDeriv, rotQ, imVec, components_unit, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

/-- **The Dirac operator in the other frame.** -/
theorem pathDirac_eq (hT : T.Carries he u he' u')
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) (t : ℝ) (y : Y) :
    pathDirac he' u' (T.form P) (T.spinor σ) t y = T.turn y (pathDirac he u P σ t (T.map y)) := by
  have h1 := hT.dirac_eq (hσ.comp (contMDiff_const.prodMk contMDiff_id)) (φ := σ t) y
  have h2 : deriv (fun s => T.spinor σ s y) t = T.turn y (deriv (fun s => σ s (T.map y)) t) :=
    ((T.turn y).hasFDerivAt.comp_hasDerivAt t ((hσ.comp (contMDiff_id.prodMk
      contMDiff_const)).contDiff.differentiable (by simp) t).hasDerivAt).deriv
  have h3 := LargeField.dirac_add_form (he := he') (u := u') 0 (T.base y) (y := y)
    (T.spinor σ t y) fun i => frameDeriv e' i (T.spinor σ t) y
  rw [zero_add] at h3
  rw [pathDirac, pathDirac, h2, map_sub, map_sub, map_smul, hT.turn_mul_direction, hT.turn_mul,
    ← h1, rotQ_star]
  have h4 : star (T.form P t y) = star (rotQ (T.matrix y) (P t (T.map y))) - imQ (T.base y) := by
    rw [form, star_add, LargeField.star_imQ, sub_eq_add_neg]
  change _ =
    _ - dirac he' u' y (T.base y) (T.spinor σ t y) (fun i => frameDeriv e' i (T.spinor σ t) y) - _
  rw [h3, h4, sub_mul, sub_mul, smul_sub]
  change _ = _ - _ - (1 / 2 : ℝ) • (_ * T.spinor σ t y * _)
  abel

/-- Carried functions have bounded derivatives. -/
theorem hasBoundedDerivs_comp [CompactSpace Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hT : T.Carries he u he' u') {f : ℝ → Y → W} (hf : HasBoundedDerivs e f) :
    HasBoundedDerivs e' fun t y => f t (T.map y) :=
  hf.clm_comp_map he he' T.map.contMDiff hT.contMDiff_matrix hT.mfderiv_frame
    (c := fun _ => .id ℝ W) contMDiff_const

/-- Carried spinors have bounded derivatives. -/
theorem hasBoundedDerivs_spinor [CompactSpace Y] (hT : T.Carries he u he' u')
    (hσ : HasBoundedDerivs e σ) : HasBoundedDerivs e' (T.spinor σ) :=
  hσ.clm_comp_map he he' T.map.contMDiff hT.contMDiff_matrix hT.mfderiv_frame hT.contMDiff_turn

/-- Carried one-forms have bounded derivatives. -/
theorem hasBoundedDerivs_form [CompactSpace Y] (hT : T.Carries he u he' u')
    (hP : HasBoundedDerivs e P) : HasBoundedDerivs e' (T.form P) := by
  have h1 := hP.clm_comp_map he he' T.map.contMDiff hT.contMDiff_matrix hT.mfderiv_frame
    (contMDiff_turnSpinor hT.contMDiff_matrix (contMDiff_const (c := 1)))
  have h2 := (h1.prodMk he' (hasBoundedDerivs_const he'
    (imQCLM.contMDiff.comp hT.contMDiff_base))).comp he' (contDiff_fst.add contDiff_snd)
  exact (funext₂ fun t y => congrArg (· + imQ (T.base y)) (mul_one _).symm : T.form P = _) ▸ h2

/-- **The isometry keeps the volume.** -/
theorem measurePreserving_map [SigmaCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (hT : T.Carries he u he' u') : MeasurePreserving T.map (frameVolume e') (frameVolume e) := by
  have h1 := frameVolume_matrix_smul_of_abs_det_eq_one he (A := fun y => T.matrix (T.map.symm y))
    fun y => by rw [hT.det_eq_one, abs_one]
  rw [← h1]
  exact measurePreserving_of_diffeomorph fun y i => by
    rw [hT.mfderiv_frame, T.map.symm_apply_apply]

end FrameTurn.Carries

end SeibergWitten.VortexSurface
