/-
Bounds for the derivatives of the curvature of the vacuum.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.VacuumCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexDerivative

/-!
# Bounds for the curvature of the vacuum

The curvature of the vacuum on the product of the line with a three-manifold depends on the field of
planes `v` only. If all derivatives of this field are bounded, so are those of the curvature.

## Main results

* `SeibergWitten.VortexSurface.hasBoundedDerivs_pathCurvature`: the curvature of a bounded one-form.
* `SeibergWitten.VortexSurface.exists_hasBoundedDerivs_vacuumCurvature`: that of the vacuum.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P : ℝ → Y → ℍ[ℝ]}
  [CompactSpace Y]

/-- The terms of order zero of the Dirac operator, for a spinor with bounded derivatives. -/
theorem hasBoundedDerivs_dirac
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hσ : HasBoundedDerivs e σ) :
    HasBoundedDerivs e fun t y => dirac he u y 0 (σ t y) 0 := by
  have h1 (q : ℍ[ℝ]) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => dirac he u y 0 q 0 := by
    have h2 := (contMDiff_pathDirac (P := 0) (φ := fun _ _ => q) hn contMDiff_const
      contMDiff_const).comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)
    refine h2.neg.congr fun y => ?_
    have h3 : (fun i => frameDeriv e i (fun _ : Y => q) y) = 0 :=
      funext fun i => FrameHodge.frameDeriv_constant q i y
    simp [pathDirac, h3]
  have h2 (t : ℝ) (y : Y) : dirac he u y 0 (σ t y) 0 =
      ∑ k, ⟪unit k, σ t y⟫ • dirac he u y 0 (unit k) 0 := by
    have h3 (q r : ℍ[ℝ]) : dirac he u y 0 (q + r) 0 = dirac he u y 0 q 0 + dirac he u y 0 r 0 := by
      rw [← dirac_add, add_zero]
    have h4 (c : ℝ) (q : ℍ[ℝ]) : dirac he u y 0 (c • q) 0 = c • dirac he u y 0 q 0 := by
      rw [← dirac_smul, smul_zero]
    let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := ⟨⟨fun q => dirac he u y 0 q 0, h3⟩, h4⟩
    have h5 := congrArg L (sum_inner_unit_smul (σ t y))
    rw [map_sum] at h5
    simp only [map_smul] at h5
    exact h5.symm
  simp only [h2]
  have h3 := hσ.prodMk he (HasBoundedDerivs.pi he fun k =>
    hasBoundedDerivs_const he (h1 (unit k)))
  have h4 (k : Fin 4) : ContDiff ℝ ∞ fun x : ℍ[ℝ] × (Fin 4 → ℍ[ℝ]) => x.2 k :=
    (contDiff_apply ℝ ℍ[ℝ] k).comp contDiff_snd
  exact h3.comp he (Φ := fun x : ℍ[ℝ] × (Fin 4 → ℍ[ℝ]) => ∑ k, ⟪unit k, x.1⟫ • x.2 k)
    (ContDiff.sum fun k _ => (contDiff_const.inner ℝ contDiff_fst).smul (h4 k))

/-- The curvature of a one-form with bounded derivatives. -/
theorem hasBoundedDerivs_pathCurvature (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hP : HasBoundedDerivs e P) : HasBoundedDerivs e (pathCurvature he u P) := by
  have h1 (i j l : Fin 3) : HasBoundedDerivs e fun _ => structureFunction he i j l :=
    hasBoundedDerivs_const he (contMDiff_structureFunction he i j l)
  have h2 (i j : Fin 3) : HasBoundedDerivs e fun _ => areaComponent e (direction he u) i j :=
    hasBoundedDerivs_const he (contMDiff_areaComponent he hn i j)
  have h3 (t : ℝ) (y : Y) : pathCurvature he u P t y =
      imQ fun k => imPart (pathDeriv e P t y (unit 0)) k - (pathDeriv e P t y (unit k.succ)).re +
        (imPart (pathDeriv e P t y (unit (k + 1).succ)) (k + 2) -
          imPart (pathDeriv e P t y (unit (k + 2).succ)) (k + 1) -
            ∑ l, structureFunction he (k + 1) (k + 2) l y * imPart (P t y) l -
              areaComponent e (direction he u) (k + 1) (k + 2) y) := by
    simp only [pathDeriv_unit_zero, pathDeriv_unit_succ]
    exact pathCurvature_eq (hP.contMDiff.mdifferentiableAt (by simp))
  have h4 := ((HasBoundedDerivs.pi he fun k : Fin 3 => HasBoundedDerivs.pi he fun l : Fin 3 =>
    h1 (k + 1) (k + 2) l).prodMk he (HasBoundedDerivs.pi he fun k : Fin 3 =>
      h2 (k + 1) (k + 2))).prodMk he (hP.prodMk he (HasBoundedDerivs.pi he fun k : Fin 4 =>
        hP.pathDeriv he k))
  have hI (i : Fin 3) : ContDiff ℝ ∞ fun q : ℍ[ℝ] => imPart q i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp imVecCLM).contDiff
  have hR : ContDiff ℝ ∞ fun q : ℍ[ℝ] => q.re := by
    have h5 : (fun q : ℍ[ℝ] => q.re) = innerSL ℝ (1 : ℍ[ℝ]) := by
      funext q
      simp [Quaternion.inner_def]
    rw [h5]
    exact (innerSL ℝ (1 : ℍ[ℝ])).contDiff
  have h5 (k : Fin 4) : ContDiff ℝ ∞
      fun x : ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℍ[ℝ] × (Fin 4 → ℍ[ℝ])) => x.2.2 k :=
    (contDiff_apply ℝ ℍ[ℝ] k).comp (contDiff_snd.comp contDiff_snd)
  have h6 (k l : Fin 3) : ContDiff ℝ ∞
      fun x : ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℍ[ℝ] × (Fin 4 → ℍ[ℝ])) => x.1.1 k l :=
    (contDiff_apply_apply ℝ ℝ k l).comp (contDiff_fst.comp contDiff_fst)
  have h7 (k : Fin 3) : ContDiff ℝ ∞
      fun x : ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℍ[ℝ] × (Fin 4 → ℍ[ℝ])) => x.1.2 k :=
    (contDiff_apply ℝ ℝ k).comp (contDiff_snd.comp contDiff_fst)
  have h8 : pathCurvature he u P = fun t y => _ := funext₂ h3
  rw [h8]
  exact h4.comp he (Φ := fun x : ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℍ[ℝ] × (Fin 4 → ℍ[ℝ])) =>
    imQ fun k => imPart (x.2.2 0) k - (x.2.2 k.succ).re + (imPart (x.2.2 (k + 1).succ) (k + 2) -
      imPart (x.2.2 (k + 2).succ) (k + 1) - ∑ l, x.1.1 k l * imPart x.2.1 l - x.1.2 k))
    (imQCLM.contDiff.comp (contDiff_pi.2 fun k => (((hI k).comp (h5 0)).sub
      (hR.comp (h5 k.succ))).add (((((hI (k + 2)).comp (h5 (k + 1).succ)).sub
        ((hI (k + 1)).comp (h5 (k + 2).succ))).sub (ContDiff.sum fun l _ => (h6 k l).mul
          ((hI l).comp (contDiff_fst.comp contDiff_snd)))).sub (h7 k))))

/-- Where a section with bounded derivatives is not small, the connection of its vacuum is the
restriction of one with bounded derivatives. -/
theorem exists_hasBoundedDerivs_vacuumForm
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hv : HasBoundedDerivs e v)
    (hσ : HasBoundedDerivs e σ) : ∃ P : ℝ → Y → ℍ[ℝ], HasBoundedDerivs e P ∧
      ∀ t y, 1 / 8 ≤ ‖σ t y‖ ^ 2 → vacuumForm he u v σ t y = P t y := by
  have h1 := ((hv.prodMk he (hasBoundedDerivs_const he hn)).prodMk he
    (hσ.prodMk he (hasBoundedDerivs_dirac hn hσ))).prodMk he
      (HasBoundedDerivs.pi he fun k => hσ.pathDeriv he k)
  have h2 (q : ℍ[ℝ]) : 0 < ‖q‖ ^ 2 + Real.smoothTransition (1 - 8 * ‖q‖ ^ 2) := by
    obtain rfl | hq := eq_or_ne q 0
    · simp
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 hq) 2)
        (Real.smoothTransition.nonneg _)
  refine ⟨_, h1.comp he (Φ := fun x : (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℍ[ℝ] × ℍ[ℝ])) ×
    (Fin 4 → ℍ[ℝ]) => (‖x.1.2.1‖ ^ 2 + Real.smoothTransition (1 - 8 * ‖x.1.2.1‖ ^ 2))⁻¹ •
      star (star (∑ k, (2 * ⟪x.2 k, x.1.2.1⟫) • unit k) * imQ x.1.1.1 -
        (2 : ℝ) • ((∑ k, star (unit k) * x.2 k - x.1.2.2) * imQ x.1.1.2 * star x.1.2.1))) ?_, ?_⟩
  · have h3 : ContDiff ℝ ∞ fun x : (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℍ[ℝ] × ℍ[ℝ])) ×
        (Fin 4 → ℍ[ℝ]) => x.1.2.1 := contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
    have h4 : ContDiff ℝ ∞ fun x : (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℍ[ℝ] × ℍ[ℝ])) ×
        (Fin 4 → ℍ[ℝ]) => x.1.2.2 := contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
    have h5 (k : Fin 4) : ContDiff ℝ ∞ fun x : (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℍ[ℝ] × ℍ[ℝ])) ×
        (Fin 4 → ℍ[ℝ]) => x.2 k := (contDiff_apply ℝ ℍ[ℝ] k).comp contDiff_snd
    have h6 : ContDiff ℝ ∞ fun x : (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℍ[ℝ] × ℍ[ℝ])) ×
        (Fin 4 → ℍ[ℝ]) => imQ x.1.1.1 :=
      imQCLM.contDiff.comp (contDiff_fst.comp (contDiff_fst.comp contDiff_fst))
    have h7 : ContDiff ℝ ∞ fun x : (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × (ℍ[ℝ] × ℍ[ℝ])) ×
        (Fin 4 → ℍ[ℝ]) => imQ x.1.1.2 :=
      imQCLM.contDiff.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
    have h8 := h3.norm_sq ℝ
    have h9 := starQuaternionCLM.contDiff (n := ∞)
    refine (((h8.add (Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul h8)))).inv fun x => (h2 _).ne').smul (h9.comp (((h9.comp
        (ContDiff.sum fun k _ => ((contDiff_const.mul ((h5 k).inner ℝ h3)).smul
          contDiff_const))).mul h6).sub ((((ContDiff.sum fun k _ =>
            contDiff_const.mul (h5 k)).sub h4).mul h7).mul (h9.comp h3) |>.const_smul 2))))
  · intro t y h
    have h3 : pathDirac he u 0 σ t y =
        ∑ k, star (unit k) * pathDeriv e σ t y (unit k) - dirac he u y 0 (σ t y) 0 := by
      simp [pathDirac_eq_sum, spinorDeriv]
    rw [vacuumForm, h3, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero, two_mul,
      ← two_smul ℝ, pathGradient]
    simp only [pathDeriv_norm_sq (hσ.contMDiff.mdifferentiableAt (by simp) :
      MDifferentiableAt _ _ _ (t, y))]

/-- One of four given sections of the line bundle is not small. -/
theorem exists_lt_norm_sq_alphaPart {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) :
    ∃ k, 1 / 8 < ‖alphaPart v n (unit k)‖ ^ 2 := by
  by_contra! h
  obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero v n
  set w := alphaPart v n q with hw
  have hwv : imQ v * w = w * imQ n := imQ_mul_alphaPart hv hn
  have h1 : ∑ k, ⟪unit k, w⟫ ^ 2 = ‖w‖ ^ 2 := by
    have h2 := unitBasis.sum_sq_norm_inner_right w
    simpa only [unitBasis_apply, Real.norm_eq_abs, sq_abs] using h2
  have h2 (k : Fin 4) : ⟪unit k, w⟫ ^ 2 ≤ 1 / 8 * ‖w‖ ^ 2 := by
    rw [← inner_alphaPart_left hv hn hwv, ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (h k) (sq_nonneg _)
  have h3 := Finset.sum_le_sum fun (k : Fin 4) (_ : k ∈ Finset.univ) => h2 k
  rw [h1] at h3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  push_cast at h3
  have h4 := pow_pos (norm_pos_iff.2 hq) 2
  linarith

/-- **The curvature of the vacuum** and its derivatives are bounded, if those of the planes are. -/
theorem exists_hasBoundedDerivs_vacuumCurvature
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : HasBoundedDerivs e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) :
    ∃ c : ℝ → Y → Fin 3 → ℝ, HasBoundedDerivs e c ∧ ∀ σ : ℝ → Y → ℍ[ℝ],
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => σ p.1 p.2) →
      (∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) → ∀ t y, σ t y ≠ 0 →
        pathCurvature he u (vacuumForm he u v σ) t y = imQ (c t y) := by
  obtain ⟨c, hc, h1⟩ := exists_pathCurvature_vacuumForm_eq (he := he) hn hn1 hv.contMDiff hv1
  let τ (k : Fin 4) (t : ℝ) (y : Y) : ℍ[ℝ] := alphaPart (v t y) (direction he u y) (unit k)
  have hτ (k : Fin 4) : HasBoundedDerivs e (τ k) :=
    (hv.prodMk he (hasBoundedDerivs_const he hn)).comp he
      (Φ := fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) => alphaPart x.1 x.2 (unit k))
      ((contDiff_const.sub (((imQCLM.contDiff.comp contDiff_fst).mul contDiff_const).mul
        (imQCLM.contDiff.comp contDiff_snd))).const_smul (1 / 2 : ℝ))
  choose P hP h2 using fun k => exists_hasBoundedDerivs_vacuumForm hn hv (hτ k)
  have h3 (k : Fin 4) : HasBoundedDerivs e fun t y => imPart (pathCurvature he u (P k) t y) :=
    (hasBoundedDerivs_pathCurvature hn (hP k)).comp he imVecCLM.contDiff
  refine ⟨c, ⟨hc, fun l => ?_⟩, h1⟩
  choose C hC using fun k => (h3 k).exists_norm_le l
  refine ⟨∑ k, |C k|, fun t y => ?_⟩
  obtain ⟨k, hk⟩ := exists_lt_norm_sq_alphaPart (hv1 t y) (hn1 y)
  have h4 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), 1 / 8 < ‖τ k q.1 q.2‖ ^ 2 :=
    ((hτ k).contMDiff.continuous.norm.pow 2).continuousAt.eventually_const_lt hk
  have h5 : ∀ᶠ q : ℝ × Y in 𝓝 (t, y), c q.1 q.2 = imPart (pathCurvature he u (P k) q.1 q.2) := by
    filter_upwards [h4.eventually_nhds] with q hq
    have h6 := h1 (τ k) (hτ k).contMDiff (fun t y => imQ_mul_alphaPart (hv1 t y) (hn1 y)) q.1 q.2
      fun h0 => by
        have h7 := hq.self_of_nhds
        rw [h0] at h7
        norm_num at h7
    rw [pathCurvature_congr (hq.mono fun r hr => h2 k r.1 r.2 hr.le)] at h6
    rw [h6]
    exact (imVec_imQ (c q.1 q.2)).symm
  have h6 := (pathDerivs_congr (e := e) (f := c)
    (g := fun t y => imPart (pathCurvature he u (P k) t y)) h5 l).self_of_nhds
  rw [h6]
  exact (hC k t y).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))

end SeibergWitten.VortexSurface
