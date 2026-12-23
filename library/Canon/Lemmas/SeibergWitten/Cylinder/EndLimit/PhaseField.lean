/-
Fields in the unitary gauge moved by phases converge with the phases.
-/
import Canon.Lemmas.Analysis.SquareMeanCauchy
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.Reading

/-!
# Fields moved by phases

The image of the constant solution plus a field under a phase `exp (i σ)` is the rotated spinor
and the one-form moved by `2 dσ`, so its derivatives are products of the derivatives of the field
and of `σ` with bounded functions.  If the field is uniformly bounded and it, `σ` and their
derivatives, the second ones of `σ` included, are Cauchy in square mean on a compact set, so are
the image and its derivatives.

## Main results

* `SeibergWitten.Cylinder.squareMeanCauchy_phaseImage`: the convergence.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The quaternion by which a phase multiplies the spinor. -/
private def phaseUnit (s : ℝ) : ℍ[ℝ] :=
  Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imQ (Pi.single 0 1)

/-- A phase is a multiplication. -/
private theorem phaseRotate_eq_mul (s : ℝ) (ψ : ℍ[ℝ]) :
    phaseRotate (Real.cos s) (Real.sin s) ψ = ψ * phaseUnit s := by
  ext <;> simp only [phaseUnit, mul_add, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, mul_smul_comm, Quaternion.re_smul, Quaternion.imI_smul,
    Quaternion.imJ_smul, Quaternion.imK_smul, mul_one] <;>
    simp [phaseRotate, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The multiplier is bounded. -/
private theorem norm_phaseUnit_le (s : ℝ) : ‖phaseUnit s‖ ≤ 2 := by
  have h : ‖imQ (Pi.single 0 1 : Fin 3 → ℝ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self]
    simp [Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, h, norm_one, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [Real.abs_cos_le_one s, Real.abs_sin_le_one s]

/-- Its derivative. -/
private theorem hasDerivAt_phaseUnit (s : ℝ) :
    HasDerivAt phaseUnit (phaseUnit (s + Real.pi / 2)) s := by
  rw [phaseUnit, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  exact ((Real.hasDerivAt_cos s).smul_const _).add ((Real.hasDerivAt_sin s).smul_const _)

/-- It is Lipschitz. -/
private theorem norm_phaseUnit_sub_le (s t : ℝ) : ‖phaseUnit s - phaseUnit t‖ ≤ 2 * ‖s - t‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hasDerivAt_phaseUnit x).hasDerivWithinAt) (fun _ _ => norm_phaseUnit_le _)
    (mem_univ t) (mem_univ s)

variable {K : Set (Fin 3 → ℝ)}

/-- A continuous function on a compact set is square integrable there and bounded. -/
theorem memLp_restrict_of_continuousOn {V : Type*} [NormedAddCommGroup V] (hK : IsCompact K)
    {f : (Fin 3 → ℝ) → V} (hf : ContinuousOn f K) :
    MemLp f 2 (volume.restrict K) ∧ ∃ C : ℝ, ∀ᵐ y ∂volume.restrict K, ‖f y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hb := ae_restrict_of_forall_mem (μ := volume) hK.measurableSet hC
  exact ⟨MemLp.of_bound (hf.aestronglyMeasurable_of_isCompact hK hK.measurableSet) C hb, C, hb⟩

variable {O : Set (Fin 3 → ℝ)} {σ : ℕ → (Fin 3 → ℝ) → ℝ} {W : ℕ → (Fin 3 → ℝ) → C₇} {S : ℝ}

/-- The multipliers of converging phases converge. -/
private theorem squareMeanCauchy_phaseUnit (hK : IsCompact K) (hσc : ∀ n, ContinuousOn (σ n) K)
    (hσ0 : SquareMeanCauchy (volume.restrict K) σ) (a : ℝ) :
    SquareMeanCauchy (volume.restrict K) fun n y => phaseUnit (σ n y + a) :=
  hσ0.mono_bound (fun n => (memLp_restrict_of_continuousOn hK
    ((continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_phaseUnit x).continuousAt).comp_continuousOn
      ((hσc n).add continuousOn_const))).1) 2 fun n k =>
    ae_of_all _ fun y => (norm_phaseUnit_sub_le _ _).trans_eq (by rw [add_sub_add_right_eq_sub])

/-- The rotated spinors converge, and are bounded. -/
private theorem squareMeanCauchy_spinor (hK : IsCompact K) (hσc : ∀ n, ContinuousOn (σ n) K)
    (hσ0 : SquareMeanCauchy (volume.restrict K) σ) (hW0 : SquareMeanCauchy (volume.restrict K) W)
    (hS : ∀ n, ∀ y ∈ K, ‖W n y‖ ≤ S) (c : ℍ[ℝ]) (a : ℝ) :
    SquareMeanCauchy (volume.restrict K)
        (fun n y => (c + (W n y).1) * phaseUnit (σ n y + a)) ∧
      ∀ n, ∀ᵐ y ∂volume.restrict K, ‖(c + (W n y).1) * phaseUnit (σ n y + a)‖ ≤ (‖c‖ + S) * 2 := by
  have hZ : SquareMeanCauchy (volume.restrict K) fun n y => c + (W n y).1 :=
    (SquareMeanCauchy.const (memLp_restrict_of_continuousOn hK continuousOn_const).1).add
      (hW0.clm (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)))
  have hZb : ∀ n, ∀ᵐ y ∂volume.restrict K, ‖c + (W n y).1‖ ≤ ‖c‖ + S := fun n =>
    ae_restrict_of_forall_mem hK.measurableSet fun y hy =>
      (norm_add_le _ _).trans (add_le_add le_rfl ((norm_fst_le (W n y)).trans (hS n y hy)))
  refine ⟨hZ.bilin (squareMeanCauchy_phaseUnit hK hσc hσ0 a) (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hZb
    fun n => ⟨2, ae_of_all _ fun y => norm_phaseUnit_le _⟩, fun n => ?_⟩
  filter_upwards [hZb n] with y h1
  exact (norm_mul_le _ _).trans
    (mul_le_mul h1 (norm_phaseUnit_le _) (norm_nonneg _) ((norm_nonneg _).trans h1))

/-- The derivatives of the rotated spinors converge. -/
private theorem squareMeanCauchy_spinorDeriv (hK : IsCompact K)
    (hσc : ∀ n, ContinuousOn (σ n) K) (hσc1 : ∀ n, ContinuousOn (fderiv ℝ (σ n)) K)
    (hWc1 : ∀ n, ContinuousOn (fderiv ℝ (W n)) K)
    (hσ0 : SquareMeanCauchy (volume.restrict K) σ)
    (hσ1 : SquareMeanCauchy (volume.restrict K) fun n => fderiv ℝ (σ n))
    (hW0 : SquareMeanCauchy (volume.restrict K) W)
    (hW1 : SquareMeanCauchy (volume.restrict K) fun n => fderiv ℝ (W n))
    (hS : ∀ n, ∀ y ∈ K, ‖W n y‖ ≤ S) (c : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    SquareMeanCauchy (volume.restrict K) fun n y => (fderiv ℝ (W n) y v).1 * phaseUnit (σ n y + 0) +
      fderiv ℝ (σ n) y v • ((c + (W n y).1) * phaseUnit (σ n y + Real.pi / 2)) := by
  obtain ⟨hX, hXb⟩ := squareMeanCauchy_spinor hK hσc hσ0 hW0 hS c (Real.pi / 2)
  let P : ((Fin 3 → ℝ) →L[ℝ] C₇) →L[ℝ] ℍ[ℝ] :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp (ContinuousLinearMap.apply ℝ C₇ v)
  have hP : ∀ L, P L = (L v).1 := fun L => rfl
  have hdW : SquareMeanCauchy (volume.restrict K) fun n y => (fderiv ℝ (W n) y v).1 :=
    (hW1.clm P).congr fun n => ae_of_all _ fun y => hP _
  have hdWb : ∀ n, ∃ C : ℝ, ∀ᵐ y ∂volume.restrict K, ‖(fderiv ℝ (W n) y v).1‖ ≤ C := fun n =>
    (memLp_restrict_of_continuousOn hK
      (continuous_fst.comp_continuousOn ((hWc1 n).clm_apply continuousOn_const))).2
  have hdσ : SquareMeanCauchy (volume.restrict K) fun n y => fderiv ℝ (σ n) y v :=
    (hσ1.clm (ContinuousLinearMap.apply ℝ ℝ v)).congr fun n => ae_of_all _ fun y => by simp
  have hdσb : ∀ n, ∃ C : ℝ, ∀ᵐ y ∂volume.restrict K, ‖fderiv ℝ (σ n) y v‖ ≤ C := fun n =>
    (memLp_restrict_of_continuousOn hK ((hσc1 n).clm_apply continuousOn_const)).2
  have h1 := (squareMeanCauchy_phaseUnit hK hσc hσ0 0).bilin hdW
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (fun n => ae_of_all _ fun y => norm_phaseUnit_le _) hdWb
  have h2 := hX.bilin hdσ (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]).flip hXb hdσb
  refine (h1.add h2).congr fun n => ae_of_all _ fun y => ?_
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.lsmul_apply]

/-- **Images by phases converge** with the phases and the fields. -/
theorem squareMeanCauchy_phaseImage (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (r : ℝ)
    (hσ : ∀ n, ContDiffOn ℝ ∞ (σ n) O) (hW : ∀ n, ContDiffOn ℝ 2 (W n) O)
    (hS : ∀ n, ∀ y ∈ K, ‖W n y‖ ≤ S) (hσ0 : SquareMeanCauchy (volume.restrict K) σ)
    (hσ1 : SquareMeanCauchy (volume.restrict K) fun n => fderiv ℝ (σ n))
    (hσ2 : SquareMeanCauchy (volume.restrict K) fun n => fderiv ℝ (fderiv ℝ (σ n)))
    (hW0 : SquareMeanCauchy (volume.restrict K) W)
    (hW1 : SquareMeanCauchy (volume.restrict K) fun n => fderiv ℝ (W n)) :
    SquareMeanCauchy (volume.restrict K) (fun n y =>
      ((gaugedFlat (fun x => Complex.exp (σ n x * Complex.I)) (addReference r (W n)) y,
        fun i => fderiv ℝ (gaugedFlat (fun x => Complex.exp (σ n x * Complex.I))
          (addReference r (W n))) y (Pi.single i 1)) : C₇ × (Fin 3 → C₇))) := by
  have hσd : ∀ n, ∀ y ∈ O, DifferentiableAt ℝ (σ n) y := fun n y hy =>
    ((hσ n).differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy)
  have hσ' : ∀ n, ContDiffOn ℝ ∞ (fderiv ℝ (σ n)) O := fun n =>
    (hσ n).fderiv_of_isOpen hO (by simp)
  have hσc := fun n => (hσ n).continuousOn.mono hKO
  have hσc1 := fun n => (hσ' n).continuousOn.mono hKO
  have hWc1 : ∀ n, ContinuousOn (fderiv ℝ (W n)) K := fun n =>
    ((hW n).continuousOn_fderiv_of_isOpen hO (by norm_num)).mono hKO
  have hX₂ : SquareMeanCauchy (volume.restrict K) fun n y j =>
      (W n y).2 j + 2 * fderiv ℝ (σ n) y (Pi.single j 1) := SquareMeanCauchy.pi fun j =>
    (hW0.clm ((ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)))).add
      (hσ1.clm ((2 : ℝ) • ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : Fin 3 → ℝ)))
  have hD₂ : ∀ i : Fin 3, SquareMeanCauchy (volume.restrict K) fun n y j =>
      (fderiv ℝ (W n) y (Pi.single i 1)).2 j +
        2 * fderiv ℝ (fderiv ℝ (σ n)) y (Pi.single i 1) (Pi.single j 1) := fun i =>
    SquareMeanCauchy.pi fun j => (hW1.clm ((ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp
        (ContinuousLinearMap.apply ℝ C₇ (Pi.single i 1 : Fin 3 → ℝ))))).add
      (hσ2.clm ((2 : ℝ) • (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : Fin 3 → ℝ)).comp
          (ContinuousLinearMap.apply ℝ ((Fin 3 → ℝ) →L[ℝ] ℝ) (Pi.single i 1 : Fin 3 → ℝ))))
  refine (((squareMeanCauchy_spinor hK hσc hσ0 hW0 hS ((2 * √r : ℝ) : ℍ[ℝ]) 0).1.prodMk
    hX₂).prodMk (SquareMeanCauchy.pi fun i : Fin 3 =>
      (squareMeanCauchy_spinorDeriv hK hσc hσc1 hWc1 hσ0 hσ1 hW0 hW1 hS ((2 * √r : ℝ) : ℍ[ℝ])
        (Pi.single i 1)).prodMk (hD₂ i))).congr fun n =>
    ae_restrict_of_forall_mem hK.measurableSet fun y hy => ?_
  have hev : gaugedFlat (fun x => Complex.exp (σ n x * Complex.I)) (addReference r (W n)) =ᶠ[𝓝 y]
      fun x => ((((2 * √r : ℝ) : ℍ[ℝ]) + (W n x).1) * phaseUnit (σ n x),
        fun j => (W n x).2 j + 2 * fderiv ℝ (σ n) x (Pi.single j 1)) := by
    filter_upwards [hO.mem_nhds (hKO hy)] with x hx
    rw [gaugedFlat_exp _ (hσd n x hx), phaseRotate_eq_mul]
    rfl
  have hWy : HasFDerivAt (W n) _ y := (((hW n).differentiableOn (by norm_num)).differentiableAt
    (hO.mem_nhds (hKO hy))).hasFDerivAt
  have hσy := (hσd n y (hKO hy)).hasFDerivAt
  have hσy2 := (((hσ' n).differentiableOn (by simp)).differentiableAt
    (hO.mem_nhds (hKO hy))).hasFDerivAt
  have hg : HasFDerivAt (fun x => phaseUnit (σ n x)) _ y :=
    (hasDerivAt_phaseUnit (σ n y)).hasFDerivAt.comp y hσy
  have h1 := ((hWy.fst).const_add ((2 * √r : ℝ) : ℍ[ℝ])).fun_mul' hg
  have h2 : HasFDerivAt (fun x j => (W n x).2 j + 2 * fderiv ℝ (σ n) x (Pi.single j 1))
      (ContinuousLinearMap.pi fun j => ((ContinuousLinearMap.proj j).comp
        ((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp (fderiv ℝ (W n) y))) +
        (2 : ℝ) • (fderiv ℝ (fderiv ℝ (σ n)) y).flip (Pi.single j 1)) y :=
    hasFDerivAt_pi.2 fun j => ((hasFDerivAt_pi'.1 hWy.snd) j).add (by
      simpa using ((hσy2.clm_apply
        (hasFDerivAt_const (Pi.single j 1 : Fin 3 → ℝ) y)).const_mul 2))
  dsimp only
  rw [hev.eq_of_nhds, hev.fderiv_eq, (h1.prodMk h2).fderiv]
  refine Prod.ext (by simp) (funext fun i => Prod.ext ?_ ?_)
  · simp [add_comm]
  · funext j
    simp

end SeibergWitten.Cylinder

end
