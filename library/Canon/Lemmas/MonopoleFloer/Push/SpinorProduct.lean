/-
The complex scalar product of spinors over a closed manifold.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.MonopoleFloer.Push.PairGradient
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Transverse

/-!
# The complex scalar product of spinors

The complex scalar product of the spinors of two solutions measures the constant phase between them.
Its derivative is given by the gradients at both points, up to a real multiple of itself.

## Main definitions

* `MonopoleFloer.spinorProduct he u φ ψ`: the complex scalar product of two spinors.

## Main results

* `MonopoleFloer.spinorProduct_spinorSMul`: it is complex linear.
* `MonopoleFloer.hasDerivAt_spinorProduct`: its derivative on paths.
* `MonopoleFloer.exists_hasDerivAt_spinorProduct`: its derivative on solutions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction direction spinorSMul direction_sq_add_sq_add_sq
  spinorSMul_add spinorSMul_smul)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The complex scalar product of two spinors over the manifold, linear in the second one. -/
def spinorProduct (φ ψ : Y → ℍ[ℝ]) : ℂ :=
  ⟨fieldInner e (0, φ) (0, ψ),
    fieldInner e (0, fun y => spinorSMul (direction he u y) Complex.I (φ y)) (0, ψ)⟩

variable {he u} (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu0

/-- Multiplication by `i` is skew. -/
theorem fieldInner_spinorSMul_I (φ ψ : Y → ℍ[ℝ]) :
    fieldInner e (0, φ) (0, fun y => spinorSMul (direction he u y) Complex.I (ψ y)) =
      -fieldInner e (0, fun y => spinorSMul (direction he u y) Complex.I (φ y)) (0, ψ) := by
  rw [fieldInner, fieldInner, ← MeasureTheory.integral_neg]
  refine congrArg _ (funext fun y => ?_)
  have h1 := inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) Complex.norm_I
    (φ y) (spinorSMul (direction he u y) Complex.I (ψ y))
  rw [spinorSMul_I_I (direction_sq_add_sq_add_sq he u (hu0 y)), inner_neg_right] at h1
  simp [← h1]

/-- The sum of a scalar product and the one with the spinors exchanged is real. -/
theorem im_spinorProduct_add (φ ψ : Y → ℍ[ℝ]) :
    (spinorProduct he u φ ψ + spinorProduct he u ψ φ).im = 0 := by
  have h := fieldInner_comm (e := e) (0, fun y => spinorSMul (direction he u y) Complex.I (ψ y))
    (0, φ)
  rw [fieldInner_spinorSMul_I hu0] at h
  rw [Complex.add_im, spinorProduct, spinorProduct, h, add_neg_cancel]

/-- The square of a unit spinor. -/
theorem spinorProduct_self {c : BlownUp Y} (hc : IsConfiguration e c) :
    spinorProduct he u c.spinor c.spinor = 1 := by
  refine Complex.ext ?_ ?_
  · simpa [spinorProduct, fieldInner] using hc.2.2
  · simpa using im_spinorProduct_add (he := he) hu0 c.spinor c.spinor

variable [CompactSpace Y]

include hu

/-- Scalar products with complex multiples. -/
theorem spinorProduct_spinorSMul {φ ψ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (c : ℂ) :
    spinorProduct he u φ (fun y => spinorSMul (direction he u y) c (ψ y)) =
      c * spinorProduct he u φ ψ := by
  have hn := contMDiff_direction he u hu hu0
  have h1 {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
      fieldInner e (0, φ) (0, fun y => spinorSMul (direction he u y) c (ψ y)) =
        c.re * fieldInner e (0, φ) (0, ψ) - c.im *
          fieldInner e (0, fun y => spinorSMul (direction he u y) Complex.I (φ y)) (0, ψ) := by
    have h2 : ((0, fun y => spinorSMul (direction he u y) c (ψ y)) : Field Y) = c.re • (0, ψ) +
        c.im • (0, fun y => spinorSMul (direction he u y) Complex.I (ψ y)) := by
      refine Prod.ext (by simp) (funext fun y => ?_)
      simp [spinorSMul, mul_add, Quaternion.mul_coe_eq_smul, sub_eq_add_neg]
    have h3 : IsSmoothField ((0, ψ) : Field Y) := ⟨contMDiff_const, hψ⟩
    have h4 : IsSmoothField
        ((0, fun y => spinorSMul (direction he u y) Complex.I (ψ y)) : Field Y) :=
      ⟨contMDiff_const, contMDiff_spinorSMul hn contMDiff_const hψ⟩
    rw [h2, fieldInner_add_right he ⟨contMDiff_const, hφ⟩ (isSmoothField_smul h3 _)
      (isSmoothField_smul h4 _), fieldInner_comm _ (_ • _), fieldInner_smul_left,
      fieldInner_comm _ (_ • _), fieldInner_smul_left, fieldInner_comm _ (0, φ),
      fieldInner_comm _ (0, φ), fieldInner_spinorSMul_I hu0]
    ring
  have h5 : (fun y => spinorSMul (direction he u y) Complex.I
      (spinorSMul (direction he u y) Complex.I (φ y))) = -φ :=
    funext fun y => spinorSMul_I_I (direction_sq_add_sq_add_sq he u (hu0 y)) (φ y)
  have h6 : fieldInner e (0, -φ) (0, ψ) = -fieldInner e (0, φ) (0, ψ) := by
    have h := fieldInner_neg_right (e := e) (0, ψ) (0, φ)
    rwa [fieldInner_comm, fieldInner_comm _ (0, φ), Prod.neg_mk, neg_zero] at h
  refine Complex.ext ?_ ?_
  · exact h1 hφ
  · refine (h1 (contMDiff_spinorSMul hn contMDiff_const hφ)).trans ?_
    rw [h5, h6, Complex.mul_im, spinorProduct]
    ring

/-- Scalar products of converging spinors. -/
theorem tendsto_spinorProduct {φ ψ : ℕ → Y → ℍ[ℝ]} {φ₀ ψ₀ : Y → ℍ[ℝ]}
    (hφ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ i)) (hφ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ₀)
    (hψ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (ψ i)) (hψ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ₀)
    (h : Tendsto (fun i => fieldNorm e 0 (0, φ i - φ₀)) atTop (𝓝 0))
    (h' : Tendsto (fun i => fieldNorm e 0 (0, ψ i - ψ₀)) atTop (𝓝 0)) :
    Tendsto (fun i => spinorProduct he u (φ i) (ψ i)) atTop (𝓝 (spinorProduct he u φ₀ ψ₀)) := by
  have hn := contMDiff_direction he u hu hu0
  have h1 {φ : ℕ → Y → ℍ[ℝ]} {φ₀ : Y → ℍ[ℝ]} (hφ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ i))
      (hφ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ₀)
      (h : Tendsto (fun i => fieldNorm e 0 (0, φ i - φ₀)) atTop (𝓝 0)) :
      Tendsto (fun i => fieldInner e (0, φ i) (0, ψ i)) atTop
        (𝓝 (fieldInner e (0, φ₀) (0, ψ₀))) := by
    have hs {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
        IsSmoothField ((0, φ) : Field Y) := ⟨contMDiff_const, hφ⟩
    have h2 := (h.mul (h'.add_const (fieldNorm e 0 (0, ψ₀)))).add
      (h'.const_mul (fieldNorm e 0 (0, φ₀)))
    simp only [zero_mul, mul_zero, add_zero] at h2
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h2)
    have h3 : fieldInner e (0, φ i) (0, ψ i) - fieldInner e (0, φ₀) (0, ψ₀) =
        fieldInner e (0, φ i - φ₀) (0, ψ i) + fieldInner e (0, φ₀) (0, ψ i - ψ₀) := by
      have h4 := fieldInner_sub_left he (hs (hφ i)) (hs hφ₀) (hs (hψ i))
      have h5 := fieldInner_sub_left he (hs (hψ i)) (hs hψ₀) (hs hφ₀)
      rw [Prod.mk_sub_mk, sub_zero] at h4 h5
      rw [h4, fieldInner_comm _ (0, ψ i - ψ₀), h5, fieldInner_comm (0, ψ i) (0, φ₀),
        fieldInner_comm (0, ψ₀) (0, φ₀)]
      ring
    rw [h3]
    have h6 := fieldNorm_add_le he 0 (x := (0, ψ i - ψ₀)) (y := (0, ψ₀)) (hs ((hψ i).sub hψ₀))
      (hs hψ₀)
    rw [Prod.mk_add_mk, zero_add, sub_add_cancel] at h6
    exact (abs_add_le _ _).trans (add_le_add ((abs_fieldInner_le he (hs ((hφ i).sub hφ₀))
      (hs (hψ i))).trans (mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _)))
        (abs_fieldInner_le he (hs hφ₀) (hs ((hψ i).sub hψ₀))))
  have h2 (φ : Y → ℍ[ℝ]) :
      fieldNorm e 0 (0, fun y => spinorSMul (direction he u y) Complex.I (φ y)) =
        fieldNorm e 0 (0, φ) := by
    rw [← Real.sqrt_sq (show 0 ≤ fieldNorm e 0 (0, φ) from Real.sqrt_nonneg _), fieldNorm_zero_sq,
      ← Real.sqrt_sq (show 0 ≤ fieldNorm e 0 (0, fun y => _) from Real.sqrt_nonneg _),
      fieldNorm_zero_sq]
    simp [SeibergWitten.norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 _)) Complex.norm_I]
  have h3 (i : ℕ) : fieldNorm e 0 (0, (fun y => spinorSMul (direction he u y) Complex.I (φ i y)) -
      fun y => spinorSMul (direction he u y) Complex.I (φ₀ y)) = fieldNorm e 0 (0, φ i - φ₀) := by
    rw [← h2 (φ i - φ₀)]
    refine congrArg (fun φ => fieldNorm e 0 (0, φ)) (funext fun y => ?_)
    simp [spinorSMul, add_mul, sub_eq_add_neg, add_comm]
  exact (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp ((h1 hφ hφ₀ h).prodMk_nhds
    (h1 (fun i => contMDiff_spinorSMul hn contMDiff_const (hφ i))
      (contMDiff_spinorSMul hn contMDiff_const hφ₀) (by simpa only [h3] using h)))

/-- The derivative of the scalar product of two paths. -/
theorem hasDerivAt_spinorProduct {z w : ℝ → Field Y} (hz : IsSmoothFamily z)
    (hw : IsSmoothFamily w) (t : ℝ) :
    HasDerivAt (fun s => spinorProduct he u (z s).2 (w s).2)
      (spinorProduct he u (timeDeriv 1 z t).2 (w t).2 +
        spinorProduct he u (z t).2 (timeDeriv 1 w t).2) t := by
  have h1 {z : ℝ → Field Y} (hz : IsSmoothFamily z) :
      IsSmoothFamily fun s => ((0, (z s).2) : Field Y) := ⟨contMDiff_const, hz.2⟩
  have h2 := isSmoothFamily_turnField (he := he) (u := u) (contMDiff_direction he u hu hu0)
    (const_mem_gaugeGroup Complex.norm_I) (h1 hz)
  have h3 := (hasDerivAt_fieldInner_path he (h1 hz) (h1 hw) t).ofReal_comp
  have h4 := (hasDerivAt_fieldInner_path he h2 (h1 hw) t).ofReal_comp
  have h5 (z : ℝ → Field Y) : timeDeriv 1 (fun s => ((0, (z s).2) : Field Y)) t =
      (0, (timeDeriv 1 z t).2) := by
    simp only [timeDeriv_one]
    refine Prod.ext (funext fun y => ?_) rfl
    simp
  have h6 : timeDeriv 1 (fun s => turnField he u (fun _ => Complex.I) ((0, (z s).2) : Field Y)) t =
      turnField he u (fun _ => Complex.I) (0, (timeDeriv 1 z t).2) := by
    rw [timeDeriv_one]
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · simp [turnField]
    · exact ((hasDerivAt_timeDeriv hz t y).2.mul_const _).deriv
  have h7 := h3.add (h4.mul_const Complex.I)
  simp only [h5, h6] at h7
  refine (h7.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · refine Complex.ext ?_ ?_ <;> simp [spinorProduct, turnField]
  · refine Complex.ext ?_ ?_ <;> simp [spinorProduct, turnField]

/-- The scalar product of two paths is smooth. -/
theorem contDiff_spinorProduct {z w : ℝ → Field Y} (hz : IsSmoothFamily z)
    (hw : IsSmoothFamily w) : ContDiff ℝ ∞ fun t => spinorProduct he u (z t).2 (w t).2 := by
  have h1 {z : ℝ → Field Y} (hz : IsSmoothFamily z) :
      IsSmoothFamily fun s => ((0, (z s).2) : Field Y) := ⟨contMDiff_const, hz.2⟩
  have h2 := isSmoothFamily_turnField (he := he) (u := u) (contMDiff_direction he u hu hu0)
    (const_mem_gaugeGroup Complex.norm_I) (h1 hz)
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_fieldInner he (h1 hz) (h1 hw)).prodMk (contDiff_fieldInner he h2 (h1 hw)))

/-- Scalar products are additive in the first spinor. -/
theorem spinorProduct_smul_add_left {φ φ' ψ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hφ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ') (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (b : ℝ) :
    spinorProduct he u (b • φ + φ') ψ = b * spinorProduct he u φ ψ + spinorProduct he u φ' ψ := by
  have hn := contMDiff_direction he u hu hu0
  have h1 {φ φ' : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
      (hφ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ') : fieldInner e (0, b • φ + φ') (0, ψ) =
        b * fieldInner e (0, φ) (0, ψ) + fieldInner e (0, φ') (0, ψ) := by
    have h := fieldInner_add_left he (x := b • (0, φ)) (x' := (0, φ')) (h := (0, ψ))
      (isSmoothField_smul ⟨contMDiff_const, hφ⟩ b) ⟨contMDiff_const, hφ'⟩ ⟨contMDiff_const, hψ⟩
    rwa [fieldInner_smul_left, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] at h
  have h2 := h1 (contMDiff_spinorSMul (he := he) hn (contMDiff_const (c := Complex.I)) hφ)
    (contMDiff_spinorSMul (he := he) hn (contMDiff_const (c := Complex.I)) hφ')
  have h3 : (fun y => spinorSMul (direction he u y) Complex.I ((b • φ + φ') y)) =
      b • (fun y => spinorSMul (direction he u y) Complex.I (φ y)) +
        fun y => spinorSMul (direction he u y) Complex.I (φ' y) := funext fun y => by
    rw [Pi.add_apply, spinorSMul_add, Pi.smul_apply, spinorSMul_smul]
    rfl
  refine Complex.ext ?_ ?_
  · simpa [spinorProduct] using h1 hφ hφ'
  · rw [← h3] at h2
    simpa [spinorProduct] using h2

/-- Scalar products are additive in the second spinor. -/
theorem spinorProduct_smul_add_right {φ ψ ψ' : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (hψ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ') (b : ℝ) :
    spinorProduct he u φ (b • ψ + ψ') = b * spinorProduct he u φ ψ + spinorProduct he u φ ψ' := by
  have hn := contMDiff_direction he u hu hu0
  have h1 {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
      fieldInner e (0, φ) (0, b • ψ + ψ') =
        b * fieldInner e (0, φ) (0, ψ) + fieldInner e (0, φ) (0, ψ') := by
    have h := fieldInner_add_left he (x := b • (0, ψ)) (x' := (0, ψ')) (h := (0, φ))
      (isSmoothField_smul ⟨contMDiff_const, hψ⟩ b) ⟨contMDiff_const, hψ'⟩ ⟨contMDiff_const, hφ⟩
    rwa [fieldInner_smul_left, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, fieldInner_comm,
      fieldInner_comm _ (0, φ), fieldInner_comm _ (0, φ)] at h
  refine Complex.ext ?_ ?_
  · simpa [spinorProduct] using h1 hφ
  · simpa [spinorProduct] using
      h1 (contMDiff_spinorSMul (he := he) hn (contMDiff_const (c := Complex.I)) hφ)

omit hu hu0 [CompactSpace Y] in
/-- The velocity of the spinor of a solution, up to real multiples of the spinor. -/
theorem exists_timeDeriv_snd {γ : ℝ → BlownUp Y} {q : Field Y → Field Y} {t : ℝ}
    (h : tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t)) : ∃ b : ℝ,
      (timeDeriv 1 (fun s => (((γ s).form, (γ s).spinor) : Field Y)) t).2 =
        b • (γ t).spinor + -(gradientPair he u q (γ t)).2 := by
  refine ⟨(blownGradient he u q (γ t)).2.1, ?_⟩
  have h1 : (timeDeriv 1 (fun s => (((γ s).form, (γ s).spinor) : Field Y)) t).2 =
      (tangentTimeDeriv (coordinates γ) t).2.2 := by
    rw [timeDeriv_one]
    rfl
  rw [h1, h]
  simp [gradientPair]

variable [T2Space Y]

/-- The derivative of the scalar product of the spinors of two solutions, up to real multiples. -/
theorem exists_hasDerivAt_spinorProduct {γ γ' : ℝ → BlownUp Y} {q q' : Field Y → Field Y}
    (hq : IsTame he u q) (hq' : IsTame he u q') (hγ : IsSmoothTangentPath (coordinates γ))
    (hγ' : IsSmoothTangentPath (coordinates γ')) {θ : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) {t : ℝ}
    (h : tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t))
    (h' : tangentTimeDeriv (coordinates γ') t = -blownGradient he u q' (γ' t)) {p : ℝ → BlownUp Y}
    (hp : ∀ t, p t = (γ' t).gauge he u fun y => Complex.exp (θ t y * Complex.I)) : ∃ b : ℝ,
      HasDerivAt (fun s => spinorProduct he u (γ s).spinor (p s).spinor)
        (b * spinorProduct he u (γ t).spinor (p t).spinor +
          (spinorProduct he u (-(gradientPair he u q (γ t)).2) (p t).spinor +
            spinorProduct he u (γ t).spinor (-(gradientPair he u q' (p t)).2 + fun y =>
              deriv (fun s => θ s y) t •
                spinorSMul (direction he u y) Complex.I ((p t).spinor y)))) t := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨b, hb⟩ := exists_timeDeriv_snd h
  obtain ⟨b', hb'⟩ := exists_timeDeriv_snd h'
  set z : ℝ → Field Y := fun s => ((γ s).form, (γ s).spinor)
  set w : ℝ → Field Y := fun s => ((γ' s).form, (γ' s).spinor)
  set W : ℝ → Field Y := fun s => gaugeField he u (fun y => Complex.exp (θ s y * Complex.I)) (w s)
  have h1 (s : ℝ) : ((p s).form, (p s).spinor) = W s := by
    rw [hp]
    rfl
  have hE (s : ℝ) : (fun y => Complex.exp (θ s y * Complex.I)) ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (f := θ s)
      (hθ.comp (contMDiff_const.prodMk contMDiff_id)) 1
  have hz : IsSmoothFamily z := hγ.1
  have hw : IsSmoothFamily w := hγ'.1
  have hW : IsSmoothFamily W := isSmoothFamily_gaugeField he hu hu0 hw
    (G := fun t y => Complex.exp (θ t y * Complex.I)) ((show ContDiff ℝ ∞ fun t : ℝ =>
      Complex.exp (t * Complex.I) from (Complex.ofRealCLM.contDiff.mul
        contDiff_const).cexp).comp_contMDiff hθ) fun t y => Complex.norm_exp_ofReal_mul_I _
  have h2 : (timeDeriv 1 W t).2 = b' • (p t).spinor + (-(gradientPair he u q' (p t)).2 + fun y =>
      deriv (fun s => θ s y) t • spinorSMul (direction he u y) Complex.I ((p t).spinor y)) := by
    refine (congrArg Prod.snd (timeDeriv_gaugeField_exp he hu0 hθ hw t)).trans ?_
    rw [hp, gradientPair_gauge hu hu0 hq' (hE t) (isSmoothField_slice hw t)]
    refine funext fun y => ?_
    have h3 := congrArg (spinorSMul (direction he u y) (Complex.exp (θ t y * Complex.I)))
      (congrFun hb' y)
    simp only [Pi.add_apply, Pi.smul_apply, spinorSMul_add, spinorSMul_smul] at h3
    simp only [Prod.snd_sub, Pi.sub_apply, turnField, orbitDirection, h3, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, neg_smul, sub_neg_eq_add, add_assoc]
    refine congrArg₂ _ rfl (congrArg₂ _ ?_ rfl)
    simp [spinorSMul]
  refine ⟨b + b', ?_⟩
  have h3 := hasDerivAt_spinorProduct (he := he) hu hu0 hz hW t
  have hs {z : ℝ → Field Y} (hz : IsSmoothFamily z) := fun s => (isSmoothField_slice hz s).2
  have hp' (s : ℝ) : (p s).spinor = (W s).2 := congrArg Prod.snd (h1 s)
  rw [hb, h2] at h3
  simp only [hp'] at h3 ⊢
  refine h3.congr_deriv ?_
  have h4 : IsSmoothField ((p t).form, (p t).spinor) := by
    rw [h1]
    exact isSmoothField_slice hW t
  have h5 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => deriv (fun s => θ s y) t :=
    (FarTopology.InstantonClosed.contMDiff_timeDeriv hθ).comp (contMDiff_const.prodMk contMDiff_id)
  have h6 := spinorProduct_smul_add_left (he := he) (φ' := -(gradientPair he u q (γ t)).2) hu hu0
    (hs hz t) (isSmoothField_gradientPair hu hu0 hq (isSmoothField_slice hz t)).2.neg (hs hW t) b
  have h7 := spinorProduct_smul_add_right (he := he) (ψ' := -(gradientPair he u q' (p t)).2 +
    fun y => deriv (fun s => θ s y) t • spinorSMul (direction he u y) Complex.I ((W t).2 y)) hu hu0
      (hs hz t) (hs hW t) ((isSmoothField_gradientPair hu hu0 hq' h4).2.neg.add
        (h5.smul (contMDiff_spinorSMul hn contMDiff_const (hs hW t)))) b'
  refine (congrArg₂ (· + ·) h6 h7).trans ?_
  push_cast
  ring

end MonopoleFloer
