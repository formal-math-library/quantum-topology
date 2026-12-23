/-
Maps of monopole fields that are bounded in the Sobolev norm of order one are bounded in covariant
norms.
-/
import Canon.Lemmas.MonopoleFloer.Push.FourthPower
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CovariantBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.OfficialNorm

/-!
# Bounds in covariant norms

Let a map of monopole fields be bounded in the Sobolev norm of order one on the cylinder.  Then it
is bounded in the covariant norm of order one, for the connection of the argument: the product of
the connection with the spinor of the value is bounded in square mean, as both are of class `L⁴`.

## Main results

* `MonopoleFloer.exists_cylinderIntegral_pow_four_le`: fourth powers on the cylinder.
* `MonopoleFloer.exists_covariantNormSq_le`: covariant norms of paths.
* `MonopoleFloer.exists_covariantNormSq_le_of_bounded`: the bound for maps of fields.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open MeasureTheory Set Manifold SeibergWitten FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- The two integrals over the cylinder. -/
theorem ofReal_cylinderIntegral {F : ℝ × Y → ℝ} (hF : Continuous F) (h0 : ∀ p, 0 ≤ F p) :
    ENNReal.ofReal (cylinderIntegral e F) = ∫⁻ p, ENNReal.ofReal (F p) ∂cylinderMeasure e := by
  rw [lintegral_cylinderMeasure he hF.measurable.ennreal_ofReal, cylinderIntegral,
    ofReal_integral_eq_lintegral_ofReal
      (continuous_integral_frameVolume he hF).continuousOn.integrableOn_Icc
      (ae_of_all _ fun t => integral_nonneg fun y => h0 (t, y))]
  exact lintegral_congr fun t => ofReal_integral_eq_lintegral_ofReal
    (integrable_frameVolume he (hF.comp (Continuous.prodMk_right t))) (ae_of_all _ fun y => h0 _)

/-- The norm of a function of the time and the point is its size. -/
theorem pathSize_one_eq {c : ℝ → Y → ℝ}
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2) :
    pathSize e (cylinderMeasure e) Finset.univ 1 c = ENNReal.ofReal (functionNormSq e c) := by
  have h0 (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have h1 (i : Option (Fin 3)) : Continuous fun p : ℝ × Y => pathDeriv e i c p.1 p.2 ^ 2 :=
    (IsSmoothFunctionFamily.pathDeriv he hc i).continuous.pow 2
  have h2 := ofReal_cylinderIntegral he (F := fun p => c p.1 p.2 ^ 2 +
    ∑ i, pathDeriv e i c p.1 p.2 ^ 2) ((hc.continuous.pow 2).add
      (continuous_finsetSum _ fun i _ => h1 i)) fun p => by positivity
  have h3 : functionNormSq e c = cylinderIntegral e fun p => c p.1 p.2 ^ 2 +
      ∑ i, pathDeriv e i c p.1 p.2 ^ 2 := by
    simp only [functionNormSq, cylinderIntegral, Fintype.sum_option, ← add_assoc]
    rfl
  rw [h3, h2, pathSize]
  simp only [pathSize, h0]
  rw [← lintegral_finsetSum _ fun i _ => (h1 i).measurable.ennreal_ofReal,
    ← lintegral_add_left (hc.continuous.fun_pow 2).measurable.ennreal_ofReal]
  refine lintegral_congr fun p => ?_
  rw [ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]

variable [T2Space Y]

/-- **Fourth powers on the cylinder.** -/
theorem exists_cylinderIntegral_pow_four_le (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : ∃ C : ℝ, ∀ w : ℝ → Y → V,
      IsSmoothFunctionFamily w → ∀ B : ℝ, 0 ≤ B →
      pathSize e (cylinderMeasure e) Finset.univ 1 w ≤ ENNReal.ofReal B →
      cylinderIntegral e (fun p => ‖w p.1 p.2‖ ^ 4) ≤ C * B ^ 2 := by
  obtain ⟨C, hC⟩ := exists_lintegral_pow_four_cylinder_le (V := V) he
  refine ⟨C, fun w hw B hB h => ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_cylinderIntegral he
    (hw.continuous.norm.fun_pow 4) fun p => by positivity, ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow hB]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact (hC w hw).trans (by gcongr)

/-- Fourth powers of the components of fields. -/
theorem exists_cylinderIntegral_component_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (L : FieldValue →L[ℝ] V) (R : ℝ) :
    ∃ K : ℝ, ∀ w : ℝ → Field Y, IsSmoothFamily w → pathNormNat e 1 w ≤ R →
      cylinderIntegral e (fun p => ‖L (fieldFunction (w p.1) p.2)‖ ^ 4) ≤ K := by
  obtain ⟨C, hC⟩ := exists_cylinderIntegral_pow_four_le he V
  obtain ⟨A, hA⟩ := exists_pathSize_clm_le (ρ := cylinderMeasure e) (D := Finset.univ) he
    (isCompact_singleton (x := (0 : ℝ))) 1 (B := fun _ _ => L) contMDiff_const
  obtain ⟨A', hA'⟩ := isSobolevNorm_cylinder he 1
  refine ⟨C * (A * (A' * R ^ 2)) ^ 2, fun w hw h => hC _ ((isSmoothFamily_iff.1 hw).clm_comp L) _
    (by positivity) ((hA 0 rfl _ (isSmoothFamily_iff.1 hw)).trans ?_)⟩
  rw [ENNReal.ofReal_mul A.coe_nonneg, ENNReal.ofReal_mul A'.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_right ((hA' w hw).2.1.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (hA' w hw).1 h 2)) _)) _

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))
  (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Covariant norms are bounded** by the norms of order one of the connection and the field. -/
theorem exists_covariantNormSq_le {c₀ : ℝ → Y → ℝ}
    (hc₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c₀ p.1 p.2) (R : ℝ) :
    ∃ C : ℝ, ∀ (c : ℝ → Y → ℝ) (z w : ℝ → Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) →
      IsSmoothFamily z → IsSmoothFamily w → functionNormSq e (c - c₀) ≤ R →
      pathNormNat e 1 z ≤ R → pathNormNat e 1 w ≤ R →
        covariantNormSq he u c (fun t => (z t).1) w ≤ C := by
  have hn := contMDiff_direction he u hu hu0
  have hf (c : ℝ → Y → ℝ) : 0 ≤ functionNormSq e c :=
    integral_nonneg fun t => integral_nonneg fun y => by positivity
  obtain ⟨C₂, hC₂⟩ := exists_pathNormNat_le_slabField he 1
  obtain ⟨R₂, hR₂⟩ := exists_covariantNormSq_add_le (he := he) hn (C₂ * R.toNNReal)
  -- fourth powers
  let L : FieldValue →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap ∘L .fst ℝ _ _
  obtain ⟨K₁, hK₁⟩ := exists_cylinderIntegral_component_le he L R
  obtain ⟨K₂, hK₂⟩ := exists_cylinderIntegral_component_le he (.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]) R
  obtain ⟨K₃, hK₃⟩ := exists_cylinderIntegral_pow_four_le he ℝ
  refine ⟨2 * R₂ + (K₁ + (K₂ + 8 * (K₃ * R ^ 2 + cylinderIntegral e fun p => c₀ p.1 p.2 ^ 4))),
    fun c z w hc hz hw hcR hzR hwR => ?_⟩
  have h5 := hR₂ 0 w contMDiff_const hw ((hC₂ _ hw).2.trans (by
    rw [ENNReal.coe_mul]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hwR) _))
  -- the integrands
  have hd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => (c - c₀) p.1 p.2 :=
    hc.sub hc₀
  set F₁ : ℝ × Y → ℝ := fun p => covariantSq he u 0 0 w p.1 p.2
  set F₂ : ℝ × Y → ℝ := fun p => ‖L (fieldFunction (z p.1) p.2)‖ ^ 4
  set F₃ : ℝ × Y → ℝ := fun p => ‖(w p.1).2 p.2‖ ^ 4
  set F₄ : ℝ × Y → ℝ := fun p => ‖(c - c₀) p.1 p.2‖ ^ 4
  set F₅ : ℝ × Y → ℝ := fun p => c₀ p.1 p.2 ^ 4
  have hF₁ : Continuous F₁ := continuous_covariantSq hn continuous_const contMDiff_const hw
  have hF₂ : Continuous F₂ := (L.continuous.comp (isSmoothFamily_iff.1 hz).continuous).norm.pow 4
  have hF₃ : Continuous F₃ := hw.2.continuous.norm.pow 4
  have hF₄ : Continuous F₄ := hd.continuous.norm.pow 4
  have hF₅ : Continuous F₅ := hc₀.continuous.pow 4
  have hF₀ := continuous_covariantSq (he := he) hn (a := fun t => (z t).1) hc.continuous hz.1 hw
  have h6 := cylinderIntegral_mono he hF₀ (G' := fun p => 2 * F₁ p + 1 * (1 * F₂ p + 1 * (1 * F₃ p +
    8 * (1 * F₄ p + 1 * F₅ p)))) (by fun_prop) fun p => ?_
  · rw [cylinderIntegral_add_mul he hF₁ (by fun_prop),
      cylinderIntegral_add_mul he hF₂ (by fun_prop),
      cylinderIntegral_add_mul he hF₃ (by fun_prop), cylinderIntegral_add_mul he hF₄ hF₅] at h6
    refine h6.trans ?_
    simp only [one_mul]
    have h7 : cylinderIntegral e F₁ ≤ R₂ := (le_add_of_nonneg_right (hf 0)).trans h5
    have h8 := hK₁ z hz hzR
    have h9 := hK₂ w hw hwR
    have h10 := hK₃ _ hd R ((hf _).trans hcR) ((pathSize_one_eq he hd).trans_le
      (ENNReal.ofReal_le_ofReal hcR))
    exact add_le_add (by gcongr) (add_le_add h8 (add_le_add h9 (by gcongr)))
  · have h7 := covariantSq_le_add he hu0 c 0 (fun t => (z t).1) 0 w p.1 p.2
    refine h7.trans (add_le_add le_rfl ?_)
    have h8 : ∑ i, (z p.1).1 p.2 i ^ 2 = ‖L (fieldFunction (z p.1) p.2)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl
    simp only [Pi.zero_apply, sub_zero, h8, F₂, F₃, F₄, F₅]
    have h9 : c p.1 p.2 ^ 4 ≤ 8 * (‖(c - c₀) p.1 p.2‖ ^ 4 + c₀ p.1 p.2 ^ 4) := by
      have h10 : |c p.1 p.2| ≤ |(c - c₀) p.1 p.2| + |c₀ p.1 p.2| :=
        (congrArg abs (sub_add_cancel _ (c₀ p.1 p.2)).symm).trans_le (abs_add_le _ _)
      have h11 := (pow_le_pow_left₀ (abs_nonneg _) h10 4).trans
        (add_pow_le (abs_nonneg _) (abs_nonneg _) 4)
      rw [Real.norm_eq_abs, ← (show Even 4 by decide).pow_abs (c p.1 p.2),
        ← (show Even 4 by decide).pow_abs (c₀ p.1 p.2)]
      exact h11.trans_eq (by norm_num)
    nlinarith [sq_nonneg (c p.1 p.2 ^ 2 - ‖L (fieldFunction (z p.1) p.2)‖ ^ 2),
      sq_nonneg (c p.1 p.2 ^ 2 + ‖L (fieldFunction (z p.1) p.2)‖ ^ 2 - ‖(w p.1).2 p.2‖ ^ 2)]

/-- **Bounds in covariant norms.**  A map of fields which is bounded in the norm of order one on the
cylinder is bounded in covariant norms. -/
theorem exists_covariantNormSq_le_of_bounded {q : Field Y → Field Y} (hq : IsSmoothMap q)
    (h1 : ∀ R : ℝ, ∃ C : ℝ, ∀ z : ℝ → Field Y, IsSmoothFamily z →
      pathNormNat e 1 z ≤ R → pathNormNat e 1 (fun t => q (z t)) ≤ C) (c₀ : ℝ → Y → ℝ)
    (a₀ : ℝ → Y → Fin 3 → ℝ)
    (hc₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c₀ p.1 p.2)
    (ha₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a₀ p.1 p.2) :
    ∃ μ : ℝ → ℝ, ∀ (c : ℝ → Y → ℝ) (z : ℝ → Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) →
      IsSmoothFamily z →
      √(covariantNormSq he u c (fun t => (z t).1) fun t => q (z t)) ≤
        μ √(covariantNormSq he u c₀ a₀ (fun t => ((z t).1 - a₀ t, (z t).2)) +
          functionNormSq e (c - c₀)) := by
  have hf (c : ℝ → Y → ℝ) : 0 ≤ functionNormSq e c :=
    integral_nonneg fun t => integral_nonneg fun y => by positivity
  have hg (c : ℝ → Y → ℝ) (a : ℝ → Y → Fin 3 → ℝ) (w : ℝ → Field Y) :
      0 ≤ covariantNormSq he u c a w :=
    integral_nonneg fun t => integral_nonneg fun y => by positivity
  suffices h : ∀ r : ℝ, ∃ m : ℝ, ∀ (c : ℝ → Y → ℝ) (z : ℝ → Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) → IsSmoothFamily z →
      covariantNormSq he u c₀ a₀ (fun t => ((z t).1 - a₀ t, (z t).2)) + functionNormSq e (c - c₀) ≤
        r ^ 2 → √(covariantNormSq he u c (fun t => (z t).1) fun t => q (z t)) ≤ m by
    choose μ hμ using h
    exact ⟨μ, fun c z hc hz => hμ _ c z hc hz (Real.sq_sqrt (add_nonneg (hg _ _ _) (hf _))).ge⟩
  intro r
  have hz₀ : IsSmoothFamily fun t => ((a₀ t, 0) : Field Y) := ⟨ha₀, contMDiff_const⟩
  obtain ⟨R₁, hR₁⟩ := exists_pathNormNat_le_of_covariantNormSq_le he
    (contMDiff_direction he u hu hu0) hc₀ ha₀ ‖r‖₊
  set R := R₁ + pathNormNat e 1 fun t => ((a₀ t, 0) : Field Y)
  obtain ⟨C₁, hC₁⟩ := h1 R
  obtain ⟨C, hC⟩ := exists_covariantNormSq_le he hu hu0 hc₀ (max (r ^ 2) (max R C₁))
  refine ⟨√C, fun c z hc hz hr => Real.sqrt_le_sqrt ?_⟩
  have hv : IsSmoothFamily fun t => (((z t).1 - a₀ t, (z t).2) : Field Y) := ⟨hz.1.sub ha₀, hz.2⟩
  have h3 := hR₁ _ hv (by
    rw [coe_nnnorm, Real.norm_eq_abs, sq_abs]
    linarith [hf (c - c₀)])
  have h4 : pathNormNat e 1 z ≤ R :=
    le_trans (le_of_eq (congrArg _ (funext fun t => Prod.ext (sub_add_cancel _ _).symm
      (add_zero _).symm))) ((pathNormNat_add_le he 1 hv hz₀).trans (add_le_add h3 le_rfl))
  exact hC c z _ hc hz (hq.isSmoothFamily hz)
    (((le_add_of_nonneg_left (hg _ _ _)).trans hr).trans (le_max_left _ _))
    (h4.trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((hC₁ z hz h4).trans ((le_max_right _ _).trans (le_max_right _ _)))

end MonopoleFloer
