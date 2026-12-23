/-
The linearised equations and the modes of the second type on a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.CutNorms
import Canon.Lemmas.FloerAnalysis.SquareStrip.LayerOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModeMaps
import Canon.Lemmas.SeibergWitten.VortexSurface.WideOperator

/-!
# Products with the modes of the second type

Variations that nearly solve the formal adjoint of the linearised equations are nearly orthogonal to
the modes of the second type of the values of the linearised equation of the curve.  We deduce that
their product with the mode of a square integrable function is bounded by a weaker norm of the
function.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_layerTerm`: the coefficient of the derivative
  in the time.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_abs_inner_comode_le`: **products with the
  modes of the second type.**
-/

open Complex FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {K κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}

/-- The coefficient of the derivative in the time is near one, and continuous on the plane. -/
theorem IsWide.exists_layerTerm (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r)
    (hZ : X.Z ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1}) :
    ∃ b : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g),
      (∀ x, ‖b x‖ ≤ 1 / 8) ∧ ∀ z a, b (z.re, z.im) a = X.A z a - a := by
  have hW := hX.isWideLift
  have h0 {z : ℂ} (hz : z.re ∈ Icc 0 1) (a : EuclideanSpace ℂ (Fin g)) (j : Fin g) :
      (X.A z a - a) j = 0 := by
    rw [(hW.eq_page hz a).1, sub_self, PiLp.zero_apply]
  have h1 (z : ℂ) (a : EuclideanSpace ℂ (Fin g)) (j : Fin g) : ‖(X.A z a - a) j‖ ≤ ‖a j‖ / 8 := by
    by_cases hz : z.re ∈ Icc 0 1
    · rw [h0 hz, norm_zero]
      positivity
    · exact (hW.norm_layer_le hz j a).1
  have h2 (a : EuclideanSpace ℂ (Fin g)) (j : Fin g) : Continuous fun z => (X.A z a - a) j := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have k1 := hX.hasBarriers.left j
    have k2 := hX.hasBarriers.right j
    by_cases hz : z.re ∈ Icc (p j false) (p j true)
    · by_cases hz0 : z.re ∈ Ioo (0 : ℝ) 1
      · exact continuousAt_const.congr (Filter.mem_of_superset
          ((isOpen_Ioo.preimage continuous_re).mem_nhds hz0)
            fun x hx => (h0 (Ioo_subset_Icc_self hx) a j).symm)
      · have k3 : z ∈ stripPart r X.Z q' j :=
          ⟨fun h => hz0 (hZ h), by linarith [hz.1], by linarith [hz.2]⟩
        have k4 : ContinuousWithinAt (fun z => (X.A z a - a) j) (stripPart r X.Z q' j) z :=
          ((hW.continuousOn a j).1 z k3).sub continuousWithinAt_const
        have k5 : ContinuousWithinAt (fun z => (X.A z a - a) j) X.Z z := by
          by_cases k6 : z ∈ closure X.Z
          · have k7 : z.re ∈ Icc 0 1 := closure_minimal (hZ.trans
              (preimage_mono Ioo_subset_Icc_self)) (isClosed_Icc.preimage continuous_re) k6
            exact continuousWithinAt_const.congr
              (fun x hx => h0 (Ioo_subset_Icc_self (hZ hx)) a j) (h0 k7 a j)
          · exact continuousWithinAt_of_notMem_closure k6
        refine (k4.union k5).continuousAt (Filter.mem_of_superset
          ((isOpen_Ioo.preimage continuous_re).mem_nhds k3.2) fun x hx => ?_)
        by_cases hx' : x ∈ X.Z
        exacts [.inr hx', .inl ⟨hx', hx⟩]
    · refine (continuousAt_const (y := (0 : ℂ))).congr (Filter.mem_of_superset
        ((isClosed_Icc.preimage continuous_re).isOpen_compl.mem_nhds hz) fun x hx => ?_)
      by_cases hx' : x.re ∈ Icc 0 1
      · exact (h0 hx' a j).symm
      · exact ((hW.norm_layer_le hx' j a).2.2 hx).1.symm
  let B (x : ℝ × ℝ) : EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g) :=
    X.A ⟨x.1, x.2⟩ - .id ℝ _
  have h3 (x : ℝ × ℝ) : ‖B x‖ ≤ 1 / 8 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun a => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((h1 _ a j).trans_eq (by ring)) 2
  refine ⟨.ofNormedAddCommGroup B (continuous_clm_apply.2 fun a => ?_) (1 / 8) h3, h3,
    fun z a => rfl⟩
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (h2 a j).comp (equivRealProdCLM.symm.continuous))

/-- The size of vectors in terms of their components. -/
private theorem norm_le_of_apply {v a : EuclideanSpace ℂ (Fin g)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, ‖v j‖ ≤ C * ‖a j‖) : ‖v‖ ≤ C * ‖a‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (h j) 2).trans_eq
    (mul_pow _ _ _)

/-- The size of paths in terms of functions on the plane. -/
private theorem norm_le_of_isPlanePath {a b : ℂ → EuclideanSpace ℂ (Fin g)}
    {x y : SquarePaths (IntervalFunctions g α β)} (hx : IsPlanePath a x) (hy : IsPlanePath b y)
    {C : ℝ} (h : ∀ z, ‖b z‖ ≤ C * ‖a z‖) : ‖y‖ ≤ C * ‖x‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hx, hy] with t h1 h2
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h1, h2] with s h3 h4
  rw [h3, h4]
  exact h _

/-- The terms without derivatives are bounded. -/
private theorem IsWide.exists_norm_apply_le (hX : X.IsWide he u K κ A r ℓ α β h p q q') :
    ∃ C, 0 ≤ C ∧ ∀ z b, ‖X.C z b‖ ≤ C * ‖b‖ := by
  refine ⟨‖X.S‖ + (|K| + ‖wallField X.m X.c‖), by positivity, fun z b => ?_⟩
  by_cases hz : z.re ∈ Icc 0 1
  · rw [(hX.isWideLift.eq_page hz b).2]
    refine (ContinuousLinearMap.le_of_opNorm_le _ (X.S.norm_coe_le_norm _) b).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have h2 : ‖X.C z b - wallField X.m X.c (z.re, z.im) b‖ ≤ |K| * ‖b‖ :=
      norm_le_of_apply (abs_nonneg K) fun j => ((hX.isWideLift.norm_layer_le hz j b).2.1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
    have h3 := ContinuousLinearMap.le_of_opNorm_le _
      ((wallField X.m X.c).norm_coe_le_norm (z.re, z.im)) b
    have h4 := norm_le_norm_sub_add (X.C z b) (wallField X.m X.c (z.re, z.im) b)
    have h5 : 0 ≤ ‖X.S‖ * ‖b‖ := by positivity
    linarith

/-- The linearised equation of the curve at functions that are cut off, up to terms without
derivatives. -/
private theorem IsWide.exists_norm_operator_sub_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hη : ∀ j, ContDiff ℝ ∞ (η j)) (hη1 : ∀ j s, η j s ∈ Icc (0 : ℝ) 1)
    (hη2 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, η j s = 1) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) {M : ℝ}
    (hM : ∀ j z, ‖fderiv ℝ (fun z : ℂ => η j z.re * τ z) z‖ ≤ M) (m : ℂ) : ∃ C, 0 ≤ C ∧
      ∀ a : ℂ → EuclideanSpace ℂ (Fin g), ContDiff ℝ ∞ a → ∀ z,
        ‖X.operator (cutStrip η τ a) z - cutStrip η τ (fun z => X.A z (fderiv ℝ a z I) +
          (m • a z - I • fderiv ℝ a z 1)) z‖ ≤ C * ‖a z‖ := by
  obtain ⟨C, hC, h1⟩ := hX.exists_norm_apply_le
  refine ⟨3 * |M| + (C + ‖m‖), by positivity, fun a ha z => ?_⟩
  have h2 : ‖X.operator (cutStrip η τ a) z - cutStrip η τ (X.operator a) z‖ ≤ 3 * |M| * ‖a z‖ :=
    norm_le_of_apply (by positivity) fun j => by
      refine (hX.norm_operator_cutStrip_sub_le hη hτ hη2 ha z j).trans ?_
      rw [mul_assoc]
      gcongr
      exact (hM j z).trans (le_abs_self M)
  obtain ⟨w, hw⟩ : ∃ w, w = fun z => X.A z (fderiv ℝ a z I) + (m • a z - I • fderiv ℝ a z 1) :=
    ⟨_, rfl⟩
  have h3 : cutStrip η τ (X.operator a) z - cutStrip η τ w z =
      cutStrip η τ (fun z => X.C z (a z) - m • a z) z := by
    have h4 : X.operator a z - w z = X.C z (a z) - m • a z := by
      have h5 (x y c d : EuclideanSpace ℂ (Fin g)) : -x + y + c - (y + (d - x)) = c - d := by abel
      rw [hw]
      exact h5 _ _ _ _
    ext j
    change (η j z.re * τ z) • X.operator a z j - (η j z.re * τ z) • w z j =
      (η j z.re * τ z) • (X.C z (a z) - m • a z) j
    rw [← h4, ← smul_sub, PiLp.sub_apply]
  have h5 := norm_cutStrip_le hη1 hτ1 (fun z => X.C z (a z) - m • a z) z
  have h6 : ‖X.C z (a z) - m • a z‖ ≤ C * ‖a z‖ + ‖m‖ * ‖a z‖ :=
    (norm_sub_le _ _).trans (add_le_add (h1 _ _) (norm_smul_le _ _))
  rw [← hw]
  have h7 := norm_sub_le_norm_sub_add_norm_sub (X.operator (cutStrip η τ a) z)
    (cutStrip η τ (X.operator a) z) (cutStrip η τ w z)
  rw [h3] at h7
  linarith

/-- The linearised equation of the curve at a function on the strip that is cut off. -/
private theorem IsWide.exists_operator_path (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hr : 0 < r) (hη : ∀ j, ContDiff ℝ ∞ (η j) ∧ (∀ s, η j s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η j s = 0)
    (hη1 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, η j s = 1) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z) {M : ℝ}
    (hM : ∀ j z, ‖fderiv ℝ (fun z : ℂ => η j z.re * τ z) z‖ ≤ M)
    {b : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hb : ∀ z a, b (z.re, z.im) a = X.A z a - a) :
    ∃ C, 0 ≤ C ∧ ∀ {a : ℂ → EuclideanSpace ℂ (Fin g)}
      {w x y : SquarePaths (IntervalFunctions g α β)}, IsStripTest α β a → IsPlanePath a w →
      IsPlanePath (fun z => fderiv ℝ a z I +
        ((intervalMass α β : ℂ) • a z - I • fderiv ℝ a z 1)) x →
      IsPlanePath (fun z => b (z.re, z.im) (fderiv ℝ a z I)) y →
      ∃ (c : ℂ → EuclideanSpace ℂ (Fin g)) (x₁ x₂ : SquarePaths (IntervalFunctions g α β)),
        IsPlanePath c (x + y) ∧ Continuous (cutStrip η τ c) ∧ HasCompactSupport (cutStrip η τ c) ∧
        IsPlanePath (cutStrip η τ c) x₁ ∧ IsPlanePath (X.operator (cutStrip η τ a)) x₂ ∧
        ‖x₂ - x₁‖ ≤ C * ‖w‖ ∧ ‖x₁‖ ≤ ‖x‖ + ‖y‖ ∧ √(∫ z, ‖cutStrip η τ a z‖ ^ 2) ≤ ‖w‖ ∧
        √(∫ z, ‖X.operator (cutStrip η τ a) z‖ ^ 2) = ‖x₂‖ := by
  obtain ⟨C, hC, h1⟩ := hX.exists_norm_operator_sub_le (fun j => (hη j).1) (fun j => (hη j).2.1)
    hη1 hτ hτ1 hM (intervalMass α β)
  refine ⟨C, hC, fun {a w x y} ha hw hx hy => ?_⟩
  let c (z : ℂ) : EuclideanSpace ℂ (Fin g) :=
    X.A z (fderiv ℝ a z I) + ((intervalMass α β : ℂ) • a z - I • fderiv ℝ a z 1)
  have hc : c = fun z => fderiv ℝ a z I + ((intervalMass α β : ℂ) • a z - I • fderiv ℝ a z 1) +
      b (z.re, z.im) (fderiv ℝ a z I) := funext fun z => by
    have k1 (x y c : EuclideanSpace ℂ (Fin g)) : y + c = x + c + (y - x) := by abel
    rw [hb]
    exact k1 _ _ _
  have hcx : IsPlanePath c (x + y) := hc ▸ hx.add hy
  have ha0 : Continuous (fderiv ℝ a) := ha.contDiff.continuous_fderiv (by simp)
  have hcc : Continuous c := by
    have k1 := ha.contDiff.continuous
    rw [hc]
    fun_prop
  have h6 : Continuous (cutStrip η τ c) := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (((hη j).1.continuous.comp continuous_re).mul hτ.continuous).smul
      ((PiLp.continuous_apply 2 _ j).comp hcc))
  have h7 : HasCompactSupport (cutStrip η τ c) := ha.hasCompactSupport.mono' fun z hz => by
    by_contra k1
    have k2 : c z = 0 := by
      simp [c, fderiv_of_notMem_tsupport ℝ k1, image_eq_zero_of_notMem_tsupport k1]
    exact hz (PiLp.ext fun j => by simp [cutStrip, k2])
  -- the function that is cut off
  have ha1 := isPlaneTest_cutStrip (a := a) hr (fun j => (hη j).1) (fun j => (hη j).2.2) hτ hτZ
    ha.contDiff ha.hasCompactSupport
  have ha2 := contDiff_of_isPlaneTest ha1
  obtain ⟨i1, i2, i3⟩ := hX.continuous_operator hr.le ha1
  obtain ⟨x₁, hx₁⟩ := exists_isPlanePath (α := α) (β := β) h6 h7
  obtain ⟨x₂, hx₂⟩ := exists_isPlanePath (α := α) (β := β) i1 i2
  obtain ⟨x₃, hx₃⟩ := exists_isPlanePath (α := α) (β := β) ha2.continuous
    (hasCompactSupport_of_isPlaneTest ha1)
  have hcut := norm_cutStrip_le (fun j => (hη j).2.1) hτ1
  have hstrip {c : ℂ → EuclideanSpace ℂ (Fin g)}
      (hc : ∀ j, tsupport (fun z => c z j) ⊆ stripPart r X.Z q' j) (z : ℂ) (hz : z.re ∉ Icc α β) :
      c z = 0 := PiLp.ext fun j => by
    by_contra k1
    have k2 := (hc j (subset_tsupport _ k1)).2
    exact hz ⟨by linarith [k2.1, (hX.hasBarriers.left j).1],
      by linarith [k2.2, (hX.hasBarriers.right j).2.2.2]⟩
  refine ⟨c, x₁, x₂, hcx, h6, h7, hx₁, hx₂, ?_, (hcx.norm_le hx₁ (hcut c)).trans (norm_add_le _ _),
    ?_, ?_⟩
  · refine norm_le_of_isPlanePath hw (b := fun z => X.operator (cutStrip η τ a) z -
      cutStrip η τ c z) ?_ (h1 a ha.contDiff)
    filter_upwards [hx₁, hx₂, Lp.coeFn_sub x₂ x₁] with t k1 k2 k3
    rw [k3, Pi.sub_apply]
    filter_upwards [k1, k2, Lp.coeFn_sub (x₂ t) (x₁ t)] with s k4 k5 k6
    rw [k6, Pi.sub_apply, k4, k5]
  · rw [← hx₃.norm_sq_eq_integral ha2.continuous (hstrip fun j => (ha1 j).tsupport_subset),
      Real.sqrt_sq (norm_nonneg _)]
    exact hw.norm_le hx₃ (hcut a)
  · rw [← hx₂.norm_sq_eq_integral i1 (hstrip i3), Real.sqrt_sq (norm_nonneg _)]

/-- Products with a vector near the value of a bounded map. -/
private theorem abs_inner_le_of_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v L F T₁ T₂ : H} {w x ε C C₁ C₂ : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hC₂ : 0 ≤ C₂) (hF : ‖F‖ ≤ C * w) (hT : ‖T₂ - T₁‖ ≤ C₂ * w)
    (h : |⟪L, F⟫ - ⟪v, T₂⟫| ≤ ε / 2 * (‖v‖ + ‖L‖) * (w + (9 / 8 * x + C₁ * w))) :
    |⟪v, T₁⟫| ≤ (‖v‖ + ‖L‖) * ((C + ε / 2 * (1 + C₁) + C₂) * w + ε * x) := by
  have h1 : |⟪L, F⟫| ≤ ‖L‖ * (C * w) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hF (norm_nonneg L))
  have h2 : |⟪v, T₂ - T₁⟫| ≤ ‖v‖ * (C₂ * w) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hT (norm_nonneg v))
  have h3 : ⟪v, T₁⟫ = ⟪L, F⟫ - (⟪L, F⟫ - ⟪v, T₂⟫) - ⟪v, T₂ - T₁⟫ := by
    rw [inner_sub_right]
    ring
  have h4 : |⟪v, T₁⟫| ≤ |⟪L, F⟫| + |⟪L, F⟫ - ⟪v, T₂⟫| + |⟪v, T₂ - T₁⟫| := by
    rw [h3]
    exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
  have h5 : 0 ≤ ‖v‖ * (C * w) + ‖L‖ * (C₂ * w) + (‖v‖ + ‖L‖) * (7 / 16 * (ε * x)) := by positivity
  linarith

/-- **Products with the modes of the second type.** Near the vortices along the curve, the product
of a variation with the mode of `x`, up to the rest in the layers, is bounded by the linearised
equations at the variation and by the solution of the standard equation on the strip, up to a small
multiple of `x`. -/
theorem IsWide.exists_abs_inner_comode_le [T2Space Y] [CompactSpace Y]
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r) (hαβ : α < β) (hf : IsProfile κ₀ f)
    (hκ₀ : 0 < κ₀) (hη : ∀ j, ContDiff ℝ ∞ (η j) ∧ (∀ s, η j s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η j s = 0)
    (hη1 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, η j s = 1) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z) {M : ℝ}
    (hM : ∀ j z, ‖fderiv ℝ (fun z : ℂ => η j z.re * τ z) z‖ ≤ M)
    {b : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hb1 : ∀ x, ‖b x‖ ≤ 1 / 8) (hb : ∀ z a, b (z.re, z.im) a = X.A z a - a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C δ ρ₀ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ {ρ : ℝ} {B φ : ℝ → Y → ℍ[ℝ]} {H : Type*}
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → H} {N : SquarePaths (IntervalFunctions g α β) →L[ℝ] H},
      ρ₀ ≤ ρ → X.IsNear he u κ₀ f δ ρ B φ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ c x V, IsPlanePath c x → Continuous (cutStrip η τ c) → HasCompactSupport (cutStrip η τ c) →
        IsTestField univ V → ⟪ι V, N x⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2,
          X.comode he u κ₀ f ρ (cutStrip η τ c) p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ∀ V, IsTestField univ V → ∀ x, |⟪ι V, N (x + layerOperator α β b x)⟫| ≤
        (‖ι V‖ + ‖ι (pathHessian he u (-1) B φ V)‖) *
          (C * ‖timeGreen (intervalInverse α β) x‖ + ε * ‖x‖) := by
  obtain ⟨δ, ρ₁, hδ, h1⟩ :=
    hX.exists_abs_integral_hessian_sub_le hr.le hf hκ₀ (ε / 2) (by positivity)
  obtain ⟨C₂, ρ₂, hC₂, h2⟩ := hX.exists_modeMaps (α := α) (β := β) hr hf hκ₀ hη hτ hτ1 hτZ
  obtain ⟨ρ₃, h3⟩ := hX.exists_comodeMap (α := α) (β := β) hf hκ₀
  obtain ⟨C₁, hC₁, h4⟩ := hX.exists_operator_path (α := α) (β := β) hr hη hη1 hτ hτ1 hτZ hM hb
  obtain ⟨C₃, hC₃, h5⟩ := hX.exists_abs_integral_mode_sub_le hf hκ₀
  refine ⟨C₂ + ε / 2 * (1 + C₁) + √(2 * K) * C₁, δ, max (max ρ₁ ρ₂) (max ρ₃ 1), by positivity, hδ,
    fun {ρ B φ H _ _ _ ι N} hρ hB hι hN V hV x => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ0⟩ := hρ
  obtain ⟨F, F', hF, hFa, -⟩ := h2 hρ2 hι
  obtain ⟨T, hT, -, hTc⟩ := h3 hρ3 hι
  refine (dense_layerOperator hαβ).induction
    (P := fun x => |⟪ι V, N (x + layerOperator α β b x)⟫| ≤
      (‖ι V‖ + ‖ι (pathHessian he u (-1) B φ V)‖) * ((C₂ + ε / 2 * (1 + C₁) + √(2 * K) * C₁) *
        ‖timeGreen (intervalInverse α β) x‖ + ε * ‖x‖))
    ?_ (isClosed_le (by fun_prop) (by fun_prop)) x
  rintro x ⟨a, ha, hu, hx, hbx⟩
  generalize timeGreen (intervalInverse α β) x = w at hu ⊢
  obtain ⟨c, x₁, x₂, hcx, h6, h7, hx₁, hx₂, n2, n1, n3, n4⟩ := h4 ha hu hx (hbx b)
  have h8 (j : Fin g) : tsupport (fun z => cutStrip η τ c z j) ⊆ stripPart r X.Z q' j :=
    (closure_mono (Function.support_smul_subset_left _ _)).trans
      (tsupport_cutoff_subset hr (fun j => (hη j).2.2) hτZ j)
  have ha1 := isPlaneTest_cutStrip (a := a) hr (fun j => (hη j).1) (fun j => (hη j).2.2) hτ hτZ
    ha.contDiff ha.hasCompactSupport
  obtain ⟨i1, i2, i3⟩ := hX.continuous_operator hr.le ha1
  -- the estimate
  have hpm {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) : pathMean e W = ‖ι W‖ := by
    rw [pathMean, ← Real.sqrt_sq (norm_nonneg (ι W)), ← real_inner_self_eq_norm_sq, hι W W hW hW]
    simp only [real_inner_self_eq_norm_sq]
  have hH := hV.pathHessian (he := he) hX.isCurveSetting.contMDiff_field
    hX.isCurveSetting.field_ne_zero hB.contMDiff_form hB.contMDiff_spinor (-1)
  have e1 := h1 ρ B φ V _ hρ1 hB hV ha1
  rw [← hι _ _ hH (h5 ρ _ _ hρ0 ha1 ha1).1, hpm hV, hpm hH, ← hTc _ _ V i1 i2 i3 hx₂ hV, n4,
    ← hFa a w ha hu] at e1
  rw [hN c _ V hcx h6 h7 hV, ← hTc _ _ V h6 h7 h8 hx₁ hV]
  have n5 : ‖x₂‖ ≤ 9 / 8 * ‖x‖ + C₁ * ‖w‖ := by
    linarith [norm_le_norm_sub_add x₂ x₁, norm_layerOperator_le hαβ (by norm_num) hb1 x]
  refine abs_inner_le_of_sub_le (norm_nonneg w) (norm_nonneg x) hε.le hC₂ (by positivity) (hF w).1
    ?_ (e1.trans (mul_le_mul_of_nonneg_left (add_le_add n3 n5) (by positivity)))
  rw [← map_sub, mul_assoc]
  exact (hT _).trans (mul_le_mul_of_nonneg_left n2 (Real.sqrt_nonneg _))

end SeibergWitten.VortexSurface.WideCurve
