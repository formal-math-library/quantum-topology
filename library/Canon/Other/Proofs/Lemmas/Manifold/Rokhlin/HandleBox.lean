import Canon.Other.Proofs.Lemmas.Knot.GaussTransport
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.ClassTransport
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LocalisedCup
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MiddleHandles
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MiddleSupport
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SqueezeDerivative
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeOrientation

/-!
# The boxes of the middle handles

In each saddle chart four-space is carried onto a box around the centre, in which the plane of
the last two coordinates is the core disc and that of the first two the cocore disc, between two
given heights. A fundamental cycle of the filling has degree one at the centre of each box.

## Main definitions

* `Canon.shrinkPair w`: pairs squeezed into those with product of the norms below `w`;
* `Canon.saddleBox`: four-space as a box in the domain of a saddle chart;
* `Canon.Bordism.MiddleHandles.handleBox`: the box of a middle handle.

## Main results

* `Canon.Bordism.MiddleHandles.isNullAway_handleBox`
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

open BoxCochain

/-- Pairs of complex numbers scaled so that the product of the norms becomes less than `w`. -/
def shrinkPair (w : ℝ) (p : ℂ × ℂ) : ℂ × ℂ := (√(1 + ‖p.1‖ * ‖p.2‖ / w))⁻¹ • p

/-- The inverse of `shrinkPair` on the pairs with product of the norms below `w`. -/
def growPair (w : ℝ) (p : ℂ × ℂ) : ℂ × ℂ := (√(1 - ‖p.1‖ * ‖p.2‖ / w))⁻¹ • p

section shrinkPair

variable {w : ℝ} (hw : 0 < w)
include hw

theorem one_le_shrinkFactor (p : ℂ × ℂ) : 1 ≤ √(1 + ‖p.1‖ * ‖p.2‖ / w) :=
  Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))

theorem norm_shrinkPair_le (p : ℂ × ℂ) :
    ‖(shrinkPair w p).1‖ ≤ ‖p.1‖ ∧ ‖(shrinkPair w p).2‖ ≤ ‖p.2‖ := by
  have h := one_le_shrinkFactor hw p
  refine ⟨?_, ?_⟩ <;>
  · simp only [shrinkPair, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h)

theorem norm_mul_shrinkPair (p : ℂ × ℂ) :
    ‖(shrinkPair w p).1‖ * ‖(shrinkPair w p).2‖ =
      ‖p.1‖ * ‖p.2‖ / (1 + ‖p.1‖ * ‖p.2‖ / w) := by
  simp only [shrinkPair, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity), inv_mul_eq_div]

theorem shrinkPair_mem (p : ℂ × ℂ) : ‖(shrinkPair w p).1‖ * ‖(shrinkPair w p).2‖ < w := by
  rw [norm_mul_shrinkPair hw, div_lt_iff₀ (by positivity), mul_add, mul_one,
    mul_div_cancel₀ _ hw.ne']
  linarith

theorem growPair_shrinkPair (p : ℂ × ℂ) : growPair w (shrinkPair w p) = p := by
  have h : 0 < 1 + ‖p.1‖ * ‖p.2‖ / w := by positivity
  rw [growPair, norm_mul_shrinkPair hw, shrinkPair, smul_smul]
  have e : 1 - ‖p.1‖ * ‖p.2‖ / (1 + ‖p.1‖ * ‖p.2‖ / w) / w = (1 + ‖p.1‖ * ‖p.2‖ / w)⁻¹ := by
    field_simp
    ring
  rw [e, Real.sqrt_inv, inv_inv, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]

theorem shrinkPair_growPair {p : ℂ × ℂ} (hp : ‖p.1‖ * ‖p.2‖ < w) :
    shrinkPair w (growPair w p) = p := by
  have h : 0 < 1 - ‖p.1‖ * ‖p.2‖ / w := sub_pos.2 ((div_lt_one hw).2 hp)
  have e : 1 + ‖(growPair w p).1‖ * ‖(growPair w p).2‖ / w = (1 - ‖p.1‖ * ‖p.2‖ / w)⁻¹ := by
    simp only [growPair, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt h.le]
    have hne : w - ‖p.1‖ * ‖p.2‖ ≠ 0 := (sub_pos.2 hp).ne'
    field_simp
    ring
  rw [shrinkPair, e, growPair, smul_smul, Real.sqrt_inv, inv_inv,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]

theorem continuous_shrinkPair : Continuous (shrinkPair w) :=
  (Continuous.inv₀ (by fun_prop) fun p => (zero_lt_one.trans_le (one_le_shrinkFactor hw
      p)).ne').smul
    continuous_id

theorem isOpenEmbedding_shrinkPair : IsOpenEmbedding (shrinkPair w) := by
  let D : Set (ℂ × ℂ) := {p | ‖p.1‖ * ‖p.2‖ < w}
  have hD : IsOpen D := isOpen_lt (continuous_fst.norm.mul continuous_snd.norm) continuous_const
  have hg : ContinuousOn (growPair w) D := fun p hp =>
    ContinuousAt.continuousWithinAt <| (ContinuousAt.inv₀
      (f := fun p : ℂ × ℂ => √(1 - ‖p.1‖ * ‖p.2‖ / w)) (by fun_prop)
      (Real.sqrt_pos.2 (sub_pos.2 ((div_lt_one hw).2 hp))).ne').smul continuousAt_id
  let Φ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    { toFun := shrinkPair w
      invFun := growPair w
      source := univ
      target := D
      map_source' := fun p _ => shrinkPair_mem hw p
      map_target' := fun _ _ => trivial
      left_inv' := fun p _ => growPair_shrinkPair hw p
      right_inv' := fun _ hp => shrinkPair_growPair hw hp
      open_source := isOpen_univ
      open_target := hD
      continuousOn_toFun := (continuous_shrinkPair hw).continuousOn
      continuousOn_invFun := hg }
  exact Φ.isOpenEmbedding rfl

omit hw in
/-- At the origin the derivative is the identity. -/
theorem hasFDerivAt_shrinkPair_zero :
    HasFDerivAt (shrinkPair w) (ContinuousLinearMap.id ℝ (ℂ × ℂ)) 0 := by
  have hk : Tendsto (fun p : ℂ × ℂ => (√(1 + ‖p.1‖ * ‖p.2‖ / w))⁻¹ - 1) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun p : ℂ × ℂ => (√(1 + ‖p.1‖ * ‖p.2‖ / w))⁻¹ - 1) 0 :=
      (ContinuousAt.inv₀ (by fun_prop) (by simp)).sub continuousAt_const
    simpa using this.tendsto
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h := (Asymptotics.isLittleO_one_iff ℝ).2 hk
  have h' : (fun p : ℂ × ℂ => ((√(1 + ‖p.1‖ * ‖p.2‖ / w))⁻¹ - 1) • p) =o[𝓝 0]
      fun p => (1 : ℝ) • p := h.smul_isBigO (Asymptotics.isBigO_refl _ _)
  refine (h'.congr_right fun p => one_smul ℝ p).congr_left fun p => ?_
  simp [shrinkPair, sub_smul]

end shrinkPair

/-- The plane squeezed into a disc, a homeomorphism onto it. -/
theorem isOpenEmbedding_squeeze (δ : ℝ) : IsOpenEmbedding (squeeze δ) :=
  (OpenPartialHomeomorph.univBall (0 : ℂ) δ).isOpenEmbedding
    (OpenPartialHomeomorph.univBall_source _ _)

/-- Every point of the disc is squeezed from one of the plane. -/
theorem exists_squeeze_eq {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : ‖z‖ < δ) : ∃ v, squeeze δ v = z :=
  ⟨(OpenPartialHomeomorph.univBall (0 : ℂ) δ).symm z,
    (OpenPartialHomeomorph.univBall (0 : ℂ) δ).right_inv
      (by rwa [OpenPartialHomeomorph.univBall_target _ hδ, mem_ball_zero_iff])⟩

/-! ### Four-space as a box -/

/-- Four-space in the domain of a saddle chart: the last two coordinates go to the disc of
radius `R₁` in the core, in reversed order, the first two to that of radius `R₂` in the cocore. -/
def saddleBox (δ R₁ R₂ : ℝ) (w : Fin 4 → ℝ) : ℂ × ℂ :=
  shrinkPair δ (Complex.I * conj (squeeze R₁ (offCocorePair w)), squeeze R₂ (offCorePair w))

section saddleBox

variable {δ R₁ R₂ : ℝ} (hδ : 0 < δ)
include hδ

theorem isOpenEmbedding_saddleBox : IsOpenEmbedding (saddleBox δ R₁ R₂) := by
  let L : (Fin 4 → ℝ) ≃ₜ ℂ × ℂ :=
    { toFun := fun w => (offCocorePair w, offCorePair w)
      invFun := fun p => ![p.2.re + 1 / 2, p.2.im + 1 / 2, p.1.re + 1 / 2, p.1.im + 1 / 2]
      left_inv := fun w => by
        funext i
        fin_cases i <;> simp [centredPair]
      right_inv := fun p => by
        refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [centredPair]
      continuous_toFun := offCocorePair.continuous.prodMk offCorePair.continuous
      continuous_invFun := continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop }
  let J : ℂ ≃ₜ ℂ := (Complex.conjLIE.toHomeomorph).trans
    (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)
  have h : IsOpenEmbedding fun p : ℂ × ℂ => (J (squeeze R₁ p.1), squeeze R₂ p.2) :=
    (J.isOpenEmbedding.comp (isOpenEmbedding_squeeze R₁)).prodMap (isOpenEmbedding_squeeze R₂)
  exact (isOpenEmbedding_shrinkPair hδ).comp (h.comp L.isOpenEmbedding)

theorem saddleBox_fst_eq_zero_iff {w : Fin 4 → ℝ} :
    (saddleBox δ R₁ R₂ w).1 = 0 ↔ offCocorePair w = 0 := by
  have h : √(1 + ‖squeeze R₁ (offCocorePair w)‖ * ‖squeeze R₂ (offCorePair w)‖ / δ) ≠ 0 :=
    (zero_lt_one.trans_le
      (one_le_shrinkFactor hδ (squeeze R₁ (offCocorePair w), squeeze R₂ (offCorePair w)))).ne'
  simp [saddleBox, shrinkPair, h, squeeze_eq_zero_iff]

theorem saddleBox_snd_eq_zero_iff {w : Fin 4 → ℝ} :
    (saddleBox δ R₁ R₂ w).2 = 0 ↔ offCorePair w = 0 := by
  have h : √(1 + ‖squeeze R₁ (offCocorePair w)‖ * ‖squeeze R₂ (offCorePair w)‖ / δ) ≠ 0 :=
    (zero_lt_one.trans_le
      (one_le_shrinkFactor hδ (squeeze R₁ (offCocorePair w), squeeze R₂ (offCorePair w)))).ne'
  simp [saddleBox, shrinkPair, h, squeeze_eq_zero_iff]

variable (h₁ : 0 < R₁) (h₂ : 0 < R₂)
include h₁ h₂

theorem norm_saddleBox_lt (w : Fin 4 → ℝ) :
    ‖(saddleBox δ R₁ R₂ w).1‖ < R₁ ∧ ‖(saddleBox δ R₁ R₂ w).2‖ < R₂ := by
  have h := norm_shrinkPair_le hδ (Complex.I * conj (squeeze R₁ (offCocorePair w)), squeeze R₂
      (offCorePair w))
  exact ⟨h.1.trans_lt (by simpa using norm_squeeze_lt h₁ _),
    h.2.trans_lt (norm_squeeze_lt h₂ _)⟩

omit hδ in
/-- The points of the axes inside the radii are in the box. -/
theorem exists_saddleBox_eq {p : ℂ × ℂ} (hp : p.1 = 0 ∨ p.2 = 0) (h1 : ‖p.1‖ < R₁)
    (h2 : ‖p.2‖ < R₂) : ∃ w, saddleBox δ R₁ R₂ w = p := by
  obtain ⟨u, hu⟩ := exists_squeeze_eq h₁ (z := conj (-Complex.I * p.1)) (by simpa using h1)
  obtain ⟨v, hv⟩ := exists_squeeze_eq h₂ h2
  refine ⟨![v.re + 1 / 2, v.im + 1 / 2, u.re + 1 / 2, u.im + 1 / 2], ?_⟩
  have e1 : offCocorePair ![v.re + 1 / 2, v.im + 1 / 2, u.re + 1 / 2, u.im + 1 / 2] = u := by
    apply Complex.ext <;> simp [centredPair]
  have e2 : offCorePair ![v.re + 1 / 2, v.im + 1 / 2, u.re + 1 / 2, u.im + 1 / 2] = v := by
    apply Complex.ext <;> simp [centredPair]
  rw [saddleBox, e1, e2, hu, hv, Complex.conj_conj, ← mul_assoc, mul_neg, Complex.I_mul_I,
    neg_neg, one_mul, shrinkPair]
  rcases hp with hp | hp <;> apply Prod.ext <;> simp [hp]

end saddleBox

/-- The derivative of the box at its centre: the first two coordinates turn into the cocore, the
last two into the core in reversed order. -/
theorem hasFDerivAt_saddleBox {δ R₁ R₂ : ℝ} (h₁ : 0 < R₁) (h₂ : 0 < R₂) :
    ∃ D : (Fin 4 → ℝ) →L[ℝ] ℂ × ℂ, HasFDerivAt (saddleBox δ R₁ R₂) D (cubeCenter 4) ∧
      Function.Bijective D ∧ ∀ u, D u = (R₁ • (⟨u 3, u 2⟩ : ℂ), R₂ • (⟨u 0, u 1⟩ : ℂ)) := by
  let P : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let Lξ : (Fin 4 → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (P 2) + Complex.I • Complex.ofRealCLM.comp (P 3)
  let Lη : (Fin 4 → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (P 0) + Complex.I • Complex.ofRealCLM.comp (P 1)
  have hξ : HasFDerivAt (fun w => offCocorePair w) Lξ (cubeCenter 4) := by
    have e : (fun w => offCocorePair w) = fun w => Lξ w - Lξ (cubeCenter 4) := funext fun w => by
      apply Complex.ext <;> simp [centredPair, Lξ, P, cubeCenter]
    rw [e]
    exact Lξ.hasFDerivAt.sub_const _
  have hη : HasFDerivAt (fun w => offCorePair w) Lη (cubeCenter 4) := by
    have e : (fun w => offCorePair w) = fun w => Lη w - Lη (cubeCenter 4) := funext fun w => by
      apply Complex.ext <;> simp [centredPair, Lη, P, cubeCenter]
    rw [e]
    exact Lη.hasFDerivAt.sub_const _
  have hξ0 : offCocorePair (cubeCenter 4) = 0 := by
    apply Complex.ext <;> simp [centredPair, cubeCenter]
  have hη0 : offCorePair (cubeCenter 4) = 0 := by
    apply Complex.ext <;> simp [centredPair, cubeCenter]
  let J : ℂ →L[ℝ] ℂ := (Complex.I • ContinuousLinearMap.id ℝ ℂ).comp
    (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have h1 := J.hasFDerivAt.comp (cubeCenter 4)
    ((hξ0.symm ▸ hasFDerivAt_squeeze_zero h₁ :
      HasFDerivAt (squeeze R₁) _ (offCocorePair (cubeCenter 4))).comp (cubeCenter 4) hξ)
  have h2 := (hη0.symm ▸ hasFDerivAt_squeeze_zero h₂ :
      HasFDerivAt (squeeze R₂) _ (offCorePair (cubeCenter 4))).comp (cubeCenter 4) hη
  set A := (J.comp ((R₁ • ContinuousLinearMap.id ℝ ℂ).comp Lξ)).prod
    ((R₂ • ContinuousLinearMap.id ℝ ℂ).comp Lη)
  have happ : ∀ u, A u = (R₁ • (⟨u 3, u 2⟩ : ℂ), R₂ • (⟨u 0, u 1⟩ : ℂ)) := fun u => by
    apply Prod.ext <;> apply Complex.ext <;>
      simp [A, J, Lξ, Lη, P]
  refine ⟨A, ?_, ?_, happ⟩
  · have h0 : (J (squeeze R₁ (offCocorePair (cubeCenter 4))), squeeze R₂ (offCorePair (cubeCenter
        4))) = 0 := by
      rw [hξ0, hη0, squeeze_zero, squeeze_zero, map_zero]; rfl
    have h := (h0.symm ▸ hasFDerivAt_shrinkPair_zero (w := δ) :
      HasFDerivAt (shrinkPair δ) _
        (J (squeeze R₁ (offCocorePair (cubeCenter 4))), squeeze R₂ (offCorePair (cubeCenter
            4)))).comp (cubeCenter 4)
          (h1.prodMk h2)
    rw [ContinuousLinearMap.id_comp] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun w => rfl)
  · refine Function.bijective_iff_has_inverse.2
      ⟨fun p => ![p.2.re / R₂, p.2.im / R₂, p.1.im / R₁, p.1.re / R₁], fun u => ?_, fun p => ?_⟩
    · funext i
      rw [happ]
      fin_cases i <;> simp <;> field_simp
    · rw [happ]
      apply Prod.ext <;> apply Complex.ext <;> simp <;> field_simp

namespace Bordism.MiddleHandles

variable {M : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {N N' : ClosedOrientedManifold 3} {f : W.carrier → ℝ} {a b : ℝ} {ι : N.carrier → W.carrier}
  {ι' : N'.carrier → W.carrier} (H : W.MiddleHandles f a b ι ι') {l h : ℝ}

/-- Heights below and above the levels within reach of the charts. -/
structure IsWindow (l h : ℝ) : Prop where
  lo_lt : H.lo < l
  lt_a : l < a
  b_lt : b < h
  lt_hi : h < H.hi

/-- The radius of the boxes in the core and in the cocore. -/
def boxRadii (l h : ℝ) (j : Fin H.count) : ℝ × ℝ := (√(H.value j - l), √(h - H.value j))

variable {H}

theorem IsWindow.radii_pos (hl : H.IsWindow l h) (j : Fin H.count) :
    0 < (H.boxRadii l h j).1 ∧ 0 < (H.boxRadii l h j).2 :=
  ⟨Real.sqrt_pos.2 (sub_pos.2 (hl.lt_a.trans (H.value_mem j).1)),
    Real.sqrt_pos.2 (sub_pos.2 ((H.value_mem j).2.trans hl.b_lt))⟩

theorem IsWindow.radii_sq (hl : H.IsWindow l h) (j : Fin H.count) :
    (H.boxRadii l h j).1 ^ 2 = H.value j - l ∧ (H.boxRadii l h j).2 ^ 2 = h - H.value j :=
  ⟨Real.sq_sqrt (sub_pos.2 (hl.lt_a.trans (H.value_mem j).1)).le,
    Real.sq_sqrt (sub_pos.2 ((H.value_mem j).2.trans hl.b_lt)).le⟩

/-- The closed discs on the axes lie in the domain of the chart. -/
theorem IsWindow.mem_saddleDomain_of_axes (hl : H.IsWindow l h) (j : Fin H.count) {p : ℂ × ℂ}
    (hp : p.1 = 0 ∧ ‖p.2‖ ≤ (H.boxRadii l h j).2 ∨ p.2 = 0 ∧ ‖p.1‖ ≤ (H.boxRadii l h j).1) :
    p ∈ saddleDomain H.width H.lo H.hi (H.value j) := by
  obtain ⟨h1, h2⟩ := hl.radii_sq j
  have hv := H.value_mem j
  have := hl.lo_lt; have := hl.lt_a; have := hl.b_lt; have := hl.lt_hi
  rcases hp with ⟨e, hp⟩ | ⟨e, hp⟩ <;> refine ⟨by simp [e, H.width_pos], ?_, ?_⟩ <;>
    have h3 := pow_le_pow_left₀ (norm_nonneg _) hp 2 <;> simp [e] <;>
    nlinarith [hv.1, hv.2, sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

/-- The box is in the domain of the chart, at heights between the two ends of the window. -/
theorem IsWindow.saddleBox_spec (hl : H.IsWindow l h) (j : Fin H.count) (w : Fin 4 → ℝ) :
    saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2 w ∈
        saddleDomain H.width H.lo H.hi (H.value j) ∧
      H.value j - ‖(saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2 w).1‖ ^ 2 +
        ‖(saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2 w).2‖ ^ 2 ∈ Ioo l h := by
  obtain ⟨h1, h2⟩ := hl.radii_sq j
  obtain ⟨hp1, hp2⟩ := hl.radii_pos j
  obtain ⟨e1, e2⟩ := norm_saddleBox_lt H.width_pos hp1 hp2 w
  have f1 := pow_lt_pow_left₀ e1 (norm_nonneg _) two_ne_zero
  have f2 := pow_lt_pow_left₀ e2 (norm_nonneg _) two_ne_zero
  rw [h1] at f1
  rw [h2] at f2
  have hmem : H.value j - ‖(saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2 w).1‖ ^ 2 +
      ‖(saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2 w).2‖ ^ 2 ∈ Ioo l h :=
    ⟨by nlinarith [sq_nonneg ‖(saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2 w).2‖],
      by nlinarith [sq_nonneg ‖(saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2 w).1‖]⟩
  exact ⟨⟨shrinkPair_mem H.width_pos _, hl.lo_lt.trans hmem.1, hmem.2.trans hl.lt_hi⟩, hmem⟩

variable (H) in
theorem continuousOn_chart (j : Fin H.count) :
    ContinuousOn (H.chart j) (saddleDomain H.width H.lo H.hi (H.value j)) := fun p hp =>
  (H.chart_isLocalDiffeomorphAt j p hp).contMDiffAt.continuousAt.continuousWithinAt

/-- The box of a middle handle: the last two coordinates are on the core, the first two on the
cocore. -/
def handleBox (hl : H.IsWindow l h) (j : Fin H.count) : C(Fin 4 → ℝ, W.carrier) :=
  ⟨fun w => H.chart j (saddleBox H.width (H.boxRadii l h j).1 (H.boxRadii l h j).2 w),
    (H.continuousOn_chart j).comp_continuous
      (isOpenEmbedding_saddleBox H.width_pos).continuous fun w => (hl.saddleBox_spec j w).1⟩

variable (hl : H.IsWindow l h) (j : Fin H.count)

theorem handleBox_height (w : Fin 4 → ℝ) : f (handleBox hl j w) ∈ Ioo l h := by
  show f (H.chart j _) ∈ _
  rw [H.chart_height j _ (hl.saddleBox_spec j w).1]
  exact (hl.saddleBox_spec j w).2

theorem range_handleBox_subset :
    range (handleBox hl j) ⊆ H.chart j '' saddleDomain H.width H.lo H.hi (H.value j) := by
  rintro _ ⟨w, rfl⟩
  exact mem_image_of_mem _ (hl.saddleBox_spec j w).1

theorem isOpenEmbedding_handleBox : IsOpenEmbedding (handleBox hl j) := by
  have hs := isOpenEmbedding_saddleBox (R₁ := (H.boxRadii l h j).1) (R₂ := (H.boxRadii l h j).2)
    H.width_pos
  refine .of_continuous_injective_isOpenMap (handleBox hl j).continuous (fun v w e => hs.injective
    (H.chart_injOn j (hl.saddleBox_spec j v).1 (hl.saddleBox_spec j w).1 e)) fun O hO => ?_
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨Φ, hΦ, heq⟩ := H.chart_isLocalDiffeomorphAt j _ (hl.saddleBox_spec j w).1
  refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    ((hs.isOpenMap O hO).inter Φ.open_source) inter_subset_right).mem_nhds
      ⟨_, ⟨mem_image_of_mem _ hw, hΦ⟩, (heq hΦ).symm⟩) ?_
  rintro _ ⟨_, ⟨⟨v, hv, rfl⟩, hvΦ⟩, rfl⟩
  exact ⟨v, hv, heq hvΦ⟩

theorem pairwise_disjoint_range_handleBox :
    Pairwise fun i j => Disjoint (range (handleBox hl i)) (range (handleBox hl j)) := fun i j hij =>
  (H.chart_disjoint hij).mono (range_handleBox_subset hl i) (range_handleBox_subset hl j)

/-- The closure of the cocore disc of a box meets the heights below the window's top only in
the disc. -/
theorem closure_cocore_inter_subset :
    {x | f x < h} ∩ closure (handleBox hl j '' {w | offCocorePair w = 0}) ⊆ handleBox hl j '' {w |
        offCocorePair w = 0} := by
  set C : Set (ℂ × ℂ) := ({0} : Set ℂ) ×ˢ Metric.closedBall (0 : ℂ) (H.boxRadii l h j).2
  have hC : C ⊆ saddleDomain H.width H.lo H.hi (H.value j) := fun p hp =>
    hl.mem_saddleDomain_of_axes j (.inl ⟨hp.1, mem_closedBall_zero_iff.1 hp.2⟩)
  have hcl : IsClosed (H.chart j '' C) :=
    ((isCompact_singleton.prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((H.continuousOn_chart j).mono hC)).isClosed
  have hsub : handleBox hl j '' {w | offCocorePair w = 0} ⊆ H.chart j '' C := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_image_of_mem _ ⟨(saddleBox_fst_eq_zero_iff H.width_pos).2 hw,
      mem_closedBall_zero_iff.2
        (norm_saddleBox_lt H.width_pos (hl.radii_pos j).1 (hl.radii_pos j).2 w).2.le⟩
  rintro x ⟨hx, hxc⟩
  obtain ⟨p, hp, rfl⟩ := closure_minimal hsub hcl hxc
  have hx' : H.value j - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < h := (H.chart_height j p (hC hp)).symm.trans_lt hx
  have h0 : p.1 = 0 := hp.1
  have hlt : ‖p.2‖ < (H.boxRadii l h j).2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
    rw [h0, norm_zero] at hx'
    rw [(hl.radii_sq j).2]
    linarith
  obtain ⟨w, hw⟩ := exists_saddleBox_eq (δ := H.width) (hl.radii_pos j).1 (hl.radii_pos j).2
    (.inl h0) (by rw [h0, norm_zero]; exact (hl.radii_pos j).1) hlt
  exact ⟨w, (saddleBox_fst_eq_zero_iff H.width_pos).1 (hw ▸ h0), congrArg (H.chart j) hw⟩

/-- The closure of the core disc of a box meets the heights above the window's bottom only in the
disc. -/
theorem closure_core_inter_subset :
    {x | l < f x} ∩ closure (handleBox hl j '' {w | offCorePair w = 0}) ⊆ handleBox hl j '' {w |
        offCorePair w = 0} := by
  set C : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) (H.boxRadii l h j).1 ×ˢ ({0} : Set ℂ)
  have hC : C ⊆ saddleDomain H.width H.lo H.hi (H.value j) := fun p hp =>
    hl.mem_saddleDomain_of_axes j (.inr ⟨hp.2, mem_closedBall_zero_iff.1 hp.1⟩)
  have hcl : IsClosed (H.chart j '' C) :=
    (((isCompact_closedBall _ _).prod isCompact_singleton).image_of_continuousOn
      ((H.continuousOn_chart j).mono hC)).isClosed
  have hsub : handleBox hl j '' {w | offCorePair w = 0} ⊆ H.chart j '' C := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2
      (norm_saddleBox_lt H.width_pos (hl.radii_pos j).1 (hl.radii_pos j).2 w).1.le,
      (saddleBox_snd_eq_zero_iff H.width_pos).2 hw⟩
  rintro x ⟨hx, hxc⟩
  obtain ⟨p, hp, rfl⟩ := closure_minimal hsub hcl hxc
  have hx' : l < H.value j - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := hx.trans_eq (H.chart_height j p (hC hp))
  have h0 : p.2 = 0 := hp.2
  have hlt : ‖p.1‖ < (H.boxRadii l h j).1 := by
    refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
    rw [h0, norm_zero] at hx'
    rw [(hl.radii_sq j).1]
    linarith
  obtain ⟨w, hw⟩ := exists_saddleBox_eq (δ := H.width) (hl.radii_pos j).1 (hl.radii_pos j).2
    (.inr h0) hlt (by rw [h0, norm_zero]; exact (hl.radii_pos j).2)
  exact ⟨w, (saddleBox_snd_eq_zero_iff H.width_pos).1 (hw ▸ h0), congrArg (H.chart j) hw⟩

/-- The closure of the core disc of a box lies at heights at most the critical value. -/
theorem closure_core_subset :
    closure (handleBox hl j '' {w | offCorePair w = 0}) ⊆ {x | f x ≤ H.value j} := by
  set C : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) (H.boxRadii l h j).1 ×ˢ ({0} : Set ℂ)
  have hC : C ⊆ saddleDomain H.width H.lo H.hi (H.value j) := fun p hp =>
    hl.mem_saddleDomain_of_axes j (.inr ⟨hp.2, mem_closedBall_zero_iff.1 hp.1⟩)
  refine (closure_minimal (t := H.chart j '' C) ?_
    (((isCompact_closedBall _ _).prod isCompact_singleton).image_of_continuousOn
      ((H.continuousOn_chart j).mono hC)).isClosed).trans ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2
      (norm_saddleBox_lt H.width_pos (hl.radii_pos j).1 (hl.radii_pos j).2 w).1.le,
      (saddleBox_snd_eq_zero_iff H.width_pos).2 hw⟩
  · rintro _ ⟨p, hp, rfl⟩
    show f (H.chart j p) ≤ _
    rw [H.chart_height j p (hC hp), show p.2 = 0 from hp.2, norm_zero]
    nlinarith [sq_nonneg ‖p.1‖]

/-- The closure of the cocore disc of a box lies at heights at least the critical value. -/
theorem closure_cocore_subset :
    closure (handleBox hl j '' {w | offCocorePair w = 0}) ⊆ {x | H.value j ≤ f x} := by
  set C : Set (ℂ × ℂ) := ({0} : Set ℂ) ×ˢ Metric.closedBall (0 : ℂ) (H.boxRadii l h j).2
  have hC : C ⊆ saddleDomain H.width H.lo H.hi (H.value j) := fun p hp =>
    hl.mem_saddleDomain_of_axes j (.inl ⟨hp.1, mem_closedBall_zero_iff.1 hp.2⟩)
  refine (closure_minimal (t := H.chart j '' C) ?_
    ((isCompact_singleton.prod (isCompact_closedBall _ _)).image_of_continuousOn
      ((H.continuousOn_chart j).mono hC)).isClosed).trans ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact mem_image_of_mem _ ⟨(saddleBox_fst_eq_zero_iff H.width_pos).2 hw,
      mem_closedBall_zero_iff.2
        (norm_saddleBox_lt H.width_pos (hl.radii_pos j).1 (hl.radii_pos j).2 w).2.le⟩
  · rintro _ ⟨p, hp, rfl⟩
    show _ ≤ f (H.chart j p)
    rw [H.chart_height j p (hC hp), show p.1 = 0 from hp.1, norm_zero]
    nlinarith [sq_nonneg ‖p.2‖]

/-- A fundamental cycle has degree one at the centre of each box. -/
theorem isNullAway_handleBox (hf : W.IsOrderedMorse f a b) {c : singularChains W.carrier 4}
    (hc : IsFundamentalCycle W.orientation c) :
    IsNullAway {handleBox hl j (cubeCenter 4)}
      (c - pushChain (handleBox hl j) 4 (cubeChain 4)) := by
  let E := EuclideanSpace ℝ (Fin 4)
  let Φ : E ≃L[ℝ] (Fin 4 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ
  let T : C(Fin 4 → ℝ, E) := ⟨Φ.symm, Φ.symm.continuous⟩
  obtain ⟨v, t₀, ht₀, hvt, hdet, hnull⟩ := exists_isNullAway_cubeChain_four_sub T fun x i => rfl
  set p := T (cubeCenter 4)
  let g : C(E, W.carrier) := (handleBox hl j).comp ⟨Φ, Φ.continuous⟩
  have hE : finrank ℝ E = 3 + 1 := finrank_euclideanSpace_fin
  set o₀ : ManifoldOrientation (𝓡 4) E := standardOrientation 4
  -- the standard frame reordered
  let π : Fin 4 → Fin 4 := ![2, 3, 0, 1]
  have hframe : ∀ w : Fin 4 → E, IsPositiveFrame (euclideanOrientation 4)
      (fun k => w (Fin.cast hE k)) ↔ 0 < Matrix.det (fun i k => w k i) := fun w => by
    rw [euclideanOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex]
    show 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det w ↔ _
    rw [Basis.det_apply]
    exact iff_of_eq (congrArg (fun A : Matrix _ _ ℝ => 0 < A.det)
      (Matrix.ext fun i k => by simp [Basis.toMatrix_apply]))
  -- the class of the straight simplex at the centre
  have hσ : HasLocalOrientationClass o₀ p (straightSimplex v).toChain := by
    refine hasLocalOrientationClass_chartSimplex (x := p) (v := v) hE (mem_extChartAt_source p)
      BoundarylessManifold.isInteriorPoint ?_ (by simp [chartAt_self_eq])
      (fun t => by simp [chartAt_self_eq]; rfl) ?_ ht₀ (by simpa [chartAt_self_eq] using hvt)
    · rw [show tangentCoordChange (𝓡 4) p p p = ContinuousLinearMap.id ℝ E from
        ContinuousLinearMap.ext fun e => tangentCoordChange_self (mem_extChartAt_source p)]
      exact preservesOrientation_id _
    · exact (hframe (simplexEdges v)).2 hdet
  obtain ⟨hp1, hp2⟩ := hl.radii_pos j
  set R₁ := (H.boxRadii l h j).1
  set R₂ := (H.boxRadii l h j).2
  obtain ⟨D, hD, hDbij, hDval⟩ := hasFDerivAt_saddleBox (δ := H.width) hp1 hp2
  set q := saddleBox H.width R₁ R₂ (cubeCenter 4)
  have hq : q ∈ saddleDomain H.width H.lo H.hi (H.value j) := (hl.saddleBox_spec j _).1
  have hΦp : Φ p = cubeCenter 4 := Φ.apply_symm_apply _
  have hd : HasMFDerivAt (𝓡 4) (collarModel 3) g p
      ((mfderiv 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) q).comp (D.comp (Φ : E →L[ℝ] _))) := by
    have h1 : HasFDerivAt (fun x : E => saddleBox H.width R₁ R₂ (Φ x))
        (D.comp (Φ : E →L[ℝ] _)) p :=
      (show HasFDerivAt (saddleBox H.width R₁ R₂) D (Φ p) by rw [hΦp]; exact hD).comp p
        Φ.hasFDerivAt
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j)
        (saddleBox H.width R₁ R₂ (Φ p)) := by
      rw [hΦp]
      exact (H.chart_isLocalDiffeomorphAt j q hq).contMDiffAt.mdifferentiableAt (by simp)
    have := h2.hasMFDerivAt.comp p h1.hasMFDerivAt
    rw [hΦp] at this
    exact this
  have hgp : g p = H.chart j q := by
    show H.chart j (saddleBox H.width R₁ R₂ (Φ p)) = _
    rw [hΦp]
  have hint : (collarModel 3).IsInteriorPoint (g p) :=
    (hf.isInteriorPoint W (((handleBox_height hl j (Φ p)).2.trans hl.lt_hi).trans H.hi_lt_one)).2
  have ho : PreservesOrientation (differential (𝓡 4) (collarModel 3) g p).toLinearMap
      (o₀.orient p) (W.orientation.orient (g p)) := by
    have hA : ∀ x, differential (𝓡 4) (collarModel 3) g p x =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) q (D (Φ x)) := fun x => by
      show mfderiv (𝓡 4) (collarModel 3) g p x = _
      rw [hd.mfderiv]
      rfl
    have hbij : Function.Bijective (differential (𝓡 4) (collarModel 3) g p) := by
      rw [show (differential (𝓡 4) (collarModel 3) g p : E → _) =
        (mfderiv 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) q) ∘ D ∘ Φ from funext hA]
      exact (bijective_differential (H.chart_isLocalDiffeomorphAt j q hq) (by simp)).comp
        (hDbij.comp Φ.bijective)
    let w : Fin 4 → E := fun k => EuclideanSpace.single (π k) 1
    have hdetw : 0 < Matrix.det (fun i k => w k i) := by
      have hM : (Matrix.of fun i k => w k i) =
          !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
        ext i k
        fin_cases i <;> fin_cases k <;> simp [w, π, PiLp.single_apply]
      show 0 < (Matrix.of fun i k => w k i).det
      rw [hM]
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    obtain ⟨y, hy, hproj, hpos⟩ := H.chart_oriented j q hq
    have hyq : H.chart j q = y := hproj 0
    subst hyq
    refine preservesOrientation_of_isPositiveFrame (v := fun k => w (Fin.cast hE k)) hbij
      ((hframe w).2 hdetw) (hy.trans hE.symm) ?_
    rw [hgp]
    have hr : ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))),
        0 < ![R₁, R₁, R₂, R₂] (Fin.cast hy i) := fun i => by
      generalize Fin.cast hy i = m
      fin_cases m <;> simp [hp1, hp2]
    refine Eq.mp (congrArg (IsPositiveFrame _) (funext fun i => ?_))
      ((isPositiveFrame_smul_iff _ _ hr).2 hpos)
    show ![R₁, R₁, R₂, R₂] (Fin.cast hy i) • mfderiv 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) q
        (![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] (Fin.cast hy i) : ℂ × ℂ) =
      differential (𝓡 4) (collarModel 3) g p (w _)
    rw [hA]
    refine ((mfderiv 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) q).map_smul _ _).symm.trans
      (congrArg _ ?_)
    rw [hDval]
    show ![R₁, R₁, R₂, R₂] (Fin.cast hy i) •
      (![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] (Fin.cast hy i) : ℂ × ℂ) = _
    generalize hm : Fin.cast hy i = m
    have hw : ∀ e k : Fin 4, Φ (EuclideanSpace.single e (1 : ℝ)) k = if k = e then 1 else 0 :=
      fun e k => by
        show EuclideanSpace.single e (1 : ℝ) k = _
        simp [PiLp.single_apply]
    rw [show (Fin.cast hE (Fin.cast (hy.trans hE.symm) i) : Fin 4) = m from Fin.ext
      (congrArg Fin.val hm :)]
    fin_cases m <;> apply Prod.ext <;> apply Complex.ext <;> simp [w, hw, π]
  have hinj : ∀ x, g x = g p → x = p := fun x hx =>
    Φ.injective ((isOpenEmbedding_handleBox hl j).injective hx)
  have hclass := hσ.pushChain (o' := W.orientation) (f := g) hE BoundarylessManifold.isInteriorPoint
    hint hd.mdifferentiableAt ho hinj
  have hmaps : MapsTo g ({p} : Set E)ᶜ ({g p} : Set W.carrier)ᶜ := fun x hx e => hx (hinj x e)
  have hpush := hnull.pushChain g hmaps
  rw [map_sub, ← pushChain_comp, show g.comp T = handleBox hl j from
    ContinuousMap.ext fun x => congrArg (handleBox hl j) (Φ.apply_symm_apply x)] at hpush
  obtain ⟨σ, s, b', hσ', hb'⟩ := hc.2 (g p) hint
  have hcp : HasLocalOrientationClass W.orientation (g p) c := ⟨σ, s, hσ', b', hb'⟩
  have := (hcp.isNullAway_sub hint hclass).sub hpush
  rw [sub_sub_sub_cancel_right] at this
  rwa [show g p = handleBox hl j (cubeCenter 4) from congrArg (handleBox hl j) hΦp] at this

end Bordism.MiddleHandles

end Canon

end
