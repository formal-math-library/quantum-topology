/-
Sections of the spinor bundle and the classes of the generators of a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.CompatibleZeros
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldIndependence
import Canon.Lemmas.SeibergWitten.GeneratorSection
import Canon.Lemmas.SeibergWitten.HomologousConjugation

/-!
# Sections off the lines of a generator

Let `v` be a field on a three-manifold with a Heegaard diagram along which the same function
increases as along a gradient-like field, but for a ball about the trajectory of the basepoint, and
whose zeros lie on the trajectories of a generator. A field without zeros has the class of the
generator if and only if off these trajectories its spinor bundle has a section without zeros on
which `v` acts by its length.

## Main definitions

* `SeibergWitten.IsSectionOn`

## Main results

* `SeibergWitten.isGeneratorSpinClass_of_isSectionOn`
* `SeibergWitten.exists_isOpen_forall_isGeneratorSpinClass`
* `SeibergWitten.exists_isSectionOn`
-/

open Filter HeegaardFloer HeegaardFloer.IsGeneratorSpinClass Manifold Matrix Quaternion Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- On the open set `U` the smooth map `σ` to the quaternions has no zeros and carries the direction
of `u` to that of the field with the components `v`. -/
structure IsSectionOn (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace (𝓡 3) x) (v : M → Fin 3 → ℝ) (U : Set M) (σ : M → ℍ[ℝ]) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ U
  ne_zero (y : M) (hy : y ∈ U) : σ y ≠ 0
  mul_eq (y : M) (hy : y ∈ U) :
    imQ (v y) * σ y = √(v y ⬝ᵥ v y) • (σ y * imQ (direction he u y))

variable {v : M → Fin 3 → ℝ}

/-- Two fields which are nowhere opposite: a section for the first one. -/
theorem isSectionOn_one_sub
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0) {U : Set M} (hU : IsOpen U) (hv : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v U)
    (hv0 : ∀ y ∈ U, v y ≠ 0)
    (h : ∀ y ∈ U, (√(∑ j, v y j ^ 2))⁻¹ • v y ≠ -direction he u y) :
    IsSectionOn he u v U fun y =>
      1 - imQ ((√(∑ j, v y j ^ 2))⁻¹ • v y) * imQ (direction he u y) := by
  have hS : ∀ y ∈ U, 0 < ∑ j, v y j ^ 2 := fun y hy =>
    (Finset.sum_nonneg fun j _ => sq_nonneg _).lt_of_ne fun h0 => hv0 y hy <| funext fun j =>
      pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        sq_nonneg (v y j)).1 h0.symm j (Finset.mem_univ j))
  have hn (y : M) : direction he u y ⬝ᵥ direction he u y = 1 :=
    dotProduct_direction_self he u (hu0 y)
  have hvv (y : M) : v y ⬝ᵥ v y = ∑ j, v y j ^ 2 := Finset.sum_congr rfl fun j _ => (sq _).symm
  have hm1 : ∀ y ∈ U, ((√(∑ j, v y j ^ 2))⁻¹ • v y) ⬝ᵥ ((√(∑ j, v y j ^ 2))⁻¹ • v y) = 1 :=
    fun y hy => by
      rw [smul_dotProduct, dotProduct_smul, hvv, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt (hS y hy).le, inv_mul_cancel₀ (hS y hy).ne']
  have hmul : ContDiff ℝ ∞ fun p : ℍ[ℝ] × ℍ[ℝ] => p.1 * p.2 := contDiff_fst.mul contDiff_snd
  refine ⟨hU, fun y hy => ContMDiffAt.contMDiffWithinAt (contMDiffAt_const.sub
    (hmul.contDiffAt.comp_contMDiffAt ((imQCLM.contDiff.contDiffAt.comp_contMDiffAt
      ((contDiffAt_inv_sqrt_smul (hS y hy).ne').comp_contMDiffAt
        (hv.contMDiffAt (hU.mem_nhds hy)))).prodMk_space
      (imQCLM.contDiff.contDiffAt.comp_contMDiffAt (contMDiff_direction he u hu hu0 y))))),
    fun y hy h0 => h y hy ?_, fun y hy => ?_⟩
  · have h1 := normSq_one_sub_imQ_mul_imQ (hm1 y hy) (hn y)
    rw [h0, map_zero] at h1
    refine eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.1 ?_)
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hn y, hm1 y hy,
      dotProduct_comm (direction he u y)]
    linarith
  · have h1 : imQ (v y) = √(∑ j, v y j ^ 2) • imQ ((√(∑ j, v y j ^ 2))⁻¹ • v y) := by
      rw [← imQCLM_apply, ← imQCLM_apply, ← map_smul, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.2 (hS y hy)).ne', one_smul]
    have h2 := imQ_mul_self_of_dotProduct_self (hm1 y hy)
    have h3 := imQ_mul_self_of_dotProduct_self (hn y)
    rw [hvv, h1, smul_mul_assoc, mul_sub, sub_mul, ← mul_assoc, h2, mul_assoc, h3]
    congr 1
    noncomm_ring

/-- Sections for two fields that are nowhere opposite. -/
theorem IsSectionOn.exists_of_ne {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : M) → TangentSpace (𝓡 3) x} {v' : M → Fin 3 → ℝ} {U U' : Set M} {s : M → ℍ[ℝ]}
    (h : IsSectionOn he u v U s) (hU' : IsOpen U') (hUU' : U' ⊆ U)
    (hv : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v U')
    (hv' : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v' U') (hv0 : ∀ y ∈ U', v y ≠ 0)
    (hne : ∀ y ∈ U', ∀ k : ℝ, 0 ≤ k → v' y ≠ -k • v y) : ∃ s', IsSectionOn he u v' U' s' := by
  have hS {y : Fin 3 → ℝ} (hy : y ≠ 0) : 0 < ∑ j, y j ^ 2 :=
    (Finset.sum_nonneg fun j _ => sq_nonneg _).lt_of_ne fun h0 => hy <| funext fun j =>
      pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        sq_nonneg (y j)).1 h0.symm j (Finset.mem_univ j))
  have hv'0 : ∀ y ∈ U', v' y ≠ 0 := fun y hy h0 => hne y hy 0 le_rfl (by simp [h0])
  have hvv (y : Fin 3 → ℝ) : y ⬝ᵥ y = ∑ j, y j ^ 2 := Finset.sum_congr rfl fun j _ => (sq _).symm
  have hm {y : Fin 3 → ℝ} (hy : y ≠ 0) : y = √(y ⬝ᵥ y) • (√(∑ j, y j ^ 2))⁻¹ • y := by
    rw [hvv, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (hS hy)).ne', one_smul]
  have hm1 {y : Fin 3 → ℝ} (hy : y ≠ 0) :
      ((√(∑ j, y j ^ 2))⁻¹ • y) ⬝ᵥ ((√(∑ j, y j ^ 2))⁻¹ • y) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, hvv, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (hS hy).le, inv_mul_cancel₀ (hS hy).ne']
  have hmul : ContDiff ℝ ∞ fun p : ℍ[ℝ] × ℍ[ℝ] => p.1 * p.2 := contDiff_fst.mul contDiff_snd
  have hms {v : M → Fin 3 → ℝ} (hv : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v U')
      (hv0 : ∀ y ∈ U', v y ≠ 0) (y : M) (hy : y ∈ U') :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => imQ ((√(∑ j, v y j ^ 2))⁻¹ • v y)) y :=
    imQCLM.contDiff.contDiffAt.comp_contMDiffAt ((contDiffAt_inv_sqrt_smul
      (hS (hv0 y hy)).ne').comp_contMDiffAt (hv.contMDiffAt (hU'.mem_nhds hy)))
  refine ⟨fun y => (1 - imQ ((√(∑ j, v' y j ^ 2))⁻¹ • v' y) *
    imQ ((√(∑ j, v y j ^ 2))⁻¹ • v y)) * s y, hU', fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have h1 := hmul.contDiffAt.comp_contMDiffAt
      ((hms hv' hv'0 y hy).prodMk_space (hms hv hv0 y hy))
    exact (hmul.contDiffAt.comp_contMDiffAt ((contMDiffAt_const.sub h1).prodMk_space
      (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hUU' hy))))).contMDiffWithinAt
  · refine mul_ne_zero (fun h0 => ?_) (h.ne_zero y (hUU' hy))
    have h1 := normSq_one_sub_imQ_mul_imQ (hm1 (hv'0 y hy)) (hm1 (hv0 y hy))
    rw [h0, map_zero] at h1
    have h2 : (√(∑ j, v' y j ^ 2))⁻¹ • v' y = -((√(∑ j, v y j ^ 2))⁻¹ • v y) := by
      refine eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.1 ?_)
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hm1 (hv'0 y hy), hm1 (hv0 y hy),
        dotProduct_comm ((√(∑ j, v y j ^ 2))⁻¹ • v y)]
      linarith
    refine hne y hy (√(v' y ⬝ᵥ v' y) * (√(∑ j, v y j ^ 2))⁻¹) (by positivity) ?_
    rw [neg_smul, mul_smul, ← smul_neg, ← h2]
    exact hm (hv'0 y hy)
  · have h1 {y : Fin 3 → ℝ} (hy : y ≠ 0) :
        imQ y = √(y ⬝ᵥ y) • imQ ((√(∑ j, y j ^ 2))⁻¹ • y) := by
      conv_lhs => rw [hm hy]
      exact imQCLM.map_smul _ _
    have h2 := h.mul_eq y (hUU' hy)
    have h3 : √(v y ⬝ᵥ v y) ≠ 0 := by
      rw [hvv]
      exact (Real.sqrt_pos.2 (hS (hv0 y hy))).ne'
    rw [h1 (hv0 y hy), smul_mul_assoc] at h2
    have h4 := smul_right_injective ℍ[ℝ] h3 h2
    have h5 := imQ_mul_self_of_dotProduct_self (hm1 (hv'0 y hy))
    have h6 := imQ_mul_self_of_dotProduct_self (hm1 (hv0 y hy))
    rw [h1 (hv'0 y hy), smul_mul_assoc, mul_assoc _ (s y), ← h4, ← mul_assoc, ← mul_assoc]
    congr 2
    rw [mul_sub, sub_mul, ← mul_assoc, h5, mul_assoc, h6]
    noncomm_ring

/-- Sections for conjugate fields. -/
theorem IsSectionOn.mul {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u u' : (x : M) → TangentSpace (𝓡 3) x} {U : Set M} {s G : M → ℍ[ℝ]}
    (h : IsSectionOn he u v U s) (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G) (hG1 : ∀ y, normSq (G y) = 1)
    (hGu : ∀ y, imQ (direction he u' y) = star (G y) * imQ (direction he u y) * G y) :
    IsSectionOn he u' v U fun y => s y * G y where
  isOpen := h.isOpen
  contMDiffOn y hy := ContDiffAt.comp_contMDiffWithinAt (g := fun p : ℍ[ℝ] × ℍ[ℝ] => p.1 * p.2)
    (contDiffAt_fst.mul contDiffAt_snd) ((h.contMDiffOn y hy).prodMk_space (hG y).contMDiffWithinAt)
  ne_zero y hy := mul_ne_zero (h.ne_zero y hy) fun h0 => by simpa [h0] using hG1 y
  mul_eq y hy := by
    rw [← mul_assoc, h.mul_eq y hy, hGu, ← mul_assoc, ← mul_assoc, mul_assoc (s y) (G y),
      self_mul_star, hG1, coe_one, mul_one, smul_mul_assoc]

variable [T2Space M] [CompactSpace M] {w : (x : M) → TangentSpace (𝓡 3) x} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {z : M} {x : Fin g → M} {f : M → ℝ} {B₀ : Set M}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (hw : IsCompatibleField H₁ H₂ α β w) (hH : H₁ ∪ H₂ = univ) (σ τ : Equiv.Perm (Fin g))
  (hxα : ∀ k, x k ∈ range (α (σ k))) (hxβ : ∀ k, x k ∈ range (β (τ k))) (hz : z ∈ H₁ ∩ H₂)
  (hzα : ∀ i, z ∉ range (α i)) (hzβ : ∀ j, z ∉ range (β j))
  (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
  (hwf : ∀ y, w y ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (w y)))
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hB₀ : IsChartBall B₀)
  (hvf : ∀ y ∉ interior B₀, v y ≠ 0 →
    0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (∑ k, v y k • e k y)))
  (hγz : ∀ γ, IsMIntegralCurve γ w → γ 0 = z → closure (range γ) ⊆ interior B₀)
  (hγx : ∀ γ, IsMIntegralCurve γ w → γ 0 ∈ range x → Disjoint (closure (range γ)) B₀)
  (hv0 : ∀ y, v y = 0 → ∃ γ, IsMIntegralCurve γ w ∧ γ 0 ∈ range x ∧ y ∈ closure (range γ))

include hw hH σ τ hxα hxβ hz hzα hzβ hB₀ hγz hγx in
/-- Balls about the lines of a generator, off a ball about the line of the basepoint. -/
theorem exists_isChartBall_disjoint : ∃ (B : Fin g → Set M) (γ : Fin g → ℝ → M),
    (∀ k, IsChartBall (B k)) ∧ (∀ k, Disjoint B₀ (B k)) ∧
      (Pairwise fun k l => Disjoint (B k) (B l)) ∧ ∀ k, IsMIntegralCurve (γ k) w ∧ γ k 0 = x k ∧
        closure (range (γ k)) ⊆ interior (B k) := by
  have hc : ∀ {B : Set M}, IsChartBall B → IsCompact B ∧ IsPreconnected B := by
    rintro _ ⟨e, -, c, r, -, hball, rfl⟩
    exact ⟨(isCompact_closedBall c r).image_of_continuousOn (e.continuousOn_symm.mono hball),
      (convex_closedBall c r).isPreconnected.image _ (e.continuousOn_symm.mono hball)⟩
  obtain ⟨_, _, _, B, -, γ, _, hB, _, hd, -, hγ, _, _, hDB⟩ :=
    FloerAnalysis.SpinClass.exists_isBallChange_disjoint hw hH σ τ hxα hxβ hz hzα hzβ
      (D := B₀ \ interior B₀) ((hc hB₀).1.diff isOpen_interior) fun γ hγ h0 => by
        obtain h1 | h1 := h0
        · exact disjoint_left.2 fun y hy hy' => hy'.2 (hγz γ hγ h1 hy)
        · exact (hγx γ hγ h1).mono_right sdiff_subset
  refine ⟨B, γ, hB, fun k => ?_, hd, hγ⟩
  have h1 : B k ⊆ B₀ᶜ := (hc (hB k)).2.subset_right_of_subset_union isOpen_interior
    (hc hB₀).1.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
    (fun y hy => or_iff_not_imp_right.2 fun h => by_contra fun h' =>
      disjoint_left.1 (hDB k) hy ⟨not_not.1 h, h'⟩)
    ⟨γ k 0, interior_subset ((hγ k).2.2 (subset_closure (mem_range_self 0))), fun h =>
      disjoint_left.1 (hγx _ (hγ k).1 ⟨k, (hγ k).2.1.symm⟩)
        (subset_closure (mem_range_self 0)) h⟩
  exact (disjoint_compl_right (a := B₀)).mono_right h1

include hw hH σ τ hxα hxβ hz hzα hzβ hf hwf hv hB₀ hvf hγz hv0 in
/-- **Sections off balls about the lines of a generator** decide the class. -/
theorem isGeneratorSpinClass_of_isSectionOn {B : Fin g → Set M} (hB : ∀ k, IsChartBall (B k))
    (hBB : ∀ k, Disjoint B₀ (B k)) (hd : Pairwise fun k l => Disjoint (B k) (B l))
    {γ : Fin g → ℝ → M} (hγ : ∀ k, IsMIntegralCurve (γ k) w ∧ γ k 0 = x k ∧
      closure (range (γ k)) ⊆ interior (B k)) {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0) {U : Set M} {s : M → ℍ[ℝ]}
    (hU : ((⋃ k, interior (B k)) ∪ interior B₀)ᶜ ⊆ U) (hs : IsSectionOn he u v U s) :
    IsGeneratorSpinClass H₁ H₂ α β z x
      (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0)) := by
  have hV : ∀ γ', IsMIntegralCurve γ' w → γ' 0 ∈ range x →
      closure (range γ') ⊆ ⋃ k, interior (B k) := fun γ' hγ' h0 => by
    obtain ⟨k, hk⟩ := h0
    rw [FloerAnalysis.SpinBalls.curve_eq hw.1 hγ' (hγ k).1 (by rw [← hk, (hγ k).2.1])]
    exact (hγ k).2.2.trans (subset_iUnion (fun k => interior (B k)) k)
  obtain ⟨Θ, -, hΘ0, hΘ, -, -⟩ := FloerAnalysis.SpinClass.exists_flow hw.1
  -- where the function increases along both fields
  have hd1 (c : M → Fin 3 → ℝ) (y : M) :
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (∑ k, c y k • e k y)) =
        ∑ k, c y k * frameDeriv e k f y :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => map_smul _ _ _)
  have hdc {c : M → Fin 3 → ℝ} (hc : Continuous c) :
      Continuous fun y => ∑ k, c y k * frameDeriv e k f y :=
    continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hc).mul
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hf).continuous
  have hcw : Continuous fun y j => he.coeff j y (w y) :=
    continuous_iff_continuousAt.2 fun y => (contMDiff_frame_coeff he hw.1 y).continuousAt
  have hO₁ : IsOpen {y | 0 < ∑ k, he.coeff k y (w y) * frameDeriv e k f y} :=
    isOpen_lt continuous_const (hdc hcw)
  have hO₂ : IsOpen {y | 0 < ∑ k, v y k * frameDeriv e k f y} :=
    isOpen_lt continuous_const (hdc hv.continuous)
  have hw1 (y : M) : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (w y)) =
      ∑ k, he.coeff k y (w y) * frameDeriv e k f y := by
    conv_lhs => rw [he.coeff_sum_eq w (mem_univ y)]
    exact hd1 (fun y k => he.coeff k y (w y)) y
  have hn0 : ∀ y, 0 < ∑ k, v y k * frameDeriv e k f y → 0 < ∑ j, v y j ^ 2 := fun y h1 => by
    refine (Finset.sum_nonneg fun j _ => sq_nonneg _).lt_of_ne fun h2 => ?_
    have h3 (j : Fin 3) : v y j = 0 := pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v y j)).1 h2.symm j
        (Finset.mem_univ j))
    simp [h3] at h1
  refine isGeneratorSpinClass_of_section he hw hB₀ hB hBB hd
    ⟨hΘ z, hΘ0 z, hγz _ (hΘ z) (hΘ0 z)⟩ hγ
    (U := U ∩ {y | 0 < ∑ k, he.coeff k y (w y) * frameDeriv e k f y} ∩
      {y | 0 < ∑ k, v y k * frameDeriv e k f y}) ((hs.isOpen.inter hO₁).inter hO₂)
    (fun y hy => ?_) (fun y hy h0 => ?_) (m := fun y => (√(∑ j, v y j ^ 2))⁻¹ • v y) (σ := s)
    (fun y hy => ?_) (fun y hy h0 => ?_) (hs.contMDiffOn.mono fun y hy => hy.1.1)
    (fun y hy => hs.ne_zero y hy.1.1) hu hu0 fun y hy => ?_
  · have hy' := hy
    rw [mem_compl_iff, mem_union, not_or] at hy
    refine ⟨⟨hU fun h => hy' h.symm, ?_⟩, ?_⟩
    · rw [mem_ofPred_eq, ← hw1]
      refine hwf y fun h0 => ?_
      obtain ⟨γ', hγ', h1 | h1, h2⟩ := FloerAnalysis.SpinClass.exists_mem_closure_of_eq_zero hw hH
        σ τ hxα hxβ hz hzα hzβ h0
      · exact hy.1 (hγz γ' hγ' h1 h2)
      · exact hy.2 (hV γ' hγ' h1 h2)
    · rw [mem_ofPred_eq, ← hd1]
      refine hvf y hy.1 fun h0 => ?_
      obtain ⟨γ', hγ', h1, h2⟩ := hv0 y h0
      exact hy.2 (hV γ' hγ' h1 h2)
  · have h1 : 0 < ∑ k, he.coeff k y (w y) * frameDeriv e k f y := hy.1.2
    rw [h0] at h1
    simp at h1
  · exact ((contDiffAt_inv_sqrt_smul (hn0 y hy.2).ne').comp_contMDiffAt (hv y)).contMDiffWithinAt
  · have h1 : 0 < ∑ k, he.coeff k y (w y) * frameDeriv e k f y := hy.1.2
    have h2 : 0 < ∑ k, v y k * frameDeriv e k f y := hy.2
    have h3 := congrArg (fun c : Fin 3 → ℝ => ∑ k, c k * frameDeriv e k f y) h0
    simp only [direction, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, neg_mul, mul_assoc,
      Finset.sum_neg_distrib, ← Finset.mul_sum] at h3
    have h4 : 0 < (√(∑ j, v y j ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (hn0 y hy.2))
    have h5 : 0 ≤ (√(∑ j, he.coeff j y (w y) ^ 2))⁻¹ := by positivity
    linarith [mul_pos h4 h2, mul_nonneg h5 h1.le]
  · have h1 := hs.mul_eq y hy.1.1
    have h2 : imQ ((√(∑ j, v y j ^ 2))⁻¹ • v y) = (√(∑ j, v y j ^ 2))⁻¹ • imQ (v y) :=
      imQCLM.map_smul _ _
    have h3 : v y ⬝ᵥ v y = ∑ j, v y j ^ 2 := Finset.sum_congr rfl fun j _ => (sq _).symm
    rw [h2, smul_mul_assoc, h1, h3, smul_smul,
      inv_mul_cancel₀ (Real.sqrt_pos.2 (hn0 y hy.2)).ne', one_smul]

include hw hH σ τ hxα hxβ hz hzα hzβ hf hwf hv hB₀ hvf hγz hγx hv0 in
/-- **Sections off the lines of a generator** decide the class. -/
theorem exists_isOpen_forall_isGeneratorSpinClass : ∃ V : Set M, IsOpen V ∧
    (∀ γ, IsMIntegralCurve γ w → γ 0 ∈ range x → closure (range γ) ⊆ V) ∧
    ∀ (u : (x : M) → TangentSpace (𝓡 3) x)
      (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
      (hu0 : ∀ x, u x ≠ 0) (U : Set M) (s : M → ℍ[ℝ]), (V ∪ interior B₀)ᶜ ⊆ U →
        IsSectionOn he u v U s → IsGeneratorSpinClass H₁ H₂ α β z x
          (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0)) := by
  obtain ⟨B, γ, hB, hBB, hd, hγ⟩ := exists_isChartBall_disjoint hw hH σ τ hxα hxβ hz hzα hzβ hB₀
    hγz hγx
  refine ⟨⋃ k, interior (B k), isOpen_iUnion fun k => isOpen_interior, fun γ' hγ' h0 => ?_,
    fun u hu hu0 U s hU hs => isGeneratorSpinClass_of_isSectionOn he hw hH σ τ hxα hxβ hz hzα hzβ hf
      hwf hv hB₀ hvf hγz hv0 hB hBB hd hγ hu hu0 hU hs⟩
  obtain ⟨k, hk⟩ := h0
  rw [FloerAnalysis.SpinBalls.curve_eq hw.1 hγ' (hγ k).1 (by rw [← hk, (hγ k).2.1])]
  exact (hγ k).2.2.trans (subset_iUnion (fun k => interior (B k)) k)

include hw hH σ τ hxα hxβ hz hzα hzβ hf hwf hv hB₀ hvf hγz hγx hv0 in
/-- **Fields of the class of a generator have sections** off its lines. -/
theorem exists_isSectionOn {V : Set M} (hV : IsOpen V)
    (hVx : ∀ γ, IsMIntegralCurve γ w → γ 0 ∈ range x → closure (range γ) ⊆ V)
    (hαc : ∀ i, Continuous (α i)) (hβc : ∀ j, Continuous (β j)) {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0)
    (h : IsGeneratorSpinClass H₁ H₂ α β z x
      (VectorFieldClass.mk u (isRelativeVectorField_of_contMDiff hu hu0))) :
    ∃ U s, Vᶜ ⊆ U ∧ IsSectionOn he u v U s := by
  obtain ⟨V₀, hV₀, hV₀x, hA⟩ := exists_isOpen_forall_isGeneratorSpinClass he hw hH σ τ hxα hxβ hz
    hzα hzβ hf hwf hv hB₀ hvf hγz hγx hv0
  have hc : ∀ {B : Set M}, IsChartBall B → IsCompact B ∧ IsPreconnected B := by
    rintro _ ⟨e, -, c, r, -, hball, rfl⟩
    exact ⟨(isCompact_closedBall c r).image_of_continuousOn (e.continuousOn_symm.mono hball),
      (convex_closedBall c r).isPreconnected.image _ (e.continuousOn_symm.mono hball)⟩
  set W : Set M := V ∩ V₀
  have hW : IsOpen W := hV.inter hV₀
  obtain ⟨q, hq, B₁, B, γ₀, γ, hB₁, hB, _, -, hγ₀, hγ, hqw, hDB₁, hDB⟩ :=
    FloerAnalysis.SpinClass.exists_isBallChange_disjoint hw hH σ τ hxα hxβ hz hzα hzβ
      (D := (interior B₀)ᶜ ∩ (B₀ ∪ Wᶜ)) (isOpen_interior.isClosed_compl.inter
        ((hc hB₀).1.isClosed.union hW.isClosed_compl)).isCompact fun γ hγ h0 => by
        obtain h1 | h1 := h0
        · exact disjoint_left.2 fun y hy hy' => hy'.1 (hγz γ hγ h1 hy)
        · exact disjoint_left.2 fun y hy hy' => hy'.2.elim
            (fun h => disjoint_left.1 (hγx γ hγ h1) hy h)
            fun h => h ⟨hVx γ hγ h1 hy, hV₀x γ hγ h1 hy⟩
  have hBB (k : Fin g) : B k ⊆ B₀ᶜ := (hc (hB k)).2.subset_right_of_subset_union isOpen_interior
    (hc hB₀).1.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
    (fun y hy => or_iff_not_imp_right.2 fun h => by_contra fun h' =>
      disjoint_left.1 (hDB k) hy ⟨h', Or.inl (not_not.1 h)⟩)
    ⟨γ k 0, interior_subset ((hγ k).2.2 (subset_closure (mem_range_self 0))), fun h =>
      disjoint_left.1 (hγx _ (hγ k).1 ⟨k, (hγ k).2.1.symm⟩) (subset_closure (mem_range_self 0)) h⟩
  have hB₁B : B₁ ⊆ B₀ := by
    refine Subset.trans ((hc hB₁).2.subset_left_of_subset_union isOpen_interior
      (hc hB₀).1.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      (fun y hy => or_iff_not_imp_right.2 fun h => by_contra fun h' =>
        disjoint_left.1 hDB₁ hy ⟨h', Or.inl (not_not.1 h)⟩) ⟨z, ?_, ?_⟩) interior_subset
    · have h1 := interior_subset (hγ₀.2.2 (subset_closure (mem_range_self 0)))
      rwa [hγ₀.2.1] at h1
    · have h1 := hγz _ hγ₀.1 hγ₀.2.1 (subset_closure (mem_range_self 0))
      rwa [hγ₀.2.1] at h1
  have hBW (k : Fin g) : B k ⊆ W := fun y hy => by_contra fun h =>
    disjoint_left.1 (hDB k) hy ⟨fun h' => hBB k hy (interior_subset h'), Or.inr h⟩
  have hxB : ∀ γ', IsMIntegralCurve γ' w → γ' 0 ∈ range x →
      closure (range γ') ⊆ ⋃ k, B k := fun γ' hγ' h0 => by
    obtain ⟨k, hk⟩ := h0
    rw [FloerAnalysis.SpinBalls.curve_eq hw.1 hγ' (hγ k).1 (by rw [← hk, (hγ k).2.1])]
    exact ((hγ k).2.2.trans interior_subset).trans (subset_iUnion B k)
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed
    (s := B₀ ∪ Wᶜ) (t := ⋃ k, B k) ((hc hB₀).1.isClosed.union hW.isClosed_compl)
    (isClosed_iUnion_of_finite fun k => (hc (hB k)).1.isClosed)
    (disjoint_right.2 fun y hy hy' => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact hy'.elim (hBB k hk) fun h => h (hBW k hk))
  -- the continuous field
  set n : M → Fin 3 → ℝ := fun y j => (1 - χ y) * v y j + χ y * he.coeff j y (q y)
  have hn : Continuous n := continuous_pi fun j =>
    ((continuous_const.sub χ.continuous).mul ((continuous_apply j).comp hv.continuous)).add
      (χ.continuous.mul (FloerAnalysis.SpinAdmissible.continuous_frame_coeff he hq.1 j))
  have hfd (c : M → Fin 3 → ℝ) (y : M) :
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (∑ k, c y k • e k y)) =
        ∑ k, c y k * frameDeriv e k f y :=
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => map_smul _ _ _)
  have hv1 {y : M} (hy : y ∉ ⋃ k, B k) : v y ≠ 0 := fun h0 => by
    obtain ⟨γ', hγ', h1, h2⟩ := hv0 y h0
    exact hy (hxB γ' hγ' h1 h2)
  have hn0 (y : M) : n y ≠ 0 := by
    intro h0
    by_cases hy : y ∈ B₀ ∪ Wᶜ
    · have h1 : n y = v y := funext fun j => by simp [n, hχ0 hy]
      refine hv1 (fun h2 => ?_) (h1 ▸ h0)
      obtain ⟨k, hk⟩ := mem_iUnion.1 h2
      exact hy.elim (hBB k hk) fun h => h (hBW k hk)
    by_cases hy' : y ∈ ⋃ k, B k
    · refine hq.2.1 y ?_
      rw [he.coeff_sum_eq q (mem_univ y)]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 := congrFun h0 j
      simp only [n, hχ1 hy', Pi.one_apply, sub_self, zero_mul, zero_add, one_mul, Pi.zero_apply]
        at h1
      rw [h1, zero_smul]
    have hyB₀ : y ∉ interior B₀ := fun h => hy (Or.inl (interior_subset h))
    have hqy : q y = w y := hqw y fun h => h.elim (fun h => hy (Or.inl (hB₁B h))) hy'
    have h1 : 0 < ∑ k, v y k * frameDeriv e k f y := by
      rw [← hfd]; exact hvf y hyB₀ (hv1 hy')
    have h2 : 0 < ∑ k, he.coeff k y (w y) * frameDeriv e k f y := by
      rw [← hfd fun y k => he.coeff k y (w y), ← he.coeff_sum_eq w (mem_univ y)]
      refine hwf y fun h0 => ?_
      obtain ⟨γ', hγ', h1 | h1, h2⟩ := FloerAnalysis.SpinClass.exists_mem_closure_of_eq_zero hw hH
        σ τ hxα hxβ hz hzα hzβ h0
      · exact hyB₀ (hγz γ' hγ' h1 h2)
      · exact hy' (hxB γ' hγ' h1 h2)
    have h3 : ∑ k, n y k * frameDeriv e k f y = 0 := by simp [h0]
    simp only [n, hqy, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at h3
    obtain h4 | h4 := (hχ y).1.eq_or_lt
    · rw [← h4] at h3
      linarith
    · linarith [mul_pos h4 h2, mul_nonneg (sub_nonneg.2 (hχ y).2) h1.le]
  -- a smooth field near it
  obtain ⟨d, hd, -⟩ := Continuous.exists_contMDiff_approx (𝓡 3) ⊤ hn (ε := fun y => ‖n y‖)
    hn.norm fun y => norm_pos_iff.2 (hn0 y)
  have hd0 (y : M) : d y ≠ 0 := fun h0 => by
    have h1 := hd y
    rw [h0, dist_zero_left] at h1
    exact h1.false
  set u₁ : (y : M) → TangentSpace (𝓡 3) y := fun y => ∑ k, d y k • e k y
  have hu₁c (y : M) (j : Fin 3) : he.coeff j y (u₁ y) = d y j := he.coeff_sum_smul (mem_univ y) _ j
  have hu₁ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u₁ y⟩ : TangentBundle (𝓡 3) M) :=
    ContMDiff.sum_section fun j _ => (contMDiff_pi_space.1 d.contMDiff j).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn he j)
  have hu₁0 (y : M) : u₁ y ≠ 0 := fun h0 => hd0 y (funext fun j => by
    rw [← hu₁c, h0, map_zero]; rfl)
  set U₁ : Set M := {y | dist (d y) (v y) < ‖v y‖}
  have hU₁ : IsOpen U₁ := isOpen_lt (d.contMDiff.continuous.dist hv.continuous) hv.continuous.norm
  have hWU : Wᶜ ⊆ U₁ := fun y hy => by
    have h1 : n y = v y := funext fun j => by simp [n, hχ0 (Or.inr hy)]
    have h2 := hd y
    rwa [h1] at h2
  have hs₁ := isSectionOn_one_sub he hu₁ hu₁0 hU₁ (hv.contMDiffOn (s := U₁))
    (fun y hy h0 => by
      have h1 : dist (d y) (v y) < ‖v y‖ := hy
      rw [h0, norm_zero] at h1
      exact h1.not_ge dist_nonneg) fun y hy h0 => by
      have h1 : dist (d y) (v y) < ‖v y‖ := hy
      have hd1 : (√(∑ j, d y j ^ 2))⁻¹ • d y = direction he u₁ y := by
        simp only [direction, hu₁c]
      have h3 : d y = -(√(∑ j, d y j ^ 2) * (√(∑ j, v y j ^ 2))⁻¹) • v y := by
        rw [neg_smul, mul_smul, h0, smul_neg, neg_neg, ← hd1, smul_smul, mul_inv_cancel₀, one_smul]
        intro h4
        rw [h4, _root_.inv_zero, zero_smul] at hd1
        have h5 := dotProduct_direction_self he u₁ (hu₁0 y)
        rw [← hd1, zero_dotProduct] at h5
        exact zero_ne_one h5
      have h4 : 0 ≤ √(∑ j, d y j ^ 2) * (√(∑ j, v y j ^ 2))⁻¹ := by positivity
      rw [h3, dist_eq_norm, neg_smul, ← neg_add', norm_neg,
        show ∀ a : ℝ, a • v y + v y = (a + 1) • v y from fun a => by rw [add_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (by linarith)] at h1
      nlinarith [norm_nonneg (v y)]
  have h₁ := hA u₁ hu₁ hu₁0 U₁ _ (fun y hy => hWU fun h => hy (Or.inl h.2)) hs₁
  have h2 := FloerAnalysis.SpinClass.isGeneratorSpinClass_unique he hH hαc hβc σ τ hxα hxβ hz hzα
    hzβ h₁ h
  obtain ⟨G, hG, hG1, hGu⟩ :=
    exists_conjugating_of_homologous he hu₁ hu₁0 hu hu0 (Quotient.exact h2)
  exact ⟨U₁, _, (compl_subset_compl.2 inter_subset_left).trans hWU, hs₁.mul hG hG1 hGu⟩

end SeibergWitten
