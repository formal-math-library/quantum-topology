/-
Germs of diffeomorphisms that keep a linear subspace.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Surface.PlaneIsotopy

/-!
# Germs that keep a subspace

A germ of a diffeomorphism of a product `P × F` of vector spaces that keeps the subspace `P × 0` is
the end of an isotopy with small support that keeps this subspace, if it preserves the orientations
of both factors.

## Main results

* `LinearMap.det_eq_mul_det_of_snd_inl`: the determinant of a map that keeps the first factor.
* `Manifold.exists_isSupportedFamily_keeping_fst`: the isotopy.
-/

open Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

/-- The determinant of a linear map that keeps the first factor of a product. -/
theorem LinearMap.det_eq_mul_det_of_snd_inl {K P F : Type*} [Field K] [AddCommGroup P] [Module K P]
    [FiniteDimensional K P] [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    {f : P × F →ₗ[K] P × F} (h : ∀ p, (f (p, 0)).2 = 0) :
    LinearMap.det f = LinearMap.det (LinearMap.fst K P F ∘ₗ f ∘ₗ LinearMap.inl K P F) *
      LinearMap.det (LinearMap.snd K P F ∘ₗ f ∘ₗ LinearMap.inr K P F) := by
  let b := Module.finBasis K P
  let c := Module.finBasis K F
  rw [← LinearMap.det_toMatrix (b.prod c), ← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix c,
    ← Matrix.det_fromBlocks_zero₂₁ _
      (LinearMap.toMatrix c b (LinearMap.fst K P F ∘ₗ f ∘ₗ LinearMap.inr K P F))]
  congr 1
  ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, h]

namespace Manifold

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Along a compact piece of a family of invertible linear maps the norm of no vector shrinks by
more than a constant factor. -/
private theorem exists_le_norm_apply {A : ℝ → F →L[ℝ] F}
    (hA : ∀ t, 0 < LinearMap.det (A t : F →ₗ[ℝ] F))
    (hs : ContDiff ℝ ∞ fun p : ℝ × F => A p.1 p.2) :
    ∃ c > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, c * ‖w‖ ≤ ‖A t w‖ := by
  have : ProperSpace F := FiniteDimensional.proper ℝ F
  obtain hS | hS := (Icc (0 : ℝ) 1 ×ˢ sphere (0 : F) 1).eq_empty_or_nonempty
  · refine ⟨1, one_pos, fun t ht w => ?_⟩
    obtain rfl | hw := eq_or_ne w 0
    · simp
    · have h1 : (t, ‖w‖⁻¹ • w) ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : F) 1 :=
        ⟨ht, by simp [norm_smul, hw]⟩
      exact (hS.le h1).elim
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : F) 1)).exists_isMinOn hS
    hs.continuous.norm.continuousOn
  have hinj : ∀ t, Injective (A t) := fun t =>
    ((A t).toContinuousLinearEquivOfDetNeZero (hA t).ne').injective
  have h0 : 0 < ‖A p.1 p.2‖ := norm_pos_iff.2 fun h => by
    have h1 := hinj p.1 (h.trans (map_zero (A p.1)).symm)
    simpa [h1] using hp.2
  refine ⟨_, h0, fun t ht w => ?_⟩
  obtain rfl | hw := eq_or_ne w 0
  · simp
  have hn := norm_pos_iff.2 hw
  have h1 : ‖A p.1 p.2‖ ≤ ‖A t (‖w‖⁻¹ • w)‖ :=
    hmin (⟨ht, by simp [norm_smul, hw]⟩ : (t, ‖w‖⁻¹ • w) ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : F) 1)
  rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hn] at h1
  exact h1

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ F] in
/-- The differential of a germ that keeps the first factor of a product keeps it as well. -/
theorem snd_fderiv_inl_eq_zero {B : P × F → P × F} {z : P × F} (hz : z.2 = 0)
    (hB : DifferentiableAt ℝ B z) (hBA : ∀ᶠ y in 𝓝 z, y.2 = 0 → (B y).2 = 0) (p : P) :
    (fderiv ℝ B z (p, 0)).2 = 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => z + ε • ((p, 0) : P × F)) (p, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((p, 0) : P × F)).const_add z
  have h2 : HasDerivAt (fun ε : ℝ => (B (z + ε • ((p, 0) : P × F))).2)
      (fderiv ℝ B z (p, 0)).2 0 :=
    (ContinuousLinearMap.snd ℝ P F).hasFDerivAt.comp_hasDerivAt 0 (HasFDerivAt.comp_hasDerivAt
      (f := fun ε : ℝ => z + ε • ((p, 0) : P × F)) 0 (by
        rw [zero_smul, add_zero]
        exact hB.hasFDerivAt) h1)
  refine h2.unique ((hasDerivAt_const 0 (0 : F)).congr_of_eventuallyEq ?_)
  have h3 : Tendsto (fun ε : ℝ => z + ε • ((p, 0) : P × F)) (𝓝 0) (𝓝 z) := by
    simpa using h1.continuousAt.tendsto
  filter_upwards [h3.eventually hBA] with ε hε
  exact hε (by simp [hz])

/-- **Germs that keep a subspace.**  A germ of a diffeomorphism that keeps the first factor of a
product and preserves the orientations of both factors is the end of an isotopy which keeps this
factor and has its support near the way of the point. -/
theorem exists_isSupportedFamily_keeping_fst {B : P × F → P × F} {z : P × F} {O : Set (P × F)}
    (hz : z.2 = 0) (hB : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ B y)
    (hBA : ∀ᶠ y in 𝓝 z, y.2 = 0 → (B y).2 = 0)
    (hP : 0 < LinearMap.det ((ContinuousLinearMap.fst ℝ P F ∘L fderiv ℝ B z ∘L
      ContinuousLinearMap.inl ℝ P F : P →L[ℝ] P) : P →ₗ[ℝ] P))
    (hF : 0 < LinearMap.det ((ContinuousLinearMap.snd ℝ P F ∘L fderiv ℝ B z ∘L
      ContinuousLinearMap.inr ℝ P F : F →L[ℝ] F) : F →ₗ[ℝ] F))
    (hO : IsOpen O) (hzO : segment ℝ z (B z) ⊆ O) :
    ∃ Θ, IsSupportedFamily O Θ ∧ (∀ t y, (Θ t y).2 = 0 ↔ y.2 = 0) ∧ Θ 1 =ᶠ[𝓝 z] B := by
  set D := fderiv ℝ B z with hD
  have hd : HasFDerivAt B D z := (hB.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hBz : (B z).2 = 0 := hBA.self_of_nhds hz
  have hDA : ∀ p : P, (D (p, 0)).2 = 0 := snd_fderiv_inl_eq_zero hz hd.differentiableAt hBA
  obtain ⟨A₁, hA₁, hA₁s, hA₁0, hA₁1⟩ := Surface.Plane.exists_linear_family _ hP
  obtain ⟨A₂, hA₂, hA₂s, hA₂0, hA₂1⟩ := Surface.Plane.exists_linear_family _ hF
  -- the linear family
  let T : ℝ → P × F →L[ℝ] P × F := fun s =>
    (A₁ (1 - s) ∘L ContinuousLinearMap.fst ℝ P F + s • (ContinuousLinearMap.fst ℝ P F ∘L D ∘L
      ContinuousLinearMap.inr ℝ P F ∘L ContinuousLinearMap.snd ℝ P F)).prod
        (A₂ (1 - s) ∘L ContinuousLinearMap.snd ℝ P F)
  have hT : ∀ s y, T s y = (A₁ (1 - s) y.1 + s • (D (0, y.2)).1, A₂ (1 - s) y.2) :=
    fun s y => rfl
  have hT0 : ∀ y, T 0 y = y := fun y => by simp [hT, hA₁1, hA₂1]
  have hT1 : ∀ y, T 1 y = D y := fun y => by
    have h1 : D y = D (y.1, 0) + D (0, y.2) := by rw [← map_add]; simp
    rw [hT, sub_self, hA₁0, hA₂0, one_smul, h1]
    refine Prod.ext rfl ?_
    simp [hDA]
  have hTb : ∀ s, Bijective (T s) := fun s => by
    have hi : Injective (T s) := (injective_iff_map_eq_zero _).2 fun y hy => by
      rw [hT, Prod.mk_eq_zero] at hy
      have h2 : y.2 = 0 := ((A₂ (1 - s)).toContinuousLinearEquivOfDetNeZero
        (hA₂ _).ne').injective (hy.2.trans (map_zero (A₂ (1 - s))).symm)
      rw [h2, Prod.mk_zero_zero, map_zero, Prod.fst_zero, smul_zero, add_zero] at hy
      exact Prod.ext (((A₁ (1 - s)).toContinuousLinearEquivOfDetNeZero
        (hA₁ _).ne').injective (hy.1.trans (map_zero (A₁ (1 - s))).symm)) h2
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hTs : ContDiff ℝ ∞ fun p : ℝ × (P × F) => T p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × (P × F) => (1 - p.1, p.2.1) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun p : ℝ × (P × F) => (1 - p.1, p.2.2) := by fun_prop
    have h3 : ContDiff ℝ ∞ fun p : ℝ × (P × F) => p.1 • (D (0, p.2.2)).1 := by fun_prop
    exact ((hA₁s.comp h1).add h3).prodMk (hA₂s.comp h2)
  obtain ⟨c, hc, hcA⟩ := exists_le_norm_apply hA₂ hA₂s
  -- a small ball
  obtain ⟨r, hr, hW⟩ := eventually_nhds_iff_ball.1 (hB.and (hBA.and
    ((((hB.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.sub
      continuousAt_const).norm.eventually_lt_const
        (show ‖fderiv ℝ B z - D‖ < c / 2 by rw [← hD, sub_self, norm_zero]; exact half_pos hc)))))
  let f : ℝ → P × F → P × F := fun s y =>
    z + s • (B z - z) + (T s (y - z) + s • (B y - B z - D (y - z)))
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ ball z r) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × (P × F) => p.2 - z := contDiff_snd.sub contDiff_const
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × (P × F) => B p.2) (univ ×ˢ ball z r) := fun p hp =>
      ((hW _ hp.2).1.comp p contDiffAt_snd).contDiffWithinAt
    exact (contDiff_const.add (contDiff_fst.smul contDiff_const)).contDiffOn.add
      ((hTs.comp (contDiff_fst.prodMk h1)).contDiffOn.add (contDiff_fst.contDiffOn.smul
        ((h2.sub contDiffOn_const).sub (D.contDiff.comp h1).contDiffOn)))
  have hfz : ∀ s, f s z = z + s • (B z - z) := fun s => by simp [f]
  have hfd : ∀ s, HasFDerivAt (f s) (T s) z := fun s => by
    have h1 : HasFDerivAt (fun y : P × F => y - z) (ContinuousLinearMap.id ℝ (P × F)) z :=
      (hasFDerivAt_id z).sub_const z
    have h2 := (((T s).hasFDerivAt.comp z h1).add (((hd.sub_const (B z)).sub
      (D.hasFDerivAt.comp z h1)).const_smul s)).const_add (z + s • (B z - z))
    refine h2.congr_fderiv ?_
    ext v <;> simp
  -- the family keeps the factor
  have hfA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball z r, (f s y).2 = 0 ↔ y.2 = 0 := by
    intro s hs y hy
    have hy' : ((y.1, 0) : P × F) ∈ ball z r := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at hy ⊢
      exact ⟨hy.1, by rw [hz, dist_self]; exact hr⟩
    have hg : ‖(B y - D y) - (B (y.1, 0) - D (y.1, 0))‖ ≤ c / 2 * ‖y - (y.1, 0)‖ := by
      refine (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun y => B y - D y) (f' := fun y => fderiv ℝ B y - D) (fun x hx => ?_)
        (fun x hx => (hW x hx).2.2.le) hy' hy
      exact (((hW x hx).1.differentiableAt (by simp)).hasFDerivAt.sub
        D.hasFDerivAt).hasFDerivWithinAt
    have hyy : y - (y.1, 0) = (0, y.2) := by ext <;> simp
    have h2 : (D z).2 = 0 := by
      rw [show z = (z.1, 0) from Prod.ext rfl hz]
      exact hDA _
    have hval : (f s y).2 = A₂ (1 - s) y.2 +
        s • ((B y - D y) - (B (y.1, 0) - D (y.1, 0))).2 := by
      have h3 := (hW _ hy').2.1 rfl
      simp only [f, hT, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, hz, hBz, h3, hDA, map_sub, h2,
        sub_zero, smul_zero, zero_add, add_zero]
    rw [hval]
    have hle : ‖s • ((B y - D y) - (B (y.1, 0) - D (y.1, 0))).2‖ ≤ c / 2 * ‖y.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      have h4 := (norm_snd_le _).trans hg
      rw [hyy, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at h4
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans h4
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h5 := hcA (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ y.2
      rw [eq_neg_of_add_eq_zero_left h, norm_neg] at h5
      have h6 : c / 2 * ‖y.2‖ ≤ 0 := by linarith [h5.trans hle]
      exact norm_le_zero_iff.1 (le_of_mul_le_mul_left (h6.trans_eq (mul_zero _).symm)
        (half_pos hc))
    · rw [h, norm_zero, mul_zero] at hle
      rw [norm_le_zero_iff.1 hle, h, map_zero, add_zero]
  obtain ⟨Θ, τ, hΘ, -, hΘA, -, -, hτ1, -, hev⟩ := exists_supportedFamily_extending_keeping
    (f := f) (K := {z}) (V := ∅) isCompact_singleton isOpen_ball
    (singleton_subset_iff.2 (mem_ball_self hr)) hf
    (fun y _ => by simp [f, hT0]) hO isOpen_empty (fun _ _ hy => hy.1.elim)
    (fun _ _ => subsingleton_singleton.injOn _)
    (fun s _ y hy => by rw [mem_singleton_iff.1 hy, (hfd s).fderiv]; exact hTb s)
    (fun s hs y hy => Or.inl (hzO (by
      rw [mem_singleton_iff.1 hy, hfz, segment_eq_image']
      exact ⟨s, hs, rfl⟩)))
  refine ⟨Θ, hΘ, fun t y => hΘA (LinearMap.ker (LinearMap.snd ℝ P F)) hfA t y, ?_⟩
  rw [nhdsSet_singleton] at hev
  filter_upwards [hev] with y hy
  rw [hy, hτ1]
  simp [f, hT1]

end Manifold

end
