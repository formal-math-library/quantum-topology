import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# Orientability of quotients of hyperbolic three-space

A space covered by hyperbolic three-space is orientable exactly when the deck isometries are
Poincaré extensions of Möbius transformations. The glide reflection `(z, t) ↦ (conj z + 1, t)`
generates a group for which this fails.
-/

noncomputable section

open Set Topology Filter
open scoped ComplexConjugate MatrixGroups

namespace Canon.UpperHalfSpace3

variable {X : Type*} [TopologicalSpace X] {q : UpperHalfSpace3 → X}

theorem toEuclidean_mem_target (p : UpperHalfSpace3) : p.toEuclidean ∈ euclideanChart.target :=
  euclideanChart.map_source (by simp [euclideanChart])

theorem tendsto_euclideanChart_symm (p : UpperHalfSpace3) :
    Tendsto euclideanChart.symm (𝓝 p.toEuclidean) (𝓝 p) := by
  have h := euclideanChart.symm.continuousAt (x := p.toEuclidean) (toEuclidean_mem_target p)
  rwa [ContinuousAt, euclideanChart_symm_toEuclidean] at h

/-- A space covered by hyperbolic three-space with Poincaré extensions as deck maps is
orientable. -/
theorem isOrientableManifold_of_forall_smul [T2Space X] [SecondCountableTopology X]
    (hq : IsLocalHomeomorph q) (hs : Function.Surjective q)
    (hdeck : ∀ p p', q p = q p' → ∃ g : SL(2, ℂ), g • p' = p ∧ ∀ y, q (g • y) = q y) :
    IsOrientableManifold 3 X := by
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    (eq_univ_of_forall fun x => ?_),
    {φ | ∃ e : OpenPartialHomeomorph UpperHalfSpace3 X, ⇑e = q ∧
      φ = e.symm.trans euclideanChart}, fun x _ => ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := hs x
    obtain ⟨e, he, hqe⟩ := hq p
    exact ⟨e.symm.trans euclideanChart, hqe ▸ e.map_source he, by simp [euclideanChart]⟩
  · obtain ⟨p, rfl⟩ := hs x
    obtain ⟨e, he, hqe⟩ := hq p
    exact ⟨_, ⟨e, hqe.symm, rfl⟩, hqe ▸ e.map_source he, by simp [euclideanChart]⟩
  rintro _ ⟨e₁, h₁, rfl⟩ _ ⟨e₂, h₂, rfl⟩ x ⟨⟨hx₁, -⟩, ⟨hx₂, -⟩⟩
  change x ∈ e₁.target at hx₁
  change x ∈ e₂.target at hx₂
  set q₁ := e₁.symm x with hq₁
  set q₂ := e₂.symm x with hq₂
  have hp₁ : q q₁ = x := (congrFun h₁ q₁).symm.trans (e₁.right_inv hx₁)
  have hp₂ : q q₂ = x := (congrFun h₂ q₂).symm.trans (e₂.right_inv hx₂)
  obtain ⟨g, hg, hgy⟩ := hdeck q₂ q₁ (hp₂.trans hp₁.symm)
  change HasLocalClass _ q₁.toEuclidean _
  refine HasLocalClass.congr
    (isOrientationPreservingAt_iff.1 (isOrientationPreservingAt_smul g q₁)) ?_
  have hnear : ∀ᶠ y in 𝓝 q₁, y ∈ e₁.source ∧ g • y ∈ e₂.source :=
    (e₁.open_source.eventually_mem (e₁.map_target hx₁)).and
      ((continuous_const_smul g).continuousAt.eventually
        (e₂.open_source.eventually_mem (show g • q₁ ∈ e₂.source from hg ▸ e₂.map_target hx₂)))
  filter_upwards [(tendsto_euclideanChart_symm q₁).eventually hnear] with w ⟨hw₁, hw₂⟩
  set y := euclideanChart.symm w
  change (g • y).toEuclidean = (e₂.symm (e₁ y)).toEuclidean
  rw [show e₁ y = e₂ (g • y) by rw [h₁, h₂, hgy], e₂.left_inv hw₂]

/-- A deck isometry of an orientable space is a Poincaré extension. -/
theorem exists_eq_smul_of_isOrientableManifold (hq : IsLocalHomeomorph q)
    (hX : IsOrientableManifold 3 X) (f : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
    (hf : ∀ y, q (f y) = q y) : ∃ g : SL(2, ℂ), ∀ p, f p = g • p := by
  obtain ⟨g, hg | hg⟩ := exists_eq_smul_or_eq_smul_conjugation f.isometry
  · exact ⟨g, hg⟩
  refine absurd hX ?_
  let φ : EuclideanSpace ℝ (Fin 3) → X := fun v => q (euclideanChart.symm v)
  have hφ : IsLocalHomeomorphOn φ euclideanChart.target :=
    IsLocalHomeomorphOn.mk _ _ fun v hv => by
      obtain ⟨e, he, hqe⟩ := hq (euclideanChart.symm v)
      exact ⟨euclideanChart.symm.trans e, ⟨hv, he⟩, fun w _ => by simp [φ, hqe]⟩
  have hint : ∀ v ∈ euclideanChart.target, φ v ∈ manifoldInterior 3 X := fun v _ => by
    obtain ⟨e, he, hqe⟩ := hq (euclideanChart.symm v)
    refine ⟨e.symm.trans euclideanChart, ?_⟩
    simp only [φ, hqe]
    exact ⟨e.map_source he, by simp [euclideanChart]⟩
  let R := Submodule.reflection (ℝ ∙ EuclideanSpace.single (1 : Fin 3) (1 : ℝ))ᗮ
  have hR : ∀ p : UpperHalfSpace3, R p.toEuclidean = (conjugation p).toEuclidean := fun p => by
    ext i
    simp [R, Submodule.reflection_orthogonal, Submodule.reflection_singleton_apply]
    fin_cases i <;> simp [toEuclidean, conjugation, EuclideanSpace.inner_single_left]
    ring
  set T := fun v => (g • euclideanChart.symm v).toEuclidean with hT
  have hTc : ∀ p : UpperHalfSpace3, ∀ᶠ w in 𝓝 p.toEuclidean, ContinuousAt T w := fun p => by
    filter_upwards [euclideanChart.open_target.mem_nhds (toEuclidean_mem_target p)] with w hw
    exact continuous_toEuclidean.continuousAt.comp
      ((continuous_const_smul _).continuousAt.comp (euclideanChart.symm.continuousAt hw))
  have hcls : HasLocalClass (T ∘ R.toContinuousLinearEquiv) (default : UpperHalfSpace3).toEuclidean
      (linearSphereClass R.toContinuousLinearEquiv) := by
    refine HasLocalClass.of_homotopic ?_ (sphereClassComp_left_homotopic _)
    refine HasLocalClass.comp ?_ (hasLocalClass_linear _ _) R.continuous.continuousAt ?_ ?_
    · exact isOrientationPreservingAt_iff.1 (by
        simpa [hR] using isOrientationPreservingAt_smul g (conjugation default))
    · simpa [hR] using hTc (conjugation default)
    · rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, hR]
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (euclideanChart.open_target.mem_nhds (toEuclidean_mem_target (conjugation default))),
        self_mem_nhdsWithin] with w hw hne h
      exact hne (euclideanChart.symm.injOn hw (toEuclidean_mem_target _)
        (MulAction.injective g (toEuclidean_injective h)))
  refine not_isOrientableManifold_of_reversing_map euclideanChart.open_target ?_ hφ hint
    (p := (default : UpperHalfSpace3).toEuclidean) (toEuclidean_mem_target _) ?_ ?_
    R.toContinuousLinearEquiv ?_ hcls ?_
  · rw [show euclideanChart.target = range toEuclidean by simp [euclideanChart]]
    exact convex_range_toEuclidean.isPreconnected
  · simp [euclideanChart, T]
  · exact ((hTc (conjugation default)).self_of_nhds).comp_of_eq R.continuous.continuousAt
      (by simp [hR])
  · have hv : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ≠ 0 := by simp
    have : LinearMap.det R.toLinearEquiv.toLinearMap < 0 := by
      simp only [R]
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv]
      norm_num
    exact this
  · filter_upwards [euclideanChart.open_target.mem_nhds (toEuclidean_mem_target default)]
      with v hv
    obtain ⟨p, rfl⟩ : ∃ p : UpperHalfSpace3, p.toEuclidean = v :=
      ⟨_, euclideanChart.right_inv hv⟩
    simp only [φ, T, Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv, hR,
      euclideanChart_symm_toEuclidean, ← hg, hf]

/-- The glide reflection `(z, t) ↦ (conj z + 1, t)`. -/
def glideReflection : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 :=
  toIsometryEquiv (translationMatrix 1) * conjugation

theorem glideReflection_apply (p : UpperHalfSpace3) :
    (glideReflection p).base.re = p.base.re + 1 ∧ (glideReflection p).base.im = -p.base.im := by
  simp [glideReflection, toIsometryEquiv_apply, conjugation]

theorem glideReflection_zpow_re (n : ℤ) (p : UpperHalfSpace3) :
    ((glideReflection ^ n) p).base.re = p.base.re + n := by
  induction n generalizing p with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, IsometryEquiv.mul_apply, ih, (glideReflection_apply p).1]
    push_cast
    ring
  | pred k ih =>
    have h := (glideReflection_apply (glideReflection⁻¹ p)).1
    rw [IsometryEquiv.apply_inv_self] at h
    rw [zpow_sub_one, IsometryEquiv.mul_apply, ih]
    push_cast
    linarith

theorem properlyDiscontinuousSMul_glideReflection :
    ProperlyDiscontinuousSMul (Subgroup.zpowers glideReflection) UpperHalfSpace3 := by
  refine ⟨fun {K L} hK hL => ?_⟩
  have hre : Continuous fun p : UpperHalfSpace3 => p.base.re :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_toEuclidean
  obtain ⟨B, hB⟩ := ((hK.union hL).image hre.abs).bddAbove
  refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
  refine ((Set.finite_Icc (-(⌈2 * B⌉₊ : ℤ)) ⌈2 * B⌉₊).image
    fun m => glideReflection ^ m).subset ?_
  rintro _ ⟨⟨_, n, rfl⟩, ⟨_, ⟨p, hp, rfl⟩, hpL⟩, rfl⟩
  have h1 : |p.base.re| ≤ B := hB ⟨p, Or.inl hp, rfl⟩
  have h2 : |((glideReflection ^ n) p).base.re| ≤ B := hB ⟨_, Or.inr hpL, rfl⟩
  rw [glideReflection_zpow_re] at h2
  have h3 : |(n : ℝ)| ≤ ((⌈2 * B⌉₊ : ℤ) : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [abs_le] at *
    constructor <;> linarith
  rw [← Int.cast_abs, Int.cast_le, abs_le] at h3
  exact ⟨n, h3, rfl⟩

theorem eq_one_of_glideReflection_smul_eq (γ : Subgroup.zpowers glideReflection)
    (p : UpperHalfSpace3) (hp : γ • p = p) : γ = 1 := by
  obtain ⟨_, n, rfl⟩ := γ
  have h := glideReflection_zpow_re n p
  change (glideReflection ^ n) p = p at hp
  rw [hp, left_eq_add, Int.cast_eq_zero] at h
  subst h
  exact Subtype.ext (zpow_zero _)

/-- A matrix that preserves all heights is upper triangular with `|d| = 1`, and then it acts
by `z ↦ (a z + b) conj d`. -/
theorem smul_base_of_smul_height_eq {a : SL(2, ℂ)}
    (h : ∀ p : UpperHalfSpace3, (a • p).height = p.height) :
    a 1 0 = 0 ∧ Complex.normSq (a 1 1) = 1 ∧
      ∀ p : UpperHalfSpace3, (a • p).base = (a 0 0 * p.base + a 0 1) * conj (a 1 1) := by
  have hN : ∀ p : UpperHalfSpace3, p.heightFactor a = 1 := fun p => by
    have h1 := h p
    simp only [smul_def, poincareExtension] at h1
    rw [div_eq_iff (p.heightFactor_pos a).ne'] at h1
    exact mul_left_cancel₀ p.height_pos.ne' (h1.symm.trans (mul_one _).symm)
  have h1 := hN ⟨0, 1, one_pos⟩
  have h2 := hN ⟨0, 2, two_pos⟩
  simp only [heightFactor, mul_zero, zero_add] at h1 h2
  norm_num at h1 h2
  have hc : a 1 0 = 0 := Complex.normSq_eq_zero.1 (by linarith)
  refine ⟨hc, by linarith [show Complex.normSq (a 1 0) = 0 by simp [hc]], fun p => ?_⟩
  simp only [smul_def, poincareExtension, hN]
  simp [hc]

/-- Only `1` and `-1` act trivially. -/
theorem eq_one_or_eq_neg_one_of_forall_smul_eq {a : SL(2, ℂ)}
    (h : ∀ p : UpperHalfSpace3, a • p = p) : a = 1 ∨ a = -1 := by
  obtain ⟨hc, hd, hb⟩ := smul_base_of_smul_height_eq fun p => by rw [h p]
  have hdd : conj (a 1 1) * a 1 1 = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hd, Complex.ofReal_one]
  have h0 := hb ⟨0, 1, one_pos⟩
  have h1 := hb ⟨1, 1, one_pos⟩
  simp only [h] at h0 h1
  simp only [mul_zero, zero_add, mul_one] at h0 h1
  have hb' : a 0 1 = 0 := by
    linear_combination (-(a 1 1)) * h0 - a 0 1 * hdd
  rw [hb', add_zero] at h1
  have had : a 0 0 = a 1 1 := by linear_combination (-(a 1 1)) * h1 - a 0 0 * hdd
  have hdet := a.det_coe
  rw [Matrix.det_fin_two, hc, hb', had, mul_zero, sub_zero] at hdet
  rcases mul_self_eq_one_iff.1 hdet with hu | hu
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, hb', had, hu]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, hb', had, hu]

theorem glideReflection_ne_smul (g : SL(2, ℂ)) : ¬∀ p, glideReflection p = g • p := by
  intro h
  have hk : ∀ p, ((translationMatrix 1)⁻¹ * g) • p = conjugation p := fun p => by
    rw [mul_smul, ← h p]
    exact inv_smul_smul (translationMatrix 1) (conjugation p)
  obtain ⟨-, -, hb⟩ := smul_base_of_smul_height_eq fun p => by rw [hk p]; rfl
  have h0 := hb ⟨0, 1, one_pos⟩
  have h1 := hb ⟨1, 1, one_pos⟩
  have h2 := hb ⟨Complex.I, 1, one_pos⟩
  simp only [hk, conjugation] at h0 h1 h2
  simp only [IsometryEquiv.coe_mk, Equiv.coe_fn_mk, map_zero, map_one, Complex.conj_I, mul_zero,
    zero_add, mul_one] at h0 h1 h2
  refine Complex.I_ne_zero ?_
  linear_combination (1 / 2 : ℂ) * ((1 - Complex.I) * h0 - h2 + Complex.I * h1)

end Canon.UpperHalfSpace3

end
