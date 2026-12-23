/-
The one-form of a Heegaard plug along the field.
-/
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Saddle

/-!
# The one-form along the field

The field `v` of an ellipsoid with a Heegaard plug has a primitive `α` with `α v > 0` off the zeros.
At a zero `α v` vanishes to the second order. We add the differential of a function to `α`, so that
the value is at least `k |v| - ε`, and the one-form stays bounded for `ε → 0`.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.exists_energy`: fields with flat zeros.
* `SeibergWitten.HeegaardPlug.Realisation.density_pos`: the one-form is positive on the field.
* `SeibergWitten.HeegaardPlug.Realisation.exists_energy`: the field with the plug.
-/

open Manifold Metric Set Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T u C : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β} {thin : Set (S × ℝ)}

section Extend

variable [T2Space M] {f : OpenPartialHomeomorph (ℂ × ℝ) M} {K : Set (ℂ × ℝ)} (hK : IsCompact K)
  (hKf : K ⊆ f.source) {φ : ℂ × ℝ → ℝ} (h0 : ∀ p ∉ K, φ p = 0)

include hK hKf h0

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The extension by zero vanishes near the points off the support. -/
theorem indicator_eventuallyEq {x : M} (hx : x ∉ f '' K) :
    f.target.indicator (φ ∘ f.symm) =ᶠ[𝓝 x] 0 := by
  have h1 : IsClosed (f '' K) := (hK.image_of_continuousOn (f.continuousOn.mono hKf)).isClosed
  filter_upwards [h1.isOpen_compl.mem_nhds hx] with y hy
  refine indicator_apply_eq_zero.2 fun hyt => h0 _ fun h => hy ⟨_, h, f.right_inv hyt⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth function with compact support in a chart, extended by zero. -/
theorem contMDiff_indicator (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f.target.indicator (φ ∘ f.symm)) := by
  intro x
  by_cases hx : x ∈ f.target
  · refine ((hφ.contMDiff.contMDiffAt.comp x (hf.contMDiffOn_symm.contMDiffAt
      (f.open_target.mem_nhds hx)))).congr_of_eventuallyEq ?_
    exact Filter.eventuallyEq_of_mem (f.open_target.mem_nhds hx) fun y hy => indicator_of_mem hy _
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (indicator_eventuallyEq hK hKf h0 ?_)
    rintro ⟨p, hp, rfl⟩
    exact hx (f.map_source (hKf hp))

end Extend

namespace ExactField

variable {F : ExactField o}

/-- The derivative of a function in the direction with the components `v`. -/
def dirDeriv (F : ExactField o) (φ : M → ℝ) (x : M) (v : Fin 3 → ℝ) : ℝ :=
  mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x (F.vector v x)

/-- The derivative of zero. -/
theorem dirDeriv_zero (x : M) (v : Fin 3 → ℝ) : F.dirDeriv 0 x v = 0 :=
  congrArg (fun A => A (F.vector v x)) (mfderiv_const (I' := 𝓘(ℝ, ℝ)) (c := (0 : ℝ)))

/-- The chart at a flat zero contains this ball. -/
theorem IsFlatZero.closedBall_subset {σ ρ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : F.IsFlatZero σ ρ f) : closedBall 0 (1 / 2) ⊆ f.source := by
  rw [hf.source_eq]
  intro p hp
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hp
  have h1 : p.2 ^ 2 = ‖p.2‖ ^ 2 := by simp
  have h2 := norm_nonneg p.1
  have h3 := norm_nonneg p.2
  change ‖p.1‖ ^ 2 + p.2 ^ 2 < 1
  rw [h1]
  nlinarith

/-- Near a flat zero there are functions that increase along the field, nearly as fast as the length
of the field. Their derivatives are bounded by a constant that does not depend on the error. -/
theorem IsFlatZero.exists_saddle [T2Space M] {σ ρ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : F.IsFlatZero σ ρ f) (hσ : |σ| = 1) (hρ : 0 < ρ) :
    ∃ B : ℝ, ∀ δ > 0, ∃ φ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ x ∉ f.target, φ x = 0) ∧
      (∀ x v, |F.dirDeriv φ x v| ≤ B * √(v ⬝ᵥ v)) ∧
      (∀ x ∉ f '' (closedBall 0 (1 / 2) \ ball 0 (1 / 4)), 0 ≤ F.dirDeriv φ x (F.field x)) ∧
      ∀ x ∈ f '' ball 0 (1 / 4), √(F.field x ⬝ᵥ F.field x) - δ ≤ F.dirDeriv φ x (F.field x) := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  obtain ⟨B, hB⟩ := HeegaardPlug.exists_saddle
  have hK := hf.closedBall_subset
  refine ⟨4 * |B|, fun δ hδ => ?_⟩
  obtain ⟨φ, hφ, h0, h1, h2⟩ := hB (δ / 2) (half_pos hδ)
  have h0' : ∀ p ∉ closedBall (0 : ℂ × ℝ) (1 / 2), 4 * ρ * σ * φ p = 0 := fun p hp => by
    rw [h0 p hp, mul_zero]
  set ψ := f.target.indicator ((fun p => 4 * ρ * σ * φ p) ∘ f.symm)
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ := contMDiff_indicator (isCompact_closedBall _ _) hK h0'
    hf.isSmoothChart (contDiff_const.mul hφ)
  have hz {x : M} (hx : x ∉ f '' closedBall 0 (1 / 2)) (v : Fin 3 → ℝ) : F.dirDeriv ψ x v = 0 := by
    rw [dirDeriv, (indicator_eventuallyEq (isCompact_closedBall _ _) hK h0' hx).mfderiv_eq]
    exact F.dirDeriv_zero x v
  have hd {p : ℂ × ℝ} (hp : p ∈ f.source) (v : Fin 3 → ℝ) : F.dirDeriv ψ (f p) v =
      4 * σ * fderiv ℝ φ p (v 0 + v 1 * Complex.I, v 2) := by
    have h3 : ψ ∘ f =ᶠ[𝓝 p] fun p => 4 * ρ * σ * φ p := by
      filter_upwards [f.open_source.mem_nhds hp] with q hq
      refine (indicator_of_mem (f.map_source hq) _).trans ?_
      rw [Function.comp_apply, f.left_inv hq]
    have h4 := mfderiv_comp p (hψ.mdifferentiableAt (by simp) (x := f p))
      (hf.isSmoothChart.mdifferentiable.mdifferentiableAt hp)
    rw [h3.mfderiv_eq, mfderiv_eq_fderiv, fderiv_const_mul (hφ.differentiable (by simp) p)] at h4
    have h5 : F.vector v (f p) =
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (ρ⁻¹ • ((v 0 + v 1 * Complex.I, v 2) : ℂ × ℝ)) := by
      rw [hf.mfderiv_apply p hp]
      refine congrArg (F.vector · (f p)) (funext fun k => ?_)
      fin_cases k <;> simp [hρ.ne']
    rw [dirDeriv, h5]
    refine (congrArg (fun A => A (ρ⁻¹ • ((v 0 + v 1 * Complex.I, v 2) : ℂ × ℝ))) h4).symm.trans ?_
    change 4 * ρ * σ * fderiv ℝ φ p (ρ⁻¹ • (v 0 + v 1 * Complex.I, v 2)) = _
    rw [map_smul, smul_eq_mul]
    field_simp
  have hf0 {p : ℂ × ℝ} (hp : p ∈ f.source) :
      F.dirDeriv ψ (f p) (F.field (f p)) = 2 * fderiv ℝ φ p (p.1, -2 * p.2) := by
    have h3 (v : Fin 3 → ℝ) (hv : v = (σ / 2) • ![p.1.re, p.1.im, -2 * p.2]) :
        ((v 0 + v 1 * Complex.I, v 2) : ℂ × ℝ) = (σ / 2) • (p.1, -2 * p.2) := by
      rw [hv]
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
    rw [hd hp, h3 _ (hf.field_apply p hp), map_smul, smul_eq_mul]
    linear_combination 2 * fderiv ℝ φ p (p.1, -2 * p.2) * hσ2
  refine ⟨ψ, hψ, fun x hx => indicator_of_notMem hx _, fun x v => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · by_cases hx : x ∈ f '' closedBall 0 (1 / 2)
    · obtain ⟨p, hp, rfl⟩ := hx
      have h3 : ‖((v 0 + v 1 * Complex.I, v 2) : ℂ × ℝ)‖ ≤ √(v ⬝ᵥ v) := by
        rw [Matrix.vec3_dotProduct]
        refine max_le ?_ (Real.abs_le_sqrt ?_)
        · rw [Complex.norm_add_mul_I]
          exact Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg (v 2)])
        · nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
      rw [hd (hK hp), abs_mul, abs_mul, hσ, abs_of_pos four_pos, mul_one, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((h1 p _).trans ?_) four_pos.le
      exact mul_le_mul (le_abs_self B) h3 (norm_nonneg _) (abs_nonneg B)
    · rw [hz hx, abs_zero]
      positivity
  · by_cases hx' : x ∈ f '' closedBall 0 (1 / 2)
    · obtain ⟨p, hp, rfl⟩ := hx'
      have h3 : p ∈ ball 0 (1 / 4) := by
        by_contra h3
        exact hx ⟨p, ⟨hp, h3⟩, rfl⟩
      rw [hf0 (hK hp)]
      have h4 := (le_max_left _ _).trans (h2 p h3)
      positivity
    · rw [hz hx']
  · obtain ⟨p, hp, rfl⟩ := hx
    have h3 := (le_max_right _ _).trans (h2 p hp)
    have h4 : p ∈ f.source :=
      hK (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hp)
    have h5 : √(F.field (f p) ⬝ᵥ F.field (f p)) ≤ 2 * ‖p‖ := by
      have h6 : ‖p.1‖ ^ 2 = p.1.re * p.1.re + p.1.im * p.1.im := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      have h7 := norm_fst_le p
      have h8 := abs_le.1 (norm_snd_le p)
      rw [hf.field_apply p h4, smul_dotProduct, dotProduct_smul, Matrix.vec3_dotProduct']
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      simp only [smul_eq_mul]
      nlinarith [norm_nonneg p.1, norm_nonneg p]
    rw [hf0 h4]
    linarith

/-- The same for finitely many zeros. -/
theorem exists_saddle [T2Space M] {J : Type*} {σ : J → ℝ} {ρ : ℝ}
    {f : J → OpenPartialHomeomorph (ℂ × ℝ) M} (hf : ∀ j, F.IsFlatZero (σ j) ρ (f j))
    (hσ : ∀ j, |σ j| = 1) (hρ : 0 < ρ) (s : Finset J) :
    ∃ B : ℝ, ∀ δ > 0, ∃ φ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ ∧
      (∀ x, (∀ j ∈ s, x ∉ (f j).target) → φ x = 0) ∧
      (∀ x v, |F.dirDeriv φ x v| ≤ B * √(v ⬝ᵥ v)) ∧
      ∀ x, (∀ j ∈ s, x ∉ f j '' (closedBall 0 (1 / 2) \ ball 0 (1 / 4))) →
        0 ≤ F.dirDeriv φ x (F.field x) ∧ ∀ j ∈ s, x ∈ f j '' ball 0 (1 / 4) →
          √(F.field x ⬝ᵥ F.field x) - δ ≤ F.dirDeriv φ x (F.field x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun δ _ => ⟨0, contMDiff_const, fun _ _ => rfl, fun x v => ?_,
      fun x _ => ⟨?_, fun j hj => ?_⟩⟩⟩
    · rw [dirDeriv_zero, abs_zero, zero_mul]
    · rw [dirDeriv_zero]
    · simp at hj
  | insert j s _ hs =>
    obtain ⟨B, hB⟩ := hs
    obtain ⟨B', hB'⟩ := (hf j).exists_saddle (hσ j) hρ
    refine ⟨B + B', fun δ hδ => ?_⟩
    obtain ⟨φ, hφ, h0, h1, h2⟩ := hB δ hδ
    obtain ⟨φ', hφ', h0', h1', h2', h3'⟩ := hB' δ hδ
    have h4 (x v) : F.dirDeriv (φ + φ') x v = F.dirDeriv φ x v + F.dirDeriv φ' x v :=
      congrArg (fun A => A (F.vector v x)) (mfderiv_add (hφ.mdifferentiableAt (by simp))
        (hφ'.mdifferentiableAt (by simp)))
    refine ⟨φ + φ', hφ.add hφ', fun x hx => ?_, fun x v => ?_, fun x hx => ?_⟩
    · rw [Pi.add_apply, h0 x fun i hi => hx i (Finset.mem_insert_of_mem hi),
        h0' x (hx j (Finset.mem_insert_self j s)), add_zero]
    · rw [h4, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (h1 x v) (h1' x v))
    · obtain ⟨h5, h6⟩ := h2 x fun i hi => hx i (Finset.mem_insert_of_mem hi)
      have h7 := h2' x (hx j (Finset.mem_insert_self j s))
      rw [h4]
      refine ⟨add_nonneg h5 h7, fun i hi hxi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [(h3' x hxi).trans (le_add_of_nonneg_left h5),
        (h6 i hi hxi).trans (le_add_of_nonneg_right h7)]

/-- The one-form in the coordinates of the frame. -/
theorem form_vector (x : M) (v : Fin 3 → ℝ) :
    F.form x (fun _ => F.vector v x) = ∑ k, v k * F.form x ![F.frame k x] := by
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm
      (F.form x)
  refine (map_sum L (fun k => v k • F.frame k x) _).trans (Finset.sum_congr rfl fun k _ => ?_)
  refine (map_smul L (v k) (F.frame k x)).trans (congrArg (v k * ·) ?_)
  exact congrArg (F.form x) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

/-- The components of the one-form are continuous. -/
theorem continuous_form_frame (k : Fin 3) : Continuous fun x => F.form x ![F.frame k x] :=
  (F.isSmoothForm.contMDiff_apply_vectorField
    (contMDiffOn_univ.1 (F.isFrame.contMDiffOn k))).continuous

/-- The value of the one-form on the field is continuous. -/
theorem continuous_density : Continuous F.density :=
  (continuous_finsetSum Finset.univ fun k _ => ((continuous_apply k).comp
    F.contMDiff.continuous).mul (F.continuous_form_frame k)).congr fun x =>
      (F.form_vector x (F.field x)).symm

/-- If the one-form is positive on the field off the zeros, and the zeros are flat, then it is
nearly as large on the field as a multiple of the length of the field, up to differentials. -/
theorem exists_energy [T2Space M] [CompactSpace M] {J : Type*} [Finite J] {σ : J → ℝ} {ρ : ℝ}
    {f : J → OpenPartialHomeomorph (ℂ × ℝ) M} (hf : ∀ j, F.IsFlatZero (σ j) ρ (f j))
    (hσ : ∀ j, |σ j| = 1) (hρ : 0 < ρ) (hd : ∀ x, (∀ j, x ≠ f j 0) → 0 < F.density x) :
    ∃ K k : ℝ, 0 < k ∧ ∀ ε > 0, ∃ φ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ ∧
      (∀ x, (∀ j, x ∉ (f j).target) → φ x = 0) ∧ ∀ x, ∀ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 →
        |F.form x (fun _ => F.vector v x) + F.dirDeriv φ x v| ≤ K ∧
          k * √(F.field x ⬝ᵥ F.field x) - ε ≤ F.density x + F.dirDeriv φ x (F.field x) := by
  cases nonempty_fintype J
  obtain ⟨B, hB⟩ := exists_saddle hf hσ hρ Finset.univ
  obtain ⟨A, hA⟩ : ∃ A, ∀ x, √(F.field x ⬝ᵥ F.field x) ≤ A := by
    have h1 : Continuous fun x => √(F.field x ⬝ᵥ F.field x) :=
      (F.contMDiff.continuous.dotProduct F.contMDiff.continuous).sqrt
    obtain ⟨A, hA⟩ := (isCompact_range h1).bddAbove
    exact ⟨A, fun x => hA ⟨x, rfl⟩⟩
  obtain ⟨A', hA'⟩ : ∃ A', ∀ x, ∑ k, |F.form x ![F.frame k x]| ≤ A' := by
    obtain ⟨A, hA⟩ := (isCompact_range (continuous_finsetSum Finset.univ fun k _ =>
      (F.continuous_form_frame k).abs)).bddAbove
    exact ⟨A, fun x => hA ⟨x, rfl⟩⟩
  set U : Set M := ⋃ j, f j '' ball 0 (1 / 4)
  set V : Set M := ⋃ j, f j '' (closedBall 0 (1 / 2) \ ball 0 (1 / 4))
  have hU : IsOpen U := isOpen_iUnion fun j => (f j).isOpen_image_of_subset_source isOpen_ball
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans
      (hf j).closedBall_subset)
  have hV : IsClosed V := isClosed_iUnion_of_finite fun j =>
    (((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
      ((f j).continuousOn.mono (sdiff_subset.trans (hf j).closedBall_subset))).isClosed
  obtain ⟨c, hc, hcD⟩ := (hU.isClosed_compl.union hV).isCompact.exists_forall_le'
    F.continuous_density.continuousOn (a := 0) (by
      rintro x (hx | hx)
      · exact hd x fun j hj => hx (mem_iUnion.2 ⟨j, 0, by simp, hj.symm⟩)
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
        refine hd _ fun i hi => hp.2 ?_
        have h1 := (hf j).field_apply p ((hf j).closedBall_subset hp.1)
        rw [hi, (hf i).field_zero] at h1
        have h2 := (smul_eq_zero.1 h1.symm).resolve_left fun h => by
          have h3 := hσ j
          rw [(div_eq_zero_iff.1 h).resolve_right two_ne_zero, abs_zero] at h3
          exact zero_ne_one h3
        have h3 : p = 0 := Prod.ext (Complex.ext (congrFun h2 0) (congrFun h2 1))
          (by simpa using congrFun h2 2)
        rw [h3]
        exact mem_ball_self (by norm_num))
  have hD0 (x : M) : 0 ≤ F.density x := by
    by_cases h : ∀ j, x ≠ f j 0
    · exact (hd x h).le
    · push Not at h
      obtain ⟨j, rfl⟩ := h
      refine (F.form_vector _ _).ge.trans' (le_of_eq (Finset.sum_eq_zero fun k _ => ?_).symm)
      rw [(hf j).field_zero, Pi.zero_apply, zero_mul]
  have hk : 0 < (|B| + 1) * |A| + 1 := by positivity
  set k := c / ((|B| + 1) * |A| + 1)
  have hk0 : 0 < k := div_pos hc hk
  refine ⟨A' + k * |B|, k, hk0, fun ε hε => ?_⟩
  obtain ⟨φ, hφ, h0, h1, h2⟩ := hB (ε / k) (by positivity)
  have h3 (x v) : F.dirDeriv (k • φ) x v = k * F.dirDeriv φ x v :=
    congrArg (fun A => A (F.vector v x)) (const_smul_mfderiv (hφ.mdifferentiableAt (by simp)) k)
  have h4 (x v) : |F.dirDeriv φ x v| ≤ |B| * √(v ⬝ᵥ v) :=
    (h1 x v).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg _))
  refine ⟨k • φ, contMDiff_const.mul hφ, fun x hx => ?_, fun x v hv => ⟨?_, ?_⟩⟩
  · rw [Pi.smul_apply, h0 x fun j _ => hx j, smul_zero]
  · rw [h3, F.form_vector]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (hA' x))
      rw [abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) (abs_le_one_iff_mul_self_le_one.2 ?_)
      exact (Finset.single_le_sum (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ i)).trans hv
    · rw [abs_mul, abs_of_pos hk0]
      refine mul_le_mul_of_nonneg_left ((h4 x v).trans ?_) hk0.le
      exact mul_le_of_le_one_right (abs_nonneg B) (Real.sqrt_le_one.2 hv)
  · rw [h3]
    by_cases hx : x ∈ Uᶜ ∪ V
    · have h5 : k * ((|B| + 1) * |A| + 1) = c := div_mul_cancel₀ c hk.ne'
      have h6 := (hA x).trans (le_abs_self A)
      have h7 := (h4 x (F.field x)).trans (mul_le_mul_of_nonneg_left h6 (abs_nonneg B))
      have h8 := mul_le_mul_of_nonneg_left (abs_le.1 h7).1 hk0.le
      have h9 := mul_le_mul_of_nonneg_left h6 hk0.le
      linarith [hcD x hx]
    · rw [mem_union, not_or, notMem_compl_iff] at hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx.1
      have h5 := (h2 x fun i _ hi => hx.2 (mem_iUnion.2 ⟨i, hi⟩)).2 j (Finset.mem_univ j) hj
      have h6 := mul_le_mul_of_nonneg_left h5 hk0.le
      rw [mul_sub, mul_div_cancel₀ _ hk0.ne'] at h6
      linarith [hD0 x]

end ExactField

namespace Realisation

/-- Outside the plug the value of the one-form on the field is that of the ellipsoid. -/
theorem density_outer (R : Realisation E P u thin) {x : X} (hx : x ∉ β '' cylinder 1 0 3) :
    R.density (P.outer x) = E.density x := by
  have h1 {r s t : ℝ} (hr : r ≤ 1) (hs : 0 ≤ s) (ht : t ≤ 3) : x ∉ β '' cylinder r s t :=
    fun h => hx (image_mono (prod_mono (closedBall_subset_closedBall hr) (Icc_subset_Icc hs ht)) h)
  have h2 : x ∈ P.outer.source := by
    rw [P.outer_source]
    exact h1 (by norm_num) (by norm_num) (by norm_num)
  refine Eq.trans ?_ (R.form_outer x hx _)
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => R.form (P.outer x) fun _ => v)
    (R.vector_outer h2 (h1 (by norm_num) (by norm_num) (by norm_num)))

/-- Outside the plug the one-form is at least one half on the field. -/
theorem half_le_density (R : Realisation E P u thin) {x : M} (hx : x ∉ interior (core β P.outer)) :
    1 / 2 ≤ R.density x := by
  have h1 : IsClosed {x | 1 / 2 ≤ R.density x} := isClosed_le continuous_const R.continuous_density
  have h2 : (core β P.outer)ᶜ ⊆ {x | 1 / 2 ≤ R.density x} := by
    rw [core, compl_compl]
    rintro _ ⟨x', hx', rfl⟩
    exact (E.density_ge x').trans_eq (R.density_outer hx').symm
  rw [← mem_compl_iff, ← closure_compl] at hx
  exact closure_minimal h2 h1 hx

/-- In the plug the value of the one-form on the field is nearly the speed of the time. -/
theorem abs_density_sub_le (hu : 0 < u) (R : Realisation E P u thin)
    (hC : ∀ x ∈ core β P.outer, ∀ v : EuclideanSpace ℝ (Fin 3),
      (∀ w, extDeriv (𝓡 3) P.form x ![v, w] = 0) →
        |P.form x fun _ => v| ≤ C * |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x v)|)
    {x : M} (hx : x ∈ interior (core β P.outer)) :
    let τ : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x (R.vector (R.field x) x)
    |R.density x - τ| ≤ u * C * |τ| := by
  intro τ
  have h2 := hC x (interior_subset hx) (R.vector (R.field x) x) fun w => by
    have h3 := R.extDeriv_apply x (R.field x) (R.coord x w)
    rw [dot_self_cross, R.extDeriv_form hx] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left hu.ne'
    rwa [show ∑ k, R.coord x w k • R.frame k x = w from R.vector_coord x w] at h4
  have h3 : R.density x = τ + u * P.form x fun _ => R.vector (R.field x) x :=
    R.form_core x (interior_subset hx) (R.vector (R.field x) x)
  rw [h3, add_sub_cancel_left, abs_mul, abs_of_pos hu, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 hu.le

/-- The one-form is positive on the field, off the zeros. -/
theorem density_pos (hu : 0 < u) (R : Realisation E P u thin)
    (hC : ∀ x ∈ core β P.outer, ∀ v : EuclideanSpace ℝ (Fin 3),
      (∀ w, extDeriv (𝓡 3) P.form x ![v, w] = 0) →
        |P.form x fun _ => v| ≤ C * |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x v)|)
    (huC : u * C < 1) {x : M} (hl : ∀ i, x ≠ R.lower i 0) (hup : ∀ i, x ≠ R.upper i 0) :
    0 < R.density x := by
  by_cases hx : x ∈ interior (core β P.outer)
  · have h1 := R.mfderiv_time_pos hu hx (fun i => by rw [← R.lower_zero]; exact hl i)
      fun i => by rw [← R.upper_zero]; exact hup i
    have h2 := (abs_le.1 (R.abs_density_sub_le hu hC hx)).1
    rw [abs_of_pos h1] at h2
    have h3 {d τ : ℝ} (h1 : 0 < τ) (h2 : -(u * C * τ) ≤ d - τ) : 0 < d := by nlinarith
    exact h3 h1 h2
  · exact one_half_pos.trans_le (R.half_le_density hx)

/-- The one-form is nearly as large on the field as a multiple of the length of the field, up to the
differential of a function on the handles, with bounds that do not depend on the error. -/
theorem exists_energy [T2Space M] [CompactSpace M] (hu : 0 < u) (R : Realisation E P u thin)
    (hC : ∀ x ∈ core β P.outer, ∀ v : EuclideanSpace ℝ (Fin 3),
      (∀ w, extDeriv (𝓡 3) P.form x ![v, w] = 0) →
        |P.form x fun _ => v| ≤ C * |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x v)|)
    (huC : u * C < 1) : ∃ K k : ℝ, 0 < k ∧ ∀ ε > 0, ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x ∉ R.handles, f x = 0) ∧ ∀ x, ∀ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 →
        let l (v : Fin 3 → ℝ) : ℝ := R.form x (fun _ => R.vector v x) +
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (R.vector v x))
        |l v| ≤ K ∧ k * √(R.field x ⬝ᵥ R.field x) - ε ≤ l (R.field x) := by
  obtain ⟨K, k, hk, h⟩ := R.toExactField.exists_energy (J := Fin g ⊕ Fin g)
    (σ := Sum.elim 1 (-1)) (f := Sum.elim R.lower R.upper) (by
      rintro (i | i)
      exacts [R.isFlatZero_lower i, R.isFlatZero_upper i]) (by rintro (i | i) <;> simp) R.scale_pos
    fun x hx => R.density_pos hu hC huC (fun i => hx (Sum.inl i)) fun i => hx (Sum.inr i)
  refine ⟨K, k, hk, fun ε hε => ?_⟩
  obtain ⟨f, hf, h0, h1⟩ := h ε hε
  refine ⟨f, hf, fun x hx => h0 x ?_, h1⟩
  rintro (i | i)
  exacts [fun h => hx (R.balls_subset i (Or.inl h)), fun h => hx (R.balls_subset i (Or.inr h))]

end Realisation

end SeibergWitten.HeegaardPlug
