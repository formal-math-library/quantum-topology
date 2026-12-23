/-
Functions that fall along the lines of an exact field on a three-manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.MovedPullback
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentExtension

/-!
# One-forms near lines

Near lines of an exact field from zero to zero there are a function that falls along the field and a
primitive that is small where this function falls slowly. We carry them along a family of
diffeomorphisms, and write them in another frame.

## Main definition

* `SeibergWitten.MovingPath.IsLineForm`: such functions and one-forms.

## Main result

* `SeibergWitten.MovingPath.IsLineForm.exists_pullback`
-/

open Filter Manifold Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- On the open set `V` the function `f` falls along the field with the primitive `α`, strictly off
`X`. The derivatives of `f` and the values of `α` are small where `f` falls slowly. -/
structure IsLineForm (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (V X : Set Y) (C : ℝ) (f : Y → ℝ)
    (α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  isOpen : IsOpen V
  smooth_function : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f V
  smooth_form : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (formField e α) V
  abs_le (y : Y) (hy : y ∈ V) :
    |f y| + ‖formField e α y‖ ≤ C * (curlField e α y ⬝ᵥ curlField e α y)
  le_fall (y : Y) (hy : y ∈ V) : let g k := frameDeriv e k f y
    g ⬝ᵥ g + formField e α y ⬝ᵥ formField e α y + |formField e α y ⬝ᵥ curlField e α y| ≤
      -(C * (g ⬝ᵥ curlField e α y))
  fall_pos (y : Y) (hy : y ∈ V) (hX : y ∉ X) : (fun k => frameDeriv e k f y) ⬝ᵥ curlField e α y < 0

variable {e e₀ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {V X : Set Y} {C : ℝ} {f : Y → ℝ}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- The function falls along the field. -/
theorem IsLineForm.fall_nonpos (h : IsLineForm e V X C f α) (hC : 0 < C) {y : Y} (hy : y ∈ V) :
    (fun k => frameDeriv e k f y) ⬝ᵥ curlField e α y ≤ 0 := by
  have h1 (a : Fin 3 → ℝ) : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine nonpos_of_neg_nonneg (nonneg_of_mul_nonneg_right (a := C) ?_ hC)
  refine le_trans ?_ ((h.le_fall y hy).trans_eq (mul_neg _ _).symm)
  exact add_nonneg (add_nonneg (h1 _) (h1 _)) (abs_nonneg _)

section Components

variable (l : Fin 3 → Fin 3 → ℝ) (g v : Fin 3 → ℝ) {B : ℝ} (hB : ∀ k j, |l k j| ≤ B)

/-- The components of one-forms and of two-forms in another frame. -/
private theorem dotProduct_components :
    (fun k => g ⬝ᵥ l k) ⬝ᵥ (fun k => v ⬝ᵥ (l (k + 1) ⨯₃ l (k + 2))) =
      (Matrix.of l).det * (g ⬝ᵥ v) := by
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, zero_add, Fin.reduceAdd, Matrix.det_fin_three,
    Matrix.of_apply]
  ring

private theorem sq_dotProduct_le (a b : Fin 3 → ℝ) (hb : ∀ j, |b j| ≤ B) :
    (a ⬝ᵥ b) ^ 2 ≤ 3 * B ^ 2 * (a ⬝ᵥ a) := by
  have h1 : (a ⬝ᵥ b) ^ 2 ≤ (∑ j, a j ^ 2) * ∑ j, b j ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have h2 : ∑ j, b j ^ 2 ≤ 3 * B ^ 2 := by
    refine (Finset.sum_le_card_nsmul Finset.univ _ (B ^ 2) fun j _ => ?_).trans_eq (by simp)
    exact sq_le_sq' (neg_le_of_abs_le (hb j)) (le_of_abs_le (hb j))
  have h3 : ∑ j, a j ^ 2 = a ⬝ᵥ a := Finset.sum_congr rfl fun j _ => sq (a j)
  rw [← h3, mul_comm]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Finset.sum_nonneg fun j _ => sq_nonneg _))

include hB

private theorem components_le :
    (fun k => g ⬝ᵥ l k) ⬝ᵥ (fun k => g ⬝ᵥ l k) ≤ 9 * B ^ 2 * (g ⬝ᵥ g) := by
  refine (Finset.sum_le_card_nsmul Finset.univ _ (3 * B ^ 2 * (g ⬝ᵥ g)) fun k _ => ?_).trans_eq ?_
  · exact (sq _).symm.trans_le (sq_dotProduct_le g (l k) (hB k))
  · simp
    ring

private theorem le_components : (Matrix.of l).det ^ 2 * (v ⬝ᵥ v) ≤
    9 * B ^ 2 * ((fun k => v ⬝ᵥ (l (k + 1) ⨯₃ l (k + 2))) ⬝ᵥ
      fun k => v ⬝ᵥ (l (k + 1) ⨯₃ l (k + 2))) := by
  set v' : Fin 3 → ℝ := fun k => v ⬝ᵥ (l (k + 1) ⨯₃ l (k + 2))
  have h1 (j : Fin 3) : ((Matrix.of l).det * v j) ^ 2 ≤ 3 * B ^ 2 * (v' ⬝ᵥ v') := by
    have h2 := dotProduct_components l (Pi.single j 1) v
    simp only [single_dotProduct, one_mul] at h2
    rw [← h2, dotProduct_comm]
    exact sq_dotProduct_le v' _ fun k => hB k j
  have h3 : (Matrix.of l).det ^ 2 * (v ⬝ᵥ v) = ∑ j, ((Matrix.of l).det * v j) ^ 2 := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3]
  refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => h1 j).trans_eq ?_
  simp
  ring

private theorem norm_components_le : ‖fun k => g ⬝ᵥ l k‖ ≤ 3 * B * ‖g‖ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul Finset.univ _ (B * ‖g‖)
    fun j _ => ?_).trans_eq (by simp; ring))
  rw [norm_mul, mul_comm]
  exact mul_le_mul (hB k j) (norm_le_pi_norm g j) (norm_nonneg _) hB0

end Components

variable [CompactSpace Y] [T2Space Y]

/-- Near each point of an open set, functions and one-forms on this set agree with smooth ones. -/
theorem exists_smooth_near (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hV : IsOpen V) (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f V)
    (hα : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (formField e α) V) {y₀ : Y} (hy : y₀ ∈ V) :
    ∃ f' α', ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' ∧ IsSmoothForm (𝓡 3) α' ∧
      ∀ᶠ y in 𝓝 y₀, f' y = f y ∧ α' y = α y := by
  obtain ⟨W, hW, hyW, hWV⟩ := normal_exists_closure_subset isClosed_singleton hV
    (singleton_subset_iff.2 hy)
  obtain ⟨k, hk1, hk0, hkI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡 3) (n := (⊤ : ℕ∞)) (isClosed_singleton (x := y₀)) (hW.interior_eq.symm ▸ hyW)
  have hkV : tsupport k ⊆ V :=
    (closure_mono (Function.support_subset_iff'.2 fun p hp => hk0 p hp)).trans hWV
  refine ⟨fun y => k y * f y, fun y => k y • α y, contMDiff_of_tsupport fun y hy => ?_,
    isSmoothForm_of_formField he (contMDiff_of_tsupport fun y hy => ?_), ?_⟩
  · exact (k.contMDiff y).mul (hf.contMDiffAt (hV.mem_nhds (hkV (tsupport_mul_subset_left hy))))
  · exact (k.contMDiff y).smul
      (hα.contMDiffAt (hV.mem_nhds (hkV (tsupport_smul_subset_left _ _ hy))))
  · rw [nhdsSet_singleton] at hk1
    exact hk1.mono fun y hy => by simp [hy]

/-- The derivative of a one-form that is pulled back. -/
theorem curlField_pullback (he₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ)
    (hV : IsOpen V) (hα : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (formField e₀ α) V) {φ : Y → Y}
    (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) {y : Y} (hy : φ y ∈ V) :
    curlField e (pullback (𝓡 3) (𝓡 3) φ α) y = fun k => extDeriv (𝓡 3) α (φ y)
      ![mfderiv (𝓡 3) (𝓡 3) φ y (e (k + 1) y), mfderiv (𝓡 3) (𝓡 3) φ y (e (k + 2) y)] := by
  obtain ⟨f', α', -, hα', h1⟩ :=
    exists_smooth_near he₀ hV (contMDiffOn_const (c := (0 : ℝ))) hα hy
  have h2 : extDeriv (𝓡 3) (pullback (𝓡 3) (𝓡 3) φ α) y =
      pullback (𝓡 3) (𝓡 3) φ (extDeriv (𝓡 3) α) y := by
    have h3 : ∀ᶠ y' in 𝓝 y, pullback (𝓡 3) (𝓡 3) φ α y' = pullback (𝓡 3) (𝓡 3) φ α' y' :=
      (hφ.continuous.continuousAt.eventually h1).mono fun y' hy' => by simp only [pullback, hy'.2]
    rw [extDeriv_congr_of_eventuallyEq h3, extDeriv_pullback hα' hφ]
    simp only [pullback, extDeriv_congr_of_eventuallyEq (h1.mono fun y hy => hy.2)]
  funext k
  refine (congrArg (fun τ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ =>
    τ ![e (k + 1) y, e (k + 2) y]) h2).trans ?_
  exact congrArg (extDeriv (𝓡 3) α (φ y)) (funext fun i => by fin_cases i <;> rfl)

omit [CompactSpace Y] [T2Space Y] in
/-- The coefficients of the fields of a frame that is carried by a family of maps. -/
theorem contMDiff_coeff_mfderiv (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ) {Ψ : ℝ → Y → Y}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Ψ p.1 p.2) (k j : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y =>
      he₀.coeff j (Ψ p.1 p.2) (mfderiv (𝓡 3) (𝓡 3) (Ψ p.1) p.2 (e k p.2)) := by
  have h1 : IsSmoothForm (𝓡 3) (ofFrame he₀ fun i _ => if i = j then (1 : ℝ) else 0) :=
    isSmoothForm_ofFrame he₀ fun i => contMDiff_const
  refine (contMDiff_form_mfderiv hΨ h1 (contMDiffOn_univ.1 (he.contMDiffOn k))).congr fun p => ?_
  refine Eq.trans ?_ (congrArg (ofFrame he₀ (fun i _ => if i = j then (1 : ℝ) else 0)
    (Ψ p.1 p.2)) (Matrix.vec_single_eq_const _))
  rw [ofFrame_apply]
  simp

/-- **One-forms near lines**, carried by a family of maps that keep the orientation. The functions
fall as fast as before, up to a factor. -/
theorem IsLineForm.exists_pullback (h : IsLineForm e₀ V X C f α) (hC : 0 < C)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₀ univ) {Ψ : ℝ → Y → Y}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => Ψ p.1 p.2)
    (hdet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, 0 < (Matrix.of fun k j =>
      he₀.coeff j (Ψ s y) (mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (e k y))).det) :
    ∃ C' ≥ 1, ∀ s ∈ Icc (0 : ℝ) 1, IsLineForm e (Ψ s ⁻¹' V) (Ψ s ⁻¹' X) C' (fun y => f (Ψ s y))
        (pullback (𝓡 3) (𝓡 3) (Ψ s) α) ∧
      ∀ y, Ψ s y ∈ V → -((fun k => frameDeriv e₀ k f (Ψ s y)) ⬝ᵥ curlField e₀ α (Ψ s y)) ≤
        -(C' * ((fun k => frameDeriv e k (fun y => f (Ψ s y)) y) ⬝ᵥ
          curlField e (pullback (𝓡 3) (𝓡 3) (Ψ s) α) y)) := by
  -- the coordinates of the fields of the frame
  let l (s : ℝ) (y : Y) (k j : Fin 3) : ℝ :=
    he₀.coeff j (Ψ s y) (mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (e k y))
  have hl (k j : Fin 3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × Y => l p.1 p.2 k j := contMDiff_coeff_mfderiv he he₀ hΨ k j
  have hls (s : ℝ) (y : Y) (k : Fin 3) :
      ∑ j, l s y k j • e₀ j (Ψ s y) = mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (e k y) :=
    (he₀.coeff_sum_eq (fun _ => mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (e k y)) (mem_univ (Ψ s y))).symm
  obtain ⟨B, hB⟩ : ∃ B, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y k j, |l s y k j| ≤ B := by
    have h1 (k j : Fin 3) := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set Y)) (hl k j).continuous.continuousOn
    choose B hB using h1
    refine ⟨∑ k, ∑ j, |B k j|, fun s hs y k j => (hB k j (s, y) ⟨hs, trivial⟩).trans ?_⟩
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |B k j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun k => ∑ j, |B k j|) (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
          (Finset.mem_univ k)))
  obtain ⟨d, hd0, hd⟩ : ∃ d > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, d ≤ (Matrix.of (l s y)).det := by
    have h1 : Continuous fun p : ℝ × Y => (Matrix.of (l p.1 p.2)).det :=
      Continuous.matrix_det (continuous_pi fun k => continuous_pi fun j => (hl k j).continuous)
    obtain ⟨d, hd, h2⟩ := (isCompact_Icc.prod isCompact_univ).exists_forall_le'
      (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set Y)) h1.continuousOn (a := 0) fun p hp => hdet _ hp.1 _
    exact ⟨d, hd, fun s hs y => h2 (s, y) ⟨hs, trivial⟩⟩
  have hform (s : ℝ) (y : Y) : formField e (pullback (𝓡 3) (𝓡 3) (Ψ s) α) y =
      fun k => formField e₀ α (Ψ s y) ⬝ᵥ l s y k := by
    funext k
    refine Eq.trans (congrArg (fun v => α (Ψ s y) fun _ => v) (hls s y k).symm) ?_
    exact oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (α (Ψ s y)) (fun j => e₀ j (Ψ s y))
      (l s y k)
  have hΨs (s : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (Ψ s) :=
    hΨ.comp (contMDiff_const.prodMk contMDiff_id)
  have hgrad (s : ℝ) (y : Y) (hy : Ψ s y ∈ V) : (fun k => frameDeriv e k (fun y => f (Ψ s y)) y) =
      fun k => (fun j => frameDeriv e₀ j f (Ψ s y)) ⬝ᵥ l s y k := by
    funext k
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (Ψ s y) :=
      (h.smooth_function.contMDiffAt (h.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
    have h2 := HasMFDerivAt.comp y h1.hasMFDerivAt
      (((hΨs s).contMDiffAt (x := y)).mdifferentiableAt (by simp)).hasMFDerivAt
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (Ψ s y)
    have h3 : frameDeriv e k (fun y => f (Ψ s y)) y = A (mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (e k y)) :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (e k y)) h2.mfderiv
    refine h3.trans ((congrArg A (hls s y k).symm).trans ((map_sum A _ _).trans ?_))
    exact Finset.sum_congr rfl fun j _ => (map_smul A _ _).trans (mul_comm _ _)
  have hcurl (s : ℝ) (y : Y) (hy : Ψ s y ∈ V) : curlField e (pullback (𝓡 3) (𝓡 3) (Ψ s) α) y =
      fun k => curlField e₀ α (Ψ s y) ⬝ᵥ (l s y (k + 1) ⨯₃ l s y (k + 2)) := by
    funext k
    rw [curlField_pullback he₀ h.isOpen h.smooth_form (hΨs s) hy]
    change extDeriv (𝓡 3) α (Ψ s y) ![mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (e (k + 1) y),
      mfderiv (𝓡 3) (𝓡 3) (Ψ s) y (e (k + 2) y)] = _
    rw [← hls, ← hls]
    exact twoForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (extDeriv (𝓡 3) α (Ψ s y))
      (fun j => e₀ j (Ψ s y)) (l s y (k + 1)) (l s y (k + 2))
  obtain ⟨C', hC1, hC2, hC3, hC4⟩ : ∃ C' ≥ 1, d⁻¹ ≤ C' ∧ C * (9 * B ^ 2 / d + 1) ≤ C' ∧
      (1 + 3 * |B|) * C * (9 * B ^ 2 / d ^ 2) ≤ C' := by
    have h1 : 0 ≤ C * (9 * B ^ 2 / d + 1) := by positivity
    have h2 : 0 ≤ (1 + 3 * |B|) * C * (9 * B ^ 2 / d ^ 2) := by positivity
    have h3 : 0 ≤ d⁻¹ := by positivity
    exact ⟨1 + d⁻¹ + C * (9 * B ^ 2 / d + 1) + (1 + 3 * |B|) * C * (9 * B ^ 2 / d ^ 2),
      by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨C', hC1, fun s hs => ⟨⟨h.isOpen.preimage (hΨs s).continuous, ?_, ?_, fun y hy => ?_,
    fun y hy => ?_, fun y hy hX => ?_⟩, fun y hy => ?_⟩⟩
  · exact h.smooth_function.comp (hΨs s).contMDiffOn fun y hy => hy
  · refine ContMDiffOn.congr ?_ fun y _ => hform s y
    refine contMDiffOn_pi_space.2 fun k => ?_
    have h1 (j : Fin 3) : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞
        (fun y => formField e₀ α (Ψ s y) j * l s y k j) (Ψ s ⁻¹' V) :=
      ((contMDiffOn_pi_space.1 h.smooth_form j).comp (hΨs s).contMDiffOn fun y hy => hy).mul
        ((hl k j).comp (contMDiff_const.prodMk contMDiff_id)).contMDiffOn
    exact contMDiffOn_finsetSum fun j _ => h1 j
  · have hdy := hd s hs y
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s hs y 0 0)
    have h1 := h.abs_le _ hy
    have h2 := norm_components_le (l s y) (formField e₀ α (Ψ s y)) (hB s hs y)
    have h3 := le_components (l s y) (curlField e₀ α (Ψ s y)) (hB s hs y)
    rw [hform, hcurl s y hy]
    set P' := (fun k => curlField e₀ α (Ψ s y) ⬝ᵥ (l s y (k + 1) ⨯₃ l s y (k + 2))) ⬝ᵥ
      fun k => curlField e₀ α (Ψ s y) ⬝ᵥ (l s y (k + 1) ⨯₃ l s y (k + 2))
    have hP' : 0 ≤ P' := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hP : 0 ≤ curlField e₀ α (Ψ s y) ⬝ᵥ curlField e₀ α (Ψ s y) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h4 : curlField e₀ α (Ψ s y) ⬝ᵥ curlField e₀ α (Ψ s y) ≤ 9 * B ^ 2 / d ^ 2 * P' := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hdy 2) hP).trans h3
    have h5 : |f (Ψ s y)| + ‖fun k => formField e₀ α (Ψ s y) ⬝ᵥ l s y k‖ ≤
        (1 + 3 * |B|) * (|f (Ψ s y)| + ‖formField e₀ α (Ψ s y)‖) := by
      rw [abs_of_nonneg hB0]
      nlinarith [abs_nonneg (f (Ψ s y)), norm_nonneg (formField e₀ α (Ψ s y)),
        mul_nonneg hB0 (abs_nonneg (f (Ψ s y)))]
    calc |f (Ψ s y)| + ‖fun k => formField e₀ α (Ψ s y) ⬝ᵥ l s y k‖
        ≤ (1 + 3 * |B|) * (C * (9 * B ^ 2 / d ^ 2 * P')) :=
          h5.trans (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h4 hC.le))
            (by positivity))
      _ = (1 + 3 * |B|) * C * (9 * B ^ 2 / d ^ 2) * P' := by ring
      _ ≤ C' * P' := mul_le_mul_of_nonneg_right hC4 hP'
  · have hdy := hd s hs y
    have h1 := h.le_fall _ hy
    have h2 := dotProduct_components (l s y) (fun j => frameDeriv e₀ j f (Ψ s y))
      (curlField e₀ α (Ψ s y))
    have h3 := dotProduct_components (l s y) (formField e₀ α (Ψ s y)) (curlField e₀ α (Ψ s y))
    have h4 := components_le (l s y) (fun j => frameDeriv e₀ j f (Ψ s y)) (hB s hs y)
    have h5 := components_le (l s y) (formField e₀ α (Ψ s y)) (hB s hs y)
    rw [hgrad s y hy, hform, hcurl s y hy]
    intro g
    set v := fun k => curlField e₀ α (Ψ s y) ⬝ᵥ (l s y (k + 1) ⨯₃ l s y (k + 2))
    set a := fun k => formField e₀ α (Ψ s y) ⬝ᵥ l s y k
    set m := -((fun j => frameDeriv e₀ j f (Ψ s y)) ⬝ᵥ curlField e₀ α (Ψ s y)) with hm
    have hD : 0 < (Matrix.of (l s y)).det := hd0.trans_le hdy
    have h6 : (fun j => frameDeriv e₀ j f (Ψ s y)) ⬝ᵥ (fun j => frameDeriv e₀ j f (Ψ s y)) +
        formField e₀ α (Ψ s y) ⬝ᵥ formField e₀ α (Ψ s y) +
          |formField e₀ α (Ψ s y) ⬝ᵥ curlField e₀ α (Ψ s y)| ≤ C * m := by
      rw [hm, mul_neg]
      exact h1
    have h7 (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h8 := h7 (formField e₀ α (Ψ s y))
    have h9 := h7 fun j => frameDeriv e₀ j f (Ψ s y)
    have h10 := abs_nonneg (formField e₀ α (Ψ s y) ⬝ᵥ curlField e₀ α (Ψ s y))
    have hm0 : 0 ≤ m := neg_nonneg.2 (h.fall_nonpos hC hy)
    have h11 : g ⬝ᵥ g + a ⬝ᵥ a ≤ 9 * B ^ 2 * (C * m) := by
      refine (add_le_add h4 h5).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h12 : |a ⬝ᵥ v| ≤ (Matrix.of (l s y)).det * (C * m) := by
      rw [h3, abs_mul, abs_of_pos hD]
      exact mul_le_mul_of_nonneg_left (by linarith) hD.le
    have h13 : m ≤ (Matrix.of (l s y)).det * m / d := by
      rw [le_div_iff₀ hd0, mul_comm]
      exact mul_le_mul_of_nonneg_right hdy hm0
    have h14 : -(C' * (g ⬝ᵥ v)) = C' * ((Matrix.of (l s y)).det * m) := by
      rw [h2, hm]
      ring
    rw [h14]
    calc g ⬝ᵥ g + a ⬝ᵥ a + |a ⬝ᵥ v|
        ≤ 9 * B ^ 2 * (C * ((Matrix.of (l s y)).det * m / d)) +
            (Matrix.of (l s y)).det * (C * m) :=
          add_le_add (h11.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h13 hC.le) (by positivity))) h12
      _ = C * (9 * B ^ 2 / d + 1) * ((Matrix.of (l s y)).det * m) := by ring
      _ ≤ C' * ((Matrix.of (l s y)).det * m) :=
          mul_le_mul_of_nonneg_right hC3 (mul_nonneg hD.le hm0)
  · have h2 := dotProduct_components (l s y) (fun j => frameDeriv e₀ j f (Ψ s y))
      (curlField e₀ α (Ψ s y))
    rw [hgrad s y hy, hcurl s y hy, h2]
    exact mul_neg_of_pos_of_neg (hd0.trans_le (hd s hs y)) (h.fall_pos _ hy hX)
  · rw [hgrad s y hy, hcurl s y hy, dotProduct_components (l s y)
      (fun j => frameDeriv e₀ j f (Ψ s y)) (curlField e₀ α (Ψ s y))]
    have h1 := h.fall_nonpos hC hy
    set m := (fun j => frameDeriv e₀ j f (Ψ s y)) ⬝ᵥ curlField e₀ α (Ψ s y)
    have h2 : 1 ≤ C' * (Matrix.of (l s y)).det := by
      rw [← inv_mul_cancel₀ hd0.ne']
      exact mul_le_mul hC2 (hd s hs y) hd0.le (by linarith)
    nlinarith

end SeibergWitten.MovingPath
