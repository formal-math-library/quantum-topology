/-
The one-form and the time of a Heegaard plug, changed in small handles.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.SpaceCoord
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatPotential
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleRise

/-!
# One function for the one-form and the time

Near the zeros of a Heegaard plug the one-form is the sum of a differential and the one-form of the
linear zero, and the time of the plug is a smooth function. Both increase along the field. We change
both functions near the zeros, so that in small handles they are multiples of a given function `h`
that increases along the handle.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_handle_functions`: the new functions.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

/-- Space in the coordinates of a flat ball: the plane is turned by the angle `α`, and all lengths
are multiplied by `l`. -/
private theorem exists_flatEquiv {l : ℝ} (hl : 0 < l) (α : ℝ) :
    ∃ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ,
      (∀ p, L (spacePoint p) = (l * exp (α * I) * p.1, l * p.2)) ∧ (∀ p, ‖L p‖ ≤ l * ‖p‖) ∧
      (∀ p, L !₂[p 0, p 1, -2 * p 2] = ((L p).1, -2 * (L p).2)) ∧
      ∀ p y, (L p).2 * (conj (L p).1 * (L y).1).im = l ^ 3 * (p 2 * (p 0 * y 1 - p 1 * y 0)) := by
  have hu : (l * exp (α * I) : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hl.ne') (exp_ne_zero _)
  set L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := FarFloer.Contact.spaceCoord.trans
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 _ hu)).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 l hl.ne')))
  have h (p) : L p = (l * exp (α * I) * (⟨p 0, p 1⟩ : ℂ), l * p 2) := rfl
  have hl2 : ‖(l * exp (α * I) : ℂ)‖ = l := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hl.le]
  refine ⟨L, fun p => rfl, fun p => ?_, fun p => ?_, fun p y => ?_⟩
  · have h1 : ‖p‖ ^ 2 = ‖(⟨p 0, p 1⟩ : ℂ)‖ ^ 2 + p 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, normSq_mk]
      simp [sq]
    rw [h, Prod.norm_mk, norm_mul, hl2, norm_mul, Real.norm_of_nonneg hl.le]
    refine max_le (mul_le_mul_of_nonneg_left ?_ hl.le) (mul_le_mul_of_nonneg_left ?_ hl.le)
    · exact le_of_sq_le_sq (by linarith [sq_nonneg (p 2)]) (norm_nonneg p)
    · refine abs_le_of_sq_le_sq ?_ (norm_nonneg p)
      linarith [sq_nonneg ‖(⟨p 0, p 1⟩ : ℂ)‖]
  · rw [h, h]
    exact Prod.ext rfl (mul_left_comm _ _ _)
  · have h1 : conj (l * exp (α * I) * (⟨p 0, p 1⟩ : ℂ)) * (l * exp (α * I) * (⟨y 0, y 1⟩ : ℂ)) =
        (l ^ 2 : ℝ) * (conj (⟨p 0, p 1⟩ : ℂ) * ⟨y 0, y 1⟩) := by
      rw [map_mul, mul_mul_mul_comm, conj_mul', hl2, ofReal_pow]
    rw [h, h, h1, im_ofReal_mul, mul_im]
    simp
    ring

/-- A function that increases along the field near its zeros is changed, so that in small handles it
becomes a multiple of `h`. -/
private theorem exists_handle_function [T2Space M] {F : ExactField o} {J : Type*} [Finite J]
    {σ : J → ℝ} (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {ρ : ℝ} (hρ : 0 < ρ)
    {f : J → OpenPartialHomeomorph (ℂ × ℝ) M} (hf : ∀ j, F.IsFlatZero (σ j) ρ (f j))
    (hd : Pairwise fun i j => Disjoint (f i).target (f j).target) {A : Set M}
    (hA : ∀ j, A ∈ 𝓝 (f j 0)) {θ : M → ℝ} {τ : J → ℂ × ℝ → ℝ}
    (hτ : ∀ j, ContDiffOn ℝ ∞ (τ j) (f j).source)
    (hθ0 : ∀ j, ∀ p ∈ (f j).source, p ≠ 0 → 0 < θ (f j p))
    (hθ : ∀ j, ∀ p ∈ (f j).source,
      θ (f j p) = σ j / (2 * ρ) * fderiv ℝ (τ j) p (p.1, -2 * p.2))
    {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ ∞ h) (hh0 : h 0 = 0)
    (hh1 : ∀ p, |h p| ≤ 1)
    (hh2 : ∀ p : EuclideanSpace ℝ (Fin 3), p ≠ 0 → 0 < fderiv ℝ h p !₂[p 0, p 1, -2 * p 2]) :
    ∃ K > 0, ∃ r > 0, ∀ (B : ℝ) (l : J → ℝ) (L : J → EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ),
      (∀ j, 0 < l j ∧ l j * B ≤ r) → (∀ j p, ‖L j p‖ ≤ l j * ‖p‖) →
      (∀ j p, L j !₂[p 0, p 1, -2 * p 2] = ((L j p).1, -2 * (L j p).2)) →
      ∃ u : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ x ∉ A, u x = 0) ∧ (∀ j, u (f j 0) = 0) ∧
        (∀ x, 0 < θ x → 0 < θ x + F.dirDeriv u x (F.field x)) ∧
        ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, L j p ∈ (f j).source ∧ ∀ y,
          fderiv ℝ (τ j) (L j p) (L j y) + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (f j (L j p))
            (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) (L j p) (L j y))) = σ j * (K * fderiv ℝ h p y) := by
  have hσ2 (j) : 0 < σ j * σ j := by rcases hσ j with h | h <;> rw [h] <;> norm_num
  obtain ⟨K, hK, r, hr, H⟩ := F.exists_eq_add_near_zeros hσ hρ hf hd hA hτ (fun j p hp hp0 => by
    have h3 := hθ0 j p hp hp0
    rw [hθ j p hp, div_mul_eq_mul_div] at h3
    exact (div_pos_iff_of_pos_right (by positivity)).1 h3) hθ
  refine ⟨K, hK, r, hr.1, fun B l L hl hL hL2 => ?_⟩
  have h3 (j) (q : ℂ × ℝ) (v : ℂ × ℝ) : fderiv ℝ (fun q => h ((L j).symm q)) q v =
      fderiv ℝ h ((L j).symm q) ((L j).symm v) :=
    congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A v) ((L j).symm.comp_right_fderiv (f := h) (x := q))
  obtain ⟨u, hu, huA, hu0, hu1⟩ := H (fun j q => h ((L j).symm q))
    (fun j => hh.comp (L j).symm.contDiff) (fun j q => hh1 _) fun j q hq => by
      have h4 := hL2 j ((L j).symm q)
      rw [(L j).apply_symm_apply] at h4
      rw [h3, ← h4, (L j).symm_apply_apply]
      exact hh2 _ fun h5 => hq ((L j).symm.map_eq_zero_iff.1 h5)
  refine ⟨u, hu, huA, fun j => ?_, hu0, fun j p hp => ?_⟩
  · have h4 := hu1 j 0 (mem_closedBall_self hr.1.le)
    rw [map_zero, hh0, mul_zero] at h4
    linarith
  · have hp1 : L j p ∈ ball 0 r := by
      rw [mem_ball_zero_iff] at hp ⊢
      exact (hL j p).trans_lt ((mul_lt_mul_of_pos_left hp (hl j).1).trans_le (hl j).2)
    have hp2 := (hf j).closedBall_subset
      (ball_subset_closedBall (ball_subset_ball hr.2.le hp1))
    refine ⟨hp2, fun y => ?_⟩
    have h4 : u ∘ f j =ᶠ[𝓝 (L j p)] fun q => τ j 0 + σ j * K * h ((L j).symm q) - τ j q := by
      filter_upwards [isOpen_ball.mem_nhds hp1] with q hq
      exact eq_sub_of_add_eq' (hu1 j q (ball_subset_closedBall hq))
    have h5 := (mfderiv_comp (L j p) (hu.mdifferentiableAt (by simp))
      ((hf j).isSmoothChart.mdifferentiable.mdifferentiableAt hp2)).symm
    have h6 : DifferentiableAt ℝ (fun q => h ((L j).symm q)) (L j p) :=
      (hh.comp (L j).symm.contDiff).differentiable (by simp) _
    have h7 : DifferentiableAt ℝ (τ j) (L j p) :=
      ((hτ j).contDiffAt ((f j).open_source.mem_nhds hp2)).differentiableAt (by simp)
    have h8 := ((h6.hasFDerivAt.const_mul (σ j * K)).const_add (τ j 0)).sub h7.hasFDerivAt
    have h9 := congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A (L j y))
      (h5.trans ((mfderiv_eq_fderiv.trans h4.fderiv_eq).trans h8.fderiv))
    refine (congrArg (fderiv ℝ (τ j) (L j p) (L j y) + ·) h9).trans ?_
    change _ + (σ j * K * fderiv ℝ (fun q => h ((L j).symm q)) (L j p) (L j y) -
      fderiv ℝ (τ j) (L j p) (L j y)) = _
    rw [h3, (L j).symm_apply_apply, (L j).symm_apply_apply]
    ring

/-- The one-form and the time of the plug are changed by differentials, so that they are multiples
of `dh` in the handles, up to the one-form of the linear zero. -/
theorem PlugField.exists_handle_functions [T2Space M] {F₀ : PlugField o ι a b c thin T L}
    (hD : IsPlugDiagram a b c T) (hF₀ : F₀.HasTime) (hd : ∀ x, F₀.field x ≠ 0 → 0 < F₀.density x)
    (hd' : Pairwise fun i j => Disjoint (Sum.elim F₀.lower F₀.upper i).target
      (Sum.elim F₀.lower F₀.upper j).target) {A : Set M}
    (hA : ∀ j, A ∈ 𝓝 (Sum.elim F₀.lower F₀.upper j 0)) {H : Handle w d}
    {h e : EuclideanSpace ℝ (Fin 3) → ℝ} {l C₀ r C : ℝ} (hH : H.IsRise l C₀ h e r C) (B : ℝ) :
    ∃ K > 0, ∃ K' > 0, ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ (thin' : Set (S × ℝ))
      (F : PlugField o ι a b c thin' T L) (A' : Set M) (P : Fin g ⊕ Fin g → ℂ → S)
      (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ : ℝ) (N : AlignedField F A' H P ν ε δ μ B),
      N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper) →
      ∃ u v : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v ∧
        (∀ x ∉ A, u x = 0) ∧
        (∀ j, u (Sum.elim F₀.lower F₀.upper j 0) = 0 ∧ v (Sum.elim F₀.lower F₀.upper j 0) = 0) ∧
        (∀ x, F₀.field x ≠ 0 → 0 < F₀.density x + F₀.dirDeriv u x (F₀.field x) ∧
          (F₀.winding x ≠ 0 → 0 < F₀.timeSpeed F₀.toExactField x +
            F₀.dirDeriv v x (F₀.field x))) ∧
        ∀ j, ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, ∀ y : EuclideanSpace ℝ (Fin 3),
          let x := N.handle j p
          let y' : TangentSpace (𝓡 3) x := mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y
          F₀.form x (fun _ => y') + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x y') =
            zeroSign j * (K * fderiv ℝ h p y - μ ^ 2 * (p 2 * (p 0 * y 1 - p 1 * y 0) / 2)) ∧
          T / (2 * π) * ((show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F₀.winding x y') / F₀.winding x).im +
            (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x y') = zeroSign j * (K' * fderiv ℝ h p y) := by
  set f := Sum.elim F₀.lower F₀.upper
  have hσ (j : Fin g ⊕ Fin g) : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by
    cases j <;> simp [zeroSign]
  have hf (j) : F₀.IsFlatZero (zeroSign j) F₀.scale (f j) := by
    rcases j with i | i
    exacts [F₀.isFlatZero_lower i, F₀.isFlatZero_upper i]
  have hf0 (j) (p) (hp : p ∈ (f j).source) (hp0 : p ≠ 0) : F₀.field (f j p) ≠ 0 :=
    (hf j).field_ne_zero (by cases j <;> simp [zeroSign]) hp hp0
  choose ψ hψ hψ1 using fun j => (hf j).exists_potential
  choose τ hτ hτ0 hτ1 using F₀.exists_time hD hF₀
  -- the field in the flat balls
  have hψ2 (j) (p) (hp : p ∈ (f j).source) : F₀.density (f j p) =
      zeroSign j / (2 * F₀.scale) * fderiv ℝ (ψ j) p (p.1, -2 * p.2) := by
    have h1 (s : ℝ) : (conj p.1 * (s • ((p.1, -2 * p.2) : ℂ × ℝ)).1).im = 0 := by
      rw [Prod.smul_fst, mul_smul_comm, smul_im, conj_mul', ← ofReal_pow, ofReal_im, smul_zero]
    rw [ExactField.density, (hf j).mfderiv_field F₀.scale_pos.ne' hp, hψ1 j p hp, h1, mul_zero,
      mul_zero, sub_zero, map_smul, smul_eq_mul]
  have hτ2 (j) (p) (hp : p ∈ (f j).source) : F₀.timeSpeed F₀.toExactField (f j p) =
      zeroSign j / (2 * F₀.scale) * fderiv ℝ (τ j) p (p.1, -2 * p.2) := by
    rw [timeSpeed, (hf j).mfderiv_field F₀.scale_pos.ne' hp, (hτ1 j p hp).2.1, map_smul,
      smul_eq_mul]
  have hτ3 (j) (p) (hp : p ∈ (f j).source) (hp0 : p ≠ 0) :
      0 < F₀.timeSpeed F₀.toExactField (f j p) :=
    hF₀ _ (hf0 j p hp hp0) ((hτ1 j p hp).1 ▸ exp_ne_zero _)
  obtain ⟨K, hK, r₁, hr₁, H₁⟩ := exists_handle_function hσ F₀.scale_pos hf hd' hA hψ
    (fun j p hp hp0 => hd _ (hf0 j p hp hp0)) hψ2 hH.contDiff_rise hH.rise_zero hH.abs_rise_le
    fun p hp => (hH.rise_pos p hp).2
  obtain ⟨K', hK', r₂, hr₂, H₂⟩ := exists_handle_function hσ F₀.scale_pos hf hd' hA hτ hτ3 hτ2
    hH.contDiff_rise hH.rise_zero hH.abs_rise_le fun p hp => (hH.rise_pos p hp).2
  have h1 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ ^ 2 * |B| ^ 3 ≤ F₀.scale ^ 2 * min r₁ r₂ ^ 3 := by
    have h2 : Continuous fun μ : ℝ => μ ^ 2 * |B| ^ 3 := by fun_prop
    refine nhdsWithin_le_nhds ((h2.tendsto' 0 0 (by simp)).eventually_le_const ?_)
    have := F₀.scale_pos
    positivity
  refine ⟨K, hK, K', hK', h1.mono fun μ hμ thin' F A' P ν ε δ N hN => ?_⟩
  choose l α hl hlμ hN using hN
  choose L hL hL1 hL2 hL3 using fun j => exists_flatEquiv (hl j) (α j)
  have hlB (j) : l j * B ≤ min r₁ r₂ := by
    by_contra! h2
    have h3 := pow_lt_pow_left₀ h2 (by positivity) three_ne_zero
    have h4 : (l j * B) ^ 3 ≤ l j ^ 3 * |B| ^ 3 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ ((show 0 < min r₁ r₂ by positivity).trans h2).le ?_ 3
      exact mul_le_mul_of_nonneg_left (le_abs_self B) (hl j).le
    have h5 := mul_lt_mul_of_pos_left (h3.trans_le h4) (pow_pos F₀.scale_pos 2)
    rw [← mul_assoc, hlμ] at h5
    exact hμ.not_gt h5
  obtain ⟨u, hu, huA, hu0, hu1, hu2⟩ := H₁ B l L
    (fun j => ⟨hl j, (hlB j).trans (min_le_left _ _)⟩) hL1 hL2
  obtain ⟨v, hv, -, hv0, hv1, hv2⟩ := H₂ B l L
    (fun j => ⟨hl j, (hlB j).trans (min_le_right _ _)⟩) hL1 hL2
  refine ⟨u, v, hu, hv, huA, fun j => ⟨hu0 j, hv0 j⟩, fun x hx => ⟨hu1 x (hd x hx), fun hW =>
    hv1 x (hF₀ x hx hW)⟩, fun j p hp y => ?_⟩
  -- the coordinates of the handle
  have h2 : N.handle j =ᶠ[𝓝 p] f j ∘ L j := by
    filter_upwards [isOpen_ball.mem_nhds hp] with p hp
    obtain ⟨q, rfl⟩ : ∃ q, spacePoint q = p :=
      ⟨_, FarFloer.Contact.spaceCoord.symm_apply_apply p⟩
    rw [(hN j q hp).2, Function.comp_apply, hL]
  obtain ⟨h3, h4⟩ := hu2 j p hp
  have h5 : (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) (L j p) (L j y) := by
    have h5 := (h2.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)).trans (mfderiv_comp p
      ((hf j).isSmoothChart.mdifferentiable.mdifferentiableAt h3) (L j).mdifferentiableAt)
    rw [(L j).mfderiv_eq] at h5
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A y) h5
  intro x y'
  constructor
  · refine (congrArg₂ (fun (x : M) (z : EuclideanSpace ℝ (Fin 3)) => F₀.form x (fun _ => z) +
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x z)) h2.eq_of_nhds h5).trans ?_
    have h6 := hψ1 j (L j p) h3 (L j y)
    rw [hL3] at h6
    refine (congrArg₂ (· + ·) h6 (eq_sub_of_add_eq' (h4 y))).trans ?_
    linear_combination -zeroSign j / 2 * (p 2 * (p 0 * y 1 - p 1 * y 0)) * hlμ j
  · refine (congrArg₂ (fun (x : M) (z : EuclideanSpace ℝ (Fin 3)) => T / (2 * π) *
      ((show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F₀.winding x z) / F₀.winding x).im +
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x z)) h2.eq_of_nhds h5).trans ?_
    exact (congrArg₂ (· + ·) ((hτ1 j (L j p) h3).2.1 (L j y)) rfl).trans ((hv2 j p hp).2 y)

end SeibergWitten.HeegaardPlug
