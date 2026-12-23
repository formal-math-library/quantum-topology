/-
One-forms relative to the surface of a disc near the edges of the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedPositive
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLines

/-!
# Joined one-forms near the edges of the pages

Behind the pages there is a one-form that vanishes on the surface of a holomorphic disc near the
curves of the diagram, and does not move elsewhere. At the edges of the pages its derivative grows
with the distance from the surface.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsJoinedForm.sq_le_apply`: the growth of the derivative.
-/

open Complex Filter HeegaardFloer Manifold Set Topology
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

/-- The one-forms are cut off where the distances from the curve and from the edge are similar. -/
private theorem sq_sub_le {x y r : ℝ} (hx : 4 * |x| ≤ r) :
    (y - x) ^ 2 ≤ 4 * (y - Real.smoothTransition (2 - (y / r) ^ 2) * x) ^ 2 := by
  rcases le_or_gt |y| r with h1 | h1
  · rw [smoothTransition_eq_one h1, one_mul]
    linarith [sq_nonneg (y - x)]
  · set χ := Real.smoothTransition (2 - (y / r) ^ 2)
    have h2 : |χ * x| ≤ |x| := by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)
    have h3 := abs_sub y x
    have h4 := abs_sub_abs_le_abs_sub y (χ * x)
    have h5 := pow_le_pow_left₀ (abs_nonneg _)
      (show |y - x| ≤ 2 * |y - χ * x| by linarith [abs_nonneg y]) 2
    rw [mul_pow, sq_abs, sq_abs] at h5
    linarith

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {r δ₁ ℓ₁ κ K C : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ}
  {h : M → ℝ} {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {η ℓ ℓ' : ℝ}

private theorem zeroSign_eq_or (j : Fin g ⊕ Fin g) : zeroSign j = 1 ∨ zeroSign j = -1 := by
  cases j <;> simp [zeroSign]

/-- On the lines through the pages the derivative of a static one-form is the growth of the
barrier. -/
private theorem IsBarrier.mul_le_apply (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hμ : 0 < μ)
    (hK : 0 < K) {j : Fin g ⊕ Fin g} {z : ℂ} {t : ℝ} (hz : |z.im| < δ₁) (ht : t ∈ Ioo (-ℓ₁) 0)
    (hn : N.IsLineMap (-zeroSign j) (ν j (z, 0)) (N.pageLine j) (z, t))
    (hx : N.pageLine j (z, t) ∈ N.back r ℓ₁ φ) {θ : PathForm M} {s : ℝ}
    (h1 : θ.1 s (N.pageLine j (z, t)) = (2 * K)⁻¹ • N.gradient h (N.pageLine j (z, t)))
    (h2 : θ.2 s (N.pageLine j (z, t)) = N.field (N.pageLine j (z, t))) (v : ℂ) :
    deriv (m j) t * e z.im ≤ 4 * K * θ.apply N.isFrame (s, N.pageLine j (z, t))
      (0, N.pageVector j (z, t) (v, 1))
      (zeroSign j, N.pageVector j (z, t) (quarterTurn (ν j (z, 0)) v, 0)) := by
  have hτ : -zeroSign j = 1 ∨ -zeroSign j = -1 := by
    rcases zeroSign_eq_or j with h | h <;> simp [h]
  have hσσ : zeroSign j * zeroSign j = 1 := by
    rcases zeroSign_eq_or j with h | h <;> simp [h]
  -- the growth of the barrier along the field
  have h3 : N.gradient h (N.pageLine j (z, t)) ⬝ᵥ N.field (N.pageLine j (z, t)) =
      deriv (m j) t * e z.im := by
    have h3 : h ∘ N.pageLine j =ᶠ[𝓝 (z, t)] fun p => -zeroSign j * m j p.2 * e p.1.im := by
      filter_upwards [(isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|) (by fun_prop)
        continuous_const).mem_nhds hz, (isOpen_Ioo.preimage continuous_snd).mem_nhds ht]
        with p hz ht
      exact hb.function_page j p.1 hz p.2 ⟨ht.1.le, ht.2.le.trans (by positivity)⟩
    have h4 : HasFDerivAt (fun p : ℂ × ℝ => -zeroSign j * m j p.2 * e p.1.im)
        ((-zeroSign j * m j t) • (deriv e z.im • (imCLM.comp (.fst ℝ ℂ ℝ))) +
          e z.im • (-zeroSign j • (deriv (m j) t • .snd ℝ ℂ ℝ))) (z, t) := by
      have h4 := ((hb.contDiff_factor j).differentiable (by simp) t).hasDerivAt
      have h5 := (hb.contDiff_square.differentiable (by simp) z.im).hasDerivAt
      exact ((h4.comp_hasFDerivAt (f := Prod.snd) (z, t) hasFDerivAt_snd).const_mul _).mul
        (h5.comp_hasFDerivAt (f := fun p : ℂ × ℝ => p.1.im) (z, t)
          (imCLM.comp (.fst ℝ ℂ ℝ)).hasFDerivAt)
    refine ((hn.gradient_eq (hb.contMDiff.mdifferentiableAt (by simp))
      (a := -zeroSign j * m j t * deriv e z.im) (b := -zeroSign j * deriv (m j) t * e z.im)
      (fun v => ?_) hτ).1).trans ?_
    · rw [h3.fderiv_eq, h4.fderiv]
      simp
      ring
    · linear_combination deriv (m j) t * e z.im * hσσ
  obtain ⟨K', hK1, hK2⟩ := hn.exists_coord_eq hn.im_pos
  have h4 := hn.dotProduct_coord hτ hn.im_pos (v, 1)
  have h5 : θ.apply N.isFrame (s, N.pageLine j (z, t)) (0, N.pageVector j (z, t) (v, 1))
      (zeroSign j, N.pageVector j (z, t) (quarterTurn (ν j (z, 0)) v, 0)) =
      0 * _ - zeroSign j * (θ.1 s (N.pageLine j (z, t)) ⬝ᵥ
        N.coord (N.pageLine j (z, t)) (N.pageVector j (z, t) (v, 1))) +
        θ.2 s (N.pageLine j (z, t)) ⬝ᵥ
          (N.coord (N.pageLine j (z, t)) (N.pageVector j (z, t) (v, 1)) ⨯₃
            N.coord (N.pageLine j (z, t))
              (N.pageVector j (z, t) (quarterTurn (ν j (z, 0)) v, 0))) := rfl
  have h6 : N.coord (N.pageLine j (z, t)) (N.pageVector j (z, t) (v, 1)) = _ := hK1 (v, 1)
  have h7 : N.coord (N.pageLine j (z, t))
    (N.pageVector j (z, t) (quarterTurn (ν j (z, 0)) v, 0)) = _ := hK1 _
  have h8 := hn.dotProduct_self
  have h9 := hb.isPositiveAt _ hx
  rw [h5, h6, h7, h1, h2, ← h3]
  rw [hK1] at h4
  set u := N.field (N.pageLine j (z, t))
  set b := N.gradient h (N.pageLine j (z, t))
  obtain ⟨h10, h11, h12⟩ := hK2 v (quarterTurn (ν j (z, 0)) v)
  have h13 := (hK2 (quarterTurn (ν j (z, 0)) v) 0).1
  have h14 := mul_sq_le_of_growth hK h9 h8 (u - zeroSign j • K' v)
  have h15 : K' v ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans h10
  simp only [mul_one, mul_zero, zero_smul, add_zero, add_dotProduct, dotProduct_add,
    dotProduct_smul, smul_dotProduct, sub_dotProduct, dotProduct_sub, h8, h10, h15, smul_eq_mul,
    turnSq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h12, dot_self_cross]
    at h4 h14 ⊢
  linear_combination h14 + 4 * K * h4 +
    4 * K * (K' v ⬝ᵥ K' v - 1 - (2 * K)⁻¹ * b ⬝ᵥ u) * hσσ

/-- The factor of a barrier grows at the edges of the pages. -/
private theorem IsBarrier.le_mul_deriv (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β)
    (j : Fin g ⊕ Fin g) {t : ℝ} (ht : t ∈ Ioo (-μ) 0) : 4 / 25 ≤ μ * deriv (m j) t := by
  have hμ : 0 < μ := by linarith [ht.1, ht.2]
  have h1 : m j =ᶠ[𝓝 t] fun t => 4 * μ / (4 * μ - t) := by
    filter_upwards [Iio_mem_nhds ht.2] with t ht using hb.factor_eq j t (le_of_lt ht)
  have h2 : 0 < 4 * μ - t := by linarith [ht.2]
  have h3 : HasDerivAt (fun t => 4 * μ / (4 * μ - t))
      ((0 * (4 * μ - t) - 4 * μ * -1) / (4 * μ - t) ^ 2) t :=
    (hasDerivAt_const t (4 * μ)).div ((hasDerivAt_id t).const_sub (4 * μ)) h2.ne'
  rw [h1.deriv_eq, h3.deriv, ← mul_div_assoc, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [ht.1, ht.2]

/-- The function `e` of the distance from the edge is not small away from it. -/
theorem IsBarrier.sq_le_mul_square (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hκ : 0 < κ)
    {y : ℝ} (hy : |y| < δ₁) : 0 ≤ e y ∧ y ^ 2 ≤ (1 + δ₁ ^ 2 / κ) * e y := by
  have h1 : 0 ≤ δ₁ ^ 2 / κ := by positivity
  obtain h2 | h2 := le_total (y ^ 2) κ
  · rw [hb.square_eq y h2]
    exact ⟨sq_nonneg y, by nlinarith [sq_nonneg y]⟩
  · have h3 := hb.le_square y h2
    have h4 : y ^ 2 ≤ δ₁ ^ 2 := sq_le_sq.2 (hy.le.trans (le_abs_self δ₁))
    have h5 : δ₁ ^ 2 = δ₁ ^ 2 / κ * κ := (div_mul_cancel₀ _ hκ.ne').symm
    have h6 := mul_le_mul_of_nonneg_left h3 h1
    exact ⟨hκ.le.trans h3, by linarith⟩

variable {δ₀ : ℝ} (hδ₁ : δ₁ ≤ δ₀)
  (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))

include hδ₁ hP

variable {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {κ₀ ℓ₀ B₀ : ℝ} {C₀ : ℕ → ℝ}

variable {φ' : ℝ → M → ℝ} {α : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Near the curves the derivative of a joined one-form grows. -/
private theorem IsJoinedForm.mul_sq_le_apply
    (hJ : N.IsJoinedForm (N.back r ℓ' φ) B₀ η ℓ K m h β f φ' α)
    (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hμ : 0 < μ) (hK : 0 < K) (hη : 0 < η)
    (hD : ∀ j, N.collar η (4 * ℓ) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j))
    (hR : ∀ j, ContDiffOn ℝ ∞ (N.relativeForm B₀ η K (m j) j (f j))
      (univ ×ˢ N.collar η (4 * ℓ) j))
    (hS : N.IsSteep B₀ η ℓ K m f) (hd : 0 < d) (hδ₀ : δ ≤ δ₀)
    (hf : ∀ j, IsEdge (zeroSign j) κ₀ ℓ₀ C₀ (ν j) (f j)) (hℓ₀ : μ + ℓ < ℓ₀) (hμℓ : μ < ℓ)
    {j : Fin g ⊕ Fin g} {s t : ℝ} (ht : t ∈ Ioo (-μ) 0)
    (hξ : 8 * |((N.guide j (f j)).curve (s, t)).im| ≤ η * N.height j 0) {z : ℂ} (hz : |z.im| < δ₁)
    (h3 : |z.im| < η * N.height j 0) (v : ℂ) :
    deriv (m j) t * (z.im - Real.smoothTransition (2 - (z.im / (η * N.height j 0 / 2)) ^ 2) *
      ((N.guide j (f j)).curve (s, t)).im) ^ 2 ≤ 64 * K *
      (PathForm.ofOneForm N.frame φ' α).apply N.isFrame (s, N.pageLine j (z, t))
        (0, N.pageVector j (z, t) (v, 1))
        (zeroSign j, N.pageVector j (z, t) (quarterTurn (ν j (z, 0)) v, 0)) := by
  have hℓδ : 4 * ℓ ≤ min δ ℓ₁ := N.le_of_collar_subset hμ hd hη (by linarith) (hD j)
  have h1 := hℓδ.trans (min_le_left _ _)
  have h2 := hℓδ.trans (min_le_right _ _)
  have hm := hb.le_mul_deriv j ht
  set ξ := (N.guide j (f j)).curve (s, t)
  have hht : collarHeight μ (N.height j) t = N.height j 0 := collarHeight_of_nonpos hμ ht.2.le
  have hD1 : μ < N.delay j := by nlinarith [N.lt_delay j]
  have hp : (z, t) ∈ N.collar η ℓ j :=
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by rwa [hht]⟩
  have hξδ : |ξ.im| < δ₀ := by
    have h4 := mul_pos hη (N.collarHeight_pos hμ j t)
    have h5 := (hD j (a := (ξ, t)) ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by
      rw [hht] at h4 ⊢
      linarith [abs_nonneg ξ.im]⟩).2
    exact (h5.trans_le (mul_exp_max_le (by linarith) hμ t)).trans_le hδ₀
  obtain ⟨k, h4, -, ε', hε', h5⟩ := hS j s (z, t) hp (by dsimp only; linarith [ht.2])
  have h6 := h5 0 (by norm_num) (v, 1)
  have h7 : (N.guide j (f j)).field η μ (N.height j) (s, z, t) = (0, 1) :=
    if_pos (by dsimp only; linarith [ht.2])
  have h8 : N.turn j (z, t) = ν j (z, 0) := by
    refine (if_pos (by dsimp only; linarith [ht.2])).trans ((hP j).2.eq_of_le
      (hP j).1.injective_mfderiv (hz.trans_le hδ₁) ?_)
    exact (div_nonpos_of_nonpos_of_nonneg ht.2.le hμ.le).trans (by norm_num)
  have h9 : fieldTurn (zeroSign j) (ν j (z, 0)) (0, 1) (v, 1) =
      (zeroSign j, quarterTurn (ν j (z, 0)) v, 0) := by
    simp [fieldTurn, quarterTurn]
  simp only [h7, h8, h9, zero_mul, add_zero] at h6
  obtain ⟨h10, -⟩ := relativeForm_eq (B₀ := B₀) (K := K) (η := η) (m := m) hP N hμ (hf j) (s := s)
    ⟨by linarith [ht.1], ht.2.le⟩ hξδ z
  have hzδ : |z.im| < δ := by
    have h4 := (hD j ⟨⟨by linarith [ht.1], hp.1.2⟩, hp.2⟩).2
    exact h4.trans_le (mul_exp_max_le (by linarith) hμ t)
  have h11 : ∀ᶠ q in 𝓝 (s, z, t),
      φ' q.1 (N.pageLine j q.2) = (N.relativeForm B₀ η K (m j) j (f j) q).2 ∧ ∀ u : ℂ × ℝ,
        α q.1 (N.pageLine j q.2) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.pageLine j) q.2 u) =
          ((N.relativeForm B₀ η K (m j) j (f j) q).1.1 - q.2.1.im) * u.1.re +
            (N.relativeForm B₀ η K (m j) j (f j) q).1.2 * u.2 := by
    have h11 : ∀ᶠ p in 𝓝 (z, t), N.pageLine j =ᶠ[𝓝 p] N.line j :=
      eventually_eventually_nhds.2 (N.eventually_pageLine_eq j hzδ
        ⟨by dsimp only; linarith [ht.1], by dsimp only; linarith [ht.2]⟩)
    have h12 : ∀ᶠ p : ℂ × ℝ in 𝓝 (z, t), p.2 < N.delay j - μ :=
      continuous_snd.continuousAt.eventually_lt continuousAt_const (by dsimp only; linarith [ht.2])
    filter_upwards [(continuous_snd.continuousAt (x := (s, z, t))).eventually
      (h11.and (h12.and ((N.isOpen_collar η ℓ j).mem_nhds hp)))] with q hq
    obtain ⟨h13, h14, h15⟩ := hq
    have h16 := hJ.line j q.1 q.2 h15 h14
    have h17 : N.pageLine j q.2 = N.line j q.2 := h13.self_of_nhds
    let D (n : ℂ × ℝ → M) : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n q.2
    have h18 : D (N.pageLine j) = D (N.line j) := h13.mfderiv_eq
    refine ⟨h17 ▸ h16.1, fun u => ?_⟩
    change α q.1 (N.pageLine j q.2) (fun _ => D (N.pageLine j) u) = _
    rw [h17, h18]
    exact h16.2 u
  have h12 := apply_ofOneForm hJ.smooth_function hJ.smooth_form (n := N.pageLine j) (p := (z, t))
    (s := s) (f := N.relativeForm B₀ η K (m j) j (f j)) (((hR j).contDiffAt ((isOpen_univ.prod
      (N.isOpen_collar _ _ j)).mem_nhds ⟨mem_univ s, ⟨by linarith [ht.1], hp.1.2⟩,
        hp.2⟩)).differentiableAt (by simp)) h11 (hb.mfderiv_pageLine hδ₁ hP hz
          ⟨by dsimp only; linarith [ht.1], by dsimp only; linarith [ht.2]⟩).1 (0, (v, 1))
    (zeroSign j, (quarterTurn (ν j (z, 0)) v, 0))
  replace h12 := h6.trans_eq h12.symm
  set X := (PathForm.ofOneForm N.frame φ' α).apply N.isFrame (s, N.pageLine j (z, t))
    (0, N.pageVector j (z, t) (v, 1))
    (zeroSign j, N.pageVector j (z, t) (quarterTurn (ν j (z, 0)) v, 0))
  replace h12 : k * (zeroSign j ^ 2 + ε' * ‖((v, 1) : ℂ × ℝ)‖ ^ 2) ≤ X := h12
  dsimp only at h4
  rw [h10, deriv_div_const] at h4
  have hσ : zeroSign j ^ 2 = 1 := by rcases zeroSign_eq_or j with h | h <;> simp [h]
  have h14 : 0 ≤ deriv (m j) t := by
    refine nonneg_of_mul_nonneg_right (a := μ) ?_ hμ
    linarith
  have h15 : 0 ≤ k := le_trans (by positivity) h4
  have h16 : k ≤ X := by
    refine le_trans ?_ h12
    rw [hσ]
    exact le_mul_of_one_le_right h15 (le_add_of_nonneg_right (by positivity))
  have h17 := h4.trans h16
  rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)] at h17
  linarith

/-- **Near the edges of the pages** the derivative of a joined one-form grows with the distance from
the surface. -/
theorem IsJoinedForm.sq_le_apply (hJ : N.IsJoinedForm (N.back r ℓ' φ) B₀ η ℓ K m h β f φ' α)
    (hb : N.IsBarrier r δ₁ ℓ₁ φ κ K C e m h β) (hμ : 0 < μ) (hK : 0 < K) (hη : 0 < η)
    (hℓ : ℓ' < ℓ) (hεℓ : ε + 2 * ℓ < 1 / 2)
    (hD : ∀ j, N.collar η (4 * ℓ) j ⊆ lineDomain δ μ (-min δ ℓ₁) (N.delay j))
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q)
    (hh : ∀ j, ∀ z : ℂ, |z.im| < δ₁ → F.height (P j z) = 0)
    (hR : ∀ j, ContDiffOn ℝ ∞ (N.relativeForm B₀ η K (m j) j (f j))
      (univ ×ˢ N.collar η (4 * ℓ) j))
    (hS : N.IsSteep B₀ η ℓ K m f) (hd : 0 < d) (hB : H.radius 0 < B) (hδ₀ : δ ≤ δ₀)
    (hf : ∀ j, IsEdge (zeroSign j) κ₀ ℓ₀ C₀ (ν j) (f j)) (hℓ₀ : μ + ℓ < ℓ₀) (hμℓ : μ ≤ ℓ')
    (hκ : 0 < κ) (hηκ : ∀ j, (η * N.height j 0) ^ 2 ≤ κ)
    (hξ : ∀ j s, ∀ t ∈ Ioo (-μ) 0, 8 * |((N.guide j (f j)).curve (s, t)).im| ≤ η * N.height j 0)
    (j : Fin g ⊕ Fin g) (s t : ℝ) (ht : t ∈ Ioo (-μ) 0) (z v : ℂ) (hz : |z.im| < δ₁) :
    (z - (N.guide j (f j)).curve (s, t)).im ^ 2 ≤ 1600 * (1 + δ₁ ^ 2 / κ) * K * μ *
      (PathForm.ofOneForm N.frame φ' α).apply N.isFrame (s, N.pageLine j (z, t))
        (0, N.pageVector j (z, t) (v, 1))
        (zeroSign j, N.pageVector j (z, t) (quarterTurn (ν j (z, 0)) v, 0)) := by
  have hℓδ : 4 * ℓ ≤ min δ ℓ₁ := N.le_of_collar_subset hμ hd hη (by linarith) (hD j)
  have h1 := hℓδ.trans (min_le_left _ _)
  have h2 := hℓδ.trans (min_le_right _ _)
  have hξ' := hξ j s t ht
  have hm := hb.le_mul_deriv j ht
  have hδκ : 0 ≤ δ₁ ^ 2 / κ := by positivity
  set ξ := (N.guide j (f j)).curve (s, t)
  rcases lt_or_ge |z.im| (η * N.height j 0) with h3 | h3
  · have h4 := hJ.mul_sq_le_apply hδ₁ hP hb hμ hK hη hD hR hS hd hδ₀ hf hℓ₀ (by linarith) ht hξ' hz
      h3 v
    set X := (PathForm.ofOneForm N.frame φ' α).apply N.isFrame (s, N.pageLine j (z, t))
      (0, N.pageVector j (z, t) (v, 1))
      (zeroSign j, N.pageVector j (z, t) (quarterTurn (ν j (z, 0)) v, 0))
    have h5 := sq_sub_le (x := ξ.im) (y := z.im) (r := η * N.height j 0 / 2) (by linarith)
    set χ := Real.smoothTransition (2 - (z.im / (η * N.height j 0 / 2)) ^ 2)
    have h6 : (z - ξ).im ^ 2 ≤ 1600 * (K * μ * X) := by
      have := mul_le_mul_of_nonneg_right hm (sq_nonneg (z.im - χ * ξ.im))
      have := mul_le_mul_of_nonneg_left h4 hμ.le
      rw [sub_im]
      linarith
    linarith [mul_nonneg hδκ ((sq_nonneg (z - ξ).im).trans h6)]
  · have ht' : t ∈ Ioo (-ℓ') 0 := ⟨by linarith [ht.1], ht.2⟩
    have hn := hb.isLineMap_pageLine hδ₁ hP hμ (by linarith) (by linarith) hF hh hB (j := j) hz ht'
    obtain ⟨h4, h5⟩ := hb.pageLine_mem hμ (by linarith) (j := j) hz ht'
    obtain ⟨-, -, h6, h7⟩ := hJ.still s _ h4 (hb.line_ne_pageLine hμ hd hℓ hεℓ hD hℓδ
      (fun q hq hq' => (hF q hq hq').1) hηκ hz ht' h3)
    have h8 := hb.mul_le_apply hμ hK hz ⟨by linarith [ht.1], ht.2⟩ hn h5 h6 h7 v
    set X := (PathForm.ofOneForm N.frame φ' α).apply N.isFrame (s, N.pageLine j (z, t))
      (0, N.pageVector j (z, t) (v, 1))
      (zeroSign j, N.pageVector j (z, t) (quarterTurn (ν j (z, 0)) v, 0))
    obtain ⟨h9, h10⟩ := hb.sq_le_mul_square hκ hz
    have h11 : e z.im ≤ 25 * (K * μ * X) := by
      have := mul_le_mul_of_nonneg_right hm h9
      have := mul_le_mul_of_nonneg_left h8 hμ.le
      linarith
    have h12 : (z - ξ).im ^ 2 ≤ 2 * z.im ^ 2 := by
      rw [sub_im, ← sq_abs z.im, ← sq_abs]
      have h12 : |ξ.im| ≤ |z.im| / 8 := by linarith
      replace h12 := (abs_sub z.im ξ.im).trans (add_le_add_right h12 _)
      nlinarith [abs_nonneg (z.im - ξ.im), abs_nonneg z.im]
    have h13 : e z.im ≤ 800 * (K * μ * X) := by linarith
    have h14 := mul_le_mul_of_nonneg_left h13 (by linarith : 0 ≤ 1 + δ₁ ^ 2 / κ)
    linarith

end SeibergWitten.HeegaardPlug.AlignedField
