/-
Lines of a field through a small copy of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PushedFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitFrames

/-!
# Lines through a scaled handle

A chart carries a field of three-space into a manifold, where all lengths are multiplied by a small
number.  Coordinates along the lines of the manifold that continue those of the field give the
lengths that the chart carries.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsLineMap.hasSameLengths`: these lengths are equal.
-/

open Complex Filter Manifold Matrix Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The two directions across the lines are orthogonal to each other and to the field. -/
theorem ExactField.IsLineMap.exists_vector {o : Manifold.Orientation (𝓡 3) M} {H : ExactField o}
    {n : ℂ × ℝ → M} {p : ℂ × ℝ} {k : ℝ} (hk : 0 < k) (h : H.IsLineMap 1 (k ^ 2 * I) n p) :
    ∃ a : Fin 3 → ℝ, H.field (n p) ⬝ᵥ a = 0 ∧ a ⬝ᵥ a = k ^ 2 ∧
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p ((1 : ℂ), (0 : ℝ)) = H.vector a (n p) ∧
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p (I, (0 : ℝ)) =
        H.vector ((k ^ 2)⁻¹ • (H.field (n p) ⨯₃ a)) (n p) := by
  let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p
  let a := H.coord (n p) (D (1, 0))
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1
    ((H.leftMul_eq (n p) (0, D (1, 0))).symm.trans h.leftMul_apply)
  have h3 : H.field (n p) ⬝ᵥ a = 0 := neg_eq_zero.1 h1
  have h4 : D (1, 0) = H.vector a (n p) := (H.vector_coord _ _).symm
  have h5 : D (I, 0) = H.vector ((k ^ 2)⁻¹ • (H.field (n p) ⨯₃ a)) (n p) := by
    have h5 : ((I, 0) : ℂ × ℝ) = (k ^ 2)⁻¹ • (k ^ 2 * I, 0) := by
      ext <;> simp [hk.ne']
    have h6 : D (k ^ 2 * I, 0) = H.vector (H.field (n p) ⨯₃ a) (n p) := by
      refine h2.symm.trans (congrArg (fun b => H.vector b (n p)) ?_)
      exact (congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _)
    rw [h5, map_smul, h6, ← H.coord_symm_apply, ← H.coord_symm_apply, map_smul]
    rfl
  refine ⟨a, h3, ?_, h4, h5⟩
  have h6 := h.extDeriv_apply
  have h7 := (H.extDeriv_apply (n p) a ((k ^ 2)⁻¹ • (H.field (n p) ⨯₃ a))).symm.trans
    ((congrArg₂ (fun v w => extDeriv (𝓡 3) H.form (n p) ![v, w]) h4.symm h5.symm).trans h6)
  rw [map_smul, dotProduct_smul, dotProduct_cross_cross, h.dotProduct_self, h3, one_mul, zero_mul,
    sub_zero, smul_eq_mul, inv_mul_eq_one₀ (pow_pos hk 2).ne'] at h7
  exact h7.symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Lines through a scaled handle** have the lengths of the handle. -/
theorem ExactField.IsLineMap.hasSameLengths {H : ExactField (Manifold.Orientation.euclidean 3)}
    {m : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} {p : ℂ × ℝ} {k : ℝ} (hk : 0 < k)
    (h : H.IsLineMap 1 (k ^ 2 * I) m p)
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M} (hφ : IsSmoothChart (𝓡 3) (𝓡 3) φ)
    (hp : m p ∈ φ.source) {σ μ c : ℝ} (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) {n : ℂ × ℝ → M}
    (hn : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ n (p.1.re + σ * μ ^ 2 * p.1.im * I, c - μ * p.2))
    (hnφ : ∀ᶠ q in 𝓝 p, n (q.1.re + σ * μ ^ 2 * q.1.im * I, c - μ * q.2) = φ (m q))
    {ℓ : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hℓ : IsLineFrame (-σ) (μ ^ 2 * k ^ 2 * I) n ℓ
      (p.1.re + σ * μ ^ 2 * p.1.im * I, c - μ * p.2)) :
    HasSameLengths (fun k x => μ⁻¹ • pushedFrame (𝓡 3) (𝓡 3) φ H.frame k x) ℓ (φ (m p)) := by
  obtain ⟨w, hw, hw1, hw2, hw3⟩ := h.exists_vector hk
  have hu := h.dotProduct_self
  have hu1 := h.mfderiv_apply
  rw [one_smul] at hu1
  set u := H.field (m p)
  let g (q : ℂ × ℝ) : ℂ × ℝ := (q.1.re + σ * μ ^ 2 * q.1.im * I, c - μ * q.2)
  let L : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
    (ofRealCLM.comp (reCLM.comp (.fst ℝ ℂ ℝ)) + (ofRealCLM.comp
      ((σ * μ ^ 2) • imCLM.comp (.fst ℝ ℂ ℝ))).smulRight I).prod (-(μ • .snd ℝ ℂ ℝ))
  have hL (v : ℂ × ℝ) : L v = (v.1.re + σ * μ ^ 2 * v.1.im * I, -(μ * v.2)) := by
    simp [L]
  have hg : HasFDerivAt g L p := by
    have h1 : g = fun q => (0, c) + L q := funext fun q => by simp [g, hL, sub_eq_add_neg]
    exact h1 ▸ L.hasFDerivAt.const_add _
  let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (g p)
  let A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) m p
  let Φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) φ (m p)
  let V : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := (H.coord (m p)).symm.toLinearMap
  let E (k : Fin 3) : EuclideanSpace ℝ (Fin 3) := H.frame k (m p)
  have hV (a : Fin 3 → ℝ) : V a = ∑ k, a k • E k := H.coord_symm_apply _ a
  have h1 (v : ℂ × ℝ) : D (L v) = Φ (A v) := by
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n ∘ g) p (D.comp L) :=
      HasMFDerivAt.comp p (hn.mdifferentiableAt (by simp)).hasMFDerivAt hg.hasMFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (φ ∘ m) p (Φ.comp A) :=
      HasMFDerivAt.comp p ((hφ.mdifferentiable.mdifferentiableAt hp)).hasMFDerivAt
        (h.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := hasMFDerivAt_unique h2 (h3.congr_of_eventuallyEq hnφ)
    exact congrArg (fun B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => B v) h4
  have hσ' : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h2 : D (0, 1) = -(μ⁻¹ • Φ (V u)) := by
    have h3 : L (0, 1) = -(μ • ((0, 1) : ℂ × ℝ)) := by simp [hL]
    have h4 : A (0, 1) = V u := hu1.trans (hV u).symm
    rw [← h4, ← h1, h3, map_neg, map_smul, smul_neg, inv_smul_smul₀ hμ.ne', neg_neg]
  have h3 : D (1, 0) = Φ (V w) := by
    have h4 : L (1, 0) = (1, 0) := by simp [hL]
    have h5 : A (1, 0) = V w := hw2.trans (hV w).symm
    rw [← h5, ← h1, h4]
  have h4 : D (I, 0) = (σ * (μ ^ 2)⁻¹ * (k ^ 2)⁻¹) • Φ (V (u ⨯₃ w)) := by
    have h5 : L (I, 0) = (σ * μ ^ 2) • ((I, 0) : ℂ × ℝ) := by simp [hL]
    have h6 : A (I, 0) = V ((k ^ 2)⁻¹ • (u ⨯₃ w)) := hw3.trans (hV _).symm
    have h7 := h1 (I, 0)
    rw [h5, h6, map_smul, map_smul, map_smul] at h7
    rw [mul_smul, ← h7, smul_smul]
    have h8 : σ * (μ ^ 2)⁻¹ * (σ * μ ^ 2) = 1 := by
      rw [mul_mul_mul_comm, hσ', one_mul, inv_mul_cancel₀ (pow_pos hμ 2).ne']
    rw [h8, one_smul]
  have h5 : n (g p) = φ (m p) := hnφ.self_of_nhds
  obtain ⟨h6, h7, h8⟩ := hℓ
  have h9 : √(μ ^ 2 * k ^ 2 * I : ℂ).im = μ * k := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_mul, im_ofReal_mul, I_im, mul_one, ← mul_pow,
      Real.sqrt_sq (mul_pos hμ hk).le]
  rw [h9] at h7 h8
  let e (k : Fin 3) (x : M) : EuclideanSpace ℝ (Fin 3) := ℓ k x
  have h10 : e 0 (φ (m p)) = (σ * μ⁻¹) • Φ (V u) := by
    have h11 : e 0 (n (g p)) = -σ • D (0, 1) := h6
    rw [← h5, h11, h2, neg_smul, smul_neg, neg_neg, mul_smul]
  have h11 : e 1 (φ (m p)) = (μ⁻¹ * k⁻¹) • Φ (V w) := by
    rw [← h5, ← mul_inv, ← h3]
    exact h7
  have h12 : e 2 (φ (m p)) = (σ * μ⁻¹ * k⁻¹) • Φ (V (u ⨯₃ w)) := by
    have h13 : ((μ ^ 2 * k ^ 2 * I, 0) : ℂ × ℝ) = (μ ^ 2 * k ^ 2) • (I, 0) := by simp
    have h14 : (μ * k)⁻¹ * (μ ^ 2 * k ^ 2) * (σ * (μ ^ 2)⁻¹ * (k ^ 2)⁻¹) = σ * μ⁻¹ * k⁻¹ := by
      field_simp
    have h15 : e 2 (n (g p)) = (μ * k)⁻¹ • D (μ ^ 2 * k ^ 2 * I, 0) := h8
    rw [← h5, h15, h13, map_smul, h4, smul_smul, smul_smul, h14]
  intro a b hab
  have h13 : a = (b 0 * σ) • u + (b 1 * k⁻¹) • w + (b 2 * (σ * k⁻¹)) • (u ⨯₃ w) := by
    refine (H.coord (m p)).symm.injective (hφ.mdifferentiable.mfderiv_injective hp ?_)
    refine smul_right_injective _ (inv_ne_zero hμ.ne') ?_
    have h14 : ∑ k, a k • μ⁻¹ • Φ (E k) = μ⁻¹ • Φ (V a) := by
      rw [hV, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_comm]
    refine h14.symm.trans (Eq.trans ?_ (hab.trans ?_))
    · exact Finset.sum_congr rfl fun k _ =>
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => a k • μ⁻¹ • v) (pushedFrame_apply hp k).symm
    have h15 : ∑ k, b k • e k (φ (m p)) = μ⁻¹ • Φ (V ((b 0 * σ) • u + (b 1 * k⁻¹) • w +
        (b 2 * (σ * k⁻¹)) • (u ⨯₃ w))) := by
      rw [Fin.sum_univ_three, h10, h11, h12]
      simp only [map_add, map_smul, smul_add, smul_smul]
      congr 2
      all_goals ring_nf
    exact h15
  have h14 : u ⬝ᵥ (u ⨯₃ w) = 0 := dot_self_cross u w
  have h15 : w ⬝ᵥ (u ⨯₃ w) = 0 := dot_cross_self u w
  have h16 : (u ⨯₃ w) ⬝ᵥ (u ⨯₃ w) = k ^ 2 := by
    rw [cross_dot_cross, hu, hw, hw1, dotProduct_comm, hw]
    ring
  have h17 : k * k⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
  have h18 : w ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  have h19 : (u ⨯₃ w) ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  have h20 : (u ⨯₃ w) ⬝ᵥ w = 0 := by rwa [dotProduct_comm]
  simp only [h13, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hu,
    hw, hw1, h14, h15, h16, h18, h19, h20]
  rw [vec3_dotProduct]
  linear_combination (b 0 ^ 2 + b 2 ^ 2 * (k * k⁻¹) ^ 2) * hσ' +
    (b 1 ^ 2 + b 2 ^ 2) * (k * k⁻¹ + 1) * h17

end SeibergWitten.HeegaardPlug
