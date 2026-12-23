/-
The growth of a barrier in the handles, along the lines behind the pages, and in the flat balls.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinesInBalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PositiveGrowth

/-!
# The growth of barriers

A barrier grows along an aligned field, and its derivatives across the field are small compared with
this growth. We show this for the functions of which it is made.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.isPositiveAt_handle`: functions on the handles.
* `SeibergWitten.HeegaardPlug.AlignedField.isPositiveAt_line`: functions on the lines behind the
  pages.
* `SeibergWitten.HeegaardPlug.AlignedField.gradient_dotProduct_pos`: functions in the flat balls.
-/

open Complex Filter Manifold Metric Set Topology
open SeibergWitten.MovingPath
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The derivatives of a function on a part of a field that is like one on `ℝ³`. -/
theorem ExactField.IsScaled.gradient_eq {N : ExactField o}
    {H : ExactField (Manifold.Orientation.euclidean 3)} {σ μ B : ℝ}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M} (h : N.IsScaled H σ μ B φ) (hμ : μ ≠ 0)
    {f : M → ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (φ p))
    (hp : p ∈ ball 0 B) {G : EuclideanSpace ℝ (Fin 3) → ℝ} (hG : DifferentiableAt ℝ G p) {k : ℝ}
    (hfG : ∀ᶠ q in 𝓝 p, f (φ q) = k * G q) : N.gradient f (φ p) = (k / μ) • H.gradient G p := by
  have hps : p ∈ φ.source := h.source_eq ▸ hp
  have h1 := hf.hasMFDerivAt.comp p
    (h.isSmoothChart.mdifferentiable.mdifferentiableAt hps).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ φ) p (k • fderiv ℝ G p) :=
    (hG.hasFDerivAt.const_smul k).hasMFDerivAt.congr_of_eventuallyEq hfG
  have h3 := hasMFDerivAt_unique h1 h2
  funext i
  have h4 := congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A (H.frame i p)) h3
  have h5 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (φ p) (μ • N.frame i (φ p))) =
      k * (show ℝ from fderiv ℝ G p (H.frame i p)) := by
    rw [← h.mfderiv_frame p hp]
    exact h4
  have h6 : μ * N.gradient f (φ p) i = k * H.gradient G p i := by
    refine (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (φ p)) μ (N.frame i (φ p))).symm.trans (h5.trans ?_)
    rw [← mfderiv_eq_fderiv]
    rfl
  change N.gradient f (φ p) i = k / μ * H.gradient G p i
  rw [div_mul_eq_mul_div, ← h6, mul_div_cancel_left₀ _ hμ]

/-- The derivative along a vector with given components. -/
private theorem gradient_dotProduct_field (H : ExactField (Manifold.Orientation.euclidean 3))
    (G : EuclideanSpace ℝ (Fin 3) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    H.gradient G p ⬝ᵥ H.field p = fderiv ℝ G p (H.vector (H.field p) p) := by
  rw [← ExactField.dirDeriv_eq_dotProduct, ExactField.dirDeriv, mfderiv_eq_fderiv]
  rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The derivatives of functions on the handles. -/
theorem AlignedField.gradient_handle (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {j : Fin g ⊕ Fin g}
    {G : EuclideanSpace ℝ (Fin 3) → ℝ} (hG : ContDiff ℝ ∞ G) {k : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B)
    (hfG : ∀ᶠ q in 𝓝 p, f (N.handle j q) = -zeroSign j * (k * G q)) :
    let x := N.handle j p
    N.gradient f x ⬝ᵥ N.field x = k / μ * -fderiv ℝ G p (H.vector (H.field p) p) ∧
      N.gradient f x ⬝ᵥ N.gradient f x = (k / μ) ^ 2 * (H.gradient G p ⬝ᵥ H.gradient G p) := by
  intro x
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  have h1 : N.gradient f x = (-zeroSign j * k / μ) • H.gradient G p :=
    (N.isScaled j).gradient_eq hμ.ne' (hf.mdifferentiable (by simp) _) hp
      (hG.differentiable (by simp) p) (hfG.mono fun q hq => hq.trans (by ring))
  have h2 : N.field x = zeroSign j • H.field p := (N.isScaled j).field_apply p hp
  have h3 := gradient_dotProduct_field H.toExactField G p
  constructor
  · rw [h1, h2, ← h3, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -k / μ * (H.gradient G p ⬝ᵥ H.field p) * hσ
  · rw [h1, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination (k / μ) ^ 2 * (H.gradient G p ⬝ᵥ H.gradient G p) * hσ

/-- **Functions on the handles** change little across the field if they decrease along the field of
the given handle. -/
theorem AlignedField.isPositiveAt_handle (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {j : Fin g ⊕ Fin g}
    {G : EuclideanSpace ℝ (Fin 3) → ℝ} (hG : ContDiff ℝ ∞ G) {k : ℝ} (hk : 0 < k)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B)
    (hfG : ∀ᶠ q in 𝓝 p, f (N.handle j q) = -zeroSign j * (k * G q)) {C K : ℝ} (hC : 0 < C)
    (hGC : H.gradient G p ⬝ᵥ H.gradient G p ≤ C * -fderiv ℝ G p (H.vector (H.field p) p))
    (hK : 0 < K) (hCK : C * k ≤ 4 * K * μ) :
    let x := N.handle j p
    IsPositiveAt (N.field x) (N.gradient f x) (K • N.field x) := by
  intro x
  obtain ⟨h4, h5⟩ := N.gradient_handle hμ hf hG hp hfG
  refine (isPositiveAt_smul_iff hK).2 ?_
  have h6 : 0 ≤ H.gradient G p ⬝ᵥ H.gradient G p :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h7 : 0 ≤ N.field x ⬝ᵥ N.field x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [h4, h5]
  set l := -fderiv ℝ G p (H.vector (H.field p) p)
  have h8 : 0 ≤ l := nonneg_of_mul_nonneg_right (h6.trans hGC) hC
  have h9 : k / μ * C ≤ 4 * K := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hμ]
    linarith
  have h10 := calc (k / μ) ^ 2 * (H.gradient G p ⬝ᵥ H.gradient G p)
      ≤ (k / μ) ^ 2 * (C * l) := by gcongr
    _ = k / μ * l * (k / μ * C) := by ring
    _ ≤ k / μ * l * (4 * K) := by gcongr
    _ = 4 * K * (k / μ * l) := by ring
  nlinarith [mul_le_mul_of_nonneg_right h10 h7, sq_nonneg (k / μ * l)]

/-- The lines behind the pages in the coordinates of the neck. -/
theorem AlignedField.exists_neck_eq (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    {j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (hp0 : 0 ≤ p.2) :
    ∃ (z : ℂ) (s : ℝ), 0 < s ∧ |z.im| < H.stretch s ^ 2 ∧ N.delay j - μ * s = p.2 ∧
      p = (z.re + zeroSign j * μ ^ 2 * z.im * I, N.delay j - μ * s) := by
  have hσ : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by cases j <;> simp [zeroSign]
  have hσσ : zeroSign j * zeroSign j = 1 := by rcases hσ with h | h <;> simp [h]
  set s := (N.delay j - p.2) / μ with hs
  have hps : N.delay j - μ * s = p.2 := by
    rw [hs, mul_div_cancel₀ _ hμ.ne', sub_sub_cancel]
  refine ⟨⟨p.1.re, zeroSign j * p.1.im / μ ^ 2⟩, s, div_pos (sub_pos.2 hp.1.2) hμ, ?_, hps,
    Prod.ext (Complex.ext ?_ ?_) hps.symm⟩
  · have h6 : |(zeroSign j : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
    rw [abs_div, abs_mul, h6, one_mul, abs_of_pos (pow_pos hμ 2), div_lt_iff₀' (pow_pos hμ 2)]
    refine hp.2.trans_le ?_
    rw [max_eq_left hp0]
    exact N.exp_le j p.2 ⟨hp0, hp.1.2.le⟩
  · simp [← ofReal_pow]
  · simp [← ofReal_pow]
    field_simp
    linear_combination -p.1.im * hσσ

/-- The quarter turn about the lines behind the pages is known as far as the end of the neck. -/
theorem AlignedField.isLineMap_turn (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hδ : 0 < δ)
    (hneck : ∀ t ∈ Ioc 0 (d + 1), ∀ z : ℂ, |z.im| < H.stretch t ^ 2 →
      neckPoint w H.radius (z, t) ∈ ball 0 B) {j : Fin g ⊕ Fin g} {p : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) :
    N.IsLineMap (-zeroSign j) (N.turn j p) (N.line j) p := by
  have h1 : |p.1.im| < δ := hp.2.trans_le (mul_exp_max_le hδ.le hμ _)
  rcases lt_or_ge p.2 (N.delay j - μ * (d + 1)) with h2 | h2
  · have h3 : N.turn j p = ν j (p.1, p.2 / μ) := by
      by_cases h3 : p.2 < μ
      · exact if_pos h3
      · refine (if_neg h3).trans ?_
        rw [N.turn_eq j p.1 p.2 h1 ⟨not_lt.1 h3, h2.le⟩]
        simp [height, neckHeight]
    rw [h3]
    exact N.isLineMap j p.1 p.2 ⟨hp.1.1, h2⟩ hp.2
  · have h3 := N.lt_delay j
    have h4 : μ ≤ p.2 := by linarith
    have hσ : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by cases j <;> simp [zeroSign]
    obtain ⟨z, s, hs0, h5, hps, h6⟩ := N.exists_neck_eq hμ hp (by linarith)
    have h7 := (N.isScaled j).isLineMap hσ hμ (N.isLineStrip j) (N.line_eq_handle j) hs0 h5
      (hneck s ⟨hs0, le_of_mul_le_mul_left (by linarith) hμ⟩ z h5) (h6 ▸ hp)
    rw [← h6] at h7
    have h8 : N.turn j p = μ ^ 2 * H.stretch s ^ 2 * I := by
      refine (if_neg h4.not_gt).trans (congrArg (· * I) ?_)
      rw [← hps]
      simp [height, neckHeight, hμ.ne']
    rwa [h8]

/-- **Functions of the lines behind the pages** that are products of the square of the distance from
the curve and a fast growing function of the time. -/
theorem AlignedField.isPositiveAt_line (N : AlignedField F A H P ν ε δ μ B) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {j : Fin g ⊕ Fin g} {p : ℂ × ℝ}
    (hp : N.IsLineMap (-zeroSign j) (N.turn j p) (N.line j) p) {m : ℝ → ℝ}
    (hm : DifferentiableAt ℝ m p.2)
    (hfm : ∀ᶠ q in 𝓝 p, f (N.line j q) = -zeroSign j * (m q.2 * q.1.im ^ 2)) {K : ℝ} (hK : 0 < K)
    (hmK : (N.turn j p).im * m p.2 ^ 2 ≤ K * deriv m p.2) :
    let x := N.line j p
    N.gradient f x ⬝ᵥ N.field x = deriv m p.2 * p.1.im ^ 2 ∧
      N.gradient f x ⬝ᵥ N.gradient f x = (deriv m p.2 * p.1.im ^ 2) ^ 2 +
        (N.turn j p).im * (2 * m p.2 * p.1.im) ^ 2 ∧
        IsPositiveAt (N.field x) (N.gradient f x) (K • N.field x) := by
  intro x
  have hσ : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by cases j <;> simp [zeroSign]
  have hσσ : zeroSign j * zeroSign j = 1 := by rcases hσ with h | h <;> simp [h]
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => -zeroSign j * (m q.2 * q.1.im ^ 2)) _ p :=
    ((hm.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd).mul
      ((imCLM.hasFDerivAt.comp p hasFDerivAt_fst).pow 2)).const_mul _
  have h2 (v : ℂ × ℝ) : fderiv ℝ (f ∘ N.line j) p v =
      -zeroSign j * (2 * m p.2 * p.1.im) * v.1.im +
        -zeroSign j * (deriv m p.2 * p.1.im ^ 2) * v.2 := by
    refine (congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L v)
      (h1.congr_of_eventuallyEq (f₁ := f ∘ N.line j) hfm).fderiv).trans ?_
    simp
    ring
  obtain ⟨h3, h4⟩ := hp.gradient_eq (hf.mdifferentiable (by simp) _) h2
    (by rcases hσ with h | h <;> simp [h])
  have h5 : N.field x ⬝ᵥ N.field x = 1 := hp.dotProduct_self
  have h6 : N.gradient f x ⬝ᵥ N.field x = deriv m p.2 * p.1.im ^ 2 := by
    rw [h3]
    linear_combination deriv m p.2 * p.1.im ^ 2 * hσσ
  have h7 : N.gradient f x ⬝ᵥ N.gradient f x = (deriv m p.2 * p.1.im ^ 2) ^ 2 +
      (N.turn j p).im * (2 * m p.2 * p.1.im) ^ 2 := by
    rw [h4]
    linear_combination ((deriv m p.2 * p.1.im ^ 2) ^ 2 +
      (N.turn j p).im * (2 * m p.2 * p.1.im) ^ 2) * hσσ
  refine ⟨h6, h7, (isPositiveAt_smul_iff hK).2 ?_⟩
  rw [h5, h6, h7]
  nlinarith [mul_le_mul_of_nonneg_right hmK (sq_nonneg p.1.im)]

/-- **Functions in the flat balls** that decrease along the linear field grow along the aligned
field, up to the sign of the zero. -/
theorem AlignedField.gradient_dotProduct_pos [T2Space M] (N : AlignedField F A H P ν ε δ μ B)
    (hB : H.core < B) {F₀ : ExactField o} (hF₀ : F₀.form = F.form) {ρ : ℝ} {j : Fin g ⊕ Fin g}
    {φ : OpenPartialHomeomorph (ℂ × ℝ) M} (hφ : F₀.IsFlatZero (zeroSign j) ρ φ) (hρ : 0 < ρ)
    {q : ℂ × ℝ} (hq : q ∈ φ.source) (hqN : ∀ i, φ q ∉ N.handle i '' closedBall 0 H.core)
    {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {u : ℂ × ℝ → ℝ} (hu : DifferentiableAt ℝ u q)
    (hfu : ∀ᶠ p in 𝓝 q, f (φ p) = -zeroSign j * u p) (hu' : fderiv ℝ u q (q.1, -2 * q.2) < 0) :
    0 < N.gradient f (φ q) ⬝ᵥ N.field (φ q) := by
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  obtain ⟨k, hk, h1⟩ := N.exists_vector_eq_smul hB hF₀ hφ hρ hq hqN
  have h2 := (hf.mdifferentiable (by simp) (φ q)).hasMFDerivAt.comp q
    (hφ.isSmoothChart.mdifferentiable.mdifferentiableAt hq).hasMFDerivAt
  have h3 := hasMFDerivAt_unique h2
    ((hu.hasFDerivAt.const_mul (-zeroSign j)).hasMFDerivAt.congr_of_eventuallyEq hfu)
  have h4 : N.gradient f (φ q) ⬝ᵥ N.field (φ q) =
      zeroSign j * k * (-zeroSign j * fderiv ℝ u q (q.1, -2 * q.2)) := by
    rw [← ExactField.dirDeriv_eq_dotProduct, ExactField.dirDeriv, h1]
    exact (map_smul _ _ _).trans (congrArg (zeroSign j * k * ·)
      (congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L (q.1, -2 * q.2)) h3))
  have h5 : zeroSign j * k * (-zeroSign j * fderiv ℝ u q (q.1, -2 * q.2)) =
      k * -fderiv ℝ u q (q.1, -2 * q.2) := by
    linear_combination -k * fderiv ℝ u q (q.1, -2 * q.2) * hσ
  rw [h4, h5]
  exact mul_pos hk (neg_pos.2 hu')

end SeibergWitten.HeegaardPlug
