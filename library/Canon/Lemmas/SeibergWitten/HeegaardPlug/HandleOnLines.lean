/-
The necks of the handles of an aligned field in the flat balls.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinesInBalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckRise

/-!
# Handles and lines in flat balls

The lines behind the pages run through the flat balls about the zeros, and end in the necks of the
handles. So far from the axis we know a function on the handle by the numbers of the lines.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatLines.exists_norm_eq`: the distance of the lines
  from the axis.
* `SeibergWitten.HeegaardPlug.fderiv_handle_neg`: a function that decreases along the field of the
  handle decreases along the linear field.
* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatLines.mul_sq_le`: a function on the lines, and one
  on the handle.
-/

open Complex Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B ρ r l s σ : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {F₀ : ExactField o}
  {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
  {E : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The function of a handle far from the axis, in the coordinates of a flat ball. -/
theorem handle_eq_flatArea (hμ : 0 < μ) (hl : 0 < l) (hlμ : ρ ^ 2 * l ^ 3 = μ ^ 2) (hσ : σ * σ = 1)
    (hE : ∀ p, ‖(E p).1‖ ^ 2 = l ^ 2 * (p 0 ^ 2 + p 1 ^ 2) ∧ (E p).2 = l * p 2 ∧
      E !₂[p 0, p 1, -2 * p 2] = ((E p).1, -2 * (E p).2))
    (hG : ∀ p, H.radius (1 / 2) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 → G p =
      (π * (p 0 ^ 2 + p 1 ^ 2) * p 2 / w) ^ 2 * (1 + 1 / (1 + (p 0 ^ 2 + p 1 ^ 2))))
    {q : ℂ × ℝ} {R : ℝ} (hq : ‖q.1‖ = l * R) (hR : H.radius (1 / 2) ≤ R) (m : ℝ) :
    m * μ ^ 3 * G (E.symm q) = m / μ * (1 + 1 / (1 + R ^ 2)) * flatArea σ ρ w q ^ 2 := by
  obtain ⟨p, rfl⟩ := E.surjective q
  have h0 := H.radius_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
  obtain ⟨h1, h2, -⟩ := hE p
  have h3 : p 0 ^ 2 + p 1 ^ 2 = R ^ 2 := by
    rw [hq, mul_pow] at h1
    exact (mul_left_cancel₀ (pow_ne_zero 2 hl.ne') h1).symm
  rw [E.symm_apply_apply, hG p (h3 ▸ pow_le_pow_left₀ h0.le hR 2), h3, flatArea, h2, hq]
  have h4 : σ * (π * ρ ^ 2 * (l * R) ^ 2 * (l * p 2)) / w = σ * μ ^ 2 * (π * R ^ 2 * p 2 / w) := by
    rw [← hlμ]
    ring
  rw [h4]
  generalize π * R ^ 2 * p 2 / w = y
  have h5 : (σ * μ ^ 2 * y) ^ 2 = μ ^ 4 * y ^ 2 := by linear_combination μ ^ 4 * y ^ 2 * hσ
  rw [h5]
  field_simp

/-- The function of a handle decreases along the linear field. -/
theorem fderiv_handle_neg
    (hE : ∀ p, ‖(E p).1‖ ^ 2 = l ^ 2 * (p 0 ^ 2 + p 1 ^ 2) ∧ (E p).2 = l * p 2 ∧
      E !₂[p 0, p 1, -2 * p 2] = ((E p).1, -2 * (E p).2)) (hG : ContDiff ℝ ∞ G)
    (hG0 : ∀ p, p 2 ≠ 0 → 0 < G p ∧ fderiv ℝ G p (H.vector (H.field p) p) < 0)
    {q : ℂ × ℝ} (hq : q.2 ≠ 0) (hq' : ∀ p ∈ closedBall 0 H.core, E p ≠ q) {m : ℝ} (hm : 0 < m) :
    fderiv ℝ (fun q => m * G (E.symm q)) q (q.1, -2 * q.2) < 0 := by
  obtain ⟨p, rfl⟩ := E.surjective q
  obtain ⟨-, h2, h3⟩ := hE p
  have h4 : p 2 ≠ 0 := fun h => hq (by rw [h2, h, mul_zero])
  have h5 : H.core < ‖p‖ := by
    by_contra! h
    exact hq' p (by simpa using h) rfl
  obtain ⟨c, hc, h6⟩ := H.exists_vector_eq_smul h5
  have h7 := (hG0 p h4).2
  rw [h6] at h7
  have h8 := (((hG.differentiable (by simp) (E.symm (E p))).hasFDerivAt.comp (E p)
    (E.symm : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt).const_mul m).fderiv
  have h9 : fderiv ℝ (fun q => m * G (E.symm q)) (E p) ((E p).1, -2 * (E p).2) =
      m * fderiv ℝ G p !₂[p 0, p 1, -2 * p 2] := by
    refine (congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ => A ((E p).1, -2 * (E p).2)) h8).trans ?_
    rw [← h3]
    simp
  rw [h9]
  exact mul_neg_of_pos_of_neg hm
    (neg_of_mul_neg_right ((map_smul (fderiv ℝ G p) c _).symm.trans_lt h7) hc.le)

/-- The lines behind the pages end in the neck of the handle. -/
theorem AlignedField.exists_line_eq_handle (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    (j : Fin g ⊕ Fin g) {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (hp0 : 0 ≤ p.2)
    (hneck : ∀ z : ℂ, |z.im| ≤ H.stretch ((N.delay j - p.2) / μ) ^ 2 →
      neckPoint w H.radius (z, (N.delay j - p.2) / μ) ∈ ball 0 B) :
    ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, N.line j p = N.handle j x ∧
      x 0 ^ 2 + x 1 ^ 2 = H.radius ((N.delay j - p.2) / μ) ^ 2 := by
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  have h0 := hp.1.2
  have h1 := hp.2
  rw [max_eq_left hp0] at h1
  have h1 := h1.trans_le (N.exp_le j p.2 ⟨hp0, h0.le⟩)
  set t := (N.delay j - p.2) / μ with ht
  set z : ℂ := ⟨p.1.re, zeroSign j * p.1.im / μ ^ 2⟩ with hz
  have h2 : |z.im| < H.stretch t ^ 2 := by
    have h2 : |zeroSign j| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sq, hσ, one_pow]
    rw [hz, abs_div, abs_mul, h2, one_mul, abs_of_pos (pow_pos hμ 2), div_lt_iff₀' (pow_pos hμ 2)]
    exact h1
  have h3 := N.line_eq_handle j z t (div_pos (sub_pos.2 h0) hμ) h2 (hneck z h2.le)
  have h4 : (z.re + zeroSign j * μ ^ 2 * z.im * I, N.delay j - μ * t) = p := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp [hz, ← ofReal_pow]
    · have h4 : zeroSign j * μ ^ 2 * (zeroSign j * p.1.im / μ ^ 2) = p.1.im := by
        field_simp
        linear_combination p.1.im * hσ
      simpa [hz, ← ofReal_pow, ← ofReal_mul, ← ofReal_div] using h4
    · rw [ht]
      field_simp
      ring
  exact ⟨_, hneck z h2.le, h4 ▸ h3, neckPoint_sq_add_sq _ _ _⟩

/-- **The distance from the axis** along the lines behind the pages. -/
theorem AlignedField.HasFlatLines.exists_norm_eq (hN : N.HasFlatLines ρ r f) (hμ : 0 < μ)
    (hw : 0 < w) (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j)) (hρ : 0 < ρ)
    (hr : r ^ 2 + (w * r / (π * ρ ^ 2)) ^ 2 < 1) (j : Fin g ⊕ Fin g) (hl : 0 < l)
    (hlμ : ρ ^ 2 * l ^ 3 = μ ^ 2)
    (hE : ∀ p, ‖(E p).1‖ ^ 2 = l ^ 2 * (p 0 ^ 2 + p 1 ^ 2) ∧ (E p).2 = l * p 2)
    (hEN : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, l * ‖p‖ < 1 ∧ N.handle j p = f j (E p))
    (hs : 0 ≤ s) (hB : H.radius s < B)
    (hneck : ∀ t ∈ Ioc 0 s, ∀ z : ℂ, |z.im| ≤ H.stretch t ^ 2 →
      neckPoint w H.radius (z, t) ∈ ball 0 B)
    (hD : 0 ≤ N.delay j - μ * s) {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) :
    ∃ R, 0 ≤ R ∧ ‖((f j).symm (N.line j p)).1‖ = l * R ∧
      (p.2 ≤ N.delay j - μ * s → H.radius s ≤ R) ∧
      (N.delay j - μ * s ≤ p.2 → R = H.radius ((N.delay j - p.2) / μ) ∧
        ∃ x ∈ ball 0 B, (f j).symm (N.line j p) = E x) := by
  obtain ⟨ht, R, hR, h1, h2⟩ := hN.exists_flatPoint hf hρ hw hr j hp
  have h3 : ‖((f j).symm (N.line j p)).1‖ = R := h1 ▸ norm_flatPoint_fst ρ hR.le p.1
  refine ⟨R / l, by positivity, by rw [h3, mul_div_cancel₀ R hl.ne'], fun h4 => ?_, fun h4 => ?_⟩
  · exact (le_div_iff₀' hl).2 (h2 l hl hlμ s hs hB.le h4)
  · have h5 : (N.delay j - p.2) / μ ∈ Ioc 0 s :=
      ⟨div_pos (sub_pos.2 hp.1.2) hμ, (div_le_iff₀' hμ).2 (by linarith)⟩
    obtain ⟨x, hx, h6, h7⟩ := N.exists_line_eq_handle hμ j hp (hD.trans h4) (hneck _ h5)
    have h8 : E x ∈ (f j).source := by
      rw [(hf j).source_eq]
      change ‖(E x).1‖ ^ 2 + (E x).2 ^ 2 < 1
      have h8 := pow_lt_one₀ (by positivity) (hEN x hx).1 two_ne_zero
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h8
      rw [(hE x).1, (hE x).2]
      linarith
    have h9 : (f j).symm (N.line j p) = E x := by
      rw [h6, (hEN x hx).2, (f j).left_inv h8]
    refine ⟨?_, x, hx, h9⟩
    rw [← h3, h9, div_eq_iff hl.ne', ← sq_eq_sq₀ (norm_nonneg _)
      (mul_nonneg (H.radius_pos h5.1.le).le hl.le), (hE x).1, h7]
    ring

/-- **The function of a handle on the lines** that run into it. -/
theorem AlignedField.HasFlatLines.mul_sq_le (hN : N.HasFlatLines ρ r f) (hμ : 0 < μ)
    (hw : 0 < w) (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j)) (hρ : 0 < ρ)
    (hr : r ^ 2 + (w * r / (π * ρ ^ 2)) ^ 2 < 1) (j : Fin g ⊕ Fin g) (hl : 0 < l)
    (hlμ : ρ ^ 2 * l ^ 3 = μ ^ 2)
    (hE : ∀ p, ‖(E p).1‖ ^ 2 = l ^ 2 * (p 0 ^ 2 + p 1 ^ 2) ∧ (E p).2 = l * p 2 ∧
      E !₂[p 0, p 1, -2 * p 2] = ((E p).1, -2 * (E p).2))
    (hEN : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, l * ‖p‖ < 1 ∧ N.handle j p = f j (E p))
    (hs : 1 ≤ s) (hB : H.radius (s + 1) < B)
    (hneck : ∀ t ∈ Ioc 0 (s + 1), ∀ z : ℂ, |z.im| ≤ H.stretch t ^ 2 →
      neckPoint w H.radius (z, t) ∈ ball 0 B)
    (hD : 0 ≤ N.delay j - μ * (s + 1)) {M₀ : ℝ} (hM₀ : 0 < M₀)
    (hG : ∀ p, H.radius (1 / 2) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 → G p =
      (π * (p 0 ^ 2 + p 1 ^ 2) * p 2 / w) ^ 2 * (1 + 1 / (1 + (p 0 ^ 2 + p 1 ^ 2))))
    {m : ℝ → ℝ} (hm : ∀ t ∈ Ico (N.delay j - μ * s) (N.delay j),
      m t = M₀ / μ * (1 + 1 / (1 + H.radius ((N.delay j - t) / μ) ^ 2)))
    (hm' : ∀ t < N.delay j,
      m t ≤ M₀ / μ * (1 + 1 / (1 + H.radius ((N.delay j - t) / μ) ^ 2)) ∧
        (t ≤ N.delay j - μ * (s + 1) → m t ≤ M₀ / μ))
    {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (hp' : p.2 ≤ N.delay j - μ / 2) :
    m p.2 * p.1.im ^ 2 ≤ M₀ * μ ^ 3 * G (E.symm ((f j).symm (N.line j p))) ∧
      (N.delay j - μ * s ≤ p.2 →
        m p.2 * p.1.im ^ 2 = M₀ * μ ^ 3 * G (E.symm ((f j).symm (N.line j p)))) := by
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  obtain ⟨R, -, h1, h2, h3⟩ := hN.exists_norm_eq hμ hw hf hρ hr j hl hlμ
    (fun p => ⟨(hE p).1, (hE p).2.1⟩) hEN (by linarith) hB hneck hD hp
  obtain ⟨-, R', hR', h4, -⟩ := hN.exists_flatPoint hf hρ hw hr j hp
  have h5 (h : H.radius (1 / 2) ≤ R) : M₀ * μ ^ 3 * G (E.symm ((f j).symm (N.line j p))) =
      M₀ / μ * (1 + 1 / (1 + R ^ 2)) * p.1.im ^ 2 := by
    rw [handle_eq_flatArea hμ hl hlμ hσ hE hG h1 h, h4, flatArea_flatPoint hσ hρ hw hR']
  have h6 : 1 / 2 ≤ (N.delay j - p.2) / μ := (le_div_iff₀ hμ).2 (by linarith)
  have h7 : N.delay j - μ * (s + 1) ≤ p.2 → M₀ * μ ^ 3 * G (E.symm ((f j).symm (N.line j p))) =
      M₀ / μ * (1 + 1 / (1 + H.radius ((N.delay j - p.2) / μ) ^ 2)) * p.1.im ^ 2 := fun h =>
    (h3 h).1 ▸ h5 ((h3 h).1 ▸ H.strictMono_radius.monotone h6)
  refine ⟨?_, fun h => ?_⟩
  · rcases le_total p.2 (N.delay j - μ * (s + 1)) with h | h
    · rw [h5 ((H.strictMono_radius.monotone (by linarith)).trans (h2 h))]
      refine mul_le_mul_of_nonneg_right (((hm' p.2 hp.1.2).2 h).trans ?_) (sq_nonneg _)
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · rw [h7 h]
      exact mul_le_mul_of_nonneg_right (hm' p.2 hp.1.2).1 (sq_nonneg _)
  · rw [h7 (by linarith), hm p.2 ⟨h, hp.1.2⟩]

end SeibergWitten.HeegaardPlug
