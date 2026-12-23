/-
The planes of the handles of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinesInBalls

/-!
# The planes of the handles

The flat ball about a zero has an invariant plane. Its points near the zero lie in the handle, and
the others on the lines that start in the curve of the zero.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatLines.exists_line_or_handle`: the lines of the
  curve fill the plane, as far as the pages.
-/

open Complex Metric Set
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The points of the invariant plane of a flat ball. -/
private theorem exists_flatPoint_eq (σ ρ : ℝ) {w : ℝ} (hw : 0 < w) {q : ℂ × ℝ} (hq : q.2 = 0) :
    ∃ y : ℝ, flatPoint σ ρ w ‖q.1‖ y = q := by
  refine ⟨w / (2 * π) * arg q.1, Prod.ext ?_ ?_⟩
  · have h1 : 2 * π * (w / (2 * π) * arg q.1) / w = arg q.1 := by field_simp
    simp only [flatPoint, ofReal_re]
    rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, ← ofReal_div, h1, norm_mul_exp_arg_mul_I]
  · rw [hq]
    simp only [flatPoint, ofReal_im, mul_zero, zero_div]

/-- A function that decreases along the linear field decreases along the rays of the plane. -/
private theorem strictAntiOn_flatPoint {s : Set (ℂ × ℝ)} (hs : s = {q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1})
    {τ : ℂ × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ s)
    (hτ' : ∀ q ∈ s, q ≠ 0 → fderiv ℝ τ q (q.1, -2 * q.2) < 0) (σ ρ w y : ℝ) :
    StrictAntiOn (fun R => τ (flatPoint σ ρ w R y)) (Ioo 0 1) := by
  have hso : IsOpen s := by
    rw [hs]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  set u : ℂ := exp (2 * π * y / w * I) with hu
  have hu1 : ‖u‖ = 1 := by
    have h1 : (2 * π * y / w * I : ℂ) = (2 * π * y / w : ℝ) * I := by
      push_cast
      ring
    rw [hu, h1, norm_exp_ofReal_mul_I]
  have h1 (R : ℝ) : flatPoint σ ρ w R y = (R • u, 0) := by
    simp [flatPoint, hu]
  have h2 (R : ℝ) (hR : R ∈ Ioo (0 : ℝ) 1) : (R • u, (0 : ℝ)) ∈ s := by
    rw [hs]
    change ‖R • u‖ ^ 2 + (0 : ℝ) ^ 2 < 1
    rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hR.1.le]
    nlinarith [hR.1, hR.2]
  have h3 (R : ℝ) (hR : R ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun R : ℝ => τ (R • u, 0)) (fderiv ℝ τ (R • u, 0) (u, 0)) R := by
    have h3 : HasDerivAt (fun R : ℝ => (R • u, (0 : ℝ))) (u, 0) R := by
      simpa using ((hasDerivAt_id R).smul_const u).prodMk (hasDerivAt_const R (0 : ℝ))
    exact ((hτ.contDiffAt (hso.mem_nhds (h2 R hR))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt R h3
  simp only [h1]
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun R hR => (h3 R hR).continuousAt.continuousWithinAt) fun R hR => ?_
  have hR := interior_subset hR
  rw [(h3 R hR).deriv]
  have hu0 : u ≠ 0 := exp_ne_zero _
  have h4 := hτ' _ (h2 R hR) fun h => smul_ne_zero hR.1.ne' hu0 (congrArg Prod.fst h)
  have h5 : ((R • u, -2 * 0) : ℂ × ℝ) = R • (u, 0) := by simp
  rw [h5, map_smul, smul_eq_mul] at h4
  exact (pos_iff_neg_of_mul_neg h4).1 hR.1

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B ρ r : ℝ}
  {F₀ : ExactField o} {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}

/-- **The planes of the handles** are filled by the lines of the curves, as far as the pages. -/
theorem AlignedField.HasFlatLines.exists_line_or_handle [T2Space M]
    {N : AlignedField F A H P ν ε δ μ B} (hN : N.HasFlatLines ρ r f) (hw : 0 < w) (hμ : 0 < μ)
    (hF₀ : F₀.form = F.form) (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j)) (hρ : 0 < ρ)
    (hr : r ^ 2 + (w * r / (π * ρ ^ 2)) ^ 2 < 1) (j : Fin g ⊕ Fin g)
    {l : ℝ} {E : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ} (hl : 0 < l)
    (hE : ∀ p, ‖(E p).1‖ ^ 2 = l ^ 2 * (p 0 ^ 2 + p 1 ^ 2) ∧ (E p).2 = l * p 2)
    (hEN : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B, l * ‖p‖ < 1 ∧ N.handle j p = f j (E p))
    {x B' : ℝ} (hx : 0 < x) (hx' : H.radius x < B') (hB : B' ≤ B) (hD : μ * x < N.delay j)
    {τ : ℂ × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (f j).source)
    (hτ' : ∀ q ∈ (f j).source, q ≠ 0 → fderiv ℝ τ q (q.1, -2 * q.2) < 0)
    (hτN : ∀ p ∈ lineDomain δ μ (-δ) (μ / 16), τ ((f j).symm (N.line j p)) = p.2)
    {δ' : ℝ} (hδ : δ' ∈ Ioc 0 δ) {q : ℂ × ℝ} (hq : q ∈ (f j).source) (hq0 : q.2 = 0)
    (hqτ : -δ' < τ q) :
    (∃ p ∈ lineDomain δ' μ (-δ') (N.delay j - μ * x), p.1.im = 0 ∧ N.line j p = f j q) ∨
      ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B', p 2 = 0 ∧ N.handle j p = f j q := by
  have hn (p : EuclideanSpace ℝ (Fin 3)) (hp : p 2 = 0) : ‖(E p).1‖ = l * ‖p‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), (hE p).1, mul_pow,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hp]
    ring
  have hrad := H.radius_pos hx.le
  have hcore : H.core < B := (H.le_radius x hx.le).trans_lt (hx'.trans_le hB)
  rcases lt_or_ge ‖q.1‖ (l * B') with h0 | h0
  · have h1 : (E.symm q) 2 = 0 := by
      have h1 := (hE (E.symm q)).2
      rw [E.apply_symm_apply, hq0] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hl.ne'
    have h2 : E.symm q ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B' := by
      have h2 := hn _ h1
      rw [E.apply_symm_apply] at h2
      rw [h2] at h0
      exact mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left h0 hl.le)
    exact .inr ⟨E.symm q, h2, h1, by rw [(hEN _ (ball_subset_ball hB h2)).2, E.apply_symm_apply]⟩
  obtain ⟨y, hy⟩ := exists_flatPoint_eq (zeroSign j) ρ hw hq0
  have hmem {δ t s s' : ℝ} (hδ : 0 < δ) (ht : t ∈ Ioo s s') : ((y : ℂ), t) ∈ lineDomain δ μ s s' :=
    ⟨ht, by
      change |(y : ℂ).im| < δ * _
      rw [ofReal_im, abs_zero]
      positivity⟩
  have hδ0 := hδ.1.trans_le hδ.2
  set n : ℝ → ℂ × ℝ := fun t => (f j).symm (N.line j (y, t)) with hn'
  have h1 (t : ℝ) (ht : t ∈ Ioo (-δ) (N.delay j)) : N.line j (y, t) ∈ (f j).target ∧
      ContinuousAt n t ∧ 0 < ‖(n t).1‖ ∧ n t = flatPoint (zeroSign j) ρ w ‖(n t).1‖ y := by
    obtain ⟨h1, q', rfl, h2, h3, h4, -⟩ := hN.exists_fderiv_eq hcore hF₀ hf hρ hw hr j (hmem hδ0 ht)
    exact ⟨h1, h2.continuousAt.comp (f := fun t : ℝ => ((y : ℂ), t)) (by fun_prop), h3, h4⟩
  -- Near the end of the line we are in the handle.
  have ht₁ : N.delay j - μ * x ∈ Ioo (-δ) (N.delay j) :=
    ⟨by linarith, by linarith [mul_pos hμ hx]⟩
  have h2 : ‖(n (N.delay j - μ * x)).1‖ < ‖q.1‖ := by
    set p := neckPoint w H.radius (y, x) with hp
    have hp2 : p 2 = 0 := by simp [hp, neckPoint, spacePoint]
    have hp1 : ‖p‖ = H.radius x := by
      have h2 : (2 * π * y / w * I : ℂ) = (2 * π * y / w : ℝ) * I := by
        push_cast
        ring
      rw [← sq_eq_sq₀ (norm_nonneg _) hrad.le, hp, neckPoint, norm_spacePoint_sq]
      simp only [ofReal_re, ofReal_im, mul_zero, zero_div]
      rw [h2, norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_of_nonneg hrad.le]
      ring
    have hpB : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B :=
      mem_ball_zero_iff.2 (hp1.trans_lt (hx'.trans_le hB))
    have h2 : N.line j (y, N.delay j - μ * x) = f j (E p) := by
      rw [← (hEN p hpB).2, hp, ← N.line_eq_handle j y x hx
        (by rw [ofReal_im, abs_zero]; exact pow_pos (H.stretch_pos x) 2) hpB]
      simp
    have h3 : E p ∈ (f j).source := by
      rw [(hf j).source_eq]
      change ‖(E p).1‖ ^ 2 + (E p).2 ^ 2 < 1
      rw [hn p hp2, (hE p).2, hp2]
      nlinarith [(hEN p hpB).1, mul_nonneg hl.le (norm_nonneg p)]
    have h4 : n (N.delay j - μ * x) = E p := by
      rw [hn']
      exact (congrArg (f j).symm h2).trans ((f j).left_inv h3)
    rw [h4, hn p hp2, hp1]
    exact (mul_lt_mul_of_pos_left hx' hl).trans_le h0
  -- Near the pages we are further away.
  obtain ⟨t₀, ht₀, ht₀'⟩ : ∃ t₀, -δ' < t₀ ∧ t₀ < min (min (μ / 16) (τ q)) (N.delay j - μ * x) :=
    exists_between (lt_min (lt_min (by linarith [hδ.1]) hqτ) (by linarith [hδ.1]))
  obtain ⟨⟨h3, h4⟩, h5⟩ : (t₀ < μ / 16 ∧ t₀ < τ q) ∧ t₀ < N.delay j - μ * x := by
    simpa only [lt_min_iff] using ht₀'
  have ht₀δ : -δ < t₀ := by linarith [hδ.2]
  have h6 : ‖q.1‖ < ‖(n t₀).1‖ := by
    obtain ⟨h6, -, h7, h8⟩ := h1 t₀ ⟨ht₀δ, h5.trans ht₁.2⟩
    have h9 {q' : ℂ × ℝ} (hq' : q' ∈ (f j).source) : ‖q'.1‖ < 1 := by
      rw [(hf j).source_eq] at hq'
      have h9 : ‖q'.1‖ ^ 2 + q'.2 ^ 2 < 1 := hq'
      nlinarith [sq_nonneg q'.2, norm_nonneg q'.1]
    have h10 : τ (n t₀) = t₀ := hτN (y, t₀) (hmem hδ0 ⟨ht₀δ, h3⟩)
    by_contra! h
    have h11 := (strictAntiOn_flatPoint (hf j).source_eq hτ hτ' (zeroSign j) ρ w y).antitoneOn
      ⟨h7, h9 ((f j).map_target h6)⟩ ⟨h7.trans_le h, h9 hq⟩ h
    simp only [← h8, hy, h10] at h11
    exact h11.not_gt h4
  obtain ⟨t, ht, h7⟩ := intermediate_value_Ioo' h5.le (f := fun t => ‖(n t).1‖)
    (fun t ht => ((h1 t ⟨ht₀δ.trans_le ht.1, ht.2.trans_lt ht₁.2⟩).2.1.fst.norm).continuousWithinAt)
    ⟨h2, h6⟩
  obtain ⟨h8, -, -, h9⟩ := h1 t ⟨ht₀δ.trans ht.1, ht.2.trans ht₁.2⟩
  refine .inl ⟨(y, t), hmem hδ.1 ⟨ht₀.trans ht.1, ht.2⟩, ofReal_im y, ?_⟩
  rw [← (f j).right_inv h8]
  exact congrArg (f j) (h9.trans (by rw [show ‖(n t).1‖ = ‖q.1‖ from h7, hy]))

end SeibergWitten.HeegaardPlug
