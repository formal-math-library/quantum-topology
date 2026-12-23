/-
The direction of an aligned field in the coordinates of the flat balls.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck

/-!
# The lines of an aligned field in the flat balls

Off the cores of the handles an aligned field has the direction of the linear field in the flat
balls about the zeros. So we know the lines behind the pages in the coordinates of these balls.

## Main definition

* `SeibergWitten.HeegaardPlug.flatArea`: the number of the line through a point of a flat ball.

## Main results

* `SeibergWitten.HeegaardPlug.fderiv_flatArea_apply`: it is constant along the linear field.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_vector_eq_smul`: the direction of the field.
* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatLines.exists_fderiv_eq`: the lines.
-/

open Complex Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The number of the line through a point of a flat ball, which is the imaginary part of `z` for
`flatPoint σ ρ w R z`. -/
def flatArea (σ ρ w : ℝ) (q : ℂ × ℝ) : ℝ := σ * (π * ρ ^ 2 * ‖q.1‖ ^ 2 * q.2) / w

theorem contDiff_flatArea (σ ρ w : ℝ) : ContDiff ℝ ∞ (flatArea σ ρ w) :=
  (contDiff_const.mul ((contDiff_const.mul (contDiff_fst.norm_sq ℝ)).mul contDiff_snd)).div_const _

theorem flatArea_flatPoint {σ ρ w R : ℝ} (hσ : σ * σ = 1) (hρ : 0 < ρ) (hw : 0 < w) (hR : 0 < R)
    (z : ℂ) : flatArea σ ρ w (flatPoint σ ρ w R z) = z.im := by
  rw [flatArea, norm_flatPoint_fst ρ hR.le]
  change σ * (π * ρ ^ 2 * R ^ 2 * (σ * w * z.im / (π * ρ ^ 2 * R ^ 2))) / w = z.im
  have h1 := Real.pi_pos.ne'
  field_simp
  linear_combination z.im * hσ

theorem flatArea_ne_zero {σ ρ w : ℝ} (hσ : σ * σ = 1) (hρ : 0 < ρ) (hw : 0 < w) {q : ℂ × ℝ}
    (h1 : 0 < ‖q.1‖) (h2 : q.2 ≠ 0) : flatArea σ ρ w q ≠ 0 := by
  have h3 : σ ≠ 0 := left_ne_zero_of_mul (hσ.trans_ne one_ne_zero)
  have h4 := Real.pi_pos
  rw [flatArea]
  positivity

/-- The number of the line is constant along the linear field. -/
theorem fderiv_flatArea_apply (σ ρ w : ℝ) (q : ℂ × ℝ) :
    fderiv ℝ (flatArea σ ρ w) q (q.1, -2 * q.2) = 0 := by
  let c (s : ℝ) : ℂ × ℝ := (Real.exp s • q.1, Real.exp (-2 * s) * q.2)
  have hc : HasDerivAt c (q.1, -2 * q.2) 0 := by
    have h1 := (Real.hasDerivAt_exp 0).smul_const q.1
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).exp.mul_const q.2
    simpa [c] using h1.prodMk h2
  have hc0 : c 0 = q := by simp [c]
  have h1 (s : ℝ) : flatArea σ ρ w (c s) = flatArea σ ρ w q := by
    have h1 : Real.exp s ^ 2 * Real.exp (-2 * s) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      simp
    simp only [flatArea, c, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    linear_combination σ * π * ρ ^ 2 * ‖q.1‖ ^ 2 * q.2 / w * h1
  have h2 := ((contDiff_flatArea σ ρ w).differentiable (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt
    0 hc
  rw [hc0] at h2
  exact h2.unique ((hasDerivAt_const 0 (flatArea σ ρ w q)).congr_of_eventuallyEq
    (.of_forall h1))

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B ρ r : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {F₀ : ExactField o}

/-- **In a flat ball** the aligned field has the direction of the linear field, off the cores of the
handles. -/
theorem AlignedField.exists_vector_eq_smul [T2Space M] (N : AlignedField F A H P ν ε δ μ B)
    (hB : H.core < B) (hF₀ : F₀.form = F.form) {σ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : F₀.IsFlatZero σ ρ f) (hρ : 0 < ρ) {q : ℂ × ℝ} (hq : q ∈ f.source)
    (hqN : ∀ i, f q ∉ N.handle i '' closedBall 0 H.core) :
    ∃ k : ℝ, 0 < k ∧ N.vector (N.field (f q)) (f q) =
      (σ * k) • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f q (q.1, -2 * q.2) := by
  have h1 : IsClosed (⋃ i, N.handle i '' closedBall 0 H.core) := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall 0 H.core).image_of_continuousOn ((N.handle i).continuousOn.mono
      ((closedBall_subset_ball hB).trans (N.isScaled i).source_eq.ge))).isClosed
  have h2 : ∀ᶠ x in 𝓝 (f q), N.form x = F₀.form x := by
    filter_upwards [h1.isOpen_compl.mem_nhds fun h => (mem_iUnion.1 h).elim hqN] with x hx
    rw [hF₀]
    exact N.form_eq x fun i hi => hx (mem_iUnion.2 ⟨i, hi⟩)
  obtain ⟨k, hk, h3⟩ := ExactField.exists_vector_eq_smul_vector (F := F₀) (N := N.toExactField)
    (extDeriv_congr_of_eventuallyEq h2)
  refine ⟨k / (2 * ρ), by positivity, h3.trans ?_⟩
  rw [hf.mfderiv_apply q hq, hf.field_apply q hq, ← F₀.coord_symm_apply, ← F₀.coord_symm_apply,
    ← map_smul, ← map_smul]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i <;> simp <;> field_simp

/-- The lines behind the pages do not meet the cores of the handles. -/
theorem AlignedField.line_notMem_core (N : AlignedField F A H P ν ε δ μ B) (hB : H.core < B)
    {i j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) :
    N.line j p ∉ N.handle i '' closedBall 0 H.core := fun h => by
  obtain rfl | hij := eq_or_ne i j
  · exact N.line_notMem i p hp (image_mono (closedBall_subset_closedBall (H.le_radius 0 le_rfl)) h)
  · obtain ⟨q, hq, h⟩ := h
    have h1 := (N.handle i).map_source ((N.isScaled i).source_eq ▸ closedBall_subset_ball hB hq)
    exact disjoint_left.1 (N.disjoint hij) (Or.inl h1) (Or.inr ⟨p, hp, h.symm⟩)

/-- The lines behind the pages are lines of the linear field in the flat balls. -/
theorem AlignedField.HasFlatLines.exists_flatPoint
    {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (hN : N.HasFlatLines ρ r f)
    (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j)) (hρ : 0 < ρ) (hw : 0 < w)
    (hr : r ^ 2 + (w * r / (π * ρ ^ 2)) ^ 2 < 1) (j : Fin g ⊕ Fin g) {p : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) :
    N.line j p ∈ (f j).target ∧ ∃ R, 0 < R ∧
      (f j).symm (N.line j p) = flatPoint (zeroSign j) ρ w R p.1 ∧
      ∀ l > 0, ρ ^ 2 * l ^ 3 = μ ^ 2 → ∀ s, 0 ≤ s → H.radius s ≤ B → p.2 ≤ N.delay j - μ * s →
        l * H.radius s ≤ R := by
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  obtain ⟨R, hR, hpR, h1, h2⟩ := hN j p hp
  have hs : flatPoint (zeroSign j) ρ w R p.1 ∈ (f j).source := by
    rw [(hf j).source_eq]
    change ‖(flatPoint (zeroSign j) ρ w R p.1).1‖ ^ 2 +
      (zeroSign j * w * p.1.im / (π * ρ ^ 2 * R ^ 2)) ^ 2 < 1
    have hr0 : 0 < r := hR.1.trans_le hR.2
    have h3 : (zeroSign j * w * p.1.im / (π * ρ ^ 2 * R ^ 2)) ^ 2 =
        (w * (|p.1.im| / R ^ 2) / (π * ρ ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow w, div_pow, sq_abs, sq (zeroSign j), hσ]
      field_simp
    have h4 : |p.1.im| / R ^ 2 ≤ r := (div_le_iff₀ (pow_pos hR.1 2)).2 hpR.le
    rw [norm_flatPoint_fst ρ hR.1.le p.1, h3]
    refine lt_of_le_of_lt (add_le_add (pow_le_pow_left₀ hR.1.le hR.2 2) ?_) hr
    gcongr
  exact ⟨h1 ▸ (f j).map_source hs, R, hR.1, (congrArg (f j).symm h1).trans ((f j).left_inv hs), h2⟩

/-- **The lines behind the pages** in the coordinates of a flat ball. -/
theorem AlignedField.HasFlatLines.exists_fderiv_eq [T2Space M]
    {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (hN : N.HasFlatLines ρ r f)
    (hB : H.core < B) (hF₀ : F₀.form = F.form) (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j))
    (hρ : 0 < ρ) (hw : 0 < w) (hr : r ^ 2 + (w * r / (π * ρ ^ 2)) ^ 2 < 1) (j : Fin g ⊕ Fin g)
    {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) :
    N.line j p ∈ (f j).target ∧ ∃ q : ℂ × ℝ, (f j).symm (N.line j p) = q ∧
      ContDiffAt ℝ ∞ ((f j).symm ∘ N.line j) p ∧ 0 < ‖q.1‖ ∧
      q = flatPoint (zeroSign j) ρ w ‖q.1‖ p.1 ∧
      ∃ k : ℝ, 0 < k ∧ fderiv ℝ ((f j).symm ∘ N.line j) p (0, 1) = -k • (q.1, -2 * q.2) := by
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  obtain ⟨ht, R, hR, h3, -⟩ := hN.exists_flatPoint hf hρ hw hr j hp
  have h2 : ‖(flatPoint (zeroSign j) ρ w R p.1).1‖ = R := norm_flatPoint_fst ρ hR.le p.1
  have hs : flatPoint (zeroSign j) ρ w R p.1 ∈ (f j).source := h3 ▸ (f j).map_target ht
  have h1 : N.line j p = f j (flatPoint (zeroSign j) ρ w R p.1) := h3 ▸ ((f j).right_inv ht).symm
  have hc := (hf j).isSmoothChart
  have h4 := (N.isLineStrip j).contMDiffAt p hp
  have hn : ContDiffAt ℝ ∞ ((f j).symm ∘ N.line j) p :=
    ((hc.contMDiffOn_symm.contMDiffAt ((f j).open_target.mem_nhds ht)).comp p h4).contDiffAt
  refine ⟨ht, _, h3, hn, h2.symm ▸ hR, by rw [h2], ?_⟩
  obtain ⟨k, hk, h5⟩ := (N.isLineStrip j).exists_smul p hp
  obtain ⟨k', hk', h6⟩ := N.exists_vector_eq_smul hB hF₀ (hf j) hρ hs
    fun i => h1 ▸ N.line_notMem_core hB hp
  refine ⟨k * k', mul_pos hk hk', ?_⟩
  set q := flatPoint (zeroSign j) ρ w R p.1 with hq
  have h7 : f j ∘ (f j).symm ∘ N.line j =ᶠ[𝓝 p] N.line j := by
    filter_upwards [h4.continuousAt.preimage_mem_nhds ((f j).open_target.mem_nhds ht)] with p' hp'
      using (f j).right_inv hp'
  have h8 := (hc.mdifferentiable.mdifferentiableAt ((f j).map_target ht)).hasMFDerivAt.comp p
    (hn.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have h9 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p (0, 1) = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) q
      (fderiv ℝ ((f j).symm ∘ N.line j) p (0, 1)) := by
    rw [← h7.mfderiv_eq, h8.mfderiv]
    exact congrArg (fun q' => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) q'
      (fderiv ℝ ((f j).symm ∘ N.line j) p (0, 1))) h3
  refine hc.mdifferentiable.mfderiv_injective hs (h9.symm.trans (h5.trans ?_))
  have h10 : N.vector (N.field (N.line j p)) (N.line j p) =
      (zeroSign j * k') • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) q (q.1, -2 * q.2) := by
    rw [← h6, h1]
  have h11 (D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (v : ℂ × ℝ) :
      (-zeroSign j * k) • (zeroSign j * k') • D v = D (-(k * k') • v) := by
    rw [smul_smul, map_smul]
    congr 1
    linear_combination -k * k' * hσ
  exact (congrArg ((-zeroSign j * k) • ·) h10).trans (h11 _ _)

end SeibergWitten.HeegaardPlug
