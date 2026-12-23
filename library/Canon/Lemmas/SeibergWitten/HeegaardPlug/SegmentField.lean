/-
The fields between the field of a plug and an aligned field, near the zeros.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Energy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck

/-!
# Fields between a plug and an aligned field

The handles of an aligned field lie in the flat balls about the zeros of the field of a plug. In the
coordinates of a handle the lines of the plug are those of a linear zero. So near the zeros we know
all fields between the two.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.extDeriv_form_eq`: one-forms with the same two-form.
* `SeibergWitten.HeegaardPlug.ExactField.exists_vector_eq_add`: the directions of these fields.
* `SeibergWitten.HeegaardPlug.AlignedField.IsFlat.exists_eq`: handles in flat coordinates.
* `SeibergWitten.HeegaardPlug.AlignedField.field_handle`: the fields near the zeros.
-/

open Complex Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

/-- Differentials do not change the two-form. -/
theorem ExactField.extDeriv_form_eq {G G' : ExactField o} {t : ℝ} {u u' : M → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hu' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u')
    (h : G'.form = G.form + differential (𝓡 3) u + t • differential (𝓡 3) u') :
    extDeriv (𝓡 3) G'.form = extDeriv (𝓡 3) G.form := by
  have hd {u : M → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) :
      extDeriv (𝓡 3) (differential (𝓡 3) u) = 0 := extDeriv_extDeriv (isSmoothForm_functionForm hu)
  rw [h, extDeriv_add (G.isSmoothForm.add (isSmoothForm_differential hu))
    ((isSmoothForm_differential hu').const_smul t),
    extDeriv_add G.isSmoothForm (isSmoothForm_differential hu), Manifold.extDeriv_smul, hd hu,
    hd hu', smul_zero, add_zero, add_zero]

/-- The direction of a field between two others. -/
theorem ExactField.exists_vector_eq_add {F G G' : ExactField o} {x : M} {s : ℝ}
    (hG : G.frame = G'.frame) (h : extDeriv (𝓡 3) G'.form x =
      (1 - s) • extDeriv (𝓡 3) F.form x + s • extDeriv (𝓡 3) G.form x) :
    ∃ k : ℝ, 0 < k ∧ G'.vector (G'.field x) x =
      ((1 - s) * k) • F.vector (F.field x) x + s • G.vector (G.field x) x := by
  obtain ⟨E, hE, hEF⟩ := exists_exactField G'.isPositiveFrame F.isSmoothForm
  obtain ⟨k, hk, h1⟩ := exists_vector_eq_smul_vector (F := F) (N := E) (x := x) (by rw [hEF])
  refine ⟨k, hk, ?_⟩
  have h2 : G'.field x = (1 - s) • E.field x + s • G.field x := by
    funext i
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, G'.field_apply, E.field_apply, G.field_apply, h,
      hE, hEF, hG]
    rfl
  have h3 (a : Fin 3 → ℝ) : G'.vector a x = E.vector a x := by rw [vector, vector, hE]
  have h4 (a : Fin 3 → ℝ) : G'.vector a x = G.vector a x := by rw [vector, vector, hG]
  rw [h2, mul_smul, ← h1, ← h3, ← h4]
  simp only [← G'.coord_symm_apply, map_add, map_smul]

namespace AlignedField

variable {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {F₀ : ExactField o} {ρ : ℝ}
  {f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}

/-- The handles in the flat balls about the zeros. -/
theorem IsFlat.exists_eq (hN : N.IsFlat ρ f) (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j))
    (j : Fin g ⊕ Fin g) : ∃ (k : ℂ) (l : ℝ), 0 < l ∧ k.re ^ 2 + k.im ^ 2 = l ^ 2 ∧
      ρ ^ 2 * l ^ 3 = μ ^ 2 ∧ ∀ q : ℂ × ℝ, spacePoint q ∈ ball 0 B →
        (k * q.1, l * q.2) ∈ (f j).source ∧ N.handle j (spacePoint q) = f j (k * q.1, l * q.2) ∧
        ∀ v : ℂ × ℝ, mfderiv (𝓡 3) (𝓡 3) (N.handle j) (spacePoint q) (spacePoint v) =
          mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) (k * q.1, l * q.2) (k * v.1, l * v.2) := by
  obtain ⟨l, α, hl, hρl, h⟩ := hN j
  have hk : ‖(l * exp (α * I) : ℂ)‖ = l := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hl.le]
  have hs (q : ℂ × ℝ) (hq : spacePoint q ∈ ball 0 B) :
      (l * exp (α * I) * q.1, l * q.2) ∈ (f j).source := by
    have h1 : ‖(l * exp (α * I) * q.1 : ℂ)‖ ^ 2 + (l * q.2) ^ 2 = (l * ‖spacePoint q‖) ^ 2 := by
      rw [norm_mul, hk, mul_pow l ‖spacePoint q‖, norm_spacePoint_sq]
      ring
    rw [(hf j).source_eq]
    exact h1.trans_lt (pow_lt_one₀ (by positivity) (h q hq).1 two_ne_zero)
  refine ⟨l * exp (α * I), l, hl, ?_, hρl, fun q hq => ⟨hs q hq, (h q hq).2, fun v => ?_⟩⟩
  · rw [← normSq_add_mul_I, re_add_im, normSq_eq_norm_sq, hk]
  · let L : ℂ × ℝ →L[ℝ] ℂ × ℝ := (ContinuousLinearMap.mul ℝ ℂ (l * exp (α * I))).prodMap
      (ContinuousLinearMap.mul ℝ ℝ l)
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => N.handle j (spacePoint q)) q
        ((mfderiv (𝓡 3) (𝓡 3) (N.handle j) (spacePoint q)).comp
          isBoundedLinearMap_spacePoint.toContinuousLinearMap) := by
      refine HasMFDerivAt.comp q (MDifferentiableAt.hasMFDerivAt ?_)
        isBoundedLinearMap_spacePoint.hasFDerivAt.hasMFDerivAt
      exact ((N.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt ((N.handle j).open_source.mem_nhds
        ((N.isScaled j).source_eq ▸ hq))).mdifferentiableAt (by simp)
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => f j (L q)) q
        ((mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f j) (L q)).comp L) := by
      refine HasMFDerivAt.comp q (MDifferentiableAt.hasMFDerivAt ?_) L.hasFDerivAt.hasMFDerivAt
      exact ((hf j).isSmoothChart.contMDiffOn.contMDiffAt ((f j).open_source.mem_nhds
        (hs q hq))).mdifferentiableAt (by simp)
    have h3 : (fun q => N.handle j (spacePoint q)) =ᶠ[𝓝 q] fun q => f j (L q) := by
      filter_upwards [isBoundedLinearMap_spacePoint.continuous.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds hq)] with q hq
      exact (h q hq).2
    exact congrArg (fun D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D v)
      (hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq h3))

/-- In the coordinates of a handle the field of the plug is that of a linear zero. -/
theorem IsFlat.vector_field (hN : N.IsFlat ρ f) (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j))
    (hρ : 0 < ρ) (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) :
    F₀.vector (F₀.field (N.handle j p)) (N.handle j p) =
      (zeroSign j / (2 * ρ)) • mfderiv (𝓡 3) (𝓡 3) (N.handle j) p !₂[p 0, p 1, -2 * p 2] := by
  obtain ⟨q, rfl⟩ := exists_spacePoint p
  obtain ⟨k, l, -, -, -, hq⟩ := hN.exists_eq hf j
  obtain ⟨hqs, hqf, hqv⟩ := hq q hp
  have h1 : !₂[spacePoint q 0, spacePoint q 1, -2 * spacePoint q 2] = spacePoint (q.1, -2 * q.2) :=
    rfl
  rw [h1, hqv, (hf j).mfderiv_apply _ hqs, hqf, (hf j).field_apply _ hqs, ← F₀.coord_symm_apply,
    ← F₀.coord_symm_apply, ← map_smul]
  congr 1
  ext i
  fin_cases i <;> simp <;> field_simp

/-- Near the zeros the fields between `F` and the aligned field `N` are combinations of the linear
field and that of the handle. -/
theorem field_handle (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hF₀ : F₀.form = F.form)
    (hf : ∀ j, F₀.IsFlatZero (zeroSign j) ρ (f j)) (hN : N.IsFlat ρ f) {G : ExactField o} {s : ℝ}
    (hG : G.frame = N.frame) {j : Fin g ⊕ Fin g} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 1 ∩ ball 0 B) (h : extDeriv (𝓡 3) G.form (N.handle j p) =
      (1 - s) • extDeriv (𝓡 3) F.form (N.handle j p) + s • extDeriv (𝓡 3) N.form (N.handle j p)) :
    G.field (N.handle j p) =
      zeroSign j • ((1 - s) • ![p 0 / 2, p 1 / 2, -p 2] + s • H.field p) := by
  obtain ⟨q, rfl⟩ := exists_spacePoint p
  obtain ⟨k, l, hl, hk, hρ, hq⟩ := hN.exists_eq hf j
  obtain ⟨hqs, hqf, hqv⟩ := hq q hp.2
  set x := N.handle j (spacePoint q) with hx
  -- the frame of the aligned field
  have h1 (i : Fin 3) (v : ℂ × ℝ) (hv : spacePoint v = EuclideanSpace.single i (1 : ℝ)) :
      N.frame i x =
        F₀.vector ![ρ / μ * (k * v.1).re, ρ / μ * (k * v.1).im, ρ / μ * (l * v.2)] x := by
    have h1 := (N.isScaled j).mfderiv_frame _ hp.2 i
    rw [H.frame_eq_single hp.1, ← hv, hqv, (hf j).mfderiv_apply _ hqs] at h1
    have h2 : F₀.vector ![ρ * (k * v.1).re, ρ * (k * v.1).im, ρ * (l * v.2)] x =
        μ • N.frame i x :=
      (congrArg (fun x => (F₀.vector ![ρ * (k * v.1).re, ρ * (k * v.1).im, ρ * (l * v.2)] x :
        EuclideanSpace ℝ (Fin 3))) hqf).trans h1
    rw [← inv_smul_smul₀ hμ.ne' (N.frame i x), ← h2, ← F₀.coord_symm_apply, ← F₀.coord_symm_apply,
      ← map_smul]
    congr 1
    ext i
    fin_cases i <;> simp <;> ring
  have h2 : F₀.field x = (zeroSign j / 2) • ![(k * q.1).re, (k * q.1).im, -2 * (l * q.2)] := by
    rw [hqf, (hf j).field_apply _ hqs]
  have h3 := h1 0 (1, 0) (by ext i; fin_cases i <;> simp [spacePoint])
  have h4 := h1 1 (I, 0) (by ext i; fin_cases i <;> simp [spacePoint])
  have h5 := h1 2 (0, 1) (by ext i; fin_cases i <;> simp [spacePoint])
  have h6 (a b : Fin 3 → ℝ) : extDeriv (𝓡 3) F₀.form x ![F₀.vector a x, F₀.vector b x] =
      F₀.field x ⬝ᵥ (a ⨯₃ b) := F₀.extDeriv_apply x a b
  have hρ0 : ρ ≠ 0 := fun h7 => hμ.ne' (by simpa [h7] using hρ.symm)
  have h7 : ρ ^ 2 * l / μ ^ 2 * (k.re ^ 2 + k.im ^ 2) = 1 := by
    rw [hk, ← hρ]
    field_simp
  funext i
  rw [G.field_apply, h, hG, ← hF₀]
  change (1 - s) * _ + s * extDeriv (𝓡 3) N.form x ![N.frame (i + 1) x, N.frame (i + 2) x] = _
  rw [← N.field_apply, (N.isScaled j).field_apply _ hp.2]
  fin_cases i
  · change (1 - s) * extDeriv (𝓡 3) F₀.form x ![N.frame 1 x, N.frame 2 x] + _ = _
    rw [h4, h5, h6, h2]
    simp [cross_apply, spacePoint, Matrix.vecHead, Matrix.vecTail]
    linear_combination (1 - s) * zeroSign j * q.1.re / 2 * h7
  · change (1 - s) * extDeriv (𝓡 3) F₀.form x ![N.frame 2 x, N.frame 0 x] + _ = _
    rw [h3, h5, h6, h2]
    simp [cross_apply, spacePoint, Matrix.vecHead, Matrix.vecTail]
    linear_combination (1 - s) * zeroSign j * q.1.im / 2 * h7
  · change (1 - s) * extDeriv (𝓡 3) F₀.form x ![N.frame 0 x, N.frame 1 x] + _ = _
    rw [h3, h4, h6, h2]
    simp [cross_apply, spacePoint, Matrix.vecHead, Matrix.vecTail]
    linear_combination -(1 - s) * zeroSign j * q.2 * h7

end AlignedField

end SeibergWitten.HeegaardPlug
