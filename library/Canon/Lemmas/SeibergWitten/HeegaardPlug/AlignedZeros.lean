/-
The zeros of aligned fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedDirection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CubicZero

/-!
# The zeros of aligned fields

Near the zeros of an aligned field the metric is flat. In suitable coordinates the field is, up to
the sign, `(c x ^ 3, (1 - 3 c x ^ 2) y, -z)`. The fields between a linear zero and this one have a
linear part, too.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_isCubicZero`: the coordinates.
* `SeibergWitten.HeegaardPlug.AlignedField.isSimpleZero`: the zeros are simple.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The zeros of the fields between a linear one and that of the handle. -/
theorem AlignedField.exists_isCubicZero (N : AlignedField F A H P ν ε δ μ B) (hB : 0 < B) : ∃ k > 0,
    ∃ f : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M, (∀ j, f j 0 = N.handle j 0) ∧
      ∀ (G : ExactField o) (s : ℝ) (j), G.frame = N.frame → (∀ p ∈ ball 0 1 ∩ ball 0 B,
        G.field (N.handle j p) =
          zeroSign j • ((1 - s) • ![p 0 / 2, p 1 / 2, -p 2] + s • H.field p)) →
        G.IsCubicZero (zeroSign j) μ ((1 - s) / 2) (s * k) (f j) := by
  obtain ⟨k, hk, h1⟩ := H.isRayProfile.eventually_eq
  let K : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearEquiv.toContinuousLinearEquiv
    { toFun := spacePoint
      invFun := fun p => (⟨p 0, p 1⟩, p 2)
      map_add' := isBoundedLinearMap_spacePoint.map_add
      map_smul' := isBoundedLinearMap_spacePoint.map_smul
      left_inv := fun p => by simp [spacePoint]
      right_inv := fun p => by ext k; fin_cases k <;> rfl }
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), H.speed t = k * t ^ 3 ∧ deriv H.speed t = 3 * k * t ^ 2 ∧
      H.rate t = 1 := by
    have h4 : ContinuousAt (fun t : ℝ => k * t ^ 3) 0 := by fun_prop
    filter_upwards [h1, h4.eventually_lt_const (by simp : _ < (1 : ℝ)), EventuallyEq.deriv h1]
      with t h5 h7 h8
    refine ⟨h5, h8.trans ?_, H.isRayProfile.rate_eq_one t (h5 ▸ h7)⟩
    simp
    ring
  have h3 : ∀ᶠ p : ℂ × ℝ in 𝓝 0, ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 := by
    have h3 : ContinuousAt (fun p : ℂ × ℝ => ‖p.1‖ ^ 2 + p.2 ^ 2) 0 := by fun_prop
    exact h3.eventually_lt_const (by simp)
  have h4 : ContinuousAt (fun p : ℂ × ℝ => p.1.re) 0 := by fun_prop
  obtain ⟨r, hr, h5⟩ := eventually_nhds_iff_ball.1 (h3.and (h4.eventually h2))
  let f (j : Fin g ⊕ Fin g) :=
    (K.toHomeomorph.toOpenPartialHomeomorph.trans (N.handle j)).restr (ball 0 r)
  have hf (j : Fin g ⊕ Fin g) {p : ℂ × ℝ} (hp : p ∈ (f j).source) :
      K p ∈ (N.handle j).source ∧ p ∈ ball 0 r := ⟨hp.1.2, interior_subset hp.2⟩
  refine ⟨k, hk, f, fun j => congrArg (N.handle j) (map_zero K), fun G s j hG hGs => ?_⟩
  have h := N.isScaled j
  refine ⟨⟨?_, ?_⟩, ?_, fun p hp v => ?_, fun p hp => ?_⟩
  · exact h.isSmoothChart.contMDiffOn.comp K.contDiff.contMDiff.contMDiffOn fun p hp => (hf j hp).1
  · exact K.symm.contDiff.contMDiff.comp_contMDiffOn
      (h.isSmoothChart.contMDiffOn_symm.mono fun x hx => hx.1.1)
  · refine ⟨⟨trivial, ?_⟩, ?_⟩
    · change K 0 ∈ (N.handle j).source
      rw [map_zero, h.source_eq]
      exact mem_ball_self hB
    · rw [isOpen_ball.interior_eq]
      exact mem_ball_self hr
  · have hp' : K p ∈ ball 0 B := h.source_eq ▸ (hf j hp).1
    have h6 := (h.isSmoothChart.contMDiffOn.contMDiffAt
      ((N.handle j).open_source.mem_nhds (hf j hp).1)).mdifferentiableAt (by simp)
    have h7 := mfderiv_comp_apply p h6 K.differentiableAt.mdifferentiableAt v
    rw [ExactField.vector, hG]
    refine h7.trans ((congrArg (mfderiv (𝓡 3) (𝓡 3) (N.handle j) (K p))
      (H.isFlatRay.mfderiv_apply p (.inl (h5 p (hf j hp).2).1) v)).trans
        ((map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)))
    refine (map_smul _ _ _).trans ((congrArg (_ • ·) (h.mfderiv_frame (K p) hp' k)).trans
      ((smul_smul _ _ _).trans (congrArg (· • N.frame k (f j p)) ?_)))
    fin_cases k <;> simp [mul_comm]
  · obtain ⟨h6, h8, h9, h10⟩ := h5 p (hf j hp).2
    have h11 : K p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _)]
      exact (norm_spacePoint_sq p).trans_lt h6
    refine (hGs (K p) ⟨h11, h.source_eq ▸ (hf j hp).1⟩).trans ?_
    rw [show H.field (K p) = _ from H.isFlatRay.field_apply p (.inl h6), one_smul, h8, h9, h10]
    congr 1
    ext i
    change _ * ![p.1.re / 2, p.1.im / 2, -p.2] i + _ = _
    fin_cases i <;> simp <;> ring

/-- **The zeros of aligned fields are simple.** -/
theorem AlignedField.isSimpleZero (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hB : 0 < B)
    (j : Fin g ⊕ Fin g) :
    N.toExactField.IsSimpleZero (SignType.sign (-zeroSign j)) (N.handle j 0) := by
  obtain ⟨k, hk, f, hf, h⟩ := N.exists_isCubicZero hB
  rw [← hf j]
  refine (h N.toExactField 1 j rfl fun p hp => ?_).isSimpleZero ?_ hμ (by simp) (by simp)
    (by simpa using hk.le) (by simpa using hk)
  · rw [(N.isScaled j).field_apply p hp.2, sub_self, zero_smul, zero_add, one_smul]
  · obtain i | i := j <;> simp [zeroSign]

end SeibergWitten.HeegaardPlug
