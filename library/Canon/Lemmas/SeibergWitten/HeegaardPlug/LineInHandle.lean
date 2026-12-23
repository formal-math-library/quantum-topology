/-
The lines behind the pages in the ball of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckRise
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingField

/-!
# The lines in the ball of a handle

The lines behind the pages of an aligned field run into the handles. In the plane of a handle they
are the lines of the neck.

## Main results

* `SeibergWitten.HeegaardPlug.Handle.exists_neckPoint_eq`: the plane of a handle.
* `SeibergWitten.HeegaardPlug.AlignedField.eq_neckPoint`: the lines in this plane.
-/

open Complex HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The points of the plane of a handle are in its neck, or near the zero. -/
theorem Handle.exists_neckPoint_eq {w d : ℝ} (H : Handle w d) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 2 = 0) {a : ℝ} (ha : H.radius a < ‖p‖) :
    ∃ x t : ℝ, a < t ∧ H.radius t = ‖p‖ ∧ neckPoint w H.radius (x, t) = p := by
  obtain ⟨T, hT, hT'⟩ := ((Filter.eventually_ge_atTop a).and
    (H.tendsto_radius.eventually_ge_atTop ‖p‖)).exists
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT H.contDiff_radius.continuous.continuousOn
    ⟨ha.le, hT'⟩
  set z : ℂ := ⟨p 0, p 1⟩
  have hz : ‖z‖ = ‖p‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← normSq_eq_norm_sq, normSq_apply, hp]
    simp [z, sq]
  refine ⟨z.arg * w / (2 * π), t, H.strictMono_radius.lt_iff_lt.1 (ha.trans_eq ht.symm), ht, ?_⟩
  have h1 := H.period_ne_zero
  have h2 : 2 * π * ((z.arg * w / (2 * π) : ℝ) : ℂ).re / w = z.arg := by
    rw [ofReal_re]
    field_simp
  rw [neckPoint_eq, h2, ht, ← hz, norm_mul_cos_arg, norm_mul_sin_arg, ofReal_im, mul_zero,
    zero_div]
  ext k
  fin_cases k
  exacts [rfl, rfl, hp.symm]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- In the plane of a handle the lines behind the pages are those of the neck. -/
theorem AlignedField.eq_neckPoint (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hδ : 0 < δ)
    (j : Fin g ⊕ Fin g) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) (hp2 : p 2 = 0)
    (hpd : ‖p‖ ≤ H.radius (d + 2)) {r t : ℝ} (ht : t ∈ Ico 0 (N.delay j))
    (h : N.line j (r, t) = N.handle j p) :
    p = neckPoint w H.radius (r, (N.delay j - t) / μ) := by
  have hdom {r t : ℝ} (ht : t ∈ Ico 0 (N.delay j)) :
      ((r : ℂ), t) ∈ lineDomain δ μ (-δ) (N.delay j) :=
    ⟨⟨by linarith [ht.1], ht.2⟩, by simpa using mul_pos hδ (Real.exp_pos _)⟩
  obtain ⟨x, τ, hτ, h1, rfl⟩ := H.exists_neckPoint_eq hp2 (a := 0) <| by
    by_contra! h1
    exact N.line_notMem j (r, t) (hdom ht) ⟨p, mem_closedBall_zero_iff.2 h1, h.symm⟩
  have h2 := H.strictMono_radius.le_iff_le.1 (h1.trans_le hpd)
  have h3 := N.line_eq_handle j x τ hτ (by simpa using pow_pos (H.stretch_pos τ) 2) hp
  rw [ofReal_im, ofReal_zero, mul_zero, zero_mul, add_zero, ofReal_re, ← h,
    (N.isLineStrip j).eq_iff _ _ (hdom ⟨by nlinarith [N.lt_delay j], by nlinarith⟩) (hdom ht)] at h3
  obtain ⟨k, hk⟩ := h3
  have h4 : (r : ℂ) = x + k * w := congrArg Prod.fst hk
  have h5 : t = N.delay j - μ * τ := congrArg Prod.snd hk
  rw [← neckPoint_add_period H.period_ne_zero H.radius k, h4, h5]
  simp [hμ.ne']

end SeibergWitten.HeegaardPlug
