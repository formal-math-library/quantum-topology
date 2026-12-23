/-
Derivatives of sections that are positive multiples of each other.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Conormal
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalFactor

/-!
# Derivatives of positive multiples

Two normal sections of one holomorphic curve that are positive multiples of each other, up to terms
of second order, have the same derivative along the curve.

## Main result

* `SeibergWitten.VortexSurface.IsNormalSection.pathDeriv_eq`: the derivatives are equal.
-/

open Filter Manifold Set SeibergWitten.LargeField SeibergWitten.VortexLine Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Multiples

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [I.Boundaryless]

/-- The derivative of a multiple of a function on a manifold. -/
theorem exists_mfderiv_eq_smul {f g : M → F} {x : M} {f' g' : E →L[ℝ] F}
    (hf : HasMFDerivAt I 𝓘(ℝ, F) f x f') (hg : HasMFDerivAt I 𝓘(ℝ, F) g x g') (h0 : g x = 0)
    {C d : ℝ} (h : ∀ᶠ y in 𝓝 x, ∃ c ∈ Icc d C, ‖f y - c • g y‖ ≤ C * ‖g y‖ ^ 2) (v : E) :
    ∃ c ∈ Icc d C, f' v = c • g' v := by
  have h1 : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
  have h2 (k : M → F) (k' : E →L[ℝ] F) (hk : HasMFDerivAt I 𝓘(ℝ, F) k x k') :
      HasFDerivAt (k ∘ (extChartAt I x).symm) k' (extChartAt I x x) := by
    have h3 : HasFDerivWithinAt (k ∘ (extChartAt I x).symm) k' (range I) (extChartAt I x x) := hk.2
    rwa [I.range_eq_univ, hasFDerivWithinAt_univ] at h3
  refine exists_fderiv_eq_smul (h2 f f' hf) (h2 g g' hg) ?_ ?_ v
  · rw [Function.comp_apply, h1, h0]
  · have h3 := continuousAt_extChartAt_symm (I := I) x
    rw [ContinuousAt, h1] at h3
    exact h3.eventually h

end Multiples

/-- Linear maps onto a subspace whose adjoints are isometries on it are equal, if they are positive
multiples of each other on each vector. -/
theorem eq_of_forall_exists_smul {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A B : E →L[ℝ] F} {L : Submodule ℝ F} (hA : ∀ x, A x ∈ L) (hB : ∀ x, B x ∈ L)
    (hA1 : ∀ w ∈ L, ‖A.adjoint w‖ = ‖w‖) (hB1 : ∀ w ∈ L, ‖B.adjoint w‖ = ‖w‖)
    (h : ∀ x, ∃ c : ℝ, 0 < c ∧ A x = c • B x) : A = B := by
  have h1 (A : E →L[ℝ] F) (hA : ∀ x, A x ∈ L) (hA1 : ∀ w ∈ L, ‖A.adjoint w‖ = ‖w‖) {w : F}
      (hw : w ∈ L) : A (A.adjoint w) = w := by
    have h2 : ∀ w' ∈ L, ⟪A (A.adjoint w) - w, w'⟫ = 0 := by
      intro w' hw'
      rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right,
        real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
        real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
        hA1 _ hw, hA1 _ hw', hA1 _ (L.add_mem hw hw'), sub_self]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 (h2 _ (L.sub_mem (hA _) hw)))
  have h2 (A B : E →L[ℝ] F) (hA : ∀ x, A x ∈ L) (hB : ∀ x, B x ∈ L)
      (hA1 : ∀ w ∈ L, ‖A.adjoint w‖ = ‖w‖) (hB1 : ∀ w ∈ L, ‖B.adjoint w‖ = ‖w‖)
      (h : ∀ x, A x = 0 → B x = 0) (x : E) : ‖B x‖ ≤ ‖A x‖ := by
    have h3 (y : E) : ‖B y‖ ≤ ‖y‖ := by
      have h4 : ‖B y‖ * ‖B y‖ ≤ ‖y‖ * ‖B y‖ := by
        rw [← real_inner_self_eq_norm_mul_norm, ← ContinuousLinearMap.adjoint_inner_right]
        exact (real_inner_le_norm _ _).trans_eq (by rw [hB1 _ (hB y)])
      rcases (norm_nonneg (B y)).eq_or_lt with h5 | h5
      · rw [← h5]
        exact norm_nonneg y
      · exact le_of_mul_le_mul_right h4 h5
    have h4 := h (x - A.adjoint (A x)) (by rw [map_sub, h1 A hA hA1 (hA x), sub_self])
    rw [map_sub, sub_eq_zero] at h4
    rw [h4]
    exact (h3 _).trans_eq (hA1 _ (hA x))
  ext x
  obtain ⟨c, hc, h3⟩ := h x
  have h4 := h2 A B hA hB hA1 hB1 (fun x hx => by
    obtain ⟨c, hc, h3⟩ := h x
    rw [hx] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left hc.ne') x
  have h5 := h2 B A hB hA hB1 hA1 (fun x hx => by
    obtain ⟨c, hc, h3⟩ := h x
    rw [h3, hx, smul_zero]) x
  rw [h3, norm_smul, Real.norm_of_nonneg hc.le] at h4 h5
  rcases (norm_nonneg (B x)).eq_or_lt with h6 | h6
  · rw [h3, norm_eq_zero.1 h6.symm, smul_zero]
  · have h7 : c = 1 := le_antisymm (by nlinarith) (by nlinarith)
    rw [h3, h7, one_smul]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}

/-- **Normal sections that are positive multiples** of each other have the same derivative at the
zeros. -/
theorem IsNormalSection.pathDeriv_eq {Ω Ω₁ : Set (ℝ × Y)} {σ P B σ₁ P₁ B₁ : ℝ → Y → ℍ[ℝ]}
    (h : IsNormalSection he u v Ω σ P B) (h₁ : IsNormalSection he u v Ω₁ σ₁ P₁ B₁)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : ℝ × Y => v q.1 q.2) {p : ℝ × Y}
    (hp : p ∈ Ω) (hp₁ : p ∈ Ω₁) (h0 : σ p.1 p.2 = 0) (h0' : σ₁ p.1 p.2 = 0) {C d : ℝ} (hd : 0 < d)
    (hc : ∀ᶠ q in 𝓝 p, ∃ c ∈ Icc d C,
      ‖σ q.1 q.2 - c • σ₁ q.1 q.2‖ ≤ C * ‖σ₁ q.1 q.2‖ ^ 2) (a : ℍ[ℝ]) :
    pathDeriv e σ p.1 p.2 a = pathDeriv e σ₁ p.1 p.2 a := by
  have h1 (σ P B : ℝ → Y → ℍ[ℝ]) (Ω : Set (ℝ × Y)) (h : IsNormalSection he u v Ω σ P B)
      (hp : p ∈ Ω) (h0 : σ p.1 p.2 = 0) :
      (∀ a, derivMap e σ p a ∈ lineSpace (v p.1 p.2) (direction he u p.2)) ∧
        ∀ w ∈ lineSpace (v p.1 p.2) (direction he u p.2), ‖(derivMap e σ p).adjoint w‖ = ‖w‖ := by
    refine ⟨fun a => ?_, fun w hw => ?_⟩
    · rw [derivMap_apply]
      exact imQ_mul_pathDeriv hn hv (h.contMDiff.mdifferentiableAt (by simp))
        (.of_forall fun q => h.imQ_mul q.1 q.2) h0 a
    · obtain ⟨C, hC⟩ := h.exists_normalVector_le
      have h2 := hC p.1 p.2 hp w hw
      rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero,
        normalVector_eq_adjoint] at h2
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  have h2 := h1 σ P B Ω h hp h0
  have h3 := h1 σ₁ P₁ B₁ Ω₁ h₁ hp₁ h0'
  have h4 := exists_mfderiv_eq_smul
    (h.contMDiff.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
    (h₁.contMDiff.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt h0' hc
  have h5 := eq_of_forall_exists_smul h2.1 h3.1 h2.2 h3.2 fun a => by
    obtain ⟨c, hc, h5⟩ := h4 (tangentVector e p a)
    refine ⟨c, hd.trans_le hc.1, ?_⟩
    rw [derivMap_apply, derivMap_apply, pathDeriv_eq_mfderiv
      (h.contMDiff.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt, pathDeriv_eq_mfderiv
      (h₁.contMDiff.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt]
    exact h5
  rw [← derivMap_apply, h5, derivMap_apply]

end SeibergWitten.VortexSurface
