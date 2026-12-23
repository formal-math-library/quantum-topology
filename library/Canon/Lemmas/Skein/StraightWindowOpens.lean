/-
Straight windows of bands in an open subset of Euclidean three-space.
-/
import Canon.Lemmas.Skein.StraightWindow

/-!
# Straight windows of bands in an open subset of `ℝ³`

The statement of `Skein.exists_straight_window` for the framed links of an open subset `U` of
`ℝ³`, with the chart given as a map `χ` of `ℝ³` which, on an open set `Z`, is smooth and
injective, has positive Jacobian determinant and takes its values in `U`.

## Main statements

* `Skein.exists_chart_opens`: such a map `χ`, as an orientation-preserving chart of the manifold
  `U`.
* `Skein.exists_straight_window_opens`: the straightening.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

/-- A map `χ` of `ℝ³` which on the open set `Z` is smooth and injective, has positive Jacobian
determinant and takes its values in the open set `U`, gives on `Z` a smooth, injective and
orientation-preserving map into the manifold `U`. -/
theorem exists_chart_opens (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) [Nonempty U]
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) :
    ∃ c : EuclideanSpace ℝ (Fin 3) → U, ContMDiffOn (𝓡 3) (𝓡 3) ∞ c Z ∧
      (∀ p ∈ Z, (Manifold.Orientation.euclidean 3).PreservesAt
        ((Manifold.Orientation.euclidean 3).restrictOpens U) c p) ∧
      InjOn c Z ∧ ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty U›
  set c : EuclideanSpace ℝ (Fin 3) → U := fun p =>
    if h : χ p ∈ (U : Set (EuclideanSpace ℝ (Fin 3))) then ⟨χ p, h⟩ else u₀ with hcdef
  have hcχ : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p := fun p hp => by
    simp only [hcdef, dif_pos (hχU hp)]
  have hc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c Z := fun p hp =>
    (ContMDiffWithinAt.subtypeVal_comp_iff U c Z p).1
      ((hχ.contMDiffOn p hp).congr (fun q hq => hcχ q hq) (hcχ p hp))
  refine ⟨c, hc, fun p hp => ?_, fun p hp q hq hpq => hχi hp hq ?_, hcχ⟩
  · refine preservesAt_restrictOpens_of_comp
      ((hc.contMDiffAt (hZ.mem_nhds hp)).mdifferentiableAt (by simp)) ?_
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    have hev : (fun y => (c y : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 p] χ := by
      filter_upwards [hZ.mem_nhds hp] with y hy
      exact hcχ y hy
    rw [hev.fderiv_eq]
    exact hχdet p hp
  · rw [← hcχ p hp, ← hcχ q hq, hpq]

/-- **Straightening a band of an open subset of `ℝ³` along a window of its core.**  The statement
of `Skein.exists_straight_window` for the framed links of an open subset `U` of `ℝ³` and a chart
given as a map `χ` of `ℝ³` which, on the open set `Z`, is smooth and injective, has positive
Jacobian determinant and takes its values in `U`; the open sets `O₁` and `O₂` are open sets of
`ℝ³`. -/
theorem exists_straight_window_opens (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    {n : ℕ} {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b) {L : FramedLink (𝓡 3) U}
    (hL : (L : Set U) = bandSet b) (i₀ : Fin n) {Z : Set (EuclideanSpace ℝ (Fin 3))}
    (hZ : IsOpen Z) {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hχ : ContDiffOn ℝ ∞ χ Z) (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) {J : Set ℝ} (hJ : IsOpen J) {τ₁ σ₁ σ₂ τ₂ : ℝ} (h1 : τ₁ < σ₁)
    (h2 : σ₁ ≤ σ₂) (h3 : σ₂ < τ₂) (hlt : τ₂ - τ₁ < 1) (hJτ : Icc τ₁ τ₂ ⊆ J) {Y : ℝ → ℝ}
    {P : ℝ → ℝ × ℝ} (hY : ContDiffOn ℝ ∞ Y J) (hP : ContDiffOn ℝ ∞ P J) {e : ℝ} (he : |e| = 1)
    (hY' : ∀ τ ∈ Icc τ₁ τ₂, 0 < e * deriv Y τ)
    (hγ : ∀ τ ∈ Icc τ₁ τ₂, !₂[Y τ, (P τ).1, (P τ).2] ∈ Z)
    (hcore : ∀ τ ∈ Icc τ₁ τ₂,
      (b i₀ (τ, 0) : EuclideanSpace ℝ (Fin 3)) = χ !₂[Y τ, (P τ).1, (P τ).2])
    {O₁ O₂ : Set (EuclideanSpace ℝ (Fin 3))} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) {ς₁ ς₂ : ℝ}
    (hς : Icc ς₁ ς₂ ⊆ Icc σ₁ σ₂)
    (hcore₁ : ∀ τ ∈ Icc ς₁ ς₂, (b i₀ (τ, 0) : EuclideanSpace ℝ (Fin 3)) ∈ O₁)
    (hcore₂ : ∀ (i : Fin n) (τ : ℝ), (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo σ₁ σ₂) →
      (b i (τ, 0) : EuclideanSpace ℝ (Fin 3)) ∈ O₂)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ (L' : FramedLink (𝓡 3) U) (b' : Fin n → ℝ × ℝ → U) (w : ℝ), 0 < w ∧ w ≤ ν ∧
      IsBandFamily (𝓡 3) b' ∧ (L' : Set U) = bandSet b' ∧ L.IsotopicB L' ∧
      (∀ i τ, b' i (τ, 0) = b i (τ, 0)) ∧
      (∀ τ ∈ Icc σ₁ σ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
        (b' i₀ (τ, s) : EuclideanSpace ℝ (Fin 3)) = χ !₂[Y τ, (P τ).1 + s * w, (P τ).2]) ∧
      (∀ (i : Fin n) (τ s : ℝ), |s| ≤ 1 → (i ≠ i₀ ∨ ∀ k : ℤ, τ + (k : ℝ) ∉ Ioo σ₁ σ₂) →
        (b' i (τ, s) : EuclideanSpace ℝ (Fin 3)) ∈ O₂) ∧
      (∀ τ ∈ Icc τ₁ τ₂, ∀ z₁ z₂ : ℝ, |z₁| ≤ 12 * w → |z₂| ≤ 12 * w →
        !₂[Y τ, (P τ).1 + z₁, (P τ).2 + z₂] ∈ Z) ∧
      ∀ τ ∈ Icc ς₁ ς₂, ∀ z₁ z₂ : ℝ, |z₁| ≤ 12 * w → |z₂| ≤ 12 * w →
        χ !₂[Y τ, (P τ).1 + z₁, (P τ).2 + z₂] ∈ O₁ := by
  have hτ₁ : τ₁ ∈ Icc τ₁ τ₂ := ⟨le_rfl, by linarith⟩
  have : Nonempty U := ⟨⟨_, hχU (hγ τ₁ hτ₁)⟩⟩
  obtain ⟨c, hc, hco, hci, hcχ⟩ := exists_chart_opens U hZ hχ hχU hχdet hχi
  have hval : Continuous (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) := continuous_subtype_val
  obtain ⟨L', b', w, hw, hwν, hb', hL', hiso, hcore', hwin, hfar, hsq, htube⟩ :=
    exists_straight_window ((Manifold.Orientation.euclidean 3).restrictOpens U) hb hL i₀ hZ hc
      hco hci hJ h1 h2 h3 hlt hJτ hY hP he hY' hγ
      (fun τ hτ => Subtype.ext ((hcore τ hτ).trans (hcχ _ (hγ τ hτ)).symm))
      (hO₁.preimage hval) (hO₂.preimage hval) hς hcore₁ hcore₂ hν
  refine ⟨L', b', w, hw, hwν, hb', hL', hiso, hcore', fun τ hτ s hs => ?_, hfar, hsq,
    fun τ hτ z₁ z₂ hz₁ hz₂ => ?_⟩
  · rw [hwin τ hτ s hs]
    have hz : |s * w| ≤ 12 * w := by
      rw [abs_mul, abs_of_pos hw]
      have := abs_le.2 hs
      nlinarith
    have h0 := hsq τ (Icc_subset_Icc h1.le h3.le hτ) (s * w) 0 hz (by simpa using by positivity)
    rw [add_zero] at h0
    exact hcχ _ h0
  · have h0 := htube τ hτ z₁ z₂ hz₁ hz₂
    have h4 := hsq τ (Icc_subset_Icc h1.le h3.le (hς hτ)) z₁ z₂ hz₁ hz₂
    rw [← hcχ _ h4]
    exact h0

end Skein
