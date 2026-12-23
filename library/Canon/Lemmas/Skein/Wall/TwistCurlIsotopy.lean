/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CurlIsCurl
import Canon.Lemmas.Skein.Wall.TwistCurlFamilies

/-!
# A full turn is a curl, off the wall

A band over a straight segment of a wall chart, on one side of the wall, whose transversal
makes a full turn about the core, and the vertical ribbon over a curl placed on the same
segment, have equivalent thin bands: the four families of framed curves of
`Canon.Lemmas.Skein.Wall.TwistCurlFamilies` are implanted one after the other, each into the
end of the one before, and each of them is a wall isotopy, since nothing moves over the wall.

## Main results

* `Skein.KRel.IsCurl.thinWallEquiv_twist`: for a curl whose loop hangs below the axis and whose
  height increases between the turning points, the germ of the full turn and the germ of the
  curl have equivalent thin bands.  Such curls exist with heights as small as we like
  (`Skein.KRel.exists_isCurl_valley`).
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}

/-- **A full turn is a given curl, off the wall.**  Let `(X, Y, Z)` be a curl of heights at
most `η` whose second coordinate decreases at the first turning point and increases at the
second one, and whose height increases between the turning points.  Two germs of tangles which
coincide off a window of chart length `6` about the point `x = d`, `3 < |d|`, of a straight
horizontal strand, the first one being there the band with the transversal
`(0, ν sin θ, cos θ)`, `θ` going from `0` to `2π`, and the second one the curl placed at `d`,
have equivalent thin bands. -/
theorem IsCurl.thinWallEquiv_twist [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {W : Set S} (hW : IsWallCurve I W) {X Y Z : ℝ → ℝ}
    {sE sW ρ η : ℝ} (hcurl : IsCurl X Y Z sE sW ρ) (hZη : ∀ s, |Z s| ≤ η)
    (hYE : deriv Y sE < 0) (hYW : 0 < deriv Y sW) (hZpos : ∀ s ∈ Icc sE sW, 0 < deriv Z s)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c₁ c₂ : Fin n → ℝ × ℝ → S × ℝ} {a₁ a₂ : Fin m → ℝ × ℝ → S × ℝ}
    (hg₁ : IsTangleGerm I (I.boundary S) c₁ a₁) (hg₂ : IsTangleGerm I (I.boundary S) c₂ a₂)
    (hgood : IsCoreGood o W c₁ a₁) {k₀ : Fin n ⊕ Fin m} {s₀ ℓ d τ z₀ H ν : ℝ} (hℓ : 0 < ℓ)
    (hℓ6 : ℓ * 6 < 1) (hτ : 0 < τ) (hν : 0 < ν) (hηH : η < H) (hd : 3 < |d|)
    (hwin : Icc (s₀ + ℓ * (d - 3)) (s₀ + ℓ * (d + 3)) ⊆
      interior (coreDom (n := n) (m := m) k₀))
    (hex : IsExactAtWall W c₁ a₁ τ)
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      core c₁ a₁ k s ∈ ψ '' {q | q 0 ∈ Icc (d - 3) (d + 3) ∧ |q 1| ≤ 2 ∧ |q 2 - z₀| ≤ H} →
      ∃ x ∈ Icc (d - 3) (d + 3), SameParam k k₀ s (s₀ + ℓ * x))
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ0 : ∀ x, x ≤ d - 2 → θ x = 0)
    (hθ1 : ∀ x, d + 2 ≤ x → θ x = 2 * Real.pi)
    (hoff : EqOffArc c₁ c₂ a₁ a₂ k₀ (s₀ + ℓ * (d - 3)) (s₀ + ℓ * (d + 3)))
    (h₁ : ∀ x ∈ Icc (d - 3) (d + 3), ∀ t, |t| ≤ τ →
      Sum.elim c₁ a₁ k₀ (s₀ + ℓ * x, t) = ψ (twistGerm ν θ z₀ (x, t)))
    (h₂ : ∀ x ∈ Icc (d - 3) (d + 3), ∀ t, |t| ≤ τ →
      Sum.elim c₂ a₂ k₀ (s₀ + ℓ * x, t) = ψ (curlGerm X Y Z z₀ d (x, t))) :
    ThinWallEquiv o W c₁ c₂ a₁ a₂ := by
  have hH : 0 ≤ H := ((abs_nonneg _).trans (hZη 0)).trans hηH.le
  have hlt : ℓ * (d + 3 - (d - 3)) < 1 := by
    have : d + 3 - (d - 3) = 6 := by ring
    rw [this]
    exact hℓ6
  have hy : d - 3 < d - 2 ∧ d - 2 < d + 2 ∧ d + 2 < d + 3 :=
    ⟨by linarith, by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∉ Icc (d - 3) (d + 3) := fun h => by
    rcases lt_abs.1 hd with h' | h'
    · linarith [h.1]
    · linarith [h.2]
  -- the four families, each implanted into the end of the one before
  obtain ⟨c₃, a₃, hg₃, hgood₃, hex₃, hoff₃, hf₃, hfree₃, he₃⟩ :=
    (hcurl.isFramedFamily_twist hZη hηH z₀ d hν hθ hθ0 hθ1).exists_thinWallEquiv hE o hW hψ hg₁
      hgood hτ hex hℓ hlt hτ hH hy h0 hwin (fun x hx t ht => (h₁ x hx t ht).trans (congrArg ψ (by
        ext i
        fin_cases i <;> simp [twistGerm, unfoldCore, angleField]
        ring))) hfree
  obtain ⟨c₄, a₄, hg₄, hgood₄, hex₄, hoff₄, hf₄, hfree₄, he₄⟩ :=
    (hcurl.isFramedFamily_mix hZη hηH hYE hYW z₀ d).exists_thinWallEquiv hE o hW hψ hg₃
      hgood₃ hτ hex₃ hℓ hlt (div_pos hτ three_pos) hH hy h0 hwin
      (fun x hx t ht => (hf₃ x hx t ht).trans (congrArg ψ (by simp))) hfree₃
  obtain ⟨c₅, a₅, hg₅, hgood₅, hex₅, hoff₅, hf₅, hfree₅, he₅⟩ :=
    (hcurl.isFramedFamily_unfold hZη hηH hZpos z₀ d).exists_thinWallEquiv hE o hW hψ hg₄
      hgood₄ hτ hex₄ hℓ hlt (div_pos (div_pos hτ three_pos) three_pos) hH hy h0 hwin
      (fun x hx t ht => (hf₄ x hx t ht).trans (congrArg ψ (by simp))) hfree₄
  obtain ⟨c₆, a₆, hg₆, -, -, hoff₆, hf₆, -, he₆⟩ :=
    (hcurl.isFramedFamily_turn hZη hηH z₀ d).exists_thinWallEquiv hE o hW hψ hg₅
      hgood₅ hτ hex₅ hℓ hlt (div_pos (div_pos (div_pos hτ three_pos) three_pos) three_pos) hH hy
      h0 hwin (fun x hx t ht => (hf₅ x hx t ht).trans (congrArg ψ (by simp))) hfree₅
  -- the end of the last family is the second germ, near the cores
  have hτ₆ : 0 < τ / 3 / 3 / 3 / 3 := by positivity
  have hlast : ThinWallEquiv o W c₆ c₂ a₆ a₂ := by
    refine thinWallEquiv_of_eqOffArc o W hg₆ hg₂
      ((((hoff₆.trans hoff₅).trans hoff₄).trans hoff₃).mono (by nlinarith) (by nlinarith))
      hoff.symm (lt_min hτ₆ hτ) fun s hs t ht => ?_
    have hx : (s - s₀) / ℓ ∈ Icc (d - 3) (d + 3) := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hℓ]
        linarith [hs.1]
      · rw [div_le_iff₀ hℓ]
        linarith [hs.2]
    have hs' : s = s₀ + ℓ * ((s - s₀) / ℓ) := by field_simp; ring
    rw [hs', hf₆ _ hx t (ht.trans (min_le_left _ _)), h₂ _ hx t (ht.trans (min_le_right _ _))]
    congr 1
    ext i
    fin_cases i <;> simp [curlGerm, unfoldCore, curlField]
  exact he₃.trans hg₃ (he₄.trans hg₄ (he₅.trans hg₅ (he₆.trans hg₆ hlast)))

end Skein.KRel
