/-
A collar from strip coordinates on which the first strip coordinate is the collar coordinate.
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Manifold.StripCollar

/-!
# A collar from strip coordinates, in normal form

The collar `(s, z) ↦ β (ε s / (1 + s), arg z)` that strip coordinates `β` on `[0, ε) × ℝ` give
(`Manifold.IsSmoothDomain.exists_collar_of_strip`) squeezes the half line into `[0, ε)`.
Composing it with the map of the half line that undoes the squeeze near the end gives a collar
which is `(s, z) ↦ β (s, arg z)` for `s ≤ ε / 4`: near the edge the collar coordinate is the
first strip coordinate.

* `Manifold.exists_contDiff_unsqueeze`: an increasing smooth function that is `t / (ε - t)` for
  `t ≤ ε / 4`.
* `Manifold.IsSmoothDomain.exists_collar_of_strip_eq`: the collar in normal form.
-/

open scoped Manifold ContDiff Topology
open Set Real

namespace Manifold

/-- For `ε > 0` there is a smooth function on the line with positive derivative which is
`t / (ε - t)` on `(-∞, ε / 4]`. -/
theorem exists_contDiff_unsqueeze {ε : ℝ} (hε : 0 < ε) :
    ∃ Θ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧ (∀ t, 0 < deriv Θ t) ∧ ∀ t, t ≤ ε / 4 → Θ t = t / (ε - t) := by
  have hder : ∀ t : ℝ, t < ε → HasDerivAt (fun t : ℝ => t / (ε - t)) (ε / (ε - t) ^ 2) t := by
    intro t ht
    have h1 : ε - t ≠ 0 := (sub_pos.2 ht).ne'
    have h2 : HasDerivAt (fun t : ℝ => t / (ε - t))
        ((1 * (ε - t) - t * (0 - 1)) / (ε - t) ^ 2) t :=
      (hasDerivAt_id' t).div ((hasDerivAt_const t ε).sub (hasDerivAt_id' t)) h1
    have h3 : (1 * (ε - t) - t * (0 - 1)) / (ε - t) ^ 2 = ε / (ε - t) ^ 2 := by ring
    rwa [h3] at h2
  obtain ⟨Θ, hΘ, hd, h0, -⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := ε / 4) (b := ε / 2) (by linarith) (f₀ := fun t : ℝ => t / (ε - t))
    (f₁ := fun t : ℝ => t + 1) (U₀ := Iio ε) (U₁ := univ) isOpen_Iio isOpen_univ
    (fun t ht => lt_of_le_of_lt (show t ≤ ε / 2 from ht) (half_lt_self hε)) (subset_univ _)
    (contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun t ht =>
      (sub_pos.2 (show t < ε from ht)).ne')
    (contDiff_id.add contDiff_const).contDiffOn
    (fun t ht => by
      rw [(hder t ht).deriv]
      have : 0 < ε - t := sub_pos.2 ht
      positivity)
    (fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 t := (hasDerivAt_id t).add_const 1
      rw [h1.deriv]
      exact one_pos)
    (fun t ht => by
      have h1 : 0 < ε - t := sub_pos.2 (ht.2.trans_lt (half_lt_self hε))
      rw [div_le_iff₀ h1]
      nlinarith [ht.1, ht.2])
  exact ⟨Θ, hΘ, hd, h0⟩

section Collar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : Set V} [ChartedSpace H F]

/-- **A collar from strip coordinates, in normal form.**  Under the hypotheses of
`Manifold.IsSmoothDomain.exists_collar_of_strip` there is an injective local diffeomorphism `c`
of the product of the half line and the circle into `F`, with values `β (s', arg z)` for some
`s'` in `[0, ε)`, which at the points `(s, z)` with `s ≤ ε / 4` is `β (s, arg z)`. -/
theorem IsSmoothDomain.exists_collar_of_strip_eq
    (hsd : IsSmoothDomain I (Subtype.val : F → V)) {ε : ℝ} {β : ℝ × ℝ → V} {h : V → ℝ}
    {U : Set V} (hε : 0 < ε) (hU : IsOpen U) (hβ : ContDiffOn ℝ ∞ β (Ico 0 ε ×ˢ univ))
    (hper : ∀ s t, β (s, t + 2 * π) = β (s, t))
    (hmem : ∀ s t, 0 ≤ s → s < ε → β (s, t) ∈ F ∩ U ∧ h (β (s, t)) = s)
    (hinj : ∀ s t t', 0 ≤ s → s < ε → β (s, t) = β (s, t') → ∃ k : ℤ, t - t' = k * (2 * π))
    (hh : ContDiff ℝ ∞ h)
    (hloc : ∀ x ∈ F ∩ U, 0 ≤ h x ∧ h x < ε ∧
      ∃ W ∈ 𝓝 x, ∃ θ : V → ℝ, ContDiffOn ℝ ∞ θ W ∧ ∀ y ∈ F ∩ W, β (h y, θ y) = y) :
    ∃ c : EuclideanHalfSpace 1 × Circle → F,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) I ∞ c ∧ Function.Injective c ∧
      (∀ p, ∃ s : ℝ, 0 ≤ s ∧ s < ε ∧ (c p : V) = β (s, Complex.arg p.2)) ∧
      ∀ p, halfLineCoord p.1 ≤ ε / 4 → (c p : V) = β (halfLineCoord p.1, Complex.arg p.2) := by
  obtain ⟨c₀, hc₀, hc₀i, hc₀v⟩ := hsd.exists_collar_of_strip hε hU hβ hper hmem hinj hh hloc
  obtain ⟨Θ, hΘ, hd, hΘ0⟩ := exists_contDiff_unsqueeze hε
  have hmono : StrictMono Θ := strictMono_of_deriv_pos hd
  have h00 : Θ 0 = 0 := by rw [hΘ0 0 (by positivity), zero_div]
  have hnn : ∀ a : EuclideanHalfSpace 1, 0 ≤ Θ (halfLineCoord a) := fun a => by
    rw [← h00]
    exact hmono.monotone (halfLineCoord_nonneg a)
  have hval : ∀ p : EuclideanHalfSpace 1 × Circle,
      (c₀ (Prod.map (halfLineMap Θ) id p) : V) =
        β (ε * Θ (halfLineCoord p.1) / (1 + Θ (halfLineCoord p.1)), Complex.arg p.2) := by
    intro p
    rw [hc₀v]
    simp only [Prod.map_fst, Prod.map_snd, id]
    rw [halfLineCoord_map (hnn p.1)]
  refine ⟨c₀ ∘ Prod.map (halfLineMap Θ) id, fun p => ?_, ?_, fun p => ?_, fun p hp => ?_⟩
  · exact (isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos (J := 𝓡 1) (X := Circle) hΘ hd
      h00 p).comp _ _ (hc₀ _)
  · intro p q hpq
    have h1 := hc₀i hpq
    have h2 : halfLineMap Θ p.1 = halfLineMap Θ q.1 := congrArg Prod.fst h1
    have h3 : p.2 = q.2 := (congrArg Prod.snd h1 :)
    have h4 := congrArg halfLineCoord h2
    rw [halfLineCoord_map (hnn p.1), halfLineCoord_map (hnn q.1)] at h4
    exact Prod.ext (halfLine_ext (hmono.injective h4)) h3
  · have h1 := hnn p.1
    have h2 : 0 < 1 + Θ (halfLineCoord p.1) := add_pos_of_pos_of_nonneg zero_lt_one h1
    refine ⟨ε * Θ (halfLineCoord p.1) / (1 + Θ (halfLineCoord p.1)), by positivity, ?_, hval p⟩
    rw [div_lt_iff₀ h2]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ zero_lt_one) hε
  · have hs := halfLineCoord_nonneg p.1
    have h1 : ε - halfLineCoord p.1 ≠ 0 :=
        (sub_pos.2 (hp.trans_lt (div_lt_self hε (by norm_num)))).ne'
    have h2 : ε * Θ (halfLineCoord p.1) / (1 + Θ (halfLineCoord p.1)) = halfLineCoord p.1 := by
      rw [hΘ0 _ hp]
      have h3 : 1 + halfLineCoord p.1 / (ε - halfLineCoord p.1) =
          ε / (ε - halfLineCoord p.1) := by
        field_simp
        exact sub_add_cancel _ _
      rw [h3, mul_div_assoc', div_div_div_cancel_right₀ h1, mul_div_cancel_left₀ _ hε.ne']
    show (c₀ (Prod.map (halfLineMap Θ) id p) : V) = _
    rw [hval p, h2]

end Collar

end Manifold
