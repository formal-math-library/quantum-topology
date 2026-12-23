/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.Fibrewise
import Canon.Lemmas.Skein.Relative.SmoothingBands
import Canon.Lemmas.Skein.Wall.ArcLengthwise
import Canon.Lemmas.BarNatan.Reparam

/-!
# The bands of a smoothing of a relative link, with unit speed on the end zones

The rectangles of the bands of a smoothing of a relative framed link
(`Skein.IsRelLinkParam.exists_isRelLinkParam_smoothing`) run through the end zones of the old
rectangles at a constant speed `w`.  Read in a lengthwise parameter that has the speed `1 / w` on
the two end zones, they agree with the old rectangles on the end zones, point for point.  The
change of parameter turns the affine germs of the new bands along the old ones into smooth germs
with non-vanishing derivative.

## Main statements

* `Skein.KRel.exists_contDiff_zoneSpeed`: a smooth function with positive derivative which is
  `σ ↦ σ / w` on `(-∞, δ]` and `σ ↦ 1 - (1 - σ) / w` on `[1 - δ, ∞)`.
* `Skein.IsRelLinkParam.comp_lengthwise`, `Skein.arcSet_comp_lengthwise`: the rectangles of a
  relative framed link read in other lengthwise parameters.
* `Skein.IsRelLinkParam.exists_isRelLinkParam_smoothing_of_zone`: the bands of a smoothing,
  equal to the old rectangles on the end zones.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KauffmanSphere KRel

/-- **The speed of the end zones.**  For `0 < δ < 1 / 2` and `w > 2 δ` there is a smooth function
on the line with positive derivative which is `σ ↦ σ / w` up to `δ` and `σ ↦ 1 - (1 - σ) / w`
from `1 - δ` on. -/
theorem KRel.exists_contDiff_zoneSpeed {δ w : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hw : 2 * δ < w) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ σ, 0 < deriv ρ σ) ∧ (∀ σ, σ ≤ δ → ρ σ = σ / w) ∧
      ∀ σ, 1 - δ ≤ σ → ρ σ = 1 - (1 - σ) / w := by
  have hw0 : 0 < w := by linarith
  have hd : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => 1 / w * σ + 0) (1 / w) σ := fun σ => by
    simpa using ((hasDerivAt_id σ).const_mul (1 / w)).add_const (0 : ℝ)
  obtain ⟨ρ, hρ, hρd, hρ0, hρ1⟩ := BarNatan.Reparam.exists_bridge (φ := fun σ => 1 / w * σ + 0)
    (a := 0) (p := δ) (q := 1 - δ) (α := 1 / w) (β := 0) (α' := 1 / w) (β' := 1 - 1 / w)
    ((contDiff_const.mul contDiff_id).add contDiff_const)
    (fun σ => by rw [(hd σ).deriv]; positivity) (fun σ _ => rfl) (by positivity) (by positivity)
    hδ0 (by linarith) (by
      have h1 : 1 / w * δ + 0 = δ / w := by ring
      have h2 : 1 / w * (1 - δ) + (1 - 1 / w) = 1 - δ / w := by ring
      rw [h1, h2]
      have h3 : δ / w < 1 / 2 := by
        rw [div_lt_iff₀ hw0]
        linarith
      linarith)
  refine ⟨ρ, hρ, hρd, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · rw [hρ0 σ hσ]
    ring
  · rw [hρ1 σ hσ]
    ring

section Lengthwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] in
/-- Rectangles read in lengthwise parameters changed by bijections of the unit interval sweep
out the same set. -/
theorem arcSet_comp_lengthwise (a : Fin m → ℝ × ℝ → W) {θ : Fin m → ℝ → ℝ}
    (hθ : ∀ j, BijOn (θ j) (Icc 0 1) (Icc 0 1)) :
    arcSet (fun j p => a j (θ j p.1, p.2)) = arcSet a := by
  ext x
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    have hs := (hθ j).mapsTo (⟨hs0, hs1⟩ : s ∈ Icc (0 : ℝ) 1)
    exact ⟨j, θ j s, t, hs.1, hs.2, ht, rfl⟩
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    obtain ⟨s', hs', rfl⟩ := (hθ j).surjOn (⟨hs0, hs1⟩ : s ∈ Icc (0 : ℝ) 1)
    exact ⟨j, s', t, hs'.1, hs'.2, ht, rfl⟩

/-- **A relative framed link with rectangles reparametrised lengthwise.**  The rectangles of a
parametrisation of a relative framed link, read in lengthwise parameters changed by smooth
functions with positive derivative which fix `0` and `1`, parametrise a relative framed link
with the same closed bands and the same framed points. -/
theorem IsRelLinkParam.comp_lengthwise {N : Set W} (h : IsRelLinkParam I N ξ b a)
    {θ : Fin m → ℝ → ℝ} (hθ : ∀ j, ContDiff ℝ ∞ (θ j)) (hd : ∀ j σ, 0 < deriv (θ j) σ)
    (h0 : ∀ j, θ j 0 = 0) (h1 : ∀ j, θ j 1 = 1) :
    IsRelLinkParam I N ξ b fun j p => a j (θ j p.1, p.2) :=
  h.comp_fibrewise (ψ := fun j p => θ j p.1) fun j =>
    { contDiffOn := ((hθ j).comp contDiff_fst).contDiffOn
      deriv_pos := fun s _ _ _ =>
        ⟨_, hd j s, ((hθ j).differentiable (by simp) s).hasDerivAt.hasDerivWithinAt⟩
      zero := fun _ _ => h0 j
      one := fun _ _ => h1 j }

end Lengthwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **The bands of a smoothing, with unit speed on the end zones.**  Under the hypotheses of
`Skein.IsRelLinkParam.exists_isRelLinkParam_smoothing`, the bands of the smoothing can be chosen
so that every new rectangle agrees with an old rectangle on each of its two end zones
`[0, δ] × [-1, 1]` and `[1 - δ, 1] × [-1, 1]`, point for point, possibly run through in the other
direction.  The germs of the new bands along the old ones, and of the old bands along the new
ones, are then lengthwise changes of parameter with non-vanishing derivative instead of affine
ones. -/
theorem IsRelLinkParam.exists_isRelLinkParam_smoothing_of_zone
    (h : IsRelLinkParam I univ ξ b a) {φ : E3 → W}
    (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ) (hinj : InjOn φ standardBall)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) I φ p))
    (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p))
    {x₁ x₂ : Fin n ⊕ Fin m} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hside : (x₁ = x₂ ∨ (x₁.isRight ∧ x₂.isRight)) → c₁ * e₁ * (c₂ * e₂) < 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hδ : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (σ ≤ δ ∨ 1 - δ ≤ σ) →
      a j (σ, t) ∉ φ '' standardBall)
    {T C : Set E3}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ (n' m' : ℕ) (b' : Fin n' → ℝ × ℝ → W) (a' : Fin m' → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b' a' ∧
      bandSet b' ∪ arcSet a' =
        ((bandSet b ∪ arcSet a) \ φ '' standardBall) ∪ φ '' (T ∩ standardBall) ∧
      (∀ x, ((∃ i s, b' i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a' j (s, 0) = x) ↔
        (((∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x) ∧
          x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall)) ∧
      (∀ (x' : Fin n' ⊕ Fin m'), ∀ s ∈ coreDom (n := n') (m := m') x',
        (∃ (x₀ : Fin n ⊕ Fin m) (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ s ∧
          deriv θ s ≠ 0 ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n') (m := m') x' →
            θ q.1 ∈ coreDom (n := n) (m := m) x₀ ∧
              Sum.elim b' a' x' q = Sum.elim b a x₀ (θ q.1, e * q.2)) ∨
        ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
          ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
          smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
            Sum.elim b' a' x' q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2))) ∧
      (∀ (x' : Fin n' ⊕ Fin m'), ∀ s ∈ coreDom (n := n') (m := m') x',
        Sum.elim b' a' x' (s, 0) ∉ φ '' crossBox →
        ∃ (x₀ : Fin n ⊕ Fin m) (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ s ∧
          deriv θ s ≠ 0 ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n') (m := m') x' →
            θ q.1 ∈ coreDom (n := n) (m := m) x₀ ∧
              Sum.elim b' a' x' q = Sum.elim b a x₀ (θ q.1, e * q.2)) ∧
      (∀ (x₀ : Fin n ⊕ Fin m), ∀ σ ∈ coreDom (n := n) (m := m) x₀,
        Sum.elim b a x₀ (σ, 0) ∉ φ '' crossBox →
        ∃ (x' : Fin n' ⊕ Fin m') (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ σ ∧
          deriv θ σ ≠ 0 ∧
          ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n) (m := m) x₀ →
            θ q.1 ∈ coreDom (n := n') (m := m') x' ∧
              Sum.elim b a x₀ q = Sum.elim b' a' x' (θ q.1, e * q.2)) ∧
      ∀ j' : Fin m',
        ((∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (σ, t) = a j (σ, t)) ∨
          ∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (σ, t) = a j (1 - σ, -t)) ∧
        ((∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (1 - σ, t) = a j (1 - σ, t)) ∨
          ∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (1 - σ, t) = a j (σ, -t)) := by
  obtain ⟨n', m', b', a', H1, H2, H3, H4, H5, H6, H7⟩ :=
    h.exists_isRelLinkParam_smoothing hφ hinj hder hint hc₁ hc₂ he₁ he₂ hover hunder hinter
      hside hδ0 hδ1 hδ hT
  choose w hw hz0 hz1 using H7
  choose ρ hρ hρd hρ0 hρ1 using fun j' => KRel.exists_contDiff_zoneSpeed hδ0 hδ1 (hw j')
  have hρ00 : ∀ j', ρ j' 0 = 0 := fun j' => by rw [hρ0 j' 0 hδ0.le, zero_div]
  have hρ11 : ∀ j', ρ j' 1 = 1 := fun j' => by
    rw [hρ1 j' 1 (by linarith), sub_self, zero_div, sub_zero]
  have hbij := fun j' =>
    MonotoneInterpolation.bijOn_Icc_of_deriv_pos (hρ j') (hρd j') (hρ00 j') (hρ11 j')
  -- the lengthwise change of parameter of every new band: the identity on the closed bands
  set r : Fin n' ⊕ Fin m' → ℝ → ℝ := Sum.elim (fun _ => id) ρ with hr_def
  have key : ∀ (x' : Fin n' ⊕ Fin m') (q : ℝ × ℝ),
      Sum.elim b' (fun j' p => a' j' (ρ j' p.1, p.2)) x' q = Sum.elim b' a' x' (r x' q.1, q.2) := by
    rintro (i | j') q <;> rfl
  have hr : ∀ x', ContDiff ℝ ∞ (r x') := by
    rintro (i | j')
    · exact contDiff_id
    · exact hρ j'
  have hrd : ∀ x' σ, 0 < deriv (r x') σ := by
    rintro (i | j') σ
    · change 0 < deriv (id : ℝ → ℝ) σ
      rw [deriv_id]
      exact one_pos
    · exact hρd j' σ
  have hrdiff : ∀ x' σ, HasDerivAt (r x') (deriv (r x') σ) σ := fun x' σ =>
    ((hr x').differentiable (by simp)).differentiableAt.hasDerivAt
  have hrmaps : ∀ x', ∀ s ∈ coreDom (n := n') (m := m') x',
      r x' s ∈ coreDom (n := n') (m := m') x' := by
    rintro (i | j') s hs
    · exact mem_univ _
    · exact (hbij j').mapsTo hs
  have hrsurj : ∀ x', ∀ s ∈ coreDom (n := n') (m := m') x',
      ∃ u ∈ coreDom (n := n') (m := m') x', r x' u = s := by
    rintro (i | j') s hs
    · exact ⟨s, mem_univ _, rfl⟩
    · exact (hbij j').surjOn hs
  have hΘ : ∀ x' (s : ℝ), Tendsto (fun q : ℝ × ℝ => (r x' q.1, q.2)) (𝓝 (s, 0))
      (𝓝 (r x' s, 0)) := fun x' s =>
    (((hr x').continuous.comp continuous_fst).prodMk continuous_snd).tendsto (s, 0)
  -- an affine germ of a new band along an old one, read in the new parameter
  have haff : ∀ (x' : Fin n' ⊕ Fin m'), ∀ s ∈ coreDom (n := n') (m := m') x',
      (∃ (x₀ : Fin n ⊕ Fin m) (α w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ᶠ q in 𝓝 ((r x' s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n') (m := m') x' →
          α + w * q.1 ∈ coreDom (n := n) (m := m) x₀ ∧
            Sum.elim b' a' x' q = Sum.elim b a x₀ (α + w * q.1, e * q.2)) →
      ∃ (x₀ : Fin n ⊕ Fin m) (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ s ∧
        deriv θ s ≠ 0 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n') (m := m') x' →
          θ q.1 ∈ coreDom (n := n) (m := m) x₀ ∧
            Sum.elim b' (fun j' p => a' j' (ρ j' p.1, p.2)) x' q =
              Sum.elim b a x₀ (θ q.1, e * q.2) := by
    rintro x' s hs ⟨x₀, α, v, e, hv, he, hev⟩
    refine ⟨x₀, fun σ => α + v * r x' σ, e, he,
      (contDiff_const.add (contDiff_const.mul (hr x'))).contDiffAt, ?_, ?_⟩
    · have hd : HasDerivAt (fun σ => α + v * r x' σ) (v * deriv (r x') s) s :=
        ((hrdiff x' s).const_mul v).const_add α
      rw [hd.deriv]
      exact mul_ne_zero hv (hrd x' s).ne'
    · filter_upwards [(hΘ x' s).eventually hev] with q hq hq1
      rw [key]
      exact hq (hrmaps x' _ hq1)
  refine ⟨n', m', b', fun j' p => a' j' (ρ j' p.1, p.2), H1.comp_lengthwise hρ hρd hρ00 hρ11,
    ?_, fun x => ?_, fun x' s hs => ?_, fun x' s hs hnot => ?_, fun x₀ σ hσ hnot => ?_,
    fun j' => ⟨?_, ?_⟩⟩
  · rw [arcSet_comp_lengthwise a' hbij]
    exact H2
  · refine Iff.trans (or_congr Iff.rfl ⟨?_, ?_⟩) (H3 x)
    · rintro ⟨j', s, hs0, hs1, rfl⟩
      have hs := (hbij j').mapsTo (⟨hs0, hs1⟩ : s ∈ Icc (0 : ℝ) 1)
      exact ⟨j', ρ j' s, hs.1, hs.2, rfl⟩
    · rintro ⟨j', s, hs0, hs1, rfl⟩
      obtain ⟨s', hs', rfl⟩ := (hbij j').surjOn (⟨hs0, hs1⟩ : s ∈ Icc (0 : ℝ) 1)
      exact ⟨j', s', hs'.1, hs'.2, rfl⟩
  · rcases H4 x' (r x' s) (hrmaps x' s hs) with haf | ⟨d, d', θ, e, hdd, he, hθ, hθd, hbox, hev⟩
    · exact Or.inl (haff x' s hs haf)
    · refine Or.inr ⟨d, d', fun σ => θ (r x' σ), e, hdd, he, hθ.comp s (hr x').contDiffAt, ?_,
        hbox, ?_⟩
      · have hd : HasDerivAt (θ ∘ r x') (deriv θ (r x' s) * deriv (r x') s) s :=
          (hθ.differentiableAt (by simp)).hasDerivAt.comp s (hrdiff x' s)
        change deriv (θ ∘ r x') s ≠ 0
        rw [hd.deriv]
        exact mul_ne_zero hθd (hrd x' s).ne'
      · filter_upwards [(hΘ x' s).eventually hev] with q hq
        rw [key]
        exact hq
  · have hkey := key x' (s, 0)
    rw [hkey] at hnot
    exact haff x' s hs (H5 x' (r x' s) (hrmaps x' s hs) hnot)
  · obtain ⟨x', α, v, e, hv, he, hev⟩ := H6 x₀ σ hσ hnot
    have hmem : α + v * σ ∈ coreDom (n := n') (m := m') x' := (hev.self_of_nhds hσ).1
    have hrange : α + v * σ ∈ range (r x') := by
      obtain ⟨u, -, hu⟩ := hrsurj x' _ hmem
      exact ⟨u, hu⟩
    have hinv := MonotoneInterpolation.contDiffAt_invFun (hr x') (hrd x') hrange
    refine ⟨x', fun τ => Function.invFun (r x') (α + v * τ), e, he,
      hinv.comp σ (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt, ?_, ?_⟩
    · have h1 : HasDerivAt (fun τ : ℝ => α + v * τ) v σ := by
        simpa using ((hasDerivAt_id σ).const_mul v).const_add α
      have h2 : HasDerivAt (Function.invFun (r x') ∘ fun τ : ℝ => α + v * τ)
          (deriv (Function.invFun (r x')) (α + v * σ) * v) σ :=
        (hinv.differentiableAt (by simp)).hasDerivAt.comp σ h1
      change deriv (Function.invFun (r x') ∘ fun τ : ℝ => α + v * τ) σ ≠ 0
      rw [h2.deriv]
      exact mul_ne_zero (MonotoneInterpolation.deriv_invFun_pos (hr x') (hrd x') hrange).ne' hv
    · filter_upwards [hev] with q hq hq1
      obtain ⟨hq2, hq3⟩ := hq hq1
      obtain ⟨u, hu, hue⟩ := hrsurj x' _ hq2
      have hu' : Function.invFun (r x') (α + v * q.1) = u := by
        rw [← hue]
        exact MonotoneInterpolation.invFun_apply (hrd x') u
      refine ⟨?_, ?_⟩
      · rw [hu']
        exact hu
      · rw [key]
        change Sum.elim b a x₀ q =
          Sum.elim b' a' x' (r x' (Function.invFun (r x') (α + v * q.1)), e * q.2)
        rw [hu', hue]
        exact hq3
  · rcases hz0 j' with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine Or.inl ⟨j, fun σ hσ t ht => ?_⟩
      change a' j' (ρ j' σ, t) = a j (σ, t)
      rw [hρ0 j' σ hσ.2]
      exact hj σ hσ t ht
    · refine Or.inr ⟨j, fun σ hσ t ht => ?_⟩
      change a' j' (ρ j' σ, t) = a j (1 - σ, -t)
      rw [hρ0 j' σ hσ.2]
      exact hj σ hσ t ht
  · rcases hz1 j' with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine Or.inl ⟨j, fun σ hσ t ht => ?_⟩
      change a' j' (ρ j' (1 - σ), t) = a j (1 - σ, t)
      rw [hρ1 j' (1 - σ) (by linarith [hσ.2]), sub_sub_cancel]
      exact hj σ hσ t ht
    · refine Or.inr ⟨j, fun σ hσ t ht => ?_⟩
      change a' j' (ρ j' (1 - σ), t) = a j (σ, -t)
      rw [hρ1 j' (1 - σ) (by linarith [hσ.2]), sub_sub_cancel]
      exact hj σ hσ t ht

end Skein
