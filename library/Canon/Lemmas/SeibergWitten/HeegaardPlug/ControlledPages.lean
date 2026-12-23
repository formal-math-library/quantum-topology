/-
The pages of exact lines that follow a disc are controlled at their edges.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeControl
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagesNearEdges

/-!
# The pages are controlled at their edges

The pages of exact lines that follow a rigid disc are a holomorphic map of a strip that is a little
narrower than the domain of the disc. If the clocks show the same time, then this map is controlled
at its edges by the imaginary parts of its points.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_isEdgeControlled`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR Function
open HeegaardFloer MeasureTheory Metric Set SymmetricProductSpace Topology
open HeegaardFloer.CurveFamily (IsCurveFamily Crosses)
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A disc hardly changes when the strip is stretched and moved a little. -/
private theorem exists_forall_stripForm_mem_of_stretch {X : Type*} [TopologicalSpace X]
    {Tα Tβ : Set X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u)
    {O : Set (X × X)} (hO : O ∈ 𝓝ˢ (diagonal X)) :
    ∃ η > 0, ∀ l τ : ℝ, |l - 1| < η → |τ| < η → ∀ q : ℝ × ℝ, q.1 ∈ Icc 0 1 →
      l * q.1 + τ ∈ Icc 0 1 → (stripForm u (l * q.1 + τ, l * q.2), stripForm u q) ∈ O := by
  have h1 (z : X) : ∃ W ∈ 𝓝 z, W ×ˢ W ⊆ O := by
    obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.1 (nhds_le_nhdsSet (mem_diagonal z) hO)
    exact ⟨U ∩ V, inter_mem hU hV, (prod_mono inter_subset_left inter_subset_right).trans h⟩
  obtain ⟨W₁, hW₁, h2⟩ := h1 x
  obtain ⟨W₂, hW₂, h3⟩ := h1 y
  obtain ⟨R₁, hR₁⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu hW₁
  obtain ⟨R₂, hR₂⟩ := StripDisc.exists_mapsTo_halfStrip_top hu hW₂
  set N : ℝ := max (max R₁ R₂) 0
  have h4 : ∀ᶠ a : ℝ × ℝ in 𝓝 (1, 0), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(2 * N)) (2 * N),
      a.1 * q.1 + a.2 ∈ Icc 0 1 ∧ q.1 ∈ Icc 0 1 →
        (stripForm u (a.1 * q.1 + a.2, a.1 * q.2), stripForm u q) ∈ O := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => ?_
    let s : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | z.1.1 * z.2.1 + z.1.2 ∈ Icc 0 1 ∧ z.2.1 ∈ Icc 0 1}
    have h5 : ContinuousWithinAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        (stripForm u (z.1.1 * z.2.1 + z.1.2, z.1.1 * z.2.2), stripForm u z.2)) s ((1, 0), q) := by
      refine ContinuousWithinAt.prodMk ?_ ?_
      · refine ContinuousWithinAt.comp (g := stripForm u) (t := strip)
          (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1 * z.2.1 + z.1.2, z.1.1 * z.2.2))
          (StripDisc.continuousOn_stripForm u _ ⟨?_, trivial⟩)
          (Continuous.continuousWithinAt (by fun_prop)) fun z hz => ⟨hz.1, trivial⟩
        simpa using hq.1
      · exact ContinuousWithinAt.comp (g := stripForm u) (t := strip)
          (StripDisc.continuousOn_stripForm u _ ⟨hq.1, trivial⟩)
          continuous_snd.continuousWithinAt fun z hz => ⟨hz.2, trivial⟩
    rw [ContinuousWithinAt] at h5
    simp only [one_mul, add_zero] at h5
    exact eventually_nhdsWithin_iff.1 (h5.eventually_mem (nhds_le_nhdsSet (mem_diagonal _) hO))
  obtain ⟨η, hη, h5⟩ := Metric.eventually_nhds_iff.1 h4
  refine ⟨min η (1 / 2), by positivity, fun l τ hl hτ q hq hq' => ?_⟩
  rw [lt_min_iff] at hl hτ
  have h6 := abs_lt.1 hl.2
  by_cases h7 : |q.2| ≤ 2 * N
  · exact h5 (y := (l, τ)) (by simpa [Prod.dist_eq, Real.dist_eq] using ⟨hl.1, hτ.1⟩) q
      ⟨hq, abs_le.1 h7⟩ ⟨hq', hq⟩
  · rw [not_le, lt_abs] at h7
    have h8 : 0 ≤ N ∧ R₁ ≤ N ∧ R₂ ≤ N := ⟨le_max_right _ _,
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
    rcases h7 with h7 | h7
    · have h9 : R₂ ≤ l * q.2 := by nlinarith
      have h10 : R₂ ≤ q.2 := by linarith
      exact h3 ⟨hR₂ ⟨hq', h9⟩, hR₂ ⟨hq, h10⟩⟩
    · have h9 : R₁ ≤ -(l * q.2) := by nlinarith
      have h10 : R₁ ≤ -q.2 := by linarith
      have h11 := hR₁ (x := (l * q.1 + τ, -(l * q.2))) ⟨hq', h9⟩
      have h12 := hR₁ (x := (q.1, -q.2)) ⟨hq, h10⟩
      simp only [neg_neg] at h11 h12
      exact h2 ⟨h11, h12⟩

/-- In a compact space, points near a common point are near each other. -/
private theorem exists_mem_nhdsSet_diagonal_comp {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {O : Set (X × X)} (hO : O ∈ 𝓝ˢ (diagonal X)) :
    ∃ O₁ ∈ 𝓝ˢ (diagonal X), ∀ z₁ z₂ z₃, (z₁, z₂) ∈ O₁ → (z₂, z₃) ∈ O₁ → (z₁, z₃) ∈ O := by
  let _ := uniformSpaceOfCompactR1 (γ := X)
  rw [nhdsSet_diagonal_eq_uniformity] at hO ⊢
  obtain ⟨O₁, hO₁, h⟩ := comp_mem_uniformity_sets hO
  exact ⟨O₁, hO₁, fun z₁ z₂ z₃ h₁ h₂ => h ⟨z₂, h₁, h₂⟩⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {g : ℕ} {a b : Fin g → Circle → S}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : StripSections g p}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  (hp : 2 < p) (hp' : p ≠ ⊤) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
  (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
  (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
    (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
  (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
  (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
  (hends : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
  {w δ κ ℓ : ℝ} {C : ℕ → ℝ} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} (hw : 0 < w) (hκ : 0 < κ) (hℓ : 0 < ℓ)
  (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j))
  (hf : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j) ∧ ∀ s, ∀ r ∈ Ioo (-ℓ) ℓ, |(f j (s, r)).im| < δ)
  (hfq : ∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ r ∈ Ico 0 ℓ, ∀ p,
    p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)) ↔
      ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i (s, r)))

include hp hp' ha hb hu h hΦ hhol hsm hends hξ hw hκ hℓ hP hf hfq

/-- **Control at the edges**: the pages of exact lines that follow a rigid disc, and whose clocks
show the same time, are controlled at their edges. -/
theorem exists_forall_isEdgeControlled (hab : Crosses a b) {m : ℕ}
    {φ : Fin m → OpenPartialHomeomorph S ℂ} {c e : Fin m → ℂ} {r : Fin m → ℝ} {α β : Fin m → ℝ → ℝ}
    {J : Set S} (hc : ∀ i, IsStripClock (fun ζ => stripForm u (ζ.re, ζ.im)) J (φ i) (c i) (r i)
      (α i) (β i)) {k : Fin m → S → ℝ}
    (hk : ∀ i, Function.support (k i) ⊆ (φ i).symm '' ball (c i) (r i))
    (hke : ∀ i, ∀ ζ : ℂ, ζ.re ∈ tsupport (α i) → ζ.im ∈ tsupport (β i) →
      ∀ᶠ s in 𝓝 ((φ i).symm (c i + coordinate (φ i) (c i) (r i) (stripForm u (ζ.re, ζ.im)))),
        k i s = ⟪e i, φ i s⟫)
    (hker : ∀ η : StripSections g p, linearisation Φ (complexStructurePath _) ξ η = 0 →
      (∀ i, ∫ ζ : ℂ, ⟪(α i ζ.re * β i ζ.im) • e i, pointVelocity Φ (φ i) (c i) (r i)
        ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))⟫ = 0) → η = 0)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ ε' s₁ γ₀ : ℝ, 0 < ε' ∧ 0 < s₁ ∧ 0 < γ₀ ∧ ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)),
      ∀ s₀ ∈ Ioo 0 s₁, ∃ ε₀ > 0, ∀ ℓ' ∈ Ioo 0 s₁, ∃ C', ∃ t₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ μ ∈ Ioo 0 t₀,
      ∀ U : ℂ → SymmetricProductSpace S g,
      (∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ) →
      (∀ ζ : ℂ, ζ.re ∈ Icc s₀ (1 - s₀) → (U ζ, stripForm u (ζ.re, ζ.im)) ∈ O) →
      (∀ ζ : ℂ, ζ.re ∈ Ioo ε s₀ →
        U ζ ∈ SymmetricProductSpace.mk '' univ.pi fun i => P (.inr i) '' {z | |z.im| < ε'}) →
      (∀ ζ : ℂ, ζ.re ∈ Ioo (1 - s₀) (1 - ε) →
        U ζ ∈ SymmetricProductSpace.mk '' univ.pi fun i => P (.inl i) '' {z | |z.im| < ε'}) →
      (∀ i, ∫ ζ : ℂ, α i ζ.re * β i ζ.im *
        ((points (U ((1 - 2 * ε + 2 * μ : ℝ) * ζ + (ε - μ : ℝ)))).map (k i)).sum =
          ∫ ζ : ℂ, α i ζ.re * β i ζ.im * ((points (stripForm u (ζ.re, ζ.im))).map (k i)).sum) →
      let ξ' j (x : ℝ × ℝ) := f j (x.1 / (1 - 2 * ε + 2 * μ), (μ - x.2) / (1 - 2 * ε + 2 * μ))
      ∃ Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ, (∀ j, ContDiffOn ℝ ∞ (Y j) (univ ×ˢ Ioo (-ℓ') 0) ∧
        ∀ s, ∀ t ∈ Ioo (-ℓ') 0, |(Y j (s, t)).im| < δ₁ ∧ fderiv ℝ (Y j) (s, t) (1, 0) =
          zeroSign j * quarterTurn (ν j (Y j (s, t), 0)) (fderiv ℝ (Y j) (s, t) (0, 1))) ∧
        (∀ s, ∀ t ∈ Ioo (-ℓ') 0,
          (U ⟨1 - ε + t, s⟩ = SymmetricProductSpace.mk fun i => P (.inl i) (Y (.inl i) (s, t))) ∧
          U ⟨ε - t, s⟩ = SymmetricProductSpace.mk fun i => P (.inr i) (Y (.inr i) (s, t))) ∧
        (∀ γ ∈ Ioc 0 γ₀, IsEdgeControlled μ ℓ' C' γ ξ' Y) ∧
        ((∀ j s, ∀ t ∈ Ioo (-ℓ') 0, Y j (s, t) = ξ' j (s, t)) → ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
          U ζ = narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ζ) := by
  have : CompactSpace (SymmetricProductSpace S g) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j = 1 ∨ zeroSign j = -1 := by
    rcases j with i | i
    exacts [.inl rfl, .inr rfl]
  -- thinner collars and shorter edges
  obtain ⟨δ', hδ', hδ'δ₁, hP', hd⟩ : ∃ δ' > 0, δ' < δ₁ ∧
      (∀ j, IsCollar (range (Sum.elim a b j)) w δ' (P j) ∧ IsSqueeze w δ' (P j) (ν j)) ∧
      Pairwise (Disjoint on fun i => P (.inl i) '' {z | |z.im| < δ'}) ∧
      Pairwise (Disjoint on fun i => P (.inr i) '' {z | |z.im| < δ'}) := by
    obtain hg | ⟨⟨i₀⟩⟩ := isEmpty_or_nonempty (Fin g)
    · exact ⟨δ₁ / 2, half_pos hδ₁, half_lt_self hδ₁, isEmptyElim, isEmptyElim, isEmptyElim⟩
    have hδ : 0 < δ := (abs_nonneg _).trans_lt ((hf (.inl i₀)).2 0 0 ⟨neg_lt_zero.2 hℓ, hℓ⟩)
    have h1 := eventually_pairwise_disjoint_collar (fun i => (hP (.inl i)).1) hw hδ
      (fun i => isCompact_range (ha.continuous i)) ha.disjoint
    have h2 := eventually_pairwise_disjoint_collar (fun i => (hP (.inr i)).1) hw hδ
      (fun i => isCompact_range (hb.continuous i)) hb.disjoint
    obtain ⟨δ', h3, h4, h5⟩ := ((h1.and h2).and (Ioo_mem_nhdsGT (lt_min hδ hδ₁))).exists
    obtain ⟨h6, h7⟩ := lt_min_iff.1 h5
    exact ⟨δ', h4, h7, fun j => ⟨(hP j).1.mono h6.le, (hP j).2.mono h6.le⟩, h3⟩
  obtain ⟨ℓ₁, hℓ₁, hℓ₁ℓ, hℓ₁4, hℓ₁C⟩ : ∃ l > 0, l ≤ ℓ ∧ l ≤ 1 / 4 ∧ |C 1| * l ≤ δ' / 4 := by
    have h1 : 0 < δ' / 4 / (|C 1| + 1) := by positivity
    refine ⟨min (min ℓ (1 / 4)) (δ' / 4 / (|C 1| + 1)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) (min_le_right _ _) (by positivity)
      (by positivity)).trans_eq ?_
    field_simp
  have hℓs : Ioo (-ℓ₁) ℓ₁ ⊆ Ioo (-ℓ) ℓ := Ioo_subset_Ioo (neg_le_neg hℓ₁ℓ) hℓ₁ℓ
  have hf4 (j s t) (ht : t ∈ Ioo (-ℓ₁) ℓ₁) : |(f j (s, t)).im| ≤ δ' / 4 :=
    ((hf j).1.abs_im_le hκ s (hℓs ht)).trans ((mul_le_mul_of_nonneg_left
      (abs_le.2 ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _)).trans hℓ₁C)
  obtain ⟨ε', L, γ₁, hε', hL, hγ₁, O, hO, H⟩ := exists_forall_page_le hp hp' ha hb hu h hΦ hhol hsm
    hends hξ hw hκ hℓ₁ hP'
    (fun j => ⟨(hf j).1.mono le_rfl hℓ₁ℓ fun n => le_rfl, fun s t ht =>
      (hf4 j s t ht).trans_lt (by linarith)⟩)
    (fun j s t ht => hfq j s t ⟨ht.1, ht.2.trans_le hℓ₁ℓ⟩) hab hδ' hd hℓ₁4
    (fun j s t ht => hf4 j s t ⟨by linarith [ht.1], ht.2⟩) hc hk hke hker
  obtain ⟨O₁, hO₁, hcomp⟩ := exists_mem_nhdsSet_diagonal_comp hO
  obtain ⟨η, hη, hstr⟩ := exists_forall_stripForm_mem_of_stretch hu hO₁
  refine ⟨ε', L / 4, γ₁ / 2, hε', by linarith [hL.1], half_pos hγ₁, O₁, hO₁, fun s₀ hs₀ =>
    ⟨min (η / 4) (min (1 / 64) s₀), by
      have := hs₀.1
      positivity, fun ℓ' hℓ' => ?_⟩⟩
  obtain ⟨C₁, hC₁, H⟩ := H (3 * ℓ' / 5) ⟨by linarith [hℓ'.1], by linarith [hℓ'.2, hL.1]⟩
  refine ⟨8 * C₁, min (min (η / 4) (L / 8)) (min (1 / 64) (ℓ' / 64)), by
    have := hℓ'.1
    have := hL.1
    positivity, fun ε hε μ hμ U hU hUO hU₂ hU₁ hUc => ?_⟩
  intro ξ'
  have hε2 := lt_min_iff.1 hε.2
  have hε3 := lt_min_iff.1 hε2.2
  have hμ2 := lt_min_iff.1 hμ.2
  have hμ3 := lt_min_iff.1 hμ2.1
  have hμ4 := lt_min_iff.1 hμ2.2
  set l : ℝ := 1 - 2 * ε + 2 * μ with hl
  have hl1 : 31 / 32 < l := by linarith [hμ.1]
  have hl2 : l < 33 / 32 := by linarith [hε.1]
  have hl0 : 0 < l := by linarith
  have hre (ζ : ℂ) : ((l : ℂ) * ζ + ((ε - μ : ℝ) : ℂ)).re = l * ζ.re + (ε - μ) := by simp
  have him (ζ : ℂ) : ((l : ℂ) * ζ + ((ε - μ : ℝ) : ℂ)).im = l * ζ.im := by simp
  have hle {t x : ℝ} (h1 : t / l ≤ x) : t ≤ l * x := by rwa [div_le_iff₀' hl0] at h1
  have hlt {t x : ℝ} (h1 : t / l < x) : t < l * x := by rwa [div_lt_iff₀' hl0] at h1
  have hgt {t x : ℝ} (h1 : x < t / l) : l * x < t := by rwa [lt_div_iff₀' hl0] at h1
  have H := H (μ / l) ((s₀ - ε + μ) / l) (div_pos hμ.1 hl0).le
    ⟨div_lt_div_of_pos_right (by linarith) hl0, (div_lt_iff₀ hl0).2 (by
      linarith [mul_lt_mul_of_pos_left hl1 hL.1, hs₀.2, hε.1])⟩
    (fun ζ => U (l * ζ + (ε - μ : ℝ))) (fun ζ hζ => (hU _ ?_).comp ζ
      (ContDiffAt.contMDiffAt (by fun_prop))) (fun ζ hζ => ?_) (fun ζ hζ => hU₂ _ ?_)
    (fun ζ hζ => hU₁ _ ?_) hUc
  · obtain ⟨Y, h1, h2, h3, h4⟩ := H
    have hA {t : ℝ} (ht : t ∈ Ioo (-ℓ') 0) : (μ - t) / l ∈ Ioo (μ / l) L :=
      ⟨div_lt_div_of_pos_right (by linarith [ht.2]) hl0, (div_lt_iff₀ hl0).2 (by
        linarith [mul_lt_mul_of_pos_left hl1 hL.1, ht.1, hℓ'.2, hL.1, hμ3.2])⟩
    refine ⟨fun j x => Y j (x.1 / l, (μ - x.2) / l), fun j => ⟨(h1 j).1.comp
      (f := fun x : ℝ × ℝ => (x.1 / l, (μ - x.2) / l)) (by fun_prop) fun x hx => ⟨trivial, hA hx.2⟩,
        fun s t ht => ⟨((h1 j).2 (s / l) _ (hA ht)).1.trans hδ'δ₁, ?_⟩⟩, fun s t ht => ?_,
          fun γ hγ => ?_, fun h5 ζ hζ => ?_⟩
    · have h5 := fderiv_comp_narrow (x := (s, t)) (((h1 j).1.contDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hA ht⟩)).differentiableAt (by simp))
      have h6 := (h1 j).2 (s / l) _ (hA ht)
      have h7 := eq_mul_quarterTurn (l := l) ((hP' j).2.im_pos _ 0 h6.1).ne' (hσ j) h6.2
      exact (h5.1.trans h7).trans (congrArg _ (congrArg _ h5.2.symm))
    · have h5 := h2 (s / l) _ (hA ht)
      have h6 : (l : ℂ) * ⟨1 - (μ - t) / l, s / l⟩ + (ε - μ : ℝ) = ⟨1 - ε + t, s⟩ := by
        refine Complex.ext ?_ ((him _).trans (mul_div_cancel₀ _ hl0.ne'))
        rw [hre, mul_sub, mul_div_cancel₀ _ hl0.ne']
        linarith
      have h7 : (l : ℂ) * ⟨(μ - t) / l, s / l⟩ + (ε - μ : ℝ) = ⟨ε - t, s⟩ := by
        refine Complex.ext ?_ ((him _).trans (mul_div_cancel₀ _ hl0.ne'))
        rw [hre, mul_div_cancel₀ _ hl0.ne']
        linarith
      rwa [h6, h7] at h5
    · have hγ' : γ * l ∈ Ioc 0 γ₁ := ⟨mul_pos hγ.1 hl0,
        (mul_le_mul hγ.2 hl2.le hl0.le (half_pos hγ₁).le).trans (by linarith)⟩
      have hr {t : ℝ} (ht : t ∈ Ioo (-μ) 0) : (μ - t) / l ∈ Ioo (μ / l) (3 * ℓ' / 5 / 4) :=
        ⟨div_lt_div_of_pos_right (by linarith [ht.2]) hl0, (div_lt_iff₀ hl0).2 (by
          linarith [mul_lt_mul_of_pos_left hl1 hℓ'.1, ht.1, hμ4.2, hℓ'.1])⟩
      have hJ (j) := integral_sq_add_comp_narrow_le (Y := Y j) (f := f j) (μ := μ) (t := -ℓ' / 2)
        (t' := -ℓ' / 3) (I := Ioo (μ / l) L) (by linarith) isOpen_Ioo ?_ (h1 j).1 ?_ ?_ ?_
        ((h3 (γ * l) hγ' _ (hr (t := -μ / 2) ⟨by linarith [hμ.1], by linarith [hμ.1]⟩)).1 j)
      · have hE (t : ℝ) : ∑ j, ∫ s, ((Y j (s / l, (μ - t) / l) - f j (s / l, (μ - t) / l)).im /
            Real.cosh (γ * s)) ^ 2 = l * ∑ j, ∫ s, ((Y j (s, (μ - t) / l) -
              f j (s, (μ - t) / l)).im / Real.cosh (γ * l * s)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h5 := Measure.integral_comp_div (fun s => ((Y j (s, (μ - t) / l) -
            f j (s, (μ - t) / l)).im / Real.cosh (γ * l * s)) ^ 2) l
          rw [abs_of_pos hl0, smul_eq_mul] at h5
          rw [← h5]
          refine integral_congr_ae (.of_forall fun s => ?_)
          have h6 : γ * l * (s / l) = γ * s := by field_simp
          simp only [h6]
        refine ⟨fun j => (hJ j).1, fun t ht => ?_, fun t ht h5 j s t' ht' => ?_⟩
        · refine (Finset.sum_le_sum fun j _ => (hJ j).2).trans ?_
          rw [← Finset.mul_sum]
          refine (mul_le_mul_of_nonneg_left (h3 (γ * l) hγ' _ (hr ht)).2.1 (by positivity)).trans ?_
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (hE t).ge (by positivity : 0 ≤ 8 * C₁))
          have h5 : 0 ≤ ∑ j, ∫ s, ((Y j (s, (μ - t) / l) - f j (s, (μ - t) / l)).im /
            Real.cosh (γ * l * s)) ^ 2 :=
            Finset.sum_nonneg fun j _ => integral_nonneg fun s => sq_nonneg _
          have h6 := mul_nonneg (mul_nonneg hl0.le hC₁) h5
          have h7 := mul_le_mul_of_nonneg_right (show 4 * l ≤ 8 by linarith) h6
          linarith
        · have h6 := hE t
          exact (h3 (γ * l) hγ' _ (hr ht)).2.2 ((mul_eq_zero.1 (h6.symm.trans h5)).resolve_left
            hl0.ne') j _ _ (hA ht')
      · refine Icc_subset_Ioo ((div_lt_iff₀ hl0).2 ?_) (by linarith [hℓ'.2, hL.1])
        linarith [mul_lt_mul_of_pos_left hl1 hℓ'.1, hμ4.2, hℓ'.1]
      · refine (hf j).1.contDiffOn.mono (prod_mono_right fun t ht => hℓs ⟨?_, ht.2.trans hL.2⟩)
        linarith [ht.1, div_pos hμ.1 hl0]
      · linarith [mul_lt_mul_of_pos_left hl2 hℓ'.1, hμ.1, hℓ'.1]
      · linarith [mul_lt_mul_of_pos_left hl1 hℓ'.1, hμ4.2, hℓ'.1]
    · have h6 := h4 ((μ + ℓ') / l) ⟨div_lt_div_of_pos_right (by linarith [hℓ'.1]) hl0, ?_⟩
        (fun j s t ht => ?_) ((ζ - (ε - μ : ℝ)) / l) ?_
      · rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 hl0.ne'), sub_add_cancel] at h6
        exact h6
      · exact ((div_lt_iff₀ hl0).2 (by
          linarith [mul_lt_mul_of_pos_left hl1 hL.1, hℓ'.2, hL.1, hμ3.2])).le
      · have h7 := h5 j (l * s) (μ - l * t) ⟨by linarith [hgt ht.2], by linarith [hlt ht.1]⟩
        simpa only [ξ', ← hl, mul_div_cancel_left₀ _ hl0.ne', sub_sub_cancel] using h7
      · have h7 : ((ζ - (ε - μ : ℝ)) / l).re = (ζ.re - (ε - μ)) / l := by
          rw [div_ofReal_re, sub_re, ofReal_re]
        rw [h7]
        refine ⟨div_lt_div_of_pos_right (by linarith [hζ.1]) hl0, lt_sub_comm.1 ?_⟩
        rw [div_lt_iff₀ hl0, sub_mul, div_mul_cancel₀ _ hl0.ne']
        linarith [hζ.2]
  · rw [hre]
    constructor <;> linarith [hlt hζ.1, hlt (lt_sub_comm.1 hζ.2)]
  · have h1 : l * ζ.re + (ε - μ) ∈ Icc s₀ (1 - s₀) := by
      constructor <;> linarith [hle hζ.1, hle (le_sub_comm.1 hζ.2)]
    have h2 := hUO (l * ζ + (ε - μ : ℝ)) (by rwa [hre])
    rw [hre, him] at h2
    refine hcomp _ _ _ h2 (hstr l (ε - μ) ?_ ?_ (ζ.re, ζ.im) ?_ ?_)
    · rw [abs_lt]
      constructor <;> linarith [hε.1, hμ.1]
    · rw [abs_lt]
      constructor <;> linarith [hε.1, hμ.1]
    · have h3 : 0 < (s₀ - ε + μ) / l := div_pos (by linarith [hμ.1]) hl0
      exact ⟨h3.le.trans hζ.1, hζ.2.trans (by linarith)⟩
    · exact ⟨hs₀.1.le.trans h1.1, h1.2.trans (by linarith [hs₀.1])⟩
  · rw [hre]
    constructor <;> linarith [hlt hζ.1, hgt hζ.2]
  · rw [hre]
    constructor <;> linarith [hlt (lt_sub_comm.1 hζ.2), hgt (sub_lt_comm.1 hζ.1)]

end SeibergWitten.HeegaardPlug
