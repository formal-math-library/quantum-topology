/-
The surface of a regular disc is invertible.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClockBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscDensity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPlan
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DualDensity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeCoordinate
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.InvertibleDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetClock

/-!
# The surfaces of regular discs

A regular disc has as many clocks as the kernel of its linearised equation has dimensions. They are
clocks of one-forms on the three-manifold, and with them the surface of the disc is invertible.

## Main results

* `FloerAnalysis.GenericCurves.RegularDisc.exists_isDiscPlan`: the values, duals and clocks.
* `SeibergWitten.HeegaardPlug.exists_isInvertible_disc`: the surface.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot Set SeibergWitten.DiscSurface
open SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A later part of a long ray. -/
theorem Handle.HasLongRay.later {w d : ℝ} {H : Handle w d} {l a₀ a₁ b₁ : ℝ}
    (h : H.HasLongRay l a₀ a₁ b₁) {l' a₀' : ℝ} (ha : a₀ ≤ a₀') (hl : 9 ≤ l') (hl' : l' ≤ l)
    (ha' : a₀' + 2 * l' ≤ a₁) : H.HasLongRay l' a₀' a₁ b₁ where
  one_le := h.one_le.trans ha
  nine_le := hl
  add_le := ha'
  lt := h.lt
  add_le_tubeLength := by linarith [h.add_le_tubeLength]
  speed_eq t ht := h.speed_eq t (ha.trans ht)
  rate_eq_of_le t ht := h.rate_eq_of_le t (by linarith)

/-- A clock is a test function in the strip. -/
theorem _root_.FloerAnalysis.GenericCurves.StripClock.isPlaneTest {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] {g : ℕ} {q : ℂ → SymmetricProductSpace S g} {K : Set S} (C : StripClock q K)
    {z : S} (hz : z ∈ K) : IsPlaneTest {ζ ∈ verticalStrip 0 1 |
      q ζ ∈ onePoint C.chart C.center C.radius g ∧ (points (q ζ)).Nodup ∧ z ∉ points (q ζ)}
      fun ζ => (C.re ζ.re * C.im ζ.im) • C.direction := by
  have h := C.isStripClock
  have h1 : tsupport (fun ζ : ℂ => (C.re ζ.re * C.im ζ.im) • C.direction) ⊆
      tsupport C.re ×ℂ tsupport C.im := by
    refine closure_minimal (fun ζ hζ => ?_)
      ((isClosed_tsupport _).preimage continuous_re |>.inter
        ((isClosed_tsupport _).preimage continuous_im))
    have h3 := mul_ne_zero_iff.1 (smul_ne_zero_iff.1 hζ).1
    exact ⟨subset_tsupport _ h3.1, subset_tsupport _ h3.2⟩
  have h2 : IsCompact (tsupport C.re ×ℂ tsupport C.im) := (isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) (h.tsupport_subset.trans Ioo_subset_Icc_self)).reProdIm
      h.hasCompactSupport
  refine ⟨?_, h2.of_isClosed_subset (isClosed_tsupport _) h1, fun ζ hζ => ?_⟩
  · exact ((h.contDiff_re.comp reCLM.contDiff).mul (h.contDiff_im.comp imCLM.contDiff)).smul
      contDiff_const
  · obtain ⟨h3, h4⟩ := h1 hζ
    exact ⟨h.tsupport_subset h3, h.mem_onePoint ζ h3 h4, h.nodup ζ h3 h4,
      fun h0 => h.notMem ζ h3 h4 z h0 hz⟩

section Plan

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T : ℝ}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n : ℕ}

/-- **A regular disc is a plan** for fields with small handles. Its linearised equation has dense
values, and dense duals up to the clocks, and the clocks are free. -/
theorem _root_.FloerAnalysis.GenericCurves.RegularDisc.exists_isDiscPlan
    (D : RegularDisc p a b (c.symm 0) x y u n) (hD : IsPlugDiagram a b c T)
    {C' : Fin n → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)}
    (hC : D.AreClocks C') {w κ ℓ δ : ℝ} (hw : 0 < w) (hκ : 0 < κ) (hℓ : 0 < ℓ) (hδ : 0 < δ)
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {C : ℕ → ℝ}
    {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ → P j z ∉ c.symm '' closedBall 0 1)
    (hf : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j))
    (hfu : ∀ j s, ∀ r ∈ Ico 0 ℓ,
      P j (f j (s, r)) ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)))
    {thin : Set (S × ℝ)} {L : ℝ} {F : PlugField o ι a b c thin T L} {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1) :
    let q (ζ : ℂ) := stripForm u (ζ.re, ζ.im)
    let X (j : Fin g ⊕ Fin g) (z : ℂ) := f j (z.im, z.re)
    let G₀ (i : Fin n) (x : ℂ × ℂ) := (x.1, (C' i).chart.symm ((C' i).center +
      coordinate (C' i).chart (C' i).center (C' i).radius (stripForm u (x.1.re, x.1.im)) + x.2))
    let f₀ (i : Fin n) (ζ : ℂ) := ((C' i).re ζ.re * (C' i).im ζ.im) • (C' i).direction
    ∃ K₀, ∃ ℓ₁ ∈ Ioc 0 ℓ, ∀ K ≥ K₀, ∀ ℓ' ∈ Ioc 0 ℓ₁, ∀ {d l a₀ a₁ b₁ : ℝ} {H : Handle w d}, 2 < d →
      H.HasLongRay l a₀ a₁ b₁ → IsDiscPlan F H P ν ε δ K κ ℓ' l a₀ a₁ b₁ q X ∧
        HasDenseValues F H P ν ε δ K κ ℓ' a₀ a₁ b₁ q X ∧
        HasDenseDuals F H P ν ε δ K κ ℓ' a₀ a₁ b₁ q X G₀ f₀ ∧
        HasFreeClocks F H P ν ε δ K κ ℓ' a₀ a₁ b₁ q X G₀ f₀ := by
  intro q X G₀ f₀
  obtain ⟨K₀, ℓ₁, hℓ₁, hplan⟩ := HeegaardPlug.exists_isDiscPlan hD D.isWhitneyDisk
    D.isHolomorphicDisk D.isCleanAt hε hF hw hδ hP hκ hℓ hf hfu
  refine ⟨K₀, min ℓ ℓ₁, ⟨lt_min hℓ hℓ₁, min_le_left _ _⟩,
    fun K hK ℓ' hℓ' {d l a₀ a₁ b₁ H} hd hH => ?_⟩
  obtain ⟨hpts, hplan⟩ := hplan K hK ℓ' ⟨hℓ'.1, hℓ'.2.trans (min_le_right _ _)⟩
  have hp := hplan hd hH
  have hf' (j) : IsEdge (zeroSign j) κ ℓ' (fun k => |C k|) (ν j) (f j) ∧
      ∀ z : ℂ, z.re ∈ Ioo 0 ℓ' → |(f j (z.im, z.re)).im| ≤ δ / 2 ∧
        ‖fderiv ℝ (fun z : ℂ => f j (z.im, z.re)) z‖ ≤ K * Real.exp (-κ * |z.im|) :=
    ⟨(hf j).mono le_rfl (hℓ'.2.trans (min_le_left _ _)) fun _ => le_rfl, fun z hz =>
      ⟨(hp.norm_le j z hz).1, (hp.norm_le j z hz).2.2⟩⟩
  have h1 : a₀ + 9 ≤ a₁ := by linarith [hH.add_le, hH.nine_le]
  have h2 : b₁ + 1 ≤ H.tubeLength := by linarith [hH.add_le_tubeLength, hH.nine_le]
  have h3 (t) (ht : t ∈ Icc a₀ b₁) : H.rate t = 1 :=
    hH.rate_eq_of_le t (by linarith [ht.2, hH.nine_le])
  have := D.finiteDimensional
  refine ⟨hp, ?_, ?_, ?_⟩
  · exact F.hasDenseValues hD hε hF D.two_lt D.ne_top D.isWhitneyDisk D.isDiscChart D.isStripCoeff
      D.isHolomorphicDisk D.isSmoothUpToBoundary D.hasExponentialEnds D.isSectionOf D.surjective
      D.isCleanAt hw hd hp.one_le_bound hκ hp.edge_mem_Ioc.1 hp.edge_mem_Ioc.2 hp.edge_le H
      hH.one_le h1 hH.lt h2 hH.speed_eq h3 hP hf' hpts
  · exact F.hasDenseDuals hD hε hF D.two_lt D.ne_top D.isWhitneyDisk D.isDiscChart D.isStripCoeff
      D.isHolomorphicDisk D.isSmoothUpToBoundary D.hasExponentialEnds D.isSectionOf D.isCleanAt hw
      hd hp.one_le_bound hκ hp.edge_mem_Ioc.1 hp.edge_mem_Ioc.2 hp.edge_le H hH.one_le h1 hH.lt h2
      hH.speed_eq h3 hP hf' hpts
      (fun i => ⟨(C' i).isStripClock.mem_maximalAtlas, (C' i).isStripClock.closedBall_subset⟩)
      (fun i => (C' i).isPlaneTest ⟨0, by simp, rfl⟩) hC
  · exact F.hasFreeClocks hD hε hF D.two_lt D.ne_top D.isWhitneyDisk D.isDiscChart D.isStripCoeff
      D.isHolomorphicDisk D.isSmoothUpToBoundary D.hasExponentialEnds D.isSectionOf D.isCleanAt hw
      hd hp.one_le_bound hκ hp.edge_mem_Ioc.1 hp.edge_mem_Ioc.2 hp.edge_le H hH.one_le h1 hH.lt h2
      hH.speed_eq h3 hP hf' hpts D.finrank_eq (fun i => (C' i).isStripClock) hC

end Plan

variable (M S : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] [Nonempty S] (g : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **The surface of a regular disc is invertible**, with as many clocks as the kernel of the
linearised equation has dimensions. -/
theorem exists_isInvertible_disc : ∃ l₀ : ℝ, ∀ {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T : ℝ} (_ : IsPlugDiagram a b c T)
    -- the disc
    {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {n : ℕ} (D : RegularDisc p a b (c.symm 0) x y u n)
    {C' : Fin n → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)}
    (_ : D.AreClocks C')
    -- its edges
    {w κ ℓ δ₀ : ℝ} (_ : 0 < w) (_ : 0 < κ) (_ : 0 < ℓ) {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {C : ℕ → ℝ} {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    (_ : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ₀ → P j z ∉ c.symm '' closedBall 0 1)
    (_ : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j))
    (_ : ∀ j s, ∀ r ∈ Ico 0 ℓ,
      P j (f j (s, r)) ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)))
    -- the plug
    {thin : Set (S × ℝ)} {L : ℝ} {F : PlugField o ι a b c thin T L} {ε δ : ℝ}
    (_ : ε ∈ Ioc 0 (1 / 4)) (_ : δ ∈ Ioc 0 δ₀) (_ : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (_ : ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2)
    -- the handle
    {d l a₀ a₁ b₁ : ℝ} {H : Handle w d} (_ : 2 < d) (_ : H.HasLongRay l a₀ a₁ b₁) (_ : l₀ ≤ l)
    (K : ℝ), ∃ K', ∃ t > 0, ∀ μ ∈ Ioc 0 t, ∃ θ : Fin n → PageFunction c,
    (∀ i, (∀ s t, (θ i).1 (s, t) = -((1 - 2 * ε + 2 * μ)⁻¹ ^ 2) *
        (C' i).re ((2 - t - ε + μ) / (1 - 2 * ε + 2 * μ)) * (C' i).weight s) ∧
      tsupport (θ i).1 ⊆ univ ×ˢ Ioo (1 + ε) (2 - ε) ∧
      ContDiff ℝ ∞ (fun t => (C' i).im (t / (1 - 2 * ε + 2 * μ))) ∧
      HasCompactSupport (fun t => (C' i).im (t / (1 - 2 * ε + 2 * μ))) ∧
      ∀ {f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
        (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
          ∀ k, f k (F.page x) = F.frame k (F.page x)) →
        clockField hf (fun t => (C' i).im (t / (1 - 2 * ε + 2 * μ))) (F.pageField (θ i)) ≠ 0) ∧
    ∀ {A : Set M} {H' : Handle w d} {B η : ℝ} {N : AlignedField F A H' P ν ε δ μ B},
      H.IsRaised H' a₁ b₁ → t⁻¹ ≤ ∫ x in a₁..b₁, H'.rate x → μ ≤ t * η → μ ≤ ε →
      0 < η → H.radius (d + 1) + 1 ≤ B →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
      (∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖) →
      ∀ (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y)
        {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
        {Y : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ},
      N.IsGuided K κ ℓ η (fun ζ => stripForm u (ζ.re, ζ.im)) G ξ Y →
      (∀ j s, ∀ t ∈ Ioc (-ℓ) 0, ξ j (s, t) =
        f j (s / (1 - 2 * ε + 2 * μ), (μ - t) / (1 - 2 * ε + 2 * μ))) →
      ∀ {u' : (y : M) → TangentSpace (𝓡 3) y} {St : StillSet N.isFrame u' (Fin g ⊕ Fin g)}
        {χ : Fin g ⊕ Fin g → M → ℝ} {V W : Set M} {v : ℝ → M → Fin 3 → ℝ} {h : ℝ → M → ℝ} {ρ : ℝ}
        {hρ : 0 < ρ} {hρF : ρ ≤ F.short.radius} {k m : ℕ} {a' : Fin m → ℂ → ℂ} {σ₀ : ℝ → M → ℍ[ℝ]},
      (∀ s, (G s).IsFilled V (v s) (h s)) → IsOpen W → St.carrier ⊆ W →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ W) →
      (∀ p ∈ N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) ξ, p.2 ∈ W →
        ∃ j, ∃ r ∈ Icc 0 a₀, N.handle j (spacePoint (r, 0)) = p.2) →
      (∀ j, (∀ y ∉ A, χ j y = 0) ∧
        ∀ r ∈ Icc 0 (a₀ + l), ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1) →
      let T' (_ : Unit) : LinearTube N.frame := (F.short.congr hFN).shrink hρ hρF
      St.HasSurface v h T' (fun _ => k) (fun _ => k) (fun _ => m) (fun _ => F.short.rotation 0) V
        (N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) ξ) (fun _ _ _ => 0) (fun _ => a') σ₀ →
      St.IsInvertibleWith χ v T' (fun _ => k) (fun _ => k) (fun _ => m) σ₀
        (fun i t => (C' i).im (t / (1 - 2 * ε + 2 * μ))) (fun i => F.pageField (θ i)) K' := by
  obtain ⟨l₀, h56⟩ := exists_isInvertible M S g
  refine ⟨l₀, fun {o ι a b c T} hD {x y u n} D {C'} hC {w κ ℓ δ₀} hw hκ hℓ {P ν C f} hP hf hfu
    {thin L F ε δ} hε hδ hF hshort {d l a₀ a₁ b₁ H} hd hH hl K => ?_⟩
  have hP' (j) : IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ → P j z ∉ c.symm '' closedBall 0 1 :=
    ⟨(hP j).1.mono hδ.2, (hP j).2.1.mono hδ.2, fun z hz => (hP j).2.2 z (hz.trans_le hδ.2)⟩
  obtain ⟨K₀, ℓ₁, hℓ₁, hplan⟩ := D.exists_isDiscPlan hD hC hw hκ hℓ hδ.1 hP' hf hfu hε hF
  set K' := max K K₀
  obtain ⟨hp, hDV, hDD, hFC⟩ := hplan K' (le_max_right _ _) ℓ₁ ⟨hℓ₁.1, le_rfl⟩ hd hH
  have := D.finiteDimensional
  have hsheet (i : Fin n) {ζ : ℂ} (hζ : stripForm u (ζ.re, ζ.im) ∈
      onePoint (C' i).chart (C' i).center (C' i).radius g) :
      let s := (C' i).center + coordinate (C' i).chart (C' i).center (C' i).radius
        (stripForm u (ζ.re, ζ.im)) + 0
      s ∈ ball (C' i).center (C' i).radius ∧
        (C' i).chart.symm s ∈ points (stripForm u (ζ.re, ζ.im)) := by
    obtain ⟨t, h1, h2, h3, h4⟩ := exists_points_eq_cons_coordinate hζ rfl
    simp only [add_zero]
    refine ⟨?_, h1 ▸ Multiset.mem_cons_self _ _⟩
    rwa [coordinate_eq h1 h2 h3 h4, add_sub_cancel, mem_ball_iff_norm]
  have hbd (i : Fin n) := hp.exists_curveIntegral_le_of_isDualField (isSheetChart_of_onePoint
    D.isHolomorphicDisk (C' i).isStripClock.mem_maximalAtlas (C' i).isStripClock.closedBall_subset)
    (((C' i).isPlaneTest ⟨0, by simp, rfl⟩).mono fun ζ hζ => ⟨hζ.1, hζ.2.1, (hsheet i hζ.2.1).1⟩)
    fun ζ hζ => by
      obtain ⟨h1, h2, -, h3⟩ := ((C' i).isPlaneTest ⟨0, by simp, rfl⟩).tsupport_subset hζ
      exact ⟨h1, fun h => h3 (h ▸ (hsheet i h2).2)⟩
  have : Nonempty (PageFunction c) := ⟨0, contMDiff_const, .zero, by simp⟩
  choose t₀ ht₀ hθ using fun i => hp.exists_isDualField hD (C' i)
  choose! θ hθ using hθ
  obtain ⟨t₁, ht₁, ht₁'⟩ : ∃ t₁ > 0, ∀ i, t₁ ≤ t₀ i := by
    obtain ⟨t, h1, h2⟩ := ((eventually_all.2 fun i => Ioc_mem_nhdsGT (ht₀ i)).and
      self_mem_nhdsWithin).exists
    exact ⟨t, h2, fun i => (h1 i).2⟩
  have hpage {μ : ℝ} (i) (hμ : μ ∈ Ioc 0 t₁) : tsupport (F.pageField (θ i μ)) ⊆
      F.page '' {x ∈ F.page.source | x.2 ∈ Ioo (1 + ε) (2 - ε)} := by
    refine (tsupport_smul_subset_left _ _).trans ((F.tsupport_indicator_subset _).trans
      (image_mono fun x hx => ⟨PlugField.mem_page_source_of_mem_Ioo (fun h => ((θ i μ).2.2.2 hx).1
        ⟨0, by simp, h.symm⟩) ((θ i μ).2.2.2 hx).2, ?_⟩))
    exact ((hθ i μ ⟨hμ.1, hμ.2.trans (ht₁' i)⟩).2.1 hx).2
  obtain ⟨K₂, t₂, ht₂, hinv⟩ := h56 hD hshort hp hDV hl _ _
    (fun μ i t => (C' i).im (t / (1 - 2 * ε + 2 * μ))) (fun μ i => F.pageField (θ i μ)) hDD hFC
    hbd ht₁
    (fun μ hμ i => ⟨(hθ i μ ⟨hμ.1, hμ.2.trans (ht₁' i)⟩).2.2.2.1, hpage i hμ⟩) fun D' hD' i => by
    have h := (hθ i D'.μ ⟨D'.pos, D'.le.trans (ht₁' i)⟩).2.2.2.2.2 (D'.ofLE (ht₁' i)) rfl
      (hD'.ofLE (ht₁' i))
    exact ⟨h.isTestField, h.isNormal, h.mem_region, h.abs_sub_le⟩
  have hK : 0 < 4 * (|K'| + 1) := by positivity
  refine ⟨K₂, min (min t₁ t₂) (4 * (|K'| + 1))⁻¹, by positivity, fun μ hμt => ⟨fun i => θ i μ,
    fun i => ?_, fun {A H' B η N} hH' ht hμη hμε hη hB hA hN hFN {G ξ Y} hG hξ {u' St χ V W v h ρ'
      hρ hρF k m a' σ₀} hfill hWo hW hWF hWs hχ hSt => ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := hθ i μ ⟨hμt.1, hμt.2.trans <| (min_le_left _ _).trans <|
      (min_le_left _ _).trans (ht₁' i)⟩
    exact ⟨h1, h2, h3, h4, fun hf hfF => h5 hf hfF (C' i).exists_ne_zero⟩
  have ht' : min (min t₁ t₂) (4 * (|K'| + 1))⁻¹ ≤ t₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hμK : 2 * K' * μ < η := by
    have h1 : μ ≤ (4 * (|K'| + 1))⁻¹ * η :=
      hμη.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hη.le)
    rw [inv_mul_eq_div, le_div_iff₀ hK] at h1
    nlinarith [le_abs_self K', abs_nonneg K', hμt.1]
  refine hinv hH' ((inv_anti₀ (by positivity) ht').trans ht) hμt.1 (hμt.2.trans ht') hμε hη hB hA hN
    hFN (hG.mono hμt.1 (le_max_left _ _) hℓ₁.2 hμK) (fun j s t ht => ?_) hfill hWo hW
    (fun _ => hWF) hWs hχ hSt
  rw [hξ j s t ⟨(neg_le_neg hℓ₁.2).trans_lt ht.1, ht.2⟩]
  simp only [div_ofReal_re, div_ofReal_im]
  simp

end SeibergWitten.HeegaardPlug
