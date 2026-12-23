/-
Limit currents of solutions near a holomorphic disc.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ControlledCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ControlledPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurrentOnPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgePeriods
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatShells
import Canon.Lemmas.SeibergWitten.MovingPath.LocalVanishing

/-!
# The current of a disc

Let the zeros of solutions tend to holomorphic pages near a regular disc, and let the clocks of the
disc show the same time on these pages as on the disc. Then the pages are those of the disc, and
behind them the limit current runs along the surface of the disc.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_vanishesOn_disc`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric Set SymmetricProductSpace Topology
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {w δ₀ : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

open Classical in
/-- **The zeros lie on the surface of the disc**, on the pages and in the flat balls, if the pages
are near the disc and the clocks show the same time. -/
theorem exists_forall_vanishesOn_disc (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (ht : (F 0).HasTime) (hw : 0 < w) (hA : IsAligning F w A P ν ε δ δ₀) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {x y : SymmetricProductSpace S g} {m : ℕ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (D : RegularDisc p a b (c.symm 0) x y u m)
    {Q : Fin m → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)}
    (hQ : D.AreClocks Q) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ)
    {x₀ y₀ : SymmetricProductSpace S g}
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu₀ : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x₀ y₀ u₀) :
    ∀ᶠ r in 𝓝[>] 0, ∀ᶠ δ₁ in 𝓝[>] 0, ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)),
      ∃ ε' > 0, ∃ s₁ > 0, ∃ Z, IsCompact Z ∧ Z ⊆ (F 0).page.target ∧
      Disjoint Z (closure {x | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t, ∃ p ∈ points (stripForm u₀ (s, t)),
        p ≠ c.symm 0 ∧ (F 0).page (p, 2 - s) = x}) ∧ ∃ s₂ > 0, ∀ s₀ ∈ Ioo 0 s₁,
      HoldsInBalls F w A P ν ε δ r δ₁ fun {n _ _ μ _} η N =>
        let q (ζ : ℂ) := stripForm u (ζ.re, ζ.im)
        ∀ (K : ℝ) (f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ) (G : ℝ → ExactField o) (G₁ G₂ : ExactField o),
        (∀ j, IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (f j)) →
        let ξ j := (N.guide j (f j)).curve
        N.IsGuided K κ ℓ η q G ξ (fun j => curlField (N.edgeForm η j (f j))) →
        IsMovingField G (A n) G₁ G₂ →
        ∀ (R : PathSequence o) (A' : Set M) (D' : ℝ) (k : ℂ → S → ℕ∞) (B' E' : ℂ → ℂ → ℕ∞)
          (U : ℂ → SymmetricProductSpace S g), A n ⊆ A' → IsFieldSequence (F n) A' (ε n) D' R →
        HasFieldLimit R (F n) (ε n) k B' E' →
        (∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) →
          (ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧
            ∀ p ≠ c.symm 0, k ζ p = (points (U ζ)).count p) ∧
          (ζ.re ∈ Icc s₀ (1 - s₀) → (U ζ, q ζ) ∈ O) ∧
          (ζ.re < s₀ → U ζ ∈
            SymmetricProductSpace.mk '' univ.pi fun j => P (.inr j) '' {z | |z.im| < ε'}) ∧
          (1 - s₀ < ζ.re → U ζ ∈
            SymmetricProductSpace.mk '' univ.pi fun j => P (.inl j) '' {z | |z.im| < ε'})) →
        (∀ i, ∫ ζ : ℂ, (Q i).re ζ.re * (Q i).im ζ.im * ((points (U
            ((1 - 2 * ε n + 2 * μ : ℝ) * ζ + (ε n - μ : ℝ)))).map (Q i).weight).sum =
          ∫ ζ : ℂ, (Q i).re ζ.re * (Q i).im ζ.im * ((points (q ζ)).map (Q i).weight).sum) →
        ∀ (l : Filter ℕ) (τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
          (Λ : PathForm M →ₗ[ℝ] ℝ), l.NeBot → l ≤ atTop →
        (∀ᶠ i in l, ∀ p : ℝ × M, p.2 ∉ A n → τ i p = R.form i p) →
        let v s := (G s).field
        TendsToCurrent N.frame v l τ Λ → IsPositiveCurrent N.frame v Λ →
        (∀ x ∈ Z, ∀ t, ∀ᶠ q in atTop ×ˢ 𝓝 (t, x), q.2 ∉ R.smallSet q.1) →
        VanishesOn v Λ (univ ×ˢ (F n).gap s₂) →
        (∀ ζ : ℂ, ζ.re ∈ Ioo (ε n) (1 - ε n) → U ζ = narrowDisc (ε n) μ q ζ) ∧
        VanishesOn v Λ (univ ×ˢ ((F n).page '' ((F n).page.source ∩
          univ ×ˢ Ioo (1 + ε n) (2 - ε n)) ∪ interior Z ∪ (F n).gap s₂ ∪
            N.back (r / 2) 0 (Sum.elim (F 0).lower (F 0).upper)) \ N.surface q ξ) := by
  have hδ₀ := hA.pos
  have hP (j : Fin g ⊕ Fin g) : IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧
      IsSqueeze w δ₀ (P j) (ν j) := ⟨hA.isCollar j, hA.isSqueeze j⟩
  -- the edges of the disc
  obtain ⟨x', hx'⟩ : ∃ x' : Fin g ⊕ Fin g → ℝ, ∀ j, P j (x' j) ∈ points x := by
    have h1 (c : Fin g → Set S) (hc : x ∈ torus c) (i : Fin g) : ∃ p ∈ c i, p ∈ points x := by
      obtain ⟨p, hp, rfl⟩ := hc
      exact ⟨p i, hp i, mem_points_mk.2 ⟨i, rfl⟩⟩
    have h2 (j : Fin g ⊕ Fin g) : ∃ p ∈ range (Sum.elim a b j), p ∈ points x := by
      have hu := D.isWhitneyDisk
      rcases j with i | i
      · exact h1 _ (hu.1 ⟨-I, by simp⟩ rfl ▸ hu.2.2.1 _ (by simp) (by simp)) i
      · exact h1 _ (hu.1 ⟨-I, by simp⟩ rfl ▸ hu.2.2.2 _ (by simp) (by simp)) i
    choose p hp hpx using h2
    choose z hz hzp using fun j => (hP j).1.subset (hp j)
    refine ⟨fun j => (z j).re, fun j => ?_⟩
    rw [show ((z j).re : ℂ) = z j from Complex.ext rfl (hz j).symm, hzp]
    exact hpx j
  have : Nonempty S := ⟨c.symm 0⟩
  obtain ⟨κ', ℓ', C', f₀, y', hκ', hℓ', hf₀⟩ := exists_isEdge hD.isCurveFamily_lower
    hD.isCurveFamily_upper D.isWhitneyDisk D.isHolomorphicDisk D.isSmoothUpToBoundary
    D.hasExponentialEnds hw hδ₀ fun j => ⟨hx' j, hP j⟩
  obtain ⟨d₀, r₀, hr₀, hE⟩ := exists_forall_vanishesOn (F 0) hD hw hδ₀ hP hκ hℓ C
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ one_pos)] with r hr
  filter_upwards [Ioo_mem_nhdsGT hδ₀, eventually_disjoint_collar hD.isCurveFamily_lower
    hD.isCurveFamily_upper hw hδ₀ fun j => (hP j).1] with δ₁ hδ₁ hdis
  obtain ⟨ε', s₁, γ₀, hε', hs₁, hγ₀, O, hO, hU⟩ := exists_forall_isEdgeControlled D.two_lt D.ne_top
    hD.isCurveFamily_lower hD.isCurveFamily_upper D.isWhitneyDisk D.isDiscChart D.isStripCoeff
    D.isHolomorphicDisk D.isSmoothUpToBoundary D.hasExponentialEnds D.isSectionOf hw hκ' hℓ' hP
    (fun j => ⟨(hf₀ j).1, (hf₀ j).2.2.2.2.1⟩) (fun j => (hf₀ j).2.2.2.2.2) hD.crosses
    (fun i => (Q i).isStripClock) (fun i => (subset_tsupport _).trans
      ((Q i).tsupport_subset_diff.trans sdiff_subset)) (fun i => (Q i).weight_eq) hQ hδ₁.1
  obtain ⟨Z, hZ, hZF, hZu, s₂, hs₂, hsh⟩ := exists_forall_mem_shell (F 0) hD ht hδ₁.1
    ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩ (fun j => (hP j).1.mono hδ₁.2.le) hu₀
  refine ⟨O, hO, ε', hε', min s₁ (1 / 2), by positivity, Z, hZ, hZF, hZu, s₂, hs₂,
    fun s₀ hs₀ => ?_⟩
  have hs₀2 : s₀ < 1 / 2 := hs₀.2.trans_le (min_le_right _ _)
  obtain ⟨ε₀, hε₀, hU⟩ := hU s₀ ⟨hs₀.1, hs₀.2.trans_le (min_le_left _ _)⟩
  refine ⟨0, d₀, 1, one_pos, fun _ d H a₀ a₁ b₁ _ hd _ _ _ => ?_⟩
  have hAZ : ∀ᶠ n in atTop, ∀ x ∈ Z, x ∉ A n := by
    have h1 : ∀ᶠ p : ℕ × M in atTop ×ˢ 𝓝ˢ Z, p.2 ∉ A p.1 :=
      hZ.mem_prod_nhdsSet_of_forall fun x hx => hA.eventually_notMem x (.inl (.inl (hZF hx)))
    exact h1.curry.mono fun n hn x hx => hn.self_of_nhdsSet x hx
  filter_upwards [hA.tendsto.eventually_lt_const (show (0 : ℝ) < min (min ε₀ (1 / 16))
    (min (s₂ / 2) s₀) by have := hs₀.1; positivity),
    hA.tendsto_right.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4), hA.eventually_le,
    hA.eventually_isProductAt,
    hAZ, hA.eventually_time s₂ hs₂] with n hεn hδ4 hδδ hprod hAZ htime
  simp only [lt_min_iff] at hεn
  obtain ⟨⟨hεn, hε16⟩, hεs₂, hεs₀⟩ := hεn
  refine .of_forall fun _ H' _ _ => ?_
  filter_upwards [eventually_ge_atTop (H'.radius (d + 1) + 1), eventually_gt_atTop (H'.radius 0)]
    with B hB hB0 ℓ₁ hℓ₁ κ₁ hκ₁ k₁ hk₁
  have hgA (x : M) (hx : x ∈ A n) : x ∉ (F n).gap s₂ :=
    (F n).notMem_gap hD.lt (fun x hx => by
      rw [hF.winding_eq]
      exact htime x hx) hx
  have hprod' (q : S × ℝ) (hq : q ∈ (F n).page.source) (ht : q.2 ∈ Ioo (1 + ε n) (2 - ε n)) :
      (F n).page q ∉ A n ∧ (F n).IsProductAt (F n).height (F n).page q := by
    rw [hF.page_eq] at hq ⊢
    rw [hF.height_eq]
    exact hprod q hq ht
  obtain ⟨η₁, hη₁, hE⟩ := hE d hd H' (thin n) (F n) (A n) (ε n) (δ n) B r δ₁ ℓ₁ κ₁ k₁
    (hF.winding_eq n) ⟨hA.pos_left n, hε16⟩ ⟨hA.pos_right n, hδ4⟩ hδδ hB hprod'
    ⟨hr.1, hr.2.le.trans (min_le_left _ _)⟩ ⟨hδ₁.1, hδ₁.2.le⟩
    (fun j z hz => (F n).height_eq_zero _ (hA.notMem j z (hz.trans hδ₁.2))) hℓ₁ hκ₁ hk₁
  filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
  obtain ⟨C₁, ℓ₂, hℓ₂, hE⟩ := hE η hη
  obtain ⟨ℓ₃, hℓ₃, h1⟩ : ∃ ℓ₃ > 0, ℓ₃ ≤ ℓ₂ ∧ ℓ₃ < s₁ ∧ ℓ₃ < s₂ / 2 ∧ ℓ₃ < 1 / 4 ∧ ℓ₃ < ℓ ∧
      4 * ℓ₃ < ℓ' ∧ |C 1| * (2 * ℓ₃) < δ₁ ∧ |C' 1| * (4 * ℓ₃) < δ₁ := by
    have h1 {k x : ℝ} (hx : 0 < x) : ∀ᶠ y in 𝓝[>] (0 : ℝ), k * y < x := by
      have h2 : Tendsto (fun y : ℝ => k * y) (𝓝[>] 0) (𝓝 0) :=
        (Continuous.tendsto' (by fun_prop) _ _ (mul_zero k)).mono_left nhdsWithin_le_nhds
      exact h2.eventually_lt_const hx
    have h2 {x : ℝ} (hx : 0 < x) : ∀ᶠ y in 𝓝[>] (0 : ℝ), y < x := by simpa using h1 (k := 1) hx
    obtain ⟨y, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := ((h2 hℓ₂).and ((h2 hs₁).and
      ((h2 (half_pos hs₂)).and ((h2 (by norm_num : (0 : ℝ) < 1 / 4)).and ((h2 hℓ).and
        ((h1 (k := 4) hℓ').and ((h1 (k := |C 1| * 2) hδ₁.1).and ((h1 (k := |C' 1| * 4) hδ₁.1).and
          self_mem_nhdsWithin)))))))).exists
    exact ⟨y, h11, h3.le, h4, h5, h6, h7, h8, by rwa [← mul_assoc], by rwa [← mul_assoc]⟩
  obtain ⟨hℓ₃ℓ₂, hℓ₃s₁, hℓ₃s₂, hℓ₃4, hℓ₃ℓ, hℓ₃ℓ', hC1, hC'1⟩ := h1
  obtain ⟨C'', t₀, ht₀, hU⟩ := hU ℓ₃ ⟨hℓ₃, hℓ₃s₁⟩
  filter_upwards [eventually_ge_atTop C₁] with C₂ hC₂
  filter_upwards [hE ℓ₃ ⟨hℓ₃, hℓ₃ℓ₂⟩ C'', Ioo_mem_nhdsGT (lt_min (lt_min ht₀ hℓ₃) (hA.pos_left n))]
    with μ hE hμ N hN
  obtain ⟨hμ0, hμ1⟩ := hμ
  simp only [lt_min_iff] at hμ1
  obtain ⟨⟨hμt, hμℓ₃⟩, hμε⟩ := hμ1
  obtain ⟨hNf, ⟨e, m', h', β, hNb⟩, -⟩ := hN
  intro q K f G G₁ G₂ hf ξ hG hGm R A' D' k' B' E' U hAA hR hL hU' hclock l τ Λ hl' hl hτ v hΛ hΛp
    hZR hgap
  have hε0 := hA.pos_left n
  have hT : 0 < T := by linarith [hD.lt]
  have hℓ₃2 : ε n + ℓ₃ ≤ 1 / 2 := by linarith
  set c' := 1 - 2 * ε n + 2 * μ with hc'
  have hc1 : 1 / 2 ≤ c' := by linarith
  have hc0 : 0 < c' := by linarith
  -- the pages are controlled at their edges
  obtain ⟨Y, hY, hUY, hYc, hYU⟩ := hU (ε n) ⟨hε0, hεn⟩ μ ⟨hμ0, hμt⟩ U (fun ζ hζ => (hU' ζ hζ).1.1)
    (fun ζ hζ => (hU' ζ ⟨by linarith [hζ.1], by linarith [hζ.2]⟩).2.1 hζ)
    (fun ζ hζ => (hU' ζ ⟨hζ.1, by linarith [hζ.2]⟩).2.2.1 hζ.2)
    (fun ζ hζ => (hU' ζ ⟨by linarith [hζ.1], hζ.2⟩).2.2.2 hζ.1) hclock
  -- the edges of the disc, up to periods
  obtain ⟨k, hk⟩ := hG.exists_curve_eq hf (fun j => (hf₀ j).1) (fun j => (hf₀ j).2.2.2.2.2) hκ hκ'
    hw.ne' (fun j => (hP j).1.mono hδ₁.2.le) hdis hc' hc1 ⟨hμ0, hμℓ₃⟩ hℓ₃ℓ hℓ₃ℓ' hC1 hC'1
  let Y' (j : Fin g ⊕ Fin g) (x : ℝ × ℝ) : ℂ := Y j x + k j * w
  have hν (j) (z : ℂ) : ν j (z + k j * w, 0) = ν j (z, 0) :=
    Function.Periodic.int_mul (f := fun z => ν j (z, 0)) (fun z => (hP j).2.add_period z 0) (k j) z
  have hPk (j) (z : ℂ) (hz : |z.im| < δ₁) : P j (z + k j * w) = P j z :=
    (((hP j).1.mono hδ₁.2.le).eq_iff _ _ hz (by simpa using hz)).2 ⟨k j, rfl⟩ |>.symm
  have hY' (j) (s t : ℝ) (ht : t ∈ Ioo (-ℓ₃) 0) : |(Y' j (s, t)).im| < δ₁ := by
    simpa [Y'] using ((hY j).2 s t ht).1
  have hctrl (γ : ℝ) (hγ : γ ∈ Ioc 0 γ₀) : IsEdgeControlled μ ℓ₃ C'' γ ξ Y' :=
    (hYc γ hγ).add_const hℓ₃ hμℓ₃.le (fun j => k j * w) hk fun _ _ _ _ => rfl
  -- the current near the edges
  have hGA (t : ℝ) (x : M) (hx : x ∉ A n) : v t x ⬝ᵥ v t x = 1 := by
    have h1 := (hG.eventually_field_eq_of_notMem hμ0 hx).self_of_nhds t
    have h2 := N.field_eq_of_notMem (hA.isClosed n) hB0 hx
    change (G t).field x ⬝ᵥ (G t).field x = 1
    rw [h1, h2.1, h2.2]
  have hFA : (F n).handles ⊆ A n := (hA.handles_subset n).trans interior_subset
  have hZA (x : M) (hx : x ∈ interior Z) := And.intro (hAZ x (interior_subset hx))
    (hZR x (interior_subset hx))
  have hpc := hL.isPageCurrent (N := N) (Y := Y') (G := v) (W := interior Z) hε0 hℓ₃ hℓ₃2
    (fun j => (hP j).1.mono hδ₁.2.le) hdis (fun j z hz => hA.notMem j z (hz.trans hδ₁.2)) hR
    (hA.isClosed n) hFA hAA (fun ζ hζ => (hU' ζ hζ).1) (fun j => ⟨(hY j).1.add contDiffOn_const,
      fun s t ht => ⟨hY' j s t ht, by
        rw [show fderiv ℝ (Y' j) (s, t) = fderiv ℝ (Y j) (s, t) from fderiv_add_const _, hν]
        exact ((hY j).2 s t ht).2⟩⟩) (fun s t ht =>
      ⟨(hUY s t ht).1.trans (congrArg _ (funext fun i => (hPk _ _ ((hY _).2 s t ht).1).symm)),
        (hUY s t ht).2.trans (congrArg _ (funext fun i => (hPk _ _ ((hY _).2 s t ht).1).symm))⟩)
    hτ hl hGA hΛ isOpen_interior hZA
  have hpc' := hpc.union ((F n).isOpen_gap hT s₂)
    ⟨1, one_pos, fun t x hx => (hGA t x fun hxA => hgA x hxA hx).ge⟩ hgap fun j s t ht =>
      N.pageLine_notMem_gap hD.lt hε0 hs₂ hℓ₃2 (fun h => hA.notMem j _ ((hY' j s t ht).trans hδ₁.2)
        ⟨0, by simp, h.symm⟩) ht
  have hNb' : N.IsBarrier r δ₁ ℓ₁ (Sum.elim (F 0).lower (F 0).upper) κ₁ (k₁ * μ) C₁ e m' h' β :=
    { hNb with le_turn_mul := fun j p hp =>
        (mul_le_mul_of_nonneg_right hC₂ (by positivity)).trans (hNb.le_turn_mul j p hp) }
  obtain ⟨hYξ, W, hW, hWb, hWΛ⟩ := hE N e m' h' β f K q G G₁ G₂ hNf hNb' hf hG hGm Λ _ Y' γ₀ hγ₀
    hΛp hpc' (fun j p hp => by
      have h1 := hsh (thin n) (F n) (A n) w d H' ν (ε n) (δ n) μ B ℓ₃ N (hF.page_eq n)
        (hF.winding_eq n) hε0 hℓ₃ (by linarith) j p hp
      rw [union_assoc _ (interior Z), show (F n).gap s₂ = (F 0).gap s₂ by
        simp only [PlugField.gap, hF.winding_eq]]
      exact h1) hctrl
  have hUq (ζ : ℂ) (hζ : ζ.re ∈ Ioo (ε n) (1 - ε n)) : U ζ = narrowDisc (ε n) μ q ζ :=
    hYU (fun j s t ht => add_right_cancel ((hYξ j s t ht).trans (hk j s t ht))) ζ hζ
  -- the current vanishes off the surface
  have h1 : VanishesOn v Λ (univ ×ˢ ((F n).page '' ((F n).page.source ∩
      univ ×ˢ Ioo (1 + ε n) (2 - ε n))) \ N.surface q ξ) :=
    hL.vanishesOn_page hR (hA.isClosed n) hFA hAA (fun ζ hζ p hp => by
      rw [← hUq ζ hζ]
      exact (hU' ζ hζ).1.2 p hp) hτ hl hΛ ξ
  have h2 : VanishesOn v Λ (univ ×ˢ interior Z \ N.surface q ξ) :=
    hR.vanishesOn (hA.isClosed n) hFA hτ hl hΛ fun p hp =>
      ⟨(hZA p.2 hp.1.2).1, (hZA p.2 hp.1.2).2 p.1⟩
  have h3 {V : Set M} (hV : IsOpen V) : IsOpen ((univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV
  have h4 := h3 ((F n).page.isOpen_image_source_inter (s := univ ×ˢ Ioo (1 + ε n) (2 - ε n))
    (isOpen_univ.prod isOpen_Ioo))
  have h5 := h4.union (h3 (isOpen_interior (s := Z)))
  have h6 := h3 ((F n).isOpen_gap hT s₂)
  have h7 := ((h1.union h2 h4 (h3 isOpen_interior)).union (hgap.mono sdiff_subset) h5 h6).union hWΛ
    (h5.union h6) (h3 hW)
  simp only [← prod_union] at h7
  exact ⟨hUq, h7.mono (sdiff_subset_sdiff_left (prod_mono_right (union_subset_union_right _ hWb)))⟩

end SeibergWitten.HeegaardPlug
