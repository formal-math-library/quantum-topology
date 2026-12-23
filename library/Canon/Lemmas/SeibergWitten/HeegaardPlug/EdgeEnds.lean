/-
The sheets of a holomorphic disc behind its edges come to rest at the ends.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripEdge
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingValues

/-!
# The sheets behind the edges come to rest

Behind its edges the surface of a holomorphic disc comes to rest at the ends of the disc. So do the
normal fields that belong to functions on the strip, and their values in the linearised equation.
The limits are the same for all discs with the same field and with the same limits of their lines.

## Main definitions

* `SeibergWitten.HeegaardPlug.DiscSetting.IsOver`: the field of a disc that does not move.
* `SeibergWitten.HeegaardPlug.AlignedField.restingPoint`: the sheet behind an edge, at rest.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.IsEdgeSheet.injOn_restingPoint`: it is embedded.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_edgeEnd`: **the sheets behind an edge come to
  rest**.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Set SymmetricProductSpace
open SeibergWitten.LargeField SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H H' : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t μ B : ℝ} {A : Set M}
  {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- The quarter turn along the lines behind the pages is smooth and positive. -/
theorem AlignedField.contDiffOn_turn (N : AlignedField F A H' P ν ε δ μ B) (hμ : 0 < μ)
    {j : Fin g ⊕ Fin g} (hν : IsSqueeze w δ (P j) (ν j)) :
    ContDiffOn ℝ ∞ (N.turn j) ({z | |z.im| < δ} ×ˢ univ) ∧
      ∀ p : ℂ × ℝ, |p.1.im| < δ → 0 < (N.turn j p).im := by
  have h1 (p : ℂ × ℝ) (hp : |p.1.im| < δ) (ht : p.2 < N.delay j - μ * (d + 1)) :
      N.turn j p = ν j (p.1, p.2 / μ) := by
    rw [turn, stripTurn]
    split_ifs with h2
    · rfl
    · rw [N.turn_eq j p.1 p.2 hp ⟨not_lt.1 h2, ht.le⟩, height, neckHeight]
      push_cast
      rfl
  have hδ : IsOpen ({z : ℂ | |z.im| < δ} ×ˢ (univ : Set ℝ)) :=
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).prod isOpen_univ
  refine ⟨fun p hp => ContDiffAt.contDiffWithinAt ?_, fun p hp => ?_⟩
  · rcases lt_or_ge p.2 (N.delay j - μ * (d + 1)) with h2 | h2
    · refine ((hν.contDiffOn.contDiffAt (x := (p.1, p.2 / μ)) (hδ.mem_nhds ⟨hp.1, mem_univ _⟩)).comp
        p (contDiffAt_fst.prodMk (contDiffAt_snd.div_const μ))).congr_of_eventuallyEq ?_
      filter_upwards [hδ.mem_nhds hp, (isOpen_lt continuous_snd continuous_const).mem_nhds h2]
        with q hq hq' using h1 q hq.1 hq'
    · have h3 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => (N.height j p.2 : ℂ) * I) p :=
        ((ofRealCLM.contDiff.comp ((contDiff_neckHeight H'.contDiff_stretch).comp
          contDiff_snd)).mul contDiff_const).contDiffAt
      refine h3.congr_of_eventuallyEq ?_
      replace h3 : μ < p.2 := by linarith [N.lt_delay j]
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h3] with q hq
      exact if_neg (not_lt.2 (le_of_lt hq))
  · rw [turn, stripTurn]
    split_ifs with h2
    · exact hν.im_pos _ _ hp
    · simpa [height] using neckHeight_pos H'.stretch_pos hμ.ne' p.2

/-- The field `N` is the one of the disc `D` that does not move. -/
def DiscSetting.IsOver (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)
    (N : AlignedField F A H' P ν ε δ μ B) : Prop :=
  D.support = A ∧ D.handle = H' ∧ D.μ = μ ∧ D.size = B ∧ D.field ≍ N

/-- The point of the place `x` near the edge at the handle `j`, if the lines are at rest at the
points `Λ`: a point of the lines, and behind them a point of the axis of the handle. -/
def AlignedField.restingPoint (N : AlignedField F A H' P ν ε δ μ B) (j : Fin g ⊕ Fin g)
    (Γ : EdgeAxis w d) (Λ : ℝ → ℂ) (x : ℝ) : M :=
  let y : ℝ := (edgeCoord (zeroSign j) x).re
  let r : ℝ := -(1 - 2 * ε) * y
  if r < N.delay j then N.line j (Λ r, r)
  else N.handle j (spacePoint (Γ.point ((N.delay j + (1 - 2 * ε) * y) / μ), 0))

variable [RiemannSurface S] [Nonempty S]

/-- The limits of the lines are in the domain of the coordinates. -/
theorem DiscSetting.limit_mem_lineDomain (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) (hμ : 8 * D.μ ≤ ℓ) {j : Fin g ⊕ Fin g}
    {ς : ℝ} {r : ℝ} (hr : r ∈ Ioo (-D.μ) (D.field.delay j)) {z : ℂ}
    (hz : Tendsto (fun s => D.curve j (ς * s, r)) atTop (𝓝 z)) :
    (z, r) ∈ lineDomain δ D.μ (-δ) (D.field.delay j) := by
  have hN := D.isDiscSection.isGuided
  obtain h0 | h0 := le_or_gt 0 r
  · exact hN.mem_lineDomain_of_lt j D.pos ⟨h0, hr.2⟩ (hN.abs_im_limit_lt D.pos ⟨h0, hr.2⟩ hz)
  have h1 := h.edge_mem_Ioc
  have h2 := h.mem_Ioc
  have h3 : 0 < δ := h1.1.trans_le h.edge_le
  have h4 : |z.im| ≤ δ / 2 := le_of_tendsto ((continuous_im.tendsto z).comp hz).abs
    (.of_forall fun s => by
      have h5 : 0 < 1 - 2 * ε + 2 * D.μ := by linarith [h2.2, D.pos]
      rw [Function.comp_apply, D.isDiscSection.curve_eq j _ _ ⟨by linarith [hr.1, D.pos], h0.le⟩]
      refine (h.norm_le j _ ?_).1
      rw [div_ofReal_re]
      simp only [add_re, sub_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
      exact ⟨div_pos (by linarith [D.pos]) h5,
        (div_lt_iff₀ h5).2 (by nlinarith [hr.1, h2.2, D.pos])⟩)
  refine ⟨⟨by linarith [hr.1, h.edge_le], hr.2⟩, ?_⟩
  rw [max_eq_right h0.le, mul_zero, zero_div, Real.exp_zero, mul_one]
  linarith

variable [MeasurableSpace M] [BorelSpace M]

/-- At rest the sheet behind an edge is embedded. -/
theorem DiscSetting.IsEdgeSheet.injOn_restingPoint
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} (hμ : 8 * D.μ ≤ ℓ) {Γ : EdgeAxis w d}
    {j : Fin g ⊕ Fin g} {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ}
    {S₀ : ℂ → ℂ →L[ℝ] ℂ} {B' : Set ℝ} {m c' : ℂ → ℝ}
    (hS : D.IsEdgeSheet Γ j C x₀ x₁ F₁ E k' n n' S₀ B' m c') {ς : ℝ} {Λ : ℝ → ℂ}
    (hΛ : ∀ r ∈ Ioo (-ℓ) (D.field.delay j),
      Tendsto (fun s => D.curve j (ς * s, r)) atTop (𝓝 (Λ r))) :
    InjOn (D.field.restingPoint j Γ Λ)
      {x | (edgeCoord (zeroSign j) x).re ∈ Ioo (x₁ - 8 * D.μ) (D.μ / (1 - 2 * ε))} := by
  have hc : 0 < 1 - 2 * ε := by linarith [h.mem_Ioc.2]
  have hμ0 := D.pos
  have hσ : zeroSign j ≠ 0 := by cases j <;> simp [zeroSign]
  have hinj {x y : ℝ} (hxy : (edgeCoord (zeroSign j) x).re = (edgeCoord (zeroSign j) y).re) :
      x = y := by
    simp only [edgeCoord, ofReal_re, add_right_inj] at hxy
    linarith [mul_left_cancel₀ hσ hxy]
  have hline {x : ℝ} (hx : (edgeCoord (zeroSign j) x).re < D.μ / (1 - 2 * ε))
      (hx' : -(1 - 2 * ε) * (edgeCoord (zeroSign j) x).re < D.field.delay j) :
      (Λ (-(1 - 2 * ε) * (edgeCoord (zeroSign j) x).re),
        -(1 - 2 * ε) * (edgeCoord (zeroSign j) x).re) ∈
        lineDomain δ D.μ (-δ) (D.field.delay j) := by
    rw [lt_div_iff₀' hc] at hx
    exact DiscSetting.limit_mem_lineDomain h D hμ ⟨by linarith, hx'⟩ (hΛ _ ⟨by linarith, hx'⟩)
  have hmem {x : ℝ} (hx : (edgeCoord (zeroSign j) x).re ∈
      Ioo (x₁ - 8 * D.μ) (D.μ / (1 - 2 * ε)))
      (hx' : ¬-(1 - 2 * ε) * (edgeCoord (zeroSign j) x).re < D.field.delay j) :
      let r : ℝ := (D.field.delay j + (1 - 2 * ε) * (edgeCoord (zeroSign j) x).re) / D.μ
      (x : ℂ) ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4) ∧
        F₁ x = (0, D.field.handle j (spacePoint (Γ.point r, 0))) ∧
        spacePoint (Γ.point r, 0) ∈ closedBall 0 (D.handle.radius 0) := by
    have h1 : (edgeCoord (zeroSign j) x).re ≤ -D.field.delay j / (1 - 2 * ε) := by
      rw [le_div_iff₀' hc]
      linarith
    have h2 : 0 < D.field.delay j := D.field.delay_pos hμ0 (by linarith [h.two_lt]) j
    have h3 : (edgeCoord (zeroSign j) x).re < ℓ / 4 := (h1.trans_lt (div_neg_of_neg_of_pos
      (neg_neg_of_pos h2) hc)).trans (by linarith [h.edge_mem_Ioc.1])
    have h4 := (hS.axis x ⟨hx.1, h1⟩).1
    simp only [ofReal_im, mul_zero] at h4
    refine ⟨⟨hx.1, h3⟩, h4, AlignedField.axis_mem_closedBall ⟨?_, ?_⟩⟩
    · have h5 := hS.point_barrier.2
      have h6 : 19 ≤ a₁ := by linarith [h.one_le, h.nine_le, h.add_le]
      obtain h7 | h7 := le_total ((D.field.delay j + (1 - 2 * ε) * x₁) / D.μ)
        ((D.field.delay j + (1 - 2 * ε) * (edgeCoord (zeroSign j) x).re) / D.μ)
      · linarith [hS.strictMono.monotone h7]
      · rw [(hS.ray _ (h5.trans_le (by
          linarith [h.lt, h.add_le_tubeLength, h.nine_le]))).2.2.2 _ h7, h5, ← sub_div]
        have h8 : -8 ≤ (D.field.delay j + (1 - 2 * ε) * (edgeCoord (zeroSign j) x).re -
            (D.field.delay j + (1 - 2 * ε) * x₁)) / D.μ := by
          rw [le_div_iff₀ hμ0]
          have h9 := mul_lt_mul_of_pos_left hx.1 hc
          have h10 := mul_nonneg (h.mem_Ioc.1.le) hμ0.le
          linarith
        linarith
    · rw [D.isRaised.radius_eq, ← hS.point_zero]
      refine hS.strictMono.monotone (div_nonpos_of_nonpos_of_nonneg ?_ hμ0.le)
      linarith
  intro x hx y hy hxy
  simp only [AlignedField.restingPoint] at hxy
  split_ifs at hxy with h1 h2 h2
  · obtain ⟨k, hk⟩ := ((D.field.isLineStrip j).eq_iff _ _ (hline hx.2 h1) (hline hy.2 h2)).1 hxy
    exact hinj (mul_left_cancel₀ (neg_ne_zero.2 hc.ne') (congrArg Prod.snd hk).symm)
  · exact absurd (hxy ▸ mem_image_of_mem _ (hmem hy h2).2.2)
      (D.field.line_notMem j _ (hline hx.2 h1))
  · exact absurd (hxy ▸ mem_image_of_mem _ (hmem hx h1).2.2)
      (D.field.line_notMem j _ (hline hy.2 h2))
  · obtain ⟨h3, h4, -⟩ := hmem hx h1
    obtain ⟨h5, h6, -⟩ := hmem hy h2
    exact ofReal_injective (hS.injOn h3 h5 (by rw [h4, h6, hxy]))

/-- **The sheets behind an edge come to rest** at the ends of a disc, and so do the normal fields of
functions on the strip and their values. The limits are the same for all discs with the field `N`
and the limits `Λ` of the lines. -/
theorem AlignedField.exists_edgeEnd (N : AlignedField F A H' P ν ε δ μ B) (hμ : 0 < μ)
    (hε : ε < 1 / 2) {j : Fin g ⊕ Fin g} (hν : IsSqueeze w δ (P j) (ν j)) (Γ : EdgeAxis w d)
    (Λ : ℝ → ℂ) :
    ∃ Θ : ℝ → ℂ × ℂ →L[ℝ] ℍ[ℝ], ∀ {H : Handle w d} {K κ ℓ l a₀ a₁ b₁ t : ℝ}
      {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
      (_ : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
      {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} (_ : D.IsOver N) (_ : 8 * μ ≤ ℓ)
      {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ}
      {S₀ : ℂ → ℂ →L[ℝ] ℂ} {B' : Set ℝ} {m c' : ℂ → ℝ}
      (_ : D.IsEdgeSheet Γ j C x₀ x₁ F₁ E k' n n' S₀ B' m c') {ς : ℝ} (_ : ς = 1 ∨ ς = -1)
      (_ : ∀ r ∈ Ioo (-ℓ) (N.delay j), Tendsto (fun s => D.curve j (ς * s, r)) atTop (𝓝 (Λ r)))
      {s v : M → ℍ[ℝ]} (_ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (_ : Continuous v)
      (_ : HasEnd N.frame s fun r => D.σ (ς * r))
      (_ : HasEnd N.frame v fun r y => imQ (D.v (ς * r) y)) {x : ℝ},
      (edgeCoord (zeroSign j) x).re ∈ Ioo (x₁ - 8 * μ) (μ / (1 - 2 * ε)) →
      let f : Filter ℂ := comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop
      let y : M := N.restingPoint j Γ Λ x
      let G : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := derivMap N.frame (fun _ => s) (0, y)
      (Tendsto (fun z => (F₁ z).2) f (𝓝 y) ∧
        Tendsto (fun z => (derivMap N.frame D.σ (F₁ z)).comp (E z)) f
          (𝓝 (G.comp ((Θ x).comp (.inr ℝ ℂ ℂ)))) ∧
        Tendsto k' f (𝓝 (restingValue (1 - 2 * ε) (v y) G (Θ x)))) ∧
      (∀ b, ‖b‖ ≤ C * ‖G (Θ x (0, b))‖) ∧
        Tendsto n' f (𝓝 (restingFactor (1 - 2 * ε) (v y) (Θ x))) := by
  have hσ : (zeroSign j : ℝ) ^ 2 = 1 := by cases j <;> simp [zeroSign]
  have hc : 0 < 1 - 2 * ε := by linarith
  by_cases hΛ : ∀ r ∈ Ioo (-μ) (N.delay j), (Λ r, r) ∈ lineDomain δ μ (-δ) (N.delay j)
  swap
  · refine ⟨0, fun {H K κ ℓ l a₀ a₁ b₁ t q X} h {D} hD hμℓ {C x₀ x₁ F₁ E k' n n' S₀ B' m c'} hS
      {ς} hς hL => absurd (fun r hr => ?_) hΛ⟩
    obtain ⟨rfl, rfl, rfl, rfl, hN⟩ := hD
    obtain rfl := eq_of_heq hN
    exact DiscSetting.limit_mem_lineDomain h _ hμℓ hr (hL r ⟨by linarith [hr.1], hr.2⟩)
  obtain ⟨hν, hν0⟩ := N.contDiffOn_turn hμ hν
  have hO : IsOpen ({z : ℂ | |z.im| < δ} ×ˢ (univ : Set ℝ)) :=
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).prod isOpen_univ
  have him (r : ℝ) (hr : r ∈ Ioo (-μ) (N.delay j)) : |(Λ r).im| < δ := by
    have h1 := (hΛ r hr).2
    refine h1.trans_le (mul_exp_max_le ?_ hμ _)
    exact ((mul_pos_iff_of_pos_right (Real.exp_pos _)).1 ((abs_nonneg _).trans_lt h1)).le
  let τ (x : ℝ) : ℝ := (N.delay j + (1 - 2 * ε) * (edgeCoord (zeroSign j) x).re) / μ
  obtain ⟨Θ, key⟩ := exists_edgeLimit N.isFrame hσ hμ hc (N.isLineStrip j).isOpen
    (fun p hp => ((N.isLineStrip j).contMDiffAt p hp).contMDiffWithinAt) (L := Λ) (ν := N.turn j)
    (D := N.delay j) (fun r hr => ⟨hΛ r hr, (hν.contDiffAt (x := (Λ r, r))
      (hO.mem_nhds ⟨him r hr, trivial⟩)).continuousAt, hν0 _ (him r hr)⟩)
    (fun x => N.handle j (spacePoint (Γ.point (τ x), 0)))
    fun x b => let y := Γ.frame H' (τ x) ((μ⁻¹ : ℝ) * b)
      mfderiv (𝓡 3) (𝓡 3) (N.handle j) (spacePoint (Γ.point (τ x), 0)) (spacePoint (y.re * I, y.im))
  refine ⟨Θ, fun {H K κ ℓ l a₀ a₁ b₁ t q X} h {D} hD hμℓ {C x₀ x₁ F₁ E k' n n' S₀ B' m c'} hS
    {ς} hς hL {s v} hs hv hσs hvv {x} hx => ?_⟩
  obtain ⟨rfl, rfl, rfl, rfl, hN⟩ := hD
  obtain rfl := eq_of_heq hN
  obtain ⟨A₁, A', S', hF, hn⟩ := hS.exists_isSurfaceChart
  have hre (x : ℝ) : -(1 - 2 * ε) * (1 / 2 + zeroSign j * (1 / 2 - x)) =
    -((1 - 2 * ε) * (edgeCoord (zeroSign j) x).re) := neg_mul _ _
  have hmem {z : ℂ} (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (x₁ - 8 * D.μ) (D.μ / (1 - 2 * ε))) :
      z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4) :=
    ⟨hz.1, hz.2.trans_le ((div_le_iff₀ hc).2 (by
      have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - 2 * ε by linarith [h.mem_Ioc.2])
        (show 0 ≤ ℓ / 4 by linarith [h.edge_mem_Ioc.1])
      linarith))⟩
  have hmem' {z : ℂ} : -(1 - 2 * ε) * (1 / 2 + zeroSign j * (1 / 2 - z.re)) ∈
      Ioo (-D.μ) (-((1 - 2 * ε) * (x₁ - 8 * D.μ))) ↔
      (edgeCoord (zeroSign j) z).re ∈ Ioo (x₁ - 8 * D.μ) (D.μ / (1 - 2 * ε)) := by
    rw [hre, mem_Ioo, mem_Ioo, neg_lt_neg_iff, neg_lt_neg_iff, mul_lt_mul_iff_right₀ hc,
      lt_div_iff₀' hc, and_comm]
    rfl
  have hline (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4))
      (hz' : -D.field.delay j / (1 - 2 * ε) < (edgeCoord (zeroSign j) z).re) :=
    hS.line z ⟨hz', hz.2⟩
  have haxis (z : ℂ) (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4))
      (hz' : (edgeCoord (zeroSign j) z).re ≤ -D.field.delay j / (1 - 2 * ε)) :=
    hS.axis z ⟨hz.1, hz'⟩
  have hD (x : ℝ) : -(1 - 2 * ε) * (1 / 2 + zeroSign j * (1 / 2 - x)) < D.field.delay j ↔
      -D.field.delay j / (1 - 2 * ε) < (edgeCoord (zeroSign j) x).re := by
    rw [hre, neg_lt, div_lt_iff₀' hc]
  obtain ⟨h1, h2⟩ := key (D.isDiscSection.isGuided.isGuide j) h.exponent_pos (by linarith) hς hL hF
    (a := -((1 - 2 * ε) * (x₁ - 8 * D.μ))) (fun z hz => hmem (hmem'.1 hz))
    (fun z hz hz' => ((hline z hz ((hD _).1 hz'.2)).imp_right fun h => h.2.2))
    (fun z hz hz' => ((haxis z hz (not_lt.1 fun h => absurd ((hD _).2 h) (not_lt.2 hz'))).imp_right
      fun h b => (h.2.2.2 b).2)) (x := x) (hmem'.2 hx)
  have hb : (comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop).NeBot := by
    refine Tendsto.neBot (f := fun s : ℝ => (⟨x, ς * s⟩ : ℂ)) (x := atTop) (tendsto_inf.2
      ⟨tendsto_comap_iff.2 tendsto_const_nhds, tendsto_comap_iff.2 (tendsto_id.congr fun s => ?_)⟩)
    rcases hς with rfl | rfl <;> simp
  have hU : Continuous fun r : ℝ => (edgeCoord (zeroSign j) r).re := by
    simp only [edgeCoord, ofReal_re]
    fun_prop
  have hU' : ∀ᶠ z in comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop,
      z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4) :=
    ((tendsto_comap.mono_left inf_le_left).eventually (hU.continuousAt.eventually
      (isOpen_Ioo.mem_nhds hx))).mono fun z hz => hmem hz
  obtain ⟨h3, h4, h5⟩ := hF.tendsto_value D.isDiscSection.isCurveSetting hc (fun z hz => by
    obtain ⟨h3, h4, -⟩ := hS.mem_region z hz
    obtain ⟨h5, -, -, -, h6⟩ := hS.factors z hz
    refine ⟨⟨D.region_subset h3, h4⟩, ?_, h5, hn z hz, h6⟩
    obtain h7 | h7 := lt_or_ge (-D.field.delay j / (1 - 2 * ε)) (edgeCoord (zeroSign j) z).re
    · exact congrArg Prod.fst (hline z hz h7).1
    · exact congrArg Prod.fst (haxis z hz h7).1) (by rcases hς with rfl | rfl <;> simp) hs hσs hv
    hvv (tendsto_comap.mono_left inf_le_right) hU' h1 h2
  exact ⟨⟨h1, h3, h4⟩, fun b => ge_of_tendsto ((((ContinuousLinearMap.apply ℝ ℍ[ℝ]
    b).continuous.tendsto _).comp h3).norm.const_mul C) (hU'.mono fun z hz =>
      (hS.norm_le z hz b).1), h5⟩

end SeibergWitten.HeegaardPlug
