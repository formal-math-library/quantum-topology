/-
The slide of a knot along a chain of three arcs.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideClass
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideStretch
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Basic

/-!
# The slide

Two spanning arcs join the ends of a segment of the left edge to those of a cap of the left edge,
across the seam. The pass of the knot beside the cap is parked in another sheet and the segment is
slid along the three arcs, while a high arc takes the stretch beside it. The knot so moved is no
wider, it is the knot of the band at the middle level, and the foot of the slid segment is an
embedded arc of this level whose class is that of the three arcs.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.exists_slide`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ}
  {γ : ℝ → M} {Θ : ℝ → M → M} {α : ℕ} {a : ℝ × ℝ → M} {U : Set M} {Φ : C(SolidTorus, M)}
  {ψ : C(ℝ × ℝ, Cover)} {δ : ℝ} {q κ : ℤ} {c c' d d' T t₀ t₁ : ℝ} {η : I}

/-- **A slide exists.** It parks the knot by `f₀` with a flow `Θ₁`, gives the foot `W` of the slid
segment with the class of the three arcs, and for all small radii moves the parked knot to one with
a low stretch over `W` and a high stretch over the high arc. -/
theorem IsBandPushed.exists_slide (o : Manifold.Orientation (𝓡 3) M) (B : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (Gp : IsGeneralPosition h γ a)
    (hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η) (hS : IsStripSide a U Φ ψ δ q κ)
    (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁) (ht₀' : t₀ < d')
    (hreg₀ : IsRegularLevel (h ∘ a) t₀) (hreg₁ : IsRegularLevel (h ∘ a) t₁)
    (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    (hknot : ∀ s, h (γ s) ∈ Icc c d → deriv (h ∘ γ) s ≠ 0)
    {pA pB p₀ q₀ e₁ p₁ q₁ : ℝ} {wA wl wB wh : ℝ → ℝ × ℝ}
    (hsl : IsSlideArcs h a (α : ℝ)⁻¹ t₀ δ pA pB p₀ q₀ wA wl wB)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e₁ p₁ q₁ wh)
    {z z₁ k₂ k₃ : ↥(bandDomain (h ∘ a) c' d')}
    {A : Path.Homotopic.Quotient (hp.push z) (hp.push k₂)}
    {L : Path.Homotopic.Quotient (hp.push k₂) (hp.push k₃)}
    {Bc : Path.Homotopic.Quotient (hp.push z₁) (hp.push k₃)}
    (hcA : hp.IsArcClass wA z k₂ A) (hL : hp.IsArcClass wl k₂ k₃ L)
    (hcB : hp.IsArcClass wB z₁ k₃ Bc) :
    ∃ (f₀ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (Θ₁ : ℝ → M → M) (W : ℝ → M) (pL : Path (hp.push z) (hp.push z₁))
      (X : Path (hp.foot z) (hp.foot z₁)),
      Homeomorph.IsotopicThrough ⊤ f₀.toHomeomorph 1 ∧ IsKnotFlow h (f₀ ∘ γ) Θ₁ c d ∧
      (∀ y, h y = T → (y ∈ range (f₀ ∘ γ) ↔ y ∈ range γ)) ∧
      (∀ v ∈ Icc c d, (range (f₀ ∘ γ) ∩ h ⁻¹' {v}).Finite) ∧
      HasFiniteExtrema (h ∘ f₀ ∘ γ) ∧
      (∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (f₀ (γ s)) ≠ 0) ∧
      (∀ s, h (f₀ (γ s)) ∈ Icc t₀ t₁ → deriv (h ∘ f₀ ∘ γ) s ≠ 0) ∧
      pairWidth (h ∘ f₀ ∘ γ) ≤ pairWidth (h ∘ γ) ∧
      (∀ s, t₁ ≤ h (γ s) ∨ t₁ ≤ h (f₀ (γ s)) → f₀ (γ s) = γ s) ∧
      (∀ x, h x = t₁ → levelProj h Θ₁ T x = levelProj h Θ T x) ∧
      (∀ s ∈ Icc ((α : ℝ) * pA) (α * pB), f₀ (γ s) = γ s) ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W ∧ (∀ r ∈ Icc (-1 : ℝ) 1, h (W r) = T) ∧
      InjOn W (Icc (-1) 1) ∧ (∀ r ∈ Icc (-1 : ℝ) 1, curveVelocity W r ≠ 0) ∧
      (∀ r ∈ Ioo (-1 : ℝ) 1, W r ∉ range (f₀ ∘ γ)) ∧
      W (-1) = levelProj h Θ₁ T (a (-1, pA)) ∧ W 1 = levelProj h Θ₁ T (a (-1, pB)) ∧
      Path.Homotopic.Quotient.mk pL = (A.trans L).trans Bc.symm ∧
      (∀ s : I, (X s : M) = W (2 * s - 1)) ∧
      IsHomotopicOff {y : {y : M // h y = T} | (y : M) ∈ range γ} X
        (((hp.germ z).trans (pL.map continuous_subtype_val)).trans (hp.germ z₁).symm) ∧
      ∀ ν A' B' : ℝ, (∀ s : ℝ, a (e₁, (α : ℝ)⁻¹ * s + ν) = γ s) →
        (α : ℝ)⁻¹ * A' + ν = p₁ → (α : ℝ)⁻¹ * B' + ν = q₁ →
        ∀ (k : ℤ) (ρ : ℝ), 0 < ρ → (α : ℝ) * pB + 5 * ρ ≤ A' + k →
          B' + k + 5 * ρ ≤ α * pA + 1 → t₀ + 2 * ρ < t₁ →
        ∃ (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (y r y' r' : ℝ → ℝ) (p₂ q₂ η₂ m₂ p₃ q₃ η₃ m₃ : ℝ),
          Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
          IsLowStretch h (f₀ ∘ γ) Θ₁ f t₀ t₁ T W (α * pA) (α * pB) ρ y r p₂ q₂ η₂ m₂ ∧
          IsHighStretch h (f₀ ∘ γ) Θ₁ f t₀ t₁ T (fun r => levelProj h Θ₁ T (a (wh r))) (A' + k)
            (B' + k) ρ y' r' p₃ q₃ η₃ m₃ ∧
          ∀ s ∈ Ico ((α : ℝ) * pA - 2 * ρ) (α * pA - 2 * ρ + 1), s ∉ Ioo p₂ q₂ → s ∉ Ioo p₃ q₃ →
            f (f₀ (γ s)) = f₀ (γ s) := by
  have hTI : T ∈ Icc c d := hp.level
  have ht₀I : t₀ ∈ Icc c d := ⟨hc, ht.le.trans hd⟩
  have hTt₀ : t₀ < T := by linarith
  have hTt₁ : T < t₁ := by linarith
  have hf : ContDiff ℝ ∞ (h ∘ γ) := (hh.comp B.knot_smooth).contDiff
  -- the charts
  obtain ⟨CA, CL, CB, εc, Cc, -⟩ := hsl.exists_slideCharts B hreg₀
  set ε₁ := min εc (min ((T - t₀) / 2) ((d' - t₀) / 2))
  have hε₁ : 0 < ε₁ := lt_min Cc.first.pos (lt_min (by linarith) (by linarith))
  have hε₁T : ε₁ ≤ (T - t₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁d : ε₁ ≤ (d' - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have Cs₁ := Cc.shrink hε₁ (min_le_left _ _)
  obtain ⟨C', εh, hCh, hC0⟩ := exists_isArcChart hreg₁.neg hhigh.arc
  set ε₁' := min εh ((t₁ - T) / 2)
  have hε₁' : 0 < ε₁' := lt_min hCh.pos (by linarith)
  have hε₁'T : ε₁' ≤ (t₁ - T) / 2 := min_le_right _ _
  have hC₁ := hCh.shrink hε₁' (min_le_left _ _)
  set t₅ := t₀ + ε₁ / 4 with ht₅
  set t₆ := t₀ + ε₁ / 2 with ht₆
  -- the parked knot
  obtain ⟨ρ₅, rJ, r, hρ₅, hrJ, hr, hwin, hlow, hside, hup⟩ := hsl.exists_slideRadii B hf hreg₀
    hhigh (hh.continuous.comp B.smooth.continuous) (t₅ := t₅) (t₆ := t₆) (by linarith)
    (by linarith)
  obtain ⟨ε, ε', ρ₀, κA, κB, hε, hεle, hε', hε'le, F⟩ :=
    hsl.exists_slideFit B hf hreg₀ Cs₁ hhigh hC₁ hC0 hρ₅ hrJ hr
  have Cs := Cs₁.shrink hε hεle
  have hC := hC₁.shrink hε' hε'le
  obtain ⟨f₀, Θ₁, hf₀, P⟩ := exists_isSlideParked o B hh Gp.knot_regular Gp.knot_morse
    (fun x hx => hp.flow.mfderiv_height_ne_zero hh hx) hknot hp.flow hTI hreg₀ hsl Cs hC hhigh F
    hc ht₀I.2 hρ₅ hrJ hwin (by linarith) (by linarith) hlow hside hup
  set γ₁ := f₀ ∘ γ
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ₁ := f₀.contMDiff.comp B.knot_smooth
  have hper : Periodic γ₁ 1 := B.knot_period.comp f₀
  have hfin₁ : ∀ v ∈ Icc c d, (range γ₁ ∩ h ⁻¹' {v}).Finite := fun v hv =>
    finite_range_inter_level hh hsm hper fun s hs => P.knot s (hs.symm ▸ hv)
  have h0 : |(0 : ℝ)| ≤ ε := by simpa using hε.le
  have hoff : ∀ x ∈ Ioo (-1 : ℝ) 1, slideChain a CA CL CB (x, 0) ∉ range γ₁ := fun x hx =>
    P.slideChain_notMem B Cs F hsl.gap_lt.le h0 hx
  obtain ⟨W, hW0, hW, hWs, hWt, hWi, hWv, hWend⟩ := Cs.exists_embedded_foot hh B hreg₀ hsl
    hsm.continuous hper (P.slideChain_ends B Cs F hsl.gap_lt.le h0).1
    (P.slideChain_ends B Cs F hsl.gap_lt.le h0).2 hoff P.flow ht₀I hTI
  have hW0' : ∀ x ∈ Icc (-1 : ℝ) 1,
      W 0 x = levelProj h Θ₁ T (slideChain a CA CL CB (x, 0)) := fun x hx => by
    rw [hW0, levelProj, Cs.height_slideChain h0 hx, add_zero]
  have hWA : W 1 (-1) = levelProj h Θ₁ T (a (-1, pA)) := by
    rw [(hWend 1).1, hW0' _ (by norm_num), Cs.slideChain_neg_one h0, Cs.first_arc, hsl.first_left]
  have hWB : W 1 1 = levelProj h Θ₁ T (a (-1, pB)) := by
    rw [(hWend 1).2, hW0' _ (by norm_num), Cs.slideChain_one h0, Cs.second_arc, hsl.second_left]
  have hα : (α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := B.two_le; omega)
  obtain ⟨pL, X, hpL, hX, hXoff⟩ := hp.exists_slidClass B hS (hfin T hTI) hsl Cs₁ (t₆ := t₆)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) P.flow hfin₁ P.band
    P.agree_flow (fun x hx _ => P.same x hx)
    (fun x hx hxI hfoot => P.join x hx hxI (by
      simpa only [B.left_edge, mul_inv_cancel_left₀ hα] using hfoot))
    hoff hW hW0' hWend hcA hL hcB
  refine ⟨f₀, Θ₁, W 1, pL, X, hf₀, P.flow, fun y hy => P.same y (by rw [hy]; linarith), hfin₁,
    P.extrema, P.regular, fun s hs => P.knot s ⟨hc.trans hs.1, hs.2.trans hd⟩, P.width,
    fun s hs => P.stay s (hs.imp (fun h' => le_trans (by linarith) h')
      fun h' => le_trans (by linarith) h'), fun x hx => ?_, fun s hs => ?_, hWs, hWt, hWi, hWv,
    fun x hx => hW.off 1 (by norm_num) x hx 0 trivial, hWA, hWB, hpL, hX, hXoff,
    fun ν A' B' hν hA' hB' k ρ hρ hbefore hafter hρt => ?_⟩
  · refine P.agree_flow _ x ⟨by rw [hx]; linarith, by rw [hx]; exact hd⟩ ?_ (by rw [hx]; linarith)
      (by rw [hx]; linarith)
    rw [hx, add_sub_cancel]
    exact hTI
  · exact P.agree s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · exact P.exists_stretches o B hh hc hd hT (by linarith) (by linarith) hreg₀ hreg₁ hsl Cs hhigh
      hC hC0 hr F hW0 hW hν hA' hB' k hρ hbefore hafter hρt

end Manifold3.SeifertIsotopy

end
