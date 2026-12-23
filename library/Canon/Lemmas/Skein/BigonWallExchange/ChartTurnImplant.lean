/-
The cap of an exchange of states is moved to the wall of its chart by a family of germs.
-/
import Canon.Lemmas.Skein.BigonWallExchange.ChartTurn
import Canon.Lemmas.Skein.BigonWallExchange.ImplantWindow

/-!
# The cap of an exchange, moved to the wall of its chart inside a germ

Let a germ of a tangle be, along a window of one of its cores, the image of the cap of an
exchange of states (`Skein.KRel.capCurve`) under a map `ψ ∘ Φ`, where `ψ` is a wall chart of
the thickened surface and `Φ` reads the coordinates `((x₀, x₁), h)` of the chart of the exchange
in the wall chart; `Φ` is an immersion where `x₀ > 0` and injective on the part of the zone
between the two lines of the strands, and no other point of the cores lies in the image of this
part.  Then the turns `Skein.KRel.chartTurn ξ m u` are implanted along the window
(`Skein.KRel.exists_implant_germ_family_of_subset`): there is a family of germs from the given
germ to a germ which is the same off an inner window and whose band along the window is the
image of the turn `chartTurn ξ m 1`, with its tip at the depth `ξ` of the chart.

## Main statements

* `Skein.KRel.exists_isTangleGermFamily_chartTurn`
* `Skein.KRel.IsImplantWindow.exists_chartTurn`: the same step for a germ with an implant window
  (`Skein.KRel.IsImplantWindow`); the window and its free region are kept.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- The part of depth at most `d` of the zone of the chart of an exchange between the two lines
of the strands, at the heights of the strands, without the wall, in the coordinates
`((x₀, x₁), h)`. -/
def turnZone (d : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {z | 0 < z.1.1 ∧ z.1.1 ≤ d ∧ |z.1.2| ≤ 1 ∧ z.2 ∈ Icc (0 : ℝ) 1}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- **The cap is moved to the wall of its chart by a family of germs.**  Let the band of the
component `k₀` of the germ `(c, a)` be, at the parameters `s₀ + ℓ x`, `x₁ ≤ x ≤ x₂`, and for
`|t| ≤ τ`, the image under `ψ ∘ Φ` of the point of the parameters `(ρ x, t)` of the cap, where
the parameter `ρ x` of the cap is beyond `7/8` in absolute value off the inner window
`(y₁, y₂)`; let `Φ` be smooth with injective differential where `x₀ > 0` and injective on the
part of depth at most `d` of the zone between the two lines, which contains the cap along the
window and whose image contains no other point of the cores.  Then for `0 < ξ ≤ 3/2` and
`0 < μ ≤ 1` there is a family of germs from `(c, a)` to a germ which coincides with `(c, a)` off
the inner window and is, on the window and for `|t| ≤ τ / 3`, the image of the turn
`chartTurn ξ μ 1`. -/
theorem exists_isTangleGermFamily_chartTurn (hψ : IsWallChart o W e ψ)
    (hg : IsTangleGerm I X c a) {s₀ ℓ x₁ x₂ y₁ y₂ τ d ξ μ : ℝ} (hℓ : 0 < ℓ)
    (hlt : ℓ * (x₂ - x₁) < 1) (hτ : 0 < τ) (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂)
    (hwin : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    {Φ : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ContDiffOn ℝ ∞ Φ {z | 0 < z.1.1})
    (hΦimm : ∀ z : (ℝ × ℝ) × ℝ, 0 < z.1.1 → Injective (fderiv ℝ Φ z))
    (hΦinj : InjOn Φ (turnZone d)) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρinj : InjOn ρ (Icc x₁ x₂)) (hρ' : ∀ x ∈ Icc y₁ y₂, deriv ρ x ≠ 0)
    (hρout : ∀ x, x ∉ Ioo y₁ y₂ → 49 / 64 ≤ ρ x ^ 2)
    (hρd : ∀ x ∈ Icc x₁ x₂, 3 / 2 + ρ x ^ 2 ≤ d)
    (hstd : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ →
      Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ (Φ (capCurve (ρ x, t))))
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' (Φ '' turnZone d) →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    (hξ : 0 < ξ) (hξ' : ξ ≤ 3 / 2) (hμ : 0 < μ) (hμ' : μ ≤ 1) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧ C 0 = c ∧ A 0 = a ∧
      EqOffArc (C 1) c (A 1) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
      ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ / 3 →
        Sum.elim (C 1) (A 1) k₀ (s₀ + ℓ * x, t) = ψ (Φ (chartTurn ξ μ 1 (ρ x, t))) := by
  have hopen : IsOpen {z : (ℝ × ℝ) × ℝ | 0 < z.1.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_fst)
  have h01 : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  -- the turns along the window, in the coordinates of the chart of the exchange
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      chartTurn ξ μ (Real.smoothTransition q.1) (ρ q.2.1, q.2.2) :=
    (contDiff_chartTurn ξ μ).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((hρ.comp (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)))
  have hpos : ∀ (u x t : ℝ), 0 < (chartTurn ξ μ (Real.smoothTransition u) (ρ x, t)).1.1 :=
    fun u x t => turnDepth_pos (h01 u) hξ hξ' hμ hμ' (ρ x)
  -- the family in the wall chart
  have hM : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      Φ (chartTurn ξ μ (Real.smoothTransition q.1) (ρ q.2.1, q.2.2)) :=
    hΦ.comp_contDiff hin fun q => hpos q.1 q.2.1 q.2.2
  have hM₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ (capCurve (ρ p.1, p.2)) := by
    have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => capCurve (ρ p.1, p.2) :=
      contDiff_capCurve.comp ((hρ.comp contDiff_fst).prodMk contDiff_snd)
    refine hΦ.comp_contDiff h0 fun p => ?_
    change (0 : ℝ) < 3 / 2 + ρ p.1 ^ 2
    positivity
  -- the turns are immersed
  have himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc y₁ y₂, Injective (fderiv ℝ
      (fun p : ℝ × ℝ => Φ (chartTurn ξ μ (Real.smoothTransition u) (ρ p.1, p.2))) (x, 0)) := by
    intro u _ x hx
    have hc : DifferentiableAt ℝ (chartTurn ξ μ (Real.smoothTransition u)) (ρ x, 0) :=
      (((contDiff_chartTurn ξ μ).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)).differentiableAt
    have hΦd : DifferentiableAt ℝ Φ (chartTurn ξ μ (Real.smoothTransition u) (ρ x, 0)) :=
      ((hΦ.contDiffAt (hopen.mem_nhds (hpos u x 0))).differentiableAt (by simp))
    have hρd' : HasFDerivAt (fun p : ℝ × ℝ => (ρ p.1, p.2))
        ((deriv ρ x • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (x, 0) :=
      (((hρ.differentiable (by simp)).differentiableAt.hasDerivAt.comp_hasFDerivAt (x, (0 : ℝ))
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, (0 : ℝ))))).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, (0 : ℝ)))))
    have hcomp : HasFDerivAt
        (fun p : ℝ × ℝ => Φ (chartTurn ξ μ (Real.smoothTransition u) (ρ p.1, p.2)))
        ((fderiv ℝ Φ (chartTurn ξ μ (Real.smoothTransition u) (ρ x, 0))).comp
          ((fderiv ℝ (chartTurn ξ μ (Real.smoothTransition u)) (ρ x, 0)).comp
            ((deriv ρ x • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))))
        (x, 0) :=
      HasFDerivAt.comp (g := Φ) (x, (0 : ℝ)) hΦd.hasFDerivAt
        (HasFDerivAt.comp (g := chartTurn ξ μ (Real.smoothTransition u)) (x, (0 : ℝ))
          hc.hasFDerivAt hρd')
    rw [hcomp.fderiv]
    refine (hΦimm _ (hpos u x 0)).comp
      ((injective_fderiv_chartTurn (h01 u) hξ' hμ hμ' _).comp fun v v' hv => ?_)
    have e1 : deriv ρ x * v.1 = deriv ρ x * v'.1 := congrArg Prod.fst hv
    have e2 : v.2 = v'.2 := by
      have := congrArg Prod.snd hv
      exact this
    exact Prod.ext (mul_left_cancel₀ (hρ' x hx) e1) e2
  -- the cores of the turns stay in the zone
  have hz : ∀ u : ℝ, ∀ x ∈ Icc x₁ x₂,
      chartTurn ξ μ (Real.smoothTransition u) (ρ x, 0) ∈ turnZone d := fun u x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := chartTurn_core_mem (h01 u) hξ hξ' hμ hμ' (ρ x)
    exact ⟨h1, h2.trans (hρd x hx), h3, h4⟩
  obtain ⟨C, A, hfam, hoff, hwinC, hsame⟩ := exists_implant_germ_family_of_subset hψ hg hℓ hlt hτ
    hy hwin hM₀ hstd (Q := Φ '' turnZone d) hfree
    (M := fun u p => Φ (chartTurn ξ μ (Real.smoothTransition u) (ρ p.1, p.2))) hM
    (T := univ) (subset_univ _)
    (fun u _ x t hx => by rw [chartTurn_of_le ξ μ _ (hρout x hx)]) himm
    (fun u _ x hx x' hx' hEq => hρinj hx hx'
      (injective_chartTurn_core (h01 u) hξ' hμ hμ' (hΦinj (hz u x hx) (hz u x' hx') hEq)))
    (fun u _ x hx => ⟨_, hz u x hx, rfl⟩)
  have h0 := hsame 0 fun x t => by rw [Real.smoothTransition.zero, chartTurn_zero]
  refine ⟨C, A, hfam, h0.1, h0.2, hoff 1 (mem_univ 1), fun x hx t ht => ?_⟩
  rw [hwinC 1 (mem_univ 1) x hx t ht, Real.smoothTransition.one]

/-- **The cap is moved to the wall of its chart, in an implant window.**  Let the germ `(c, a)`
have an implant window whose model is the image under `Φ` of the cap of an exchange of states,
run through by the parameter `ρ`, and whose free region contains the image of the part of depth
at most `d` of the zone between the two lines; under the hypotheses on `Φ` and `ρ` of
`Skein.KRel.exists_isTangleGermFamily_chartTurn` there is a family of germs from `(c, a)` to a
germ which coincides with `(c, a)` off the inner window and has the implant window with the same
parameters, a third of the width, the same free region, and the image of the turn
`chartTurn ξ μ 1` as its model. -/
theorem IsImplantWindow.exists_chartTurn (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ ℓ x₁ x₂ y₁ y₂ τ d ξ μ : ℝ} {Φ : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)} {ρ : ℝ → ℝ}
    {P : Set (S × ℝ)}
    (hw : IsImplantWindow ψ c a k₀ s₀ ℓ x₁ x₂ τ (fun p => Φ (capCurve (ρ p.1, p.2))) P)
    (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂) (hΦ : ContDiffOn ℝ ∞ Φ {z | 0 < z.1.1})
    (hΦimm : ∀ z : (ℝ × ℝ) × ℝ, 0 < z.1.1 → Injective (fderiv ℝ Φ z))
    (hΦinj : InjOn Φ (turnZone d)) (hΦP : ψ '' (Φ '' turnZone d) ⊆ P) (hρ : ContDiff ℝ ∞ ρ)
    (hρinj : InjOn ρ (Icc x₁ x₂)) (hρ' : ∀ x ∈ Icc y₁ y₂, deriv ρ x ≠ 0)
    (hρout : ∀ x, x ∉ Ioo y₁ y₂ → 49 / 64 ≤ ρ x ^ 2)
    (hρd : ∀ x ∈ Icc x₁ x₂, 3 / 2 + ρ x ^ 2 ≤ d)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 3 / 2) (hμ : 0 < μ) (hμ' : μ ≤ 1) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧ C 0 = c ∧ A 0 = a ∧
      EqOffArc (C 1) c (A 1) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
      IsImplantWindow ψ (C 1) (A 1) k₀ s₀ ℓ x₁ x₂ (τ / 3)
        (fun p => Φ (chartTurn ξ μ 1 (ρ p.1, p.2))) P := by
  obtain ⟨C, A, hfam, hC, hA, hoff, hwin⟩ := exists_isTangleGermFamily_chartTurn hψ hg hw.pos
    hw.lt hw.tau_pos hy hw.mem hΦ hΦimm hΦinj hρ hρinj hρ' hρout hρd hw.std
    (fun k s hs hmem => hw.free k s hs (hΦP hmem)) hξ hξ' hμ hμ'
  refine ⟨C, A, hfam, hC, hA, hoff, ?_⟩
  have hin : ContDiff ℝ ∞ fun p : ℝ × ℝ => chartTurn ξ μ 1 (ρ p.1, p.2) :=
    (contDiff_chartTurn ξ μ).comp (contDiff_const.prodMk
      ((hρ.comp contDiff_fst).prodMk contDiff_snd))
  exact
    { pos := hw.pos
      lt := hw.lt
      tau_pos := by linarith [hw.tau_pos]
      lt_x := hw.lt_x
      mem := hw.mem
      smooth := hΦ.comp_contDiff hin fun p =>
        turnDepth_pos ⟨zero_le_one, le_rfl⟩ hξ hξ' hμ hμ' (ρ p.1)
      std := hwin
      free := free_of_eqOffArc hw.pos hy.1.le hy.2.2.le hw.free hoff }

end Skein.KRel
