/-
Traces of discs on the middle level read by integrals of the field.
-/
import Canon.Lemmas.Bordism.FlowLine
import Canon.Lemmas.Sutured.DiagramOfField.Assembly

/-!
# Traces read by integrals

## Main results

* `Sutured.DiagramModel.integral_eq_zero_iff`
* `Sutured.DiagramModel.hasTransverseTraces_of_functions`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The derivative of a function along a trajectory. -/
private theorem hasDerivWithinAt_comp {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {G : M → ℝ} {c : ℝ → M}
    {S : Set ℝ} {s : ℝ} (hc : IsMIntegralCurveOn c u S) (hs : s ∈ S)
    (hG : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) G (c s)) :
    HasDerivWithinAt (fun t => G (c t))
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (c s) (u (c s))) S s := by
  have h := hG.hasMFDerivAt.comp_hasMFDerivWithinAt s (hc s hs)
  rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
  change mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (c s) ((1 : ℝ) • u (c s)) =
    (1 : ℝ) • mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (c s) (u (c s))
  rw [map_smul]

/-- Along a trajectory that starts at level zero the level is not negative and the integral is
constant. -/
private theorem integral_comp_eq {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {E G : M → ℝ}
    (hE : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ E)
    (hEu : ∀ r, 0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) E r (u r)))
    (hG : ∀ r, 0 ≤ E r → MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) G r ∧
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G r (u r)) = 0)
    {c : ℝ → M} {S : Set ℝ} (hS : Convex ℝ S) (h0 : 0 ∈ S) (hS0 : ∀ s ∈ S, 0 ≤ s)
    (hc : IsMIntegralCurveOn c u S) (hq : E (c 0) = 0) {s : ℝ} (hs : s ∈ S) :
    0 ≤ E (c s) ∧ G (c s) = G (c 0) := by
  have hlev : ∀ s ∈ S, 0 ≤ E (c s) := fun s hs => by
    have hd : ∀ r ∈ S, HasDerivWithinAt (fun t => E (c t)) _ S r := fun r hr =>
      hasDerivWithinAt_comp hc hr (hE.mdifferentiable (by simp) _)
    exact hq.symm.trans_le (monotoneOn_of_hasDerivWithinAt_nonneg hS
      (fun r hr => (hd r hr).continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).mono interior_subset) (fun r _ => hEu _) h0 hs
      (hS0 s hs))
  have hd : ∀ r ∈ S, HasDerivWithinAt (fun t => G (c t)) 0 S r := fun r hr =>
    (hasDerivWithinAt_comp hc hr (hG _ (hlev r hr)).1).congr_deriv (hG _ (hlev r hr)).2
  have hcont : ContinuousOn (fun t => G (c t)) S := fun r hr => (hd r hr).continuousWithinAt
  have hd' : ∀ r ∈ interior S, HasDerivWithinAt (fun t => G (c t)) 0 (interior S) r := fun r hr =>
    (hd r (interior_subset hr)).mono interior_subset
  exact ⟨hlev s hs, le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos hS hcont hd' (fun _ _ => le_rfl) h0 hs (hS0 s hs))
    (monotoneOn_of_hasDerivWithinAt_nonneg hS hcont hd' (fun _ _ => le_rfl) h0 hs (hS0 s hs))⟩

/-- **A trace read by an integral.**  The function `G` is constant along the field `u` where the
level `E` is not negative, and its only zeros at the level `c₀` and at zeros of the field are at
`p₀`.  Then the forward trajectory of a point `q` of level zero tends to `p₀` exactly if `G q = 0`,
provided that it tends to a zero or reaches a point that, if it is a zero of `G`, is above `p₀`. -/
theorem integral_eq_zero_iff [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {u : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hu : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
    {E G : M → ℝ} (hE : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ E)
    (hEu : ∀ r, 0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) E r (u r)))
    (hG : ∀ r, 0 ≤ E r → MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) G r ∧
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G r (u r)) = 0)
    {p₀ : M} {c₀ : ℝ} (hc₀ : 0 < c₀) (hp₀ : u p₀ = 0) (hE₀ : E p₀ = c₀) (hG₀ : G p₀ = 0)
    (hlev : ∀ r, G r = 0 → E r = c₀ → r = p₀) (hz : ∀ r, u r = 0 → 0 ≤ E r → G r = 0 → r = p₀)
    {q : M} (hq : E q = 0)
    (hdich : (∃ (c : ℝ → M) (p : M), IsMIntegralCurveOn c u (Ici 0) ∧ c 0 = q ∧ u p = 0 ∧
        Tendsto c atTop (𝓝 p)) ∨
      ∃ (c : ℝ → M) (t : ℝ), 0 < t ∧ IsMIntegralCurveOn c u (Icc 0 t) ∧ c 0 = q ∧
        (G (c t) = 0 → c₀ < E (c t))) :
    G q = 0 ↔ ∃ c : ℝ → M, IsMIntegralCurveOn c u (Ici 0) ∧ c 0 = q ∧ Tendsto c atTop (𝓝 p₀) := by
  have hIci : ∀ {c : ℝ → M} {p : M}, IsMIntegralCurveOn c u (Ici 0) → c 0 = q →
      Tendsto c atTop (𝓝 p) → 0 ≤ E p ∧ G p = G q := fun {c p} hc hc0 hp => by
    have key := fun s (hs : s ∈ Ici (0 : ℝ)) => integral_comp_eq hE hEu hG (convex_Ici 0)
      self_mem_Ici (fun _ h => h) hc (by rw [hc0, hq]) hs
    have hEp : 0 ≤ E p := ge_of_tendsto ((hE.continuous.tendsto p).comp hp)
      ((eventually_ge_atTop 0).mono fun s hs => (key s hs).1)
    refine ⟨hEp, tendsto_nhds_unique ((hG p hEp).1.continuousAt.tendsto.comp hp)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun s hs => ?_))⟩
    rw [← hc0]
    exact (key s hs).2.symm
  refine ⟨fun hGq => ?_, fun ⟨c, hc, hc0, hp⟩ => by rw [← (hIci hc hc0 hp).2, hG₀]⟩
  rcases hdich with ⟨c, p, hc, hc0, hup, hp⟩ | ⟨c, t, ht, hc, hc0, hct⟩
  · obtain ⟨h1, h2⟩ := hIci hc hc0 hp
    exact ⟨c, hc, hc0, hz p hup h1 (h2.trans hGq) ▸ hp⟩
  · -- the trajectory would run through the zero
    have key := fun s (hs : s ∈ Icc 0 t) => integral_comp_eq hE hEu hG (convex_Icc 0 t)
      (left_mem_Icc.2 ht.le) (fun _ h => h.1) hc (by rw [hc0, hq]) hs
    have hGc : ∀ s ∈ Icc 0 t, G (c s) = 0 := fun s hs => by rw [(key s hs).2, hc0, hGq]
    have hlt := hct (hGc t (right_mem_Icc.2 ht.le))
    obtain ⟨s, hs, hsE⟩ := intermediate_value_Icc ht.le
      (hE.continuous.comp_continuousOn hc.continuousOn)
      (show c₀ ∈ Icc ((E ∘ c) 0) ((E ∘ c) t) from
        ⟨by rw [comp_apply, hc0, hq]; exact hc₀.le, hlt.le⟩)
    have hcs : c s = p₀ := hlev _ (hGc s hs) hsE
    have := Manifold.eqOn_Icc_of_isMIntegralCurveOn (γ' := fun _ => p₀)
      (hc.mono (Icc_subset_Icc_left hs.1)) (isMIntegralCurve_const hp₀ |>.isMIntegralCurveOn _)
      (fun r _ => (hu _).of_le (by simp)) hcs (right_mem_Icc.2 hs.2)
    rw [this, hE₀] at hlt
    exact (lt_irrefl _ hlt).elim

/-- Traces are transverse if at every common point the first lies in the zeros of a function and the
second in the common zeros of two functions, and the three differentials vanish on no vector other
than zero. -/
theorem hasTransverseTraces_of_functions {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ}
    {a b : Fin d → M}
    (h : ∀ i j, ∀ q ∈ ascendingTrace w f (a i),
      q ∈ ascendingTrace (fun q => -w q) (fun q => -f q) (b j) → ∃ g g' g'' : M → ℝ,
        MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) g q ∧ MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) g' q ∧
        MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) g'' q ∧
        (∀ᶠ r in 𝓝 q, r ∈ ascendingTrace w f (a i) → g r = 0) ∧
        (∀ᶠ r in 𝓝 q, r ∈ ascendingTrace (fun q => -w q) (fun q => -f q) (b j) →
          g' r = 0 ∧ g'' r = 0) ∧
        ∀ v : TangentSpace (𝓡∂ 3) q, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q v = 0 →
          mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g' q v = 0 → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g'' q v = 0 → v = 0) :
    HasTransverseTraces w f a b := by
  intro i j c c' hc hc' hd hd' h0 hv
  obtain ⟨g, g', g'', hg, hg', hg'', hgt, hgt', key⟩ :=
    h i j (c' 0) (h0 ▸ hc ⟨0, rfl⟩) (hc' ⟨0, rfl⟩)
  have hzero : ∀ (G : M → ℝ) (k : ℝ → M), MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) G (k 0) →
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) k 0 → (∀ᶠ s in 𝓝 0, G (k s) = 0) →
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) G (k 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) k 0 (1 : ℝ)) = 0 := by
    intro G k hG hk h
    have h' := mfderiv_comp_apply (f := k) (g := G) 0 hG hk (1 : ℝ)
    rw [(show G ∘ k =ᶠ[𝓝 0] fun _ => 0 from h).mfderiv_eq, mfderiv_const] at h'
    exact h'.symm
  have h1 := hd'.continuousAt.eventually hgt'
  refine key _ ?_ (hzero g' c' hg' hd' (h1.mono fun s hs => (hs (hc' ⟨s, rfl⟩)).1))
    (hzero g'' c' hg'' hd' (h1.mono fun s hs => (hs (hc' ⟨s, rfl⟩)).2))
  have hv' := hzero g c (h0 ▸ hg) hd ((hd.continuousAt.eventually (h0 ▸ hgt)).mono fun s hs =>
    hs (hc ⟨s, rfl⟩))
  refine (congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (c' 0)) hv.symm).trans ?_
  rw [← h0]
  exact hv'

end Sutured.DiagramModel

end
