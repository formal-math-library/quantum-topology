/-
The marked pair of corners at a crossing of the shadow of a relative band germ.
-/
import Canon.Lemmas.Skein.RelFibred.ShadowLocal

/-!
# The marks of the shadow of a relative band germ

At a crossing of the shadows of the centre lines of a relative band germ over a smoothly fibred
three-manifold, the pair of opposite corners swept counterclockwise from the upper to the lower
branch does not depend on the fibre chart in which heights and the sense of rotation are read,
nor on the parameters which name the two points over the crossing.  This is a statement on two
curves of the manifold through two points of one fibre; the curves of the system enter only
through the list of the parameter points over the crossing.

## Main results

* `Skein.RelFibred.eventuallyEq_cornerSet`: for two curves through different points of one
  fibre, the pair of corners swept from the upper to the lower one is the same in all fibre
  charts.
* `Skein.RelFibred.cornerSet_congr`: the pair of corners depends only on the two branches.
* `Skein.RelFibred.IsRelBandGerm.window_mem_nhds_of_not_sameParam`: a double point of the shadows
  is not the shadow of an end.
* `Skein.RelFibred.IsRelBandGerm.exists_mark`: the marked pair of corners at a crossing.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W}
  {k : ℕ} {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {δ : ℝ} {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-! ### Two curves through one fibre -/

omit [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] in
/-- The pair of opposite corners at a crossing of two plane curves depends only on the two
branches: it is the same for two other curves which, after translation of the parameters, are
the given ones. -/
theorem cornerSet_congr {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {γ₁ γ₁' γ₂ γ₂' : ℝ → EuclideanSpace ℝ (Fin 2)} {s₁ s₁' s₂ s₂' : ℝ}
    (h₁ : ∀ u, γ₁' (s₁' + u) = γ₁ (s₁ + u)) (h₂ : ∀ u, γ₂' (s₂' + u) = γ₂ (s₂ + u)) (η : ℝ) :
    cornerSet e γ₁' γ₂' s₁' s₂' η = cornerSet e γ₁ γ₂ s₁ s₂ η := by
  have key : ∀ {γ γ' : ℝ → EuclideanSpace ℝ (Fin 2)} {t t' : ℝ},
      (∀ u, γ' (t' + u) = γ (t + u)) → deriv γ' t' = deriv γ t ∧ γ' t' = γ t := by
    intro γ γ' t t' h
    have hfun : γ' = fun v => γ (v + (t - t')) := by
      funext v
      have := h (v - t')
      rw [add_sub_cancel] at this
      rw [this]
      congr 1
      ring
    refine ⟨?_, by simpa using h 0⟩
    rw [hfun, deriv_comp_add_const]
    congr 1
    ring
  simp only [cornerSet, (key h₁).1, (key h₂).1, (key h₁).2, h₁, h₂]

/-- **The pair of corners swept from the upper to the lower branch does not depend on the fibre
chart.**  Let `α` and `β` be two curves of `W`, smooth near the parameters `s` and `s'`, through
two different interior points `α s`, `β s'` of one fibre at which their shadows are transverse,
let `α s` be the upper one in a fibre chart over `e₀`, and let `κ₀` be corner coordinates for the
two shadows read in `e₀`, the upper branch first.  In any other fibre chart over a chart `e`,
whichever of the two points is the upper one there, the pair of opposite corners swept from the
upper to the lower branch read in `e` is, near the crossing and for all small sizes, the set on
which the product of the two coordinates of `κ₀` has the sign of the determinant of the two
velocities read in `e₀`. -/
theorem eventuallyEq_cornerSet (hp : IsSmoothlyFibred o p)
    {e₀ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ₀ ψ : EuclideanSpace ℝ (Fin 3) → W} (h₀ : IsFibreChart o p e₀ ψ₀)
    (h : IsFibreChart o p e ψ) {α β : ℝ → W} {s s' : ℝ}
    (hα : ∀ᶠ t in 𝓝 s, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ α t)
    (hβ : ∀ᶠ t in 𝓝 s', ContMDiffAt 𝓘(ℝ, ℝ) I ∞ β t) (hαi : I.IsInteriorPoint (α s))
    (hβi : I.IsInteriorPoint (β s')) (hαβ : p (α s) = p (β s')) (hne : α s ≠ β s')
    (hs₀ : p (α s) ∈ e₀.source) (hs : p (α s) ∈ e.source)
    (hd : planeDet (deriv (fun t => e (p (α t))) s) (deriv (fun t => e (p (β t))) s') ≠ 0)
    (hup₀ : chartHeight ψ₀ (β s') < chartHeight ψ₀ (α s))
    {κ₀ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (hκ₀ : IsCrossingChart e₀ (fun t => e₀ (p (α t))) (fun t => e₀ (p (β t))) s s'
      (p (α s)) κ₀) :
    (chartHeight ψ (β s') < chartHeight ψ (α s) → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
      (fun q => q ∈ cornerSet e (fun t => e (p (α t))) (fun t => e (p (β t))) s s' η)
        =ᶠ[𝓝 (p (α s))] fun q => 0 < κ₀ q 0 * (planeDet (deriv (fun t => e₀ (p (α t))) s)
          (deriv (fun t => e₀ (p (β t))) s') * κ₀ q 1)) ∧
    (chartHeight ψ (α s) < chartHeight ψ (β s') → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
      (fun q => q ∈ cornerSet e (fun t => e (p (β t))) (fun t => e (p (α t))) s' s η)
        =ᶠ[𝓝 (p (α s))] fun q => 0 < κ₀ q 0 * (planeDet (deriv (fun t => e₀ (p (α t))) s)
          (deriv (fun t => e₀ (p (β t))) s') * κ₀ q 1)) := by
  obtain ⟨L, hL⟩ := h₀.exists_linearEquiv_deriv h hs₀ hs
  set D : ℝ := planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) with hD
  set d₀ : ℝ := planeDet (deriv (fun t => e₀ (p (α t))) s)
    (deriv (fun t => e₀ (p (β t))) s') with hd₀
  have hT₁ : deriv (fun t => e (p (α t))) s = L (deriv (fun t => e₀ (p (α t))) s) :=
    hL α s hα.self_of_nhds hαi rfl
  have hT₂ : deriv (fun t => e (p (β t))) s' = L (deriv (fun t => e₀ (p (β t))) s') :=
    hL β s' hβ.self_of_nhds hβi hαβ.symm
  have hd' : planeDet (deriv (fun t => e (p (α t))) s) (deriv (fun t => e (p (β t))) s') =
      D * d₀ := by
    rw [hT₁, hT₂]
    exact planeDet_map (LinearMap.toContinuousLinearMap
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) _ _
  have hheight := h₀.planeDet_mul_chartHeight_sub_pos h hs₀ hs hL hαi hβi rfl hαβ.symm hne
  have hdne : D * d₀ ≠ 0 := by
    rw [← hd']
    exact hd
  have hs' : p (β s') ∈ e.source := hαβ ▸ hs
  have hγ : (fun t => e (p (α t))) s = (fun t => e (p (β t))) s' := by
    change e (p (α s)) = e (p (β s'))
    rw [hαβ]
  -- corner coordinates in the second chart
  obtain ⟨κ, hκ, -⟩ := exists_isCrossingChart (hp.2 e ψ h)
    (h.eventually_contDiffAt_comp hα (h.mem_range _ hαi hs))
    (h.eventually_contDiffAt_comp hβ (h.mem_range _ hβi hs')) hs hγ (by rw [hd']; exact hdne)
  have hcα : ContinuousAt (fun t => p (α t)) s :=
    ContinuousAt.comp (hp.1.continuousAt hαi) hα.self_of_nhds.continuousAt
  have hcβ : ContinuousAt (fun t => p (β t)) s' :=
    ContinuousAt.comp (hp.1.continuousAt hβi) hβ.self_of_nhds.continuousAt
  have hsign := IsCrossingChart.eventually_sign_eq (α := fun t => p (α t))
    (β := fun t => p (β t)) hcα hcβ hαβ hκ₀ hκ
  obtain ⟨η₁, hη₁, hgerm⟩ := hκ.exists_eventuallyEq
  constructor
  · intro hup
    have hDpos : 0 < D :=
      (mul_pos_iff_of_pos_right (mul_pos (sub_pos.2 hup₀) (sub_pos.2 hup))).1 hheight
    refine ⟨η₁, hη₁, fun η hη => ?_⟩
    have h2 := hgerm η hη.1 hη.2.le fun x => 0 < x 0 *
      (planeDet (deriv (fun t => e (p (α t))) s) (deriv (fun t => e (p (β t))) s') * x 1)
    have h3 : (fun q => q ∈ cornerSet e (fun t => e (p (α t))) (fun t => e (p (β t)))
        s s' η) = fun q => q ∈ e.source ∧ ∃ x : EuclideanSpace ℝ (Fin 2), |x 0| < η ∧
          |x 1| < η ∧ 0 < x 0 * (planeDet (deriv (fun t => e (p (α t))) s)
            (deriv (fun t => e (p (β t))) s') * x 1) ∧
          e q = cornerMap (fun t => e (p (α t))) (fun t => e (p (β t))) s s' x :=
      funext fun q => propext mem_cornerSet_iff
    rw [h3]
    filter_upwards [h2, hsign] with q hq hsq
    rw [hq]
    exact propext (mul_mul_pos_iff_of_sign_eq (hsq 0) (hsq 1)
      (by rw [hd', sign_mul, sign_pos hDpos, one_mul]))
  · intro hup
    have hDneg : D < 0 := by
      have h1 : (chartHeight ψ₀ (α s) - chartHeight ψ₀ (β s')) *
          (chartHeight ψ (α s) - chartHeight ψ (β s')) < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.2 hup₀) (sub_neg.2 hup)
      by_contra hcon
      have h2 : D * ((chartHeight ψ₀ (α s) - chartHeight ψ₀ (β s')) *
          (chartHeight ψ (α s) - chartHeight ψ (β s'))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) h1.le
      exact absurd hheight (not_lt.2 h2)
    refine ⟨η₁, hη₁, fun η hη => ?_⟩
    have h2 := hgerm η hη.1 hη.2.le fun x => 0 < x 1 *
      (planeDet (deriv (fun t => e (p (β t))) s') (deriv (fun t => e (p (α t))) s) * x 0)
    have h3 : (fun q => q ∈ cornerSet e (fun t => e (p (β t))) (fun t => e (p (α t)))
        s' s η) = fun q => q ∈ e.source ∧ ∃ x : EuclideanSpace ℝ (Fin 2), |x 0| < η ∧
          |x 1| < η ∧ 0 < x 1 * (planeDet (deriv (fun t => e (p (β t))) s')
            (deriv (fun t => e (p (α t))) s) * x 0) ∧
          e q = cornerMap (fun t => e (p (α t))) (fun t => e (p (β t))) s s' x :=
      funext fun q => propext (mem_cornerSet_swap_iff hγ)
    rw [h3]
    filter_upwards [h2, hsign] with q hq hsq
    rw [hq]
    have hsw : planeDet (deriv (fun t => e (p (β t))) s') (deriv (fun t => e (p (α t))) s) =
        -D * d₀ := by
      rw [planeDet_swap, hd', neg_mul]
    have e1 : κ₀ q 1 * (d₀ * κ₀ q 0) = κ₀ q 0 * (d₀ * κ₀ q 1) := by ring
    rw [← e1]
    exact propext (mul_mul_pos_iff_of_sign_eq (hsq 1) (hsq 0)
      (by rw [hsw, sign_mul, sign_pos (neg_pos.2 hDneg), one_mul]))

/-! ### The marks of the shadow of a relative band germ -/

namespace IsRelBandGerm

variable {x x' : Fin (n + m)} {σ σ' : ℝ}

omit [IsManifold I ∞ W] in
/-- **A double point of the shadows is not the shadow of an end.**  If two different parameter
points of the centre lines of a relative band germ with ends in standard position have the same
shadow, the first lies in the interior of its window: the shadows of the ends are boundary
points of the surface in pairwise disjoint charts. -/
theorem window_mem_nhds_of_not_sameParam [IsManifold (𝓡∂ 2) ∞ F]
    (hba : IsRelBandGerm I s χ δ b a) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (hσ : σ ∈ window (relPer n m) x)
    (hσ' : σ' ∈ window (relPer n m) x')
    (hxx : p (relGerm b a x (σ, 0)) = p (relGerm b a x' (σ', 0)))
    (hne : ¬ SameParam (relPer n m) x x' σ σ') : window (relPer n m) x ∈ 𝓝 σ := by
  by_contra hcon
  obtain ⟨i, hi, -⟩ := hba.exists_collar_of_window_notMem_nhds hσ hcon
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hbd : (𝓡∂ 2).IsBoundaryPoint (p (relGerm b a x (σ, 0))) := by
    rw [hi, proj_collarBand hps.proj_section]
    exact (hst.isBoundaryPoint_symm_halfPoint_iff i zero_le_one h0).2 le_rfl
  by_cases hσ'n : window (relPer n m) x' ∈ 𝓝 σ'
  · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hps.isInteriorPoint_proj (hba.isInteriorPoint_relGerm hσ'n)) (hxx ▸ hbd)
  · obtain ⟨i', hi', -⟩ := hba.exists_collar_of_window_notMem_nhds hσ' hσ'n
    rw [hi, hi', proj_collarBand hps.proj_section, proj_collarBand hps.proj_section] at hxx
    obtain rfl : i = i' := hst.eq_of_mem_source
      (hst.symm_halfPoint_mem_source i zero_le_one h0)
      (hxx ▸ hst.symm_halfPoint_mem_source i' zero_le_one h0)
    exact hne (hba.sameParam hσ hσ' (hi.trans hi'.symm))

/-- **The marked pair of corners at a crossing.**  Let two different parameter points of the
centre lines of a relative band germ with regular shadows, in the interior of their windows,
have the same shadow, the first being the upper one in some fibre chart.  Then there is a germ
of a subset of the surface at this point which is a pair of opposite corners of the crossing of
the shadow and which, in every fibre chart and for every pair of parameter points over the
crossing, is the pair of corners swept from the upper to the lower branch, of all small
sizes. -/
theorem exists_mark_of_chartHeight_lt [T2Space F] (hba : IsRelBandGerm I s χ δ b a)
    (hp : IsSmoothlyFibred o p) (hpc : Continuous p)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    {e₀ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ₀ : EuclideanSpace ℝ (Fin 3) → W} (h₀ : IsFibreChart o p e₀ ψ₀)
    (hσ : window (relPer n m) x ∈ 𝓝 σ) (hσ' : window (relPer n m) x' ∈ 𝓝 σ')
    (hxx : p (relGerm b a x (σ, 0)) = p (relGerm b a x' (σ', 0)))
    (hne : ¬ SameParam (relPer n m) x x' σ σ') (hs₀ : p (relGerm b a x (σ, 0)) ∈ e₀.source)
    (hup₀ : chartHeight ψ₀ (relGerm b a x' (σ', 0)) < chartHeight ψ₀ (relGerm b a x (σ, 0))) :
    ∃ mk : Filter.Germ (𝓝 (p (relGerm b a x (σ, 0)))) Prop,
      IsCrossingAt {y | ∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y}
        (p (relGerm b a x (σ, 0))) mk ∧
      ∀ e ψ, IsFibreChart o p e ψ → ∀ y y', ∀ τ ∈ window (relPer n m) y,
        ∀ τ' ∈ window (relPer n m) y',
        p (relGerm b a y (τ, 0)) = p (relGerm b a x (σ, 0)) →
        p (relGerm b a y' (τ', 0)) = p (relGerm b a x (σ, 0)) →
        p (relGerm b a x (σ, 0)) ∈ e.source → ¬ SameParam (relPer n m) y y' τ τ' →
        chartHeight ψ (relGerm b a y' (τ', 0)) < chartHeight ψ (relGerm b a y (τ, 0)) →
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
          mk = ((fun q => q ∈ cornerSet e (fun u => e (p (relGerm b a y (u, 0))))
            (fun u => e (p (relGerm b a y' (u, 0)))) τ τ' η : F → Prop) :
              Filter.Germ (𝓝 (p (relGerm b a x (σ, 0)))) Prop) := by
  have hmσ := mem_of_mem_nhds hσ
  have hmσ' := mem_of_mem_nhds hσ'
  have hαi := hba.isInteriorPoint_relGerm hσ
  have hβi := hba.isInteriorPoint_relGerm hσ'
  have hα := hba.eventually_contMDiffAt_core hσ
  have hβ := hba.eventually_contMDiffAt_core hσ'
  have hs₀' : p (relGerm b a x' (σ', 0)) ∈ e₀.source := hxx ▸ hs₀
  have hγ₀ : (fun t => e₀ (p (relGerm b a x (t, 0)))) σ =
      (fun t => e₀ (p (relGerm b a x' (t, 0)))) σ' := by
    change e₀ (p (relGerm b a x (σ, 0))) = e₀ (p (relGerm b a x' (σ', 0)))
    rw [hxx]
  obtain ⟨κ₀, hκ₀, hκ₀sm⟩ := exists_isCrossingChart (hp.2 e₀ ψ₀ h₀)
    (h₀.eventually_contDiffAt_comp hα (h₀.mem_range _ hαi hs₀))
    (h₀.eventually_contDiffAt_comp hβ (h₀.mem_range _ hβi hs₀')) hs₀ hγ₀
    (planeDet_ne_zero_of_linearIndependent
      (hreg.2.1 e₀ ψ₀ h₀ x x' σ hmσ σ' hmσ' (mem_univ _) hs₀ hxx hne))
  refine ⟨_, hba.isCrossingAt_shadow hpc hreg h₀ hσ hσ' hxx hne hs₀ hκ₀ hκ₀sm, ?_⟩
  intro e ψ h y y' τ hτ τ' hτ' hy hy' hs hne' hup
  -- the parameter points over the crossing are the two given ones
  have key : ∀ (z : Fin (n + m)) (u : ℝ), u ∈ window (relPer n m) z →
      p (relGerm b a z (u, 0)) = p (relGerm b a x (σ, 0)) →
      SameParam (relPer n m) x z σ u ∨ SameParam (relPer n m) x' z σ' u := by
    intro z u hu hzu
    rcases hreg.2.2 x x' z σ hmσ σ' hmσ' u hu (mem_univ _) hxx (hxx.symm.trans hzu.symm) with
      h1 | h1 | h1
    · exact absurd h1 hne
    · exact Or.inr h1
    · exact Or.inl h1
  have hxne : relGerm b a x (σ, 0) ≠ relGerm b a x' (σ', 0) := fun hx =>
    hne (hba.sameParam hmσ hmσ' hx)
  have both := eventuallyEq_cornerSet hp h₀ h hα hβ hαi hβi hxx hxne hs₀ hs
    (planeDet_ne_zero_of_linearIndependent
      (hreg.2.1 e ψ h x x' σ hmσ σ' hmσ' (mem_univ _) hs hxx hne)) hup₀ hκ₀
  have hcong : ∀ {z z' : Fin (n + m)} {u u' : ℝ}, SameParam (relPer n m) z z' u u' → ∀ v,
      (fun t => e (p (relGerm b a z' (t, 0)))) (u' + v) =
        (fun t => e (p (relGerm b a z (t, 0)))) (u + v) := by
    intro z z' u u' hzz v
    change e (p (relGerm b a z' (u' + v, 0))) = e (p (relGerm b a z (u + v, 0)))
    rw [hba.relGerm_add_of_sameParam hzz v 0]
  have hpt : ∀ {z z' : Fin (n + m)} {u u' : ℝ}, SameParam (relPer n m) z z' u u' →
      relGerm b a z' (u', 0) = relGerm b a z (u, 0) := by
    intro z z' u u' hzz
    simpa using hba.relGerm_add_of_sameParam hzz 0 0
  rcases key y τ hτ hy with h1 | h1 <;> rcases key y' τ' hτ' hy' with h2 | h2
  · exact absurd (h1.symm.trans h2) hne'
  · rw [hpt h1, hpt h2] at hup
    obtain ⟨η₀, hη₀, hev⟩ := both.1 hup
    refine ⟨η₀, hη₀, fun η hη => ?_⟩
    rw [cornerSet_congr (γ₁ := fun t => e (p (relGerm b a x (t, 0))))
      (γ₂ := fun t => e (p (relGerm b a x' (t, 0)))) (s₁ := σ) (s₂ := σ') (hcong h1) (hcong h2) η]
    exact Filter.Germ.coe_eq.2 (hev η hη).symm
  · rw [hpt h1, hpt h2] at hup
    obtain ⟨η₀, hη₀, hev⟩ := both.2 hup
    refine ⟨η₀, hη₀, fun η hη => ?_⟩
    rw [cornerSet_congr (γ₁ := fun t => e (p (relGerm b a x' (t, 0))))
      (γ₂ := fun t => e (p (relGerm b a x (t, 0)))) (s₁ := σ') (s₂ := σ) (hcong h1) (hcong h2) η]
    exact Filter.Germ.coe_eq.2 (hev η hη).symm
  · exact absurd (h1.symm.trans h2) hne'

/-- **The marked pair of corners at a crossing of the shadow.**  At every point of the surface
which is the shadow of two different parameter points of the centre lines of a relative band
germ with regular shadows and ends in standard position there is a germ of a subset of the
surface which is a pair of opposite corners of the crossing and which, in every fibre chart, is
the pair of corners swept from the upper to the lower branch, of all small sizes. -/
theorem exists_mark [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (hba : IsRelBandGerm I s χ δ b a)
    (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ) {y : F}
    (hy : ∃ x x', ∃ σ ∈ window (relPer n m) x, ∃ σ' ∈ window (relPer n m) x',
      p (relGerm b a x (σ, 0)) = y ∧ p (relGerm b a x' (σ', 0)) = y ∧
        ¬ SameParam (relPer n m) x x' σ σ') :
    ∃ mk : Filter.Germ (𝓝 y) Prop,
      IsCrossingAt {y | ∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y} y mk ∧
      ∀ e ψ, IsFibreChart o p e ψ → ∀ x x', ∀ σ ∈ window (relPer n m) x,
        ∀ σ' ∈ window (relPer n m) x', p (relGerm b a x (σ, 0)) = y →
        p (relGerm b a x' (σ', 0)) = y → y ∈ e.source → ¬ SameParam (relPer n m) x x' σ σ' →
        chartHeight ψ (relGerm b a x' (σ', 0)) < chartHeight ψ (relGerm b a x (σ, 0)) →
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
          mk = ((fun q => q ∈ cornerSet e (fun t => e (p (relGerm b a x (t, 0))))
            (fun t => e (p (relGerm b a x' (t, 0)))) σ σ' η : F → Prop) :
              Filter.Germ (𝓝 y) Prop) := by
  obtain ⟨x, x', σ, hσ, σ', hσ', h1, h2, hne⟩ := hy
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  have hxx : p (relGerm b a x (σ, 0)) = p (relGerm b a x' (σ', 0)) := h1.trans h2.symm
  have hne' : ¬ SameParam (relPer n m) x' x σ' σ := fun h => hne h.symm
  have hσn := hba.window_mem_nhds_of_not_sameParam hps hst hσ hσ' hxx hne
  have hσ'n := hba.window_mem_nhds_of_not_sameParam hps hst hσ' hσ hxx.symm hne'
  have hαi := hba.isInteriorPoint_relGerm hσn
  have hβi := hba.isInteriorPoint_relGerm hσ'n
  obtain ⟨e₀, ψ₀, h₀, hs₀⟩ := hp.1 _ hαi
  have hxne : relGerm b a x (σ, 0) ≠ relGerm b a x' (σ', 0) := fun hx =>
    hne (hba.sameParam hσ hσ' hx)
  -- the two points over the crossing have different heights
  have hhne : chartHeight ψ₀ (relGerm b a x (σ, 0)) ≠ chartHeight ψ₀ (relGerm b a x' (σ', 0)) := by
    intro heq
    have hpos := h₀.planeDet_mul_chartHeight_sub_pos h₀ hs₀ hs₀
      (L := LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) (fun σ s _ _ _ => rfl) hαi hβi rfl
      hxx.symm hxne
    rw [heq, sub_self, zero_mul, mul_zero] at hpos
    exact lt_irrefl _ hpos
  rcases lt_or_gt_of_ne hhne with hlt | hgt
  · subst h2
    obtain ⟨mk, hmk, hmk'⟩ := hba.exists_mark_of_chartHeight_lt hp hpc hreg h₀ hσ'n hσn hxx.symm
      hne' (hxx ▸ hs₀) hlt
    exact ⟨mk, hmk, fun e ψ h y y' τ hτ τ' hτ' hy hy' => hmk' e ψ h y y' τ hτ τ' hτ' hy hy'⟩
  · subst h1
    obtain ⟨mk, hmk, hmk'⟩ := hba.exists_mark_of_chartHeight_lt hp hpc hreg h₀ hσn hσ'n hxx hne
      hs₀ hgt
    exact ⟨mk, hmk, fun e ψ h y y' τ hτ τ' hτ' hy hy' => hmk' e ψ h y y' τ hτ τ' hτ' hy hy'⟩

end IsRelBandGerm

end Skein.RelFibred
