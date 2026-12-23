/-
Admissible perturbations near tame ones with non-degenerate critical points.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Detection
import Canon.Lemmas.MonopoleFloer.BlownUp.EarlyEnds
import Canon.Lemmas.MonopoleFloer.BlownUp.FixedForm
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericTrajectories
import Canon.Lemmas.MonopoleFloer.BlownUp.NormalDirection
import Canon.Lemmas.MonopoleFloer.BlownUp.SeparatingFamily
import Canon.Lemmas.MonopoleFloer.OpenCondition
import Canon.Lemmas.MonopoleFloer.Reducible.NondegenerateData

/-!
# Admissible perturbations

Let the critical points of a tame perturbation be non-degenerate.  A small generic member of a
family of perturbations which vanish near the critical points to high order, and which separate the
paths elsewhere, keeps the critical points and makes all trajectories regular.

## Main results

* `MonopoleFloer.exists_isAdmissiblePerturbation_of_separates`: the families.
* `MonopoleFloer.exists_forall_isAdmissiblePerturbation`: small admissible changes.
* `MonopoleFloer.exists_tameFamily_isAdmissiblePerturbation`: one family with small admissible
  members.
* `MonopoleFloer.exists_isAdmissiblePerturbation_of_tendsto`: with a property that survives small
  non-degenerate changes.
* `MonopoleFloer.exists_isAdmissiblePerturbation_of_isOpenCondition`: with an open property.
* `MonopoleFloer.exists_isAdmissiblePerturbation`: they exist, for torsion classes too.
-/

open scoped Manifold ContDiff Topology
open Filter Set FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

section Trajectories

variable (hq : IsTame he u q) {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
  (hγ : IsTrajectory he u q a b γ)

include hq hγ

omit [ConnectedSpace Y] in
/-- A trajectory off the boundary which is constant modulo gauge is a critical point. -/
theorem IsTrajectory.exists_eq_const (hr : ∀ t, 0 < (γ t).radius)
    (h : IsConstantModuloGauge (e := e) he u γ) :
    ∃ c, IsCriticalPoint he u q c ∧ γ = fun _ => c := by
  obtain ⟨c, hc, h1⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h2⟩ := hγ.2.2.2.2
  have hz := isFlowLine_blowDown hu hu0 hq hγ hc.1.1 hc'.1.1 h1 h2
  have h0 : (γ 0).blowDown = c.blowDown := by
    by_contra h0
    obtain ⟨g, hg, h3⟩ := h 1
    exact one_ne_zero (hz.eq_of_eq_gaugeField hu hu0 hq h0 hg (s := 1) (t := 0)
      ((congrArg BlownUp.blowDown h3).trans (blowDown_gauge ..)))
  have h3 (t : ℝ) : γ t = γ 0 := by
    have h3 := hz.eq_of_gradient_eq_zero hu hu0 hq (t₀ := 0)
      (h0 ▸ gradient_blowDown_eq_zero_of_isTame hq hu0 (contMDiff_direction he u hu hu0) hc.1)
    rw [← blowUp_blowDown (hγ.2.1 t) (hr t).ne', ← blowUp_blowDown (hγ.2.1 0) (hr 0).ne']
    exact congrArg (blowUp e) ((h3 t).trans (h3 0).symm)
  have h4 : γ = fun _ => γ 0 := funext h3
  refine ⟨γ 0, ⟨hγ.2.1 0, neg_eq_zero.1 ((hγ.2.2.1 0).symm.trans ?_)⟩, h4⟩
  rw [h4]
  exact Prod.ext (funext fun y => funext fun k => deriv_const _ _)
    (Prod.ext (deriv_const _ _) (funext fun y => deriv_const _ _))

/-- **Trajectories are regular** if families of perturbations that separate paths make those with
detected obstructions regular. -/
private theorem isRegularAt (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : TameFamily he u E}
    (hQ : Q.SeparatesIrreducibly {x | IsSmoothField x ∧ gradient he u q x = 0})
    (hQ' : (∀ t, (γ t).radius = 0) → (∃ t, (γ t).form ≠ (γ 0).form) →
      Q.DetectsWithin boundaryVariations q γ)
    (h : (∀ t, 0 < (γ t).radius) → Q.DetectsWithin univ q γ → IsRegularWithin he u q univ γ)
    (h' : (∀ t, (γ t).radius = 0) → Q.DetectsWithin boundaryVariations q γ →
      IsRegularWithin he u q boundaryVariations γ) : IsRegularAt he u q a b γ := by
  by_cases h0 : ∃ t, 0 < (γ t).radius
  · obtain ⟨t₀, ht₀⟩ := h0
    have hr := hγ.radius_pos hu hu0 hq ht₀
    refine ⟨fun hab => (hγ.notMem_stableClasses hu hu0 hq ht₀ hab.1).elim, fun _ => h hr ?_⟩
    by_cases hne : IsConstantModuloGauge (e := e) he u γ
    · obtain ⟨c, hc, rfl⟩ := hγ.exists_eq_const hu hu0 hq hr hne
      exact fun κ hκ _ => hκ.eq_zero_of_const hu hu0 hq hc (hr 0).ne'
    · exact detectsWithin_univ hu hu0 hq hQ hγ hr hne
  · have hr (t : ℝ) : (γ t).radius = 0 := le_antisymm (not_lt.1 fun h => h0 ⟨t, h⟩) (hγ.2.1 t).2.1
    have h1 := h' hr <| by
      by_cases hf : ∃ t, (γ t).form ≠ (γ 0).form
      · exact hQ' hr hf
      · exact fun κ hκ _ => hκ.eq_zero_of_form_const hu hu0 hq hγ hr
          fun t => not_not.1 fun h => hf ⟨t, h⟩
    exact ⟨fun _ => h1, fun hab => h1.univ_of_boundary hu hu0 hq
      (fun c h => hc c (h.elim (·.1) (·.1))) hγ hr hab⟩

end Trajectories

/-- Small members of a family make a perturbation admissible if they separate irreducible paths and
detect the obstructions along trajectories on the boundary with moving one-forms. -/
theorem exists_isAdmissiblePerturbation_of_separates (hq : IsTame he u q)
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
    (hi : ¬ HasFlatConnection he u → IsIrreducible he u q) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] {Q : TameFamily he u E}
    (hQ : Q.IsFlatOn 2 {x | IsSmoothField x ∧ gradient he u q x = 0})
    (hQ₁ : Q.SeparatesIrreducibly {x | IsSmoothField x ∧ gradient he u q x = 0})
    (hQ₂ : ∀ ε, {x | IsSmoothField x ∧ gradient he u (q + Q.map ε) x = 0} =
      {x | IsSmoothField x ∧ gradient he u q x = 0} → ∀ (a b : CriticalClass he u (q + Q.map ε)) γ,
        IsTrajectory he u (q + Q.map ε) a b γ → (∀ t, (γ t).radius = 0) →
          (∃ t, (γ t).form ≠ (γ 0).form) → Q.DetectsWithin boundaryVariations (q + Q.map ε) γ)
    {r : ℝ} (hr : 0 < r) : ∃ ε, ‖ε‖ < r ∧ IsAdmissiblePerturbation he u (q + Q.map ε) ∧
      ∀ c, IsCriticalPoint he u (q + Q.map ε) c ↔ IsCriticalPoint he u q c := by
  obtain ⟨r₀, hr₀, h3⟩ := exists_forall_isCriticalPoint_iff hu hu0 hq hc hQ
  obtain ⟨G, -, hG, hGQ⟩ := exists_isGδ_isRegularWithin hu hu0 hq hQ
  obtain ⟨ε, hεG, hε⟩ := hG.exists_mem_open (Metric.isOpen_ball (x := 0) (ε := min r r₀))
    ⟨0, by simp [hr, hr₀]⟩
  rw [mem_ball_zero_iff, lt_min_iff] at hε
  obtain ⟨h4, h5, h6⟩ := h3 ε hε.2
  have hC : {x | IsSmoothField x ∧ gradient he u (q + Q.map ε) x = 0} =
      {x | IsSmoothField x ∧ gradient he u q x = 0} :=
    ext fun x => and_congr_right fun hx => h4 x hx
  refine ⟨ε, hε.1, ⟨fun c hc => h6 c ((h5 c).1 hc), fun a b γ hγ => ?_,
    fun hf c hc => hi hf c ((h5 c).1 hc)⟩, h5⟩
  obtain ⟨h7, h8⟩ := hGQ ε hεG a b γ hγ fun c h => hc c ((h5 c).1 (h.elim (·.1) (·.1)))
  exact isRegularAt hu hu0 (isTame_add hu hu0 hq (Q.isTame ε)) hγ (fun c hc => h6 c ((h5 c).1 hc))
    (hC ▸ hQ₁) (hQ₂ ε hC a b γ hγ) h7 h8

/-- The zeros of the gradient are finitely many up to gauge if the critical points are
non-degenerate. -/
theorem exists_finite_gradient_eq_zero (hq : IsTame he u q)
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) :
    ∃ (ι : Type) (_ : Finite ι) (x : ι → Field Y),
      (∀ i, IsSmoothField (x i) ∧ gradient he u q (x i) = 0) ∧
      ∀ y, IsSmoothField y → gradient he u q y = 0 →
        ∃ i, ∃ g ∈ gaugeGroup Y, y = gaugeField he u g (x i) := by
  obtain ⟨S, hS⟩ := (isMorse_of_isNondegenerate hu hu0 hq hc).exists_isStationarySystem hu hu0 hq
  refine ⟨S, hS.finite.to_subtype, (↑), fun x => ⟨(hS.isStationary x x.2).smooth,
    (hS.isStationary x x.2).gradient_eq_zero⟩, fun y hy hy0 => ?_⟩
  obtain ⟨x, ⟨hx, g, hg, rfl⟩, -⟩ := hS.existsUnique y (mem_univ y) ⟨hy, hy0⟩
  exact ⟨⟨_, hx⟩, _, inv_mem_gaugeGroup hg, (gaugeField_inv_gaugeField hu0 hg y).symm⟩

/-- **Small admissible changes** of tame perturbations with non-degenerate critical points, with one
family for a sequence of perturbations. -/
theorem exists_forall_isAdmissiblePerturbation {q : ℕ → Field Y → Field Y}
    (hq : ∀ n, IsTame he u (q n))
    (hc : ∀ n c, IsCriticalPoint he u (q n) c → IsNondegenerate he u (q n) c)
    (hi : ∀ n, ¬ HasFlatConnection he u → IsIrreducible he u (q n)) :
    ∃ Q : TameFamily he u (lp (fun _ : ℕ => ℝ) 1), ∀ n, ∀ r > 0, ∃ ε, ‖ε‖ < r ∧
      IsAdmissiblePerturbation he u (q n + Q.map ε) ∧
      (∀ c, IsCriticalPoint he u (q n + Q.map ε) c ↔ IsCriticalPoint he u (q n) c) ∧
      ∀ y, IsSmoothField y → gradient he u (q n) y = 0 → ∀ m ≤ 2, ∀ hs : Fin m → Field Y,
        (∀ i, IsSmoothField (hs i)) → fieldDerivative (Q.map ε) hs y = 0 := by
  have hn := contMDiff_direction he u hu hu0
  choose ι hι x hx hx' using fun n => exists_finite_gradient_eq_zero hu hu0 (hq n) (hc n)
  obtain ⟨Q, hQ⟩ := exists_tameFamily_separates hu hu0 (C := fun n => {y | IsSmoothField y ∧
    gradient he u (q n) y = 0}) (fun n y hy => ⟨hy.1, fun g hg => ⟨isSmoothField_gaugeField hn hg
      hy.1, (gradient_gaugeField_eq_zero_iff hu hu0 (hq n) hg hy.1).2 hy.2⟩⟩) hx
        fun n y hy => hx' n y hy.1 hy.2
  have := InstantonFloer.Closed.separableSpace_lp_one
  have := UniformSpace.secondCountable_of_separable (lp (fun _ : ℕ => ℝ) 1)
  refine ⟨Q, fun n r hr => ?_⟩
  obtain ⟨F, hF, h1, h2, h3, -⟩ := hQ n
  have := hF.completeSpace_coe
  obtain ⟨ε, hε, h4, h5⟩ := exists_isAdmissiblePerturbation_of_separates hu hu0 (hq n) (hc n) (hi n)
    h1 h2 (fun ε hC a b γ => detectsWithin_boundaryVariations hu hu0
      (isTame_add hu hu0 (hq n) (TameFamily.isTame _ ε)) (hC ▸ h3)) hr
  exact ⟨ε, hε, h4, h5, fun y hy hy0 => h1 y ⟨hy, hy0⟩ ε⟩

/-- **One family with small admissible members** near a tame perturbation that is exact at the
reducible pairs. -/
theorem exists_tameFamily_isAdmissiblePerturbation (hq : IsTame he u q)
    {ξ : Y → Fin 3 → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
    (hqξ : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → q (a, 0) = exactPerturbation he ξ (a, 0)) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (Q : TameFamily he u E),
      ∀ r > 0, ∃ ε, ‖ε‖ < r ∧ IsAdmissiblePerturbation he u (q + Q.map ε) := by
  obtain ⟨Q₀, h0⟩ := exists_tameFamily_isNondegenerate hu hu0 hq hξ hqξ
  choose ε₀ hε₀ hc₀ hi₀ using fun n : ℕ => h0 (1 / (n + 1)) (by positivity)
  obtain ⟨Q, h⟩ := exists_forall_isAdmissiblePerturbation hu hu0
    (fun n => isTame_add hu hu0 hq (Q₀.isTame (ε₀ n))) hc₀ hi₀
  refine ⟨_, _, _, inferInstance, Q₀.prod hu hu0 Q, fun r hr => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  obtain ⟨ε, hε, ha, -⟩ := h n r hr
  refine ⟨(ε₀ n, ε), max_lt ((hε₀ n).trans hn) hε, ?_⟩
  have h1 : q + (Q₀.prod hu hu0 Q).map (ε₀ n, ε) = q + Q₀.map (ε₀ n) + Q.map ε := by
    rw [add_assoc]
    rfl
  rwa [h1]

/-- **Admissible perturbations with a property** which holds for a tame perturbation that is exact
at the reducible pairs.  The property must survive small members of families of perturbations after
which the critical points are non-degenerate. -/
theorem exists_isAdmissiblePerturbation_of_tendsto (hq : IsTame he u q)
    {ξ : Y → Fin 3 → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
    (hqξ : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → q (a, 0) = exactPerturbation he ξ (a, 0))
    {P : (Field Y → Field Y) → Prop} (hP : ∀ q, IsTame he u q → P q → ∀ (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (Q : TameFamily he u E)
      (ε : ℕ → E), Tendsto ε atTop (𝓝 0) → (∀ n c, IsCriticalPoint he u (q + Q.map (ε n)) c →
        IsNondegenerate he u (q + Q.map (ε n)) c) → ∃ n, P (q + Q.map (ε n))) (hqP : P q) :
    ∃ q', IsTame he u q' ∧ P q' ∧ IsAdmissiblePerturbation he u q' := by
  obtain ⟨E, _, _, _, Q, h⟩ := exists_tameFamily_isAdmissiblePerturbation hu hu0 hq hξ hqξ
  choose ε hε ha using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  obtain ⟨n, hn⟩ := hP q hq hqP E Q ε (squeeze_zero_norm (fun n => (hε n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat) fun n => (ha n).1
  exact ⟨_, isTame_add hu hu0 hq (Q.isTame (ε n)), hn, ha n⟩

/-- **Admissible perturbations with an open property**, if a tame perturbation which is exact at the
reducible pairs has it. -/
theorem exists_isAdmissiblePerturbation_of_isOpenCondition (hq : IsTame he u q)
    {ξ : Y → Fin 3 → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
    (hqξ : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a → q (a, 0) = exactPerturbation he ξ (a, 0))
    {P : (Field Y → Field Y) → Prop} (hP : IsOpenCondition he u P) (hqP : P q) :
    ∃ q', IsTame he u q' ∧ P q' ∧ IsAdmissiblePerturbation he u q' :=
  exists_isAdmissiblePerturbation_of_tendsto hu hu0 hq hξ hqξ (fun q hq hqP _ _ _ _ Q ε hε _ =>
    let ⟨_, hr, h⟩ := hP q hq hqP _ Q
    let ⟨n, hn⟩ := (hε.eventually (Metric.ball_mem_nhds 0 hr)).exists
    ⟨n, h _ (by simpa using hn)⟩) hqP

/-- **Admissible perturbations exist**, for torsion classes too. -/
theorem exists_isAdmissiblePerturbation : ∃ q, IsTame he u q ∧ IsAdmissiblePerturbation he u q := by
  obtain ⟨q, hq, -, h⟩ := exists_isAdmissiblePerturbation_of_isOpenCondition hu hu0
    (isTame_exactPerturbation contMDiff_const) (contMDiff_const (c := 0)) (fun _ _ => rfl)
    (P := fun _ => True) (fun _ _ _ _ _ _ _ _ => ⟨1, one_pos, fun _ _ => trivial⟩) trivial
  exact ⟨q, hq, h⟩

end MonopoleFloer
