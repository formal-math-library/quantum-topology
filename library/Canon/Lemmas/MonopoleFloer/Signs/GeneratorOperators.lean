/-
Signs of operators which lead to generators near a monopole.
-/
import Canon.Lemmas.MonopoleFloer.Signs.EndSigns
import Canon.Lemmas.MonopoleFloer.Signs.GreenLines

/-!
# Operators which lead to generators near a monopole

An invertible operator on paths leads from a complex linear limit to a monopole for a one-form.  For
small perturbations there is an operator near it which leads to a generator near the monopole.  Its
sign is that of the given operator, times the sign of the generator.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathSign.const_eq_const`: limits which do not move have
  the same sign.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitAt.exists_line_of_hasEndSign`: **operators which
  lead to a generator**.
-/

open Filter MeasureTheory Set Topology UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {κ : D.LimitPath → ℤ}

/-- Limits which do not move have the same sign. -/
theorem IsPathSign.const_eq_const (hκ : IsPathSign ρ κ) (hρ : D.IsLimitLine ρ) (s t : D.Limit) :
    κ (.const s) = κ (.const t) := by
  obtain ⟨p, q, S, hS, i⟩ := (isGlueing_limits 0 s s t).second.exists_isInvertible
  have h1 := hκ.eq_of_continuous (p := .const s) (q := .const t) (S := fun _ => S) continuous_const
    (fun _ => hS) fun _ => i
  have h2 : ρ s t S * ρ s t S = 1 := (hρ.orients s t).mul_self hS i
  have h3 := hκ.mul_self (.const t)
  have h4 : κ (.const s) * κ (.const t) = 1 := by
    change ρ s t S = κ (.const s) * κ (.const t) * ρ s t S at h1
    linear_combination (-ρ s t S) * h1 - (κ (.const s) * κ (.const t) - 1) * h2
  linear_combination κ (.const t) * h4 - κ (.const s) * h3

private theorem continuous_line_const :
    Continuous fun β : D.ZeroTerm => D.line (.const ℝ β) :=
  continuous_line.comp (LipschitzWith.mk_one fun _ _ =>
    (BoundedContinuousFunction.dist_le dist_nonneg).2 fun _ => le_rfl).continuous

/-- Operators near an invertible one are invertible. -/
private theorem eventually_isInvertible {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : X → E →L[ℝ] F} {x₀ : X} (hT : ContinuousAt T x₀)
    (h : (T x₀).IsInvertible) : ∀ᶠ x in 𝓝 x₀, (T x).IsInvertible := by
  obtain ⟨L, hL⟩ := h
  exact hT.eventually (hL ▸ L.nhds)

private theorem eventually_norm_sub_le {X G : Type*} [TopologicalSpace X] [NormedAddCommGroup G]
    {U : X → G} {x₀ : X} (hU : ContinuousAt U x₀) {S : G} (hS : U x₀ = S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ‖U x - S‖ ≤ ε := by
  subst hS
  exact (hU.eventually (Metric.closedBall_mem_nhds _ hε)).mono fun _ => mem_closedBall_iff_norm.1

/-- What holds near a point of an open set holds on a ball. -/
private theorem exists_forall_of_eventually {E : Type*} [NormedAddCommGroup E] {p : E → Prop}
    {q : {x // p x} → Prop} {x₀ : {x // p x}} (hp : ∀ᶠ x in 𝓝 x₀.1, p x) (hq : ∀ᶠ x in 𝓝 x₀, q x) :
    ∃ r > 0, ∀ x, ‖x - x₀.1‖ ≤ r → ∃ hx : p x, q ⟨x, hx⟩ := by
  rw [nhds_subtype_eq_comap, eventually_comap] at hq
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hp.and hq)
  exact ⟨r, hr, fun x hx =>
    let h1 := h (mem_closedBall_iff_norm.2 hx)
    ⟨h1.1, h1.2 ⟨x, h1.1⟩ rfl⟩⟩

/-- Carried operators depend continuously on the identification of the unknowns. -/
private theorem continuousAt_carried {X E F G U W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] {L : X → E →L[ℝ] F}
    {a : X → E ≃L[ℝ] G} {b : F ≃L[ℝ] G} (h : ∀ x u, a x u = b (L x u)) {x₀ : X}
    (hL : ContinuousAt L x₀) {S : X → E × U →L[ℝ] F × W} (hS : ContinuousAt S x₀) :
    ContinuousAt (fun x => carried (a x) b (S x)) x₀ := by
  have h1 (x : X) : (a x).toContinuousLinearMap = b.toContinuousLinearMap ∘L L x :=
    ContinuousLinearMap.ext (h x)
  have h2 : ContinuousAt (fun x => (a x).toContinuousLinearMap) x₀ := by
    simp only [h1]
    exact continuousAt_const.clm_comp hL
  have h3 := (contDiffAt_map_inverse (n := 0) (a x₀)).continuousAt.comp
    (f := fun x => (a x).toContinuousLinearMap) h2
  have h4 : ContinuousAt (fun x => (a x).symm.toContinuousLinearMap) x₀ := by
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using h3
  have h5 : ContinuousAt (fun x => (a x).symm.toContinuousLinearMap.prodMap (.id ℝ U)) x₀ :=
    (ContinuousLinearMap.prodMapL ℝ G E U U).continuous.continuousAt.comp
      (f := fun x => ((a x).symm.toContinuousLinearMap, ContinuousLinearMap.id ℝ U))
      (h4.prodMk continuousAt_const)
  have h6 : ContinuousAt (fun x => S x ∘L (a x).symm.toContinuousLinearMap.prodMap (.id ℝ U)) x₀ :=
    hS.clm_comp h5
  exact (continuousAt_const (y := b.toContinuousLinearMap.prodMap (.id ℝ W))).clm_comp h6

/-- The operators which lead from a complex linear limit to terms that move. -/
private theorem exists_isMoving_lines (b : D.ComplexTerm) (T : D.PlacedTerm) :
    ∃ K : D.InvertibleTerm → D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume,
      IsMoving K fun z => D.lines (-1) (by norm_num) b.1 z.1 := by
  have h := MetricBundle.exists_isMoving_lineOperators
    (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) (F := D.pairs) (F' := D.spinc.pairs)
    (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) (β₀ := fun _ : D.InvertibleTerm => b.1)
    (β₁ := fun z => z.1)
  exact h continuous_const continuous_subtype_val fun z =>
    (isGlueing_limits 0 (.inr b) (.inr b) (.inl ⟨(T.1.1, z.1), T.2.1, z.2⟩)).second

variable {b : D.ComplexTerm} {T₀ T₁ : D.PlacedTerm} {p q : ℕ}

/-- An operator on paths moves with its limit. -/
private theorem exists_moving_operator
    {S : SquarePaths (Completion (SmoothSection D.pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs)) × (Fin q → ℝ)}
    (hS : corner S ∈ greenOperators (-1) (D.green T₀.1.2) (b.1 - T₀.1.2) 0) (iS : S.IsInvertible) :
    ∃ M : D.InvertibleTerm → D.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
        Lp PairSpace 2 D.metric.cylinder.volume × (Fin q → ℝ), Continuous M ∧
      (∀ z, corner (M z) ∈ D.lines (-1) (by norm_num) b.1 z.1) ∧
      (M ⟨T₀.1.2, T₀.2.2⟩).IsInvertible ∧
        carried (jetPaths T₀.2.2) D.valuePaths (M ⟨T₀.1.2, T₀.2.2⟩) = S := by
  have h1 := exists_isMoving_lines b T₀
  obtain ⟨K, hK⟩ := h1
  let z₀ : D.InvertibleTerm := ⟨T₀.1.2, T₀.2.2⟩
  have h1 : corner S ∈ greenOperators (-1) (D.green T₀.1.2) (b.1 - T₀.1.2) (T₀.1.2 - T₀.1.2) := by
    rwa [sub_self]
  rw [← carriedClass_lines T₀.2.2 (by norm_num)] at h1
  have h2 := corner_carried_symm_mem h1
  refine ⟨fun z => moved K z₀ z (carried (jetPaths T₀.2.2).symm D.valuePaths.symm S),
    continuous_moved hK.continuous z₀ _, fun z => hK.corner_moved_mem (z := z₀) h2 z, ?_, ?_⟩
  · have h3 := moved_self K z₀ (carried (jetPaths T₀.2.2).symm D.valuePaths.symm S)
    exact (congrArg ContinuousLinearMap.IsInvertible h3).mpr (isInvertible_carried iS)
  · have h3 := moved_self K z₀ (carried (jetPaths T₀.2.2).symm D.valuePaths.symm S)
    exact (congrArg _ h3).trans
      (carried_symm_carried (a := (jetPaths T₀.2.2).symm) (b := D.valuePaths.symm) S)

/-- The sign of an operator which moves with its limit. -/
private theorem exists_areJoined_and_eq (hκ : IsPathSign ρ κ)
    {M : D.InvertibleTerm → D.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin q → ℝ)} (hM : Continuous M)
    (hb : ∀ z, corner (M z) ∈ D.lines (-1) (by norm_num) b.1 z.1) {r : ℝ}
    (hr : ∀ β : D.ZeroTerm, ‖β - T₀.1.2‖ ≤ r → ∃ hβ, (M ⟨β, hβ⟩).IsInvertible)
    (h : ‖T₁.1.2 - T₀.1.2‖ ≤ r) : ∃ ε, AreJoined κ T₀ T₁ ε ∧
      ρ (.inr b) (.inl T₁) (M ⟨T₁.1.2, T₁.2.2⟩) =
        κ (.const (.inr b)) * ε * ρ (.inr b) (.inl T₀) (M ⟨T₀.1.2, T₀.2.2⟩) := by
  have h1 {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : ‖(1 - z) • T₀.1.2 + z • T₁.1.2 - T₀.1.2‖ ≤ r := by
    rw [show (1 - z) • T₀.1.2 + z • T₁.1.2 - T₀.1.2 = z • (T₁.1.2 - T₀.1.2) by module, norm_smul,
      Real.norm_of_nonneg hz.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans h
  have h2 := hκ.exists_areJoined (S := T₀) (T := T₁) fun z hz => (hr _ (h1 hz)).1
  obtain ⟨ε, -, h2⟩ := h2
  refine ⟨ε, h2, ?_⟩
  obtain ⟨P, hP0, hP1, hP, rfl⟩ := h2
  have h3 (z : unitInterval) : (M ⟨(P.1 z).term, (P.1 z).isInvertible_line⟩).IsInvertible :=
    (hr (P.1 z).term (by rw [hP]; exact h1 z.2)).2
  have h4 := hκ.eq_of_continuous (p := .const (.inr b)) (q := P)
    (S := fun z => M ⟨(P.1 z).term, (P.1 z).isInvertible_line⟩) (hM.comp (P.2.subtype_mk _))
    (fun z => hb ⟨(P.1 z).term, (P.1 z).isInvertible_line⟩) h3
  have h5 {s : D.Limit} {T : D.PlacedTerm} (h : s = .inl T) :
      ρ (.inr b) s (M ⟨s.term, s.isInvertible_line⟩) =
        ρ (.inr b) (.inl T) (M ⟨T.1.2, T.2.2⟩) := by
    subst h
    rfl
  exact (h5 hP1).symm.trans (h4.trans (congrArg _ (h5 hP0)))

/-- Signs of operators on paths. -/
private theorem IsPathLine.apply_carried
    {τ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
      (SquarePaths (Completion (SmoothSection D.pairs)))} (hτ : IsPathLine T₀.1.2 ρ τ)
    {S : D.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin q → ℝ)}
    (hS : corner S ∈ D.lines (-1) (by norm_num) b.1 T₀.1.2) (iS : S.IsInvertible) :
    τ (.inr b) (.inl T₀) (carried (jetPaths T₀.2.2) D.valuePaths S) = ρ (.inr b) (.inl T₀) S := by
  refine (hτ.apply_eq (s := .inr b) (t := .inl T₀) hS iS fun J v => ?_).2
  have h1 : D.paths (D.line (.const ℝ T₀.1.2) J) = jetPaths T₀.2.2 J :=
    ((jetPaths_apply T₀.2.2 J).trans (valuePaths_eq_paths _)).symm
  rw [h1]
  have h2 : (jetPaths T₀.2.2).symm (jetPaths T₀.2.2 J) = J :=
    (jetPaths T₀.2.2).symm_apply_apply J
  exact congrArg (fun x => (D.valuePaths (S (x, v)).1, (S (x, v)).2)) h2

/-- Signs of operators which lead to a monopole of a changed datum. -/
private theorem apply_of_isLimitSign {c : D.Change} {hc : c.datum.HasRegularLines}
    {σ : c.datum.LineSigns} {e : c.datum.Label → ℤ} (he : c.IsLimitSign hc ρ σ e)
    {A : c.datum.Monopole} (hT : c.toLimit hc (.inl A) = .inl T₁)
    {S : D.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin q → ℝ)}
    (hS : corner S ∈ D.lines (-1) (by norm_num) b.1 T₁.1.2) (iS : S.IsInvertible) :
    σ (.inr b) (.inl A) S = e (.inl A) * ρ (.inr b) (.inl T₁) S := by
  have h1 := (c.term_toLimit hc (.inl A)).symm.trans (congrArg Limit.term hT)
  have h2 := he.isMultiple (.inr b) (.inl A) S
  rw [h1, hT] at h2
  exact (h2 hS iS).trans (congrArg (· * _) ((congrArg (· * _) (he.eq_one b)).trans (one_mul _)))

/-- **Operators which lead to a generator** near a monopole for a one-form.  Their signs `σ` are
products of the sign `μ` of the generator and of the sign of an operator which leads to the
monopole. -/
theorem IsLimitAt.exists_line_of_hasEndSign (hρ : D.IsLimitLine ρ) (hκ : IsPathSign ρ κ)
    {w : D.Slice → Fin 3 → ℝ} {x : MonopoleFloer.Field D.Slice} {s : D.Limit}
    (hs : D.IsLimitAt w x s)
    {τ : D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
      (SquarePaths (Completion (SmoothSection D.pairs)))} (hτ : IsPathLine s.term ρ τ)
    {S : SquarePaths (Completion (SmoothSection D.pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs)) × (Fin q → ℝ)}
    (hS : corner S ∈ greenOperators (-1) (D.green s.term) (b.1 - s.term) 0) (iS : S.IsInvertible)
    {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ {c : D.Change} {hc : c.datum.HasRegularLines}
      {σ : c.datum.LineSigns} {e : c.datum.Label → ℤ} {A : c.datum.Monopole} {μ : ℤ}
      {T₁ : D.PlacedTerm}, c.IsLimitSign hc ρ σ e → c.HasEndSign hc κ e r s A.toClass μ →
      c.toLimit hc (.inl A) = .inl T₁ → ‖T₁.1.2 - s.term‖ ≤ r →
      ∃ T : D.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
          Lp PairSpace 2 D.metric.cylinder.volume × (Fin q → ℝ),
        corner T ∈ D.lines (-1) (by norm_num) b.1 T₁.1.2 ∧ T.IsInvertible ∧
        ‖carried (jetPaths T₁.2.2) D.valuePaths T - S‖ ≤ ε ∧
        σ (.inr b) (.inl A) T = μ * (κ (.const s) * τ (.inr b) s S) := by
  obtain ⟨r₀, hr₀, h0⟩ := hs.exists_eq_of_hasEndSign hρ hκ
  obtain ⟨-, -, T₀, -, rfl⟩ := hs
  have h1 := exists_moving_operator hS iS
  obtain ⟨M, hM, hb, h2, h3⟩ := h1
  let z₀ : D.InvertibleTerm := ⟨T₀.1.2, T₀.2.2⟩
  have h4 := continuousAt_carried (fun z : D.InvertibleTerm => jetPaths_apply z.2)
    (continuous_line_const.comp continuous_subtype_val).continuousAt (hM.continuousAt (x := z₀))
  have h5 := eventually_norm_sub_le h4 h3 hε
  have h6 := (eventually_isInvertible (hM.continuousAt (x := z₀)) h2).and h5
  have h7 : ∀ᶠ β in 𝓝 T₀.1.2, (D.line (.const ℝ β)).IsInvertible :=
    eventually_isInvertible continuous_line_const.continuousAt T₀.2.2
  have h8 := exists_forall_of_eventually (x₀ := z₀) h7 h6
  obtain ⟨r₁, hr₁, h8⟩ := h8
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun {c hc σ e A μ T₁} he hμ hT₁ hA => ?_⟩
  have h9 := exists_areJoined_and_eq hκ hM hb (fun β hβ => (h8 β hβ).imp fun _ h => h.1)
    (hA.trans (min_le_right r₀ r₁))
  obtain ⟨ε', hj, h9⟩ := h9
  have h10 : μ = e (.inl A) * ε' := h0 c hc he.smul (hμ.mono (min_le_left r₀ r₁))
    ⟨A, T₀, T₁, ε', rfl, A.isRepresentedBy, hT₁, hA.trans (min_le_left r₀ r₁), hj, rfl⟩
  have h11 := h8 T₁.1.2 (hA.trans (min_le_right r₀ r₁))
  obtain ⟨_, h11, h12⟩ := h11
  refine ⟨M ⟨T₁.1.2, T₁.2.2⟩, hb ⟨T₁.1.2, T₁.2.2⟩, h11, h12, ?_⟩
  have h13 := hτ.apply_carried (hb z₀) h2
  rw [h3] at h13
  refine (apply_of_isLimitSign he hT₁ (hb ⟨T₁.1.2, T₁.2.2⟩) h11).trans ?_
  rw [h10, h13, hκ.const_eq_const hρ (.inl T₀) (.inr b)]
  linear_combination e (.inl A) * h9

end FurtherProofs.MonopoleKnot.SliceDatum
