/-
Operators which cross zero in the direction normal to the boundary have one sign.
-/
import Canon.Lemmas.MonopoleFloer.Push.Crossings
import Canon.Lemmas.MonopoleFloer.Signs.MovedOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ScalarSolutions

/-!
# Crossings have signs

Let the rate in the direction normal to the boundary be negative at a critical point on the
boundary.  All operators over the cylinder which raise it to one are invertible with one further
condition, a positive multiple of the spinor of the point.  They are connected by segments, so they
have the same sign, and gauge transformations keep it.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.pathLp_gaugePath`: gauge transforms of square integrable
  paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isCrossingSign`: **the sign of crossings**.
-/

open scoped ContDiff BoundedContinuousFunction Topology RealInnerProductSpace
open Set Filter MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}
  (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)

/-- Multiples of a constant by functions of time. -/
private theorem eq_add_of_smul {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {f g h : Lp S 2 (volume : Measure ℝ)} {χ χ' : ℝ → ℝ} {a b : ℝ} {v : S}
    (hf : f =ᵐ[volume] fun t => χ t • v) (hg : g =ᵐ[volume] fun t => χ' t • v)
    (hh : h =ᵐ[volume] fun t => (a * χ t + b * χ' t) • v) : h = a • f + b • g := by
  refine Lp.ext ?_
  filter_upwards [hf, hg, hh, Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g]
    with t h1 h2 h3 h4 h5 h6
  rw [h3, h4, Pi.add_apply, h5, h6, Pi.smul_apply, Pi.smul_apply, h1, h2, add_smul, mul_smul,
    mul_smul]

private theorem carried_withForms {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'} {L : E →L[ℝ] F}
    {L' : E' →L[ℝ] F'} (h : ∀ v, L' (a v) = b (L v)) {k : ℕ} (ℓ : E →L[ℝ] Fin k → ℝ) :
    carried a b (withForms L ℓ) = withForms L' (ℓ ∘L (a.symm : E' →L[ℝ] E)) :=
  ContinuousLinearMap.ext fun ⟨v, _⟩ =>
    Prod.ext ((h _).symm.trans (congrArg L' (a.apply_symm_apply v))) rfl

private theorem map_add_smul {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (L : E →ₗ[ℝ] F) {a b : ℝ} {u v : E} :
    L (a • u + b • v) = a • L u + b • L v := by
  rw [map_add, map_smul, map_smul]

/-- Gauge transformations of paths of triples, as square integrable sections. -/
theorem pathLp_gaugePath (g : D.turns) (v : ExtendedPath D.Slice) :
    D.pathLp (gaugePath (e := D.frame) D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) v) =
      D.lpTurns g (D.pathLp v) := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  have h1 (g : D.turns) (v) (hv : v ∈ decayingPaths D.Slice) :
      gaugePath (e := D.frame) D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) v ∈
        decayingPaths D.Slice :=
    ⟨gaugePath_mem_slowPaths hn D.field_ne_zero (coe_mem_gaugeGroup g) hv.1,
      gaugePath_mem_slowPaths hn D.field_ne_zero (coe_mem_gaugeGroup g) hv.2⟩
  by_cases hv : v ∈ decayingPaths D.Slice
  · obtain ⟨w, hw, h2⟩ := (isCarried_gaugePath g inf_le_left h1 (fun _ _ => rfl)
      isSquareSpace_decayingPaths contDiff_const).exists_value ⟨v, hv⟩
    have h3 : D.pathLp w = D.pairLp.symm (D.decayingSpaces.value w) := dif_pos w.2
    have h4 : D.pathLp v = D.pairLp.symm (D.decayingSpaces.value ⟨v, hv⟩) := dif_pos hv
    have h5 : D.decayingSpaces.value w = D.pairLp (D.lpTurns g (D.pathLp v)) := by
      rw [h4]
      exact h2
    exact (congrArg D.pathLp hw.symm).trans (h3.trans (D.pairLp.symm_apply_eq.2 h5))
  · obtain ⟨φ, h2, h3⟩ := exists_linearEquiv_gaugePath (e := D.frame) (he := D.isLocalFrameOn)
      D.field_ne_zero (coe_mem_gaugeGroup g)
    have h4 : gaugePath (e := D.frame) D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) v ∉
        decayingPaths D.Slice := fun h => hv <| by
      have h5 := h1 g⁻¹ _ h
      have h6 : (fun y => ((g⁻¹).1 y : ℂ)) = fun y => (g.1 y : ℂ)⁻¹ :=
        funext fun y => Circle.coe_inv (g.1 y)
      rwa [h6, ← h3, ← h2, φ.symm_apply_apply] at h5
    have h5 : D.pathLp v = 0 := dif_neg hv
    exact (dif_neg h4).trans ((congrArg _ h5).trans (map_zero _)).symm

/-- An operator over the cylinder which raises the rate in the normal direction at `x`, with one
condition. -/
private structure IsCrossing (x : D.Point) (f χ : ℝ → ℝ) (c : ℝ →ᵇ D.ZeroTerm)
    (ℓ : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ) : Prop where
  continuous : Continuous f
  early : ∀ᶠ t in atBot, f t = 0
  late : ∀ᶠ t in atTop, f t = 1 - rate D.isLocalFrameOn D.field D.perturbation x.1
  term (t : ℝ) : c t = D.pointTerm x.1 + f t • D.normalTerm x.1
  contDiff : ContDiff ℝ ∞ χ
  hasCompactSupport : HasCompactSupport χ
  nonneg (t : ℝ) : 0 ≤ χ t
  ne_zero : χ ≠ 0
  form (v : D.spinc.pairs.jets) (i : Fin 1) :
    ℓ v i = ⟪D.pathLp fun t => (0, (0, fun y => χ t • x.1.spinor y)), D.spinc.pairs.jetValue v⟫

variable {x : D.Point} {f χ : ℝ → ℝ} {c : ℝ →ᵇ D.ZeroTerm}
  {ℓ : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ}

namespace IsCrossing

variable (h : IsCrossing x f χ c ℓ)

include h hD

private theorem mem_lines (h0 : x.1.radius = 0) : D.line c ∈ D.lines (-1) (by norm_num)
    (Limit.term (.inl (raised hD x h0))) (Limit.term (.inl (placed hD x))) := by
  refine line_mem_lines_of_tendsto (tendsto_const_nhds.congr' <| h.early.mono fun t ht => ?_)
    (tendsto_const_nhds.congr' <| h.late.mono fun t ht => ?_)
  · rw [h.term, ht, zero_smul, add_zero]
    rfl
  · rw [h.term, ht]
    rfl

/-- The equation of a crossing has a closed range. -/
private theorem isClosed_range (h0 : x.1.radius = 0) :
    IsClosed (range (D.pairs.evolution slicePairSymbol c)) := by
  have h1 : range (D.pairs.evolution slicePairSymbol c) = D.pairLp '' range (D.line c) := by
    rw [← range_comp]
    refine Subset.antisymm (fun g ⟨J, hJ⟩ => ⟨D.pairJets.symm J, ?_⟩) fun g ⟨v, hv⟩ =>
      ⟨D.pairJets v, (evolution_pairJets c v).trans hv⟩
    exact (evolution_pairJets c _).symm.trans
      ((congrArg _ (D.pairJets.apply_symm_apply J)).trans hJ)
  rw [h1]
  exact D.pairLp.toHomeomorph.isClosed_image.2
    (Limit.isFredholm_of_mem_lines (h.mem_lines hD h0)).isClosed_range

/-- **The operator of a crossing** is invertible. -/
private theorem isInvertible (h0 : x.1.radius = 0)
    (hr : rate D.isLocalFrameOn D.field D.perturbation x.1 < 0) :
    (withForms (D.line c) ℓ).IsInvertible := by
  obtain ⟨w, hw, h1, h2, h3⟩ := exists_normal_fields x h0
  have h4 := isInvertible_withForms_of_scalarPart D.isParallelSymbol_slicePairSymbol
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol h2 h.term
    ((isInvertible_line_iff _).1 (isInvertible_line_point hD (.inl x))) hr h1 h3 h.continuous
    h.early one_pos (h.late.mono fun t ht => by rw [ht, add_sub_cancel]) (h.isClosed_range hD h0)
    h.contDiff.continuous h.hasCompactSupport h.nonneg h.ne_zero
    (sliceEquiv_pathLp hw h.contDiff h.hasCompactSupport)
    (ℓ := ℓ ∘L (D.pairJets.symm : D.pairs.cylinder.jets →L[ℝ] D.spinc.pairs.jets)) fun J i => by
      refine (h.form (D.pairJets.symm J) i).trans ((inner_pairLp _ _).symm.trans ?_)
      rw [← jetValue_pairJets, D.pairJets.apply_symm_apply]
  rw [← carried_symm_carried (a := D.pairJets) (b := D.pairLp) (withForms (D.line c) ℓ),
    carried_withForms (evolution_pairJets c)]
  exact isInvertible_carried h4

omit hD in
/-- **Two crossings are connected by a segment.** -/
private theorem add (h0 : x.1.radius = 0) {f' χ' : ℝ → ℝ} {c' : ℝ →ᵇ D.ZeroTerm}
    {ℓ' : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ} (h' : IsCrossing x f' χ' c' ℓ') {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsCrossing x (fun t => a * f t + b * f' t) (fun t => a * χ t + b * χ' t) (a • c + b • c')
      (a • ℓ + b • ℓ') where
  continuous := (continuous_const.mul h.continuous).add (continuous_const.mul h'.continuous)
  early := by
    filter_upwards [h.early, h'.early] with t h1 h2
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  late := by
    filter_upwards [h.late, h'.late] with t h1 h2
    rw [h1, h2, ← add_mul, hab, one_mul]
  term t := by
    have h1 : (a • c + b • c') t = a • c t + b • c' t := rfl
    rw [h1, h.term, h'.term, eq_sub_of_add_eq hab]
    module
  contDiff := (contDiff_const.mul h.contDiff).add (contDiff_const.mul h'.contDiff)
  hasCompactSupport := h.hasCompactSupport.mul_left.add h'.hasCompactSupport.mul_left
  nonneg t := add_nonneg (mul_nonneg ha (h.nonneg t)) (mul_nonneg hb (h'.nonneg t))
  ne_zero h1 := by
    have h2 (t : ℝ) : a * χ t = 0 ∧ b * χ' t = 0 :=
      (add_eq_zero_iff_of_nonneg (mul_nonneg ha (h.nonneg t)) (mul_nonneg hb (h'.nonneg t))).1
        (congrFun h1 t)
    obtain ⟨s, hs⟩ := Function.ne_iff.1 h.ne_zero
    obtain ⟨s', hs'⟩ := Function.ne_iff.1 h'.ne_zero
    rw [(mul_eq_zero.1 (h2 s).1).resolve_right hs, (mul_eq_zero.1 (h2 s').2).resolve_right hs',
      add_zero] at hab
    exact zero_ne_one hab
  form v i := by
    obtain ⟨w, hw, -⟩ := exists_normal_fields x h0
    have h1 : D.pathLp (fun t => (0, (0, fun y => (a * χ t + b * χ' t) • x.1.spinor y))) =
        a • D.pathLp (fun t => (0, (0, fun y => χ t • x.1.spinor y))) +
          b • D.pathLp (fun t => (0, (0, fun y => χ' t • x.1.spinor y))) := by
      refine D.pairLp.injective (D.pairs.sliceEquiv.injective (Eq.trans ?_
        (map_add_smul (D.pairs.sliceEquiv.toLinearMap ∘ₗ D.pairLp.toLinearMap)).symm))
      exact eq_add_of_smul (sliceEquiv_pathLp hw h.contDiff h.hasCompactSupport)
        (sliceEquiv_pathLp hw h'.contDiff h'.hasCompactSupport)
        (sliceEquiv_pathLp hw (χ := fun t => a * χ t + b * χ' t)
          ((contDiff_const.mul h.contDiff).add (contDiff_const.mul h'.contDiff))
          (h.hasCompactSupport.mul_left.add h'.hasCompactSupport.mul_left))
    rw [h1, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← h.form v i, ← h'.form v i]
    rfl

/-- **All crossings have the same sign.** -/
private theorem sign_eq (h0 : x.1.radius = 0)
    (hr : rate D.isLocalFrameOn D.field D.perturbation x.1 < 0) {f' χ' : ℝ → ℝ}
    {c' : ℝ →ᵇ D.ZeroTerm} {ℓ' : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ}
    (h' : IsCrossing x f' χ' c' ℓ') {ρ} (hρ : D.IsLimitLine ρ) :
    ρ (.inl (raised hD x h0)) (.inl (placed hD x)) (withForms (D.line c') ℓ') =
      ρ (.inl (raised hD x h0)) (.inl (placed hD x)) (withForms (D.line c) ℓ) := by
  obtain ⟨e, he⟩ := exists_isPathSign hρ
  let p := LimitPath.const (.inl (raised hD x h0))
  let q := LimitPath.const (.inl (placed hD x))
  have h1 (z : unitInterval) := h.add h0 h' (sub_nonneg.2 z.2.2) z.2.1 (sub_add_cancel 1 (z : ℝ))
  have h2 : Continuous fun z : unitInterval => (1 - (z : ℝ)) • c + (z : ℝ) • c' := by fun_prop
  have h3 : Continuous fun z : unitInterval => (1 - (z : ℝ)) • ℓ + (z : ℝ) • ℓ' := by fun_prop
  have h4 := he.eq_of_continuous (p := p) (q := q)
    (continuous_withForms (continuous_line.comp h2) h3)
    (fun z => by rw [corner_withForms]; exact (h1 z).mem_lines hD h0)
    fun z => (h1 z).isInvertible hD h0 hr
  have h5 := he.eq_of_continuous (p := p) (q := q) (S := fun _ => withForms (D.line c) ℓ)
    continuous_const (fun _ => by rw [corner_withForms]; exact h.mem_lines hD h0)
    fun _ => h.isInvertible hD h0 hr
  simp only [Function.comp_apply, Icc.coe_zero, Icc.coe_one, sub_zero, sub_self, one_smul,
    zero_smul ℝ c, zero_smul ℝ c', zero_smul ℝ ℓ, zero_smul ℝ ℓ', add_zero, zero_add] at h4
  exact h4.trans h5.symm

/-- **Gauge transforms of crossings** are crossings with the same sign. -/
private theorem exists_smul (h0 : x.1.radius = 0)
    (hr : rate D.isLocalFrameOn D.field D.perturbation x.1 < 0) (g : D.turns) {ρ}
    (hρ : D.IsLimitLine ρ) {y : D.Point} (hy : g • x = y) (h0' : y.1.radius = 0) :
    ∃ c' ℓ', IsCrossing y f χ c' ℓ' ∧
      ρ (.inl (raised hD y h0')) (.inl (placed hD y)) (withForms (D.line c') ℓ') =
        ρ (.inl (raised hD x h0)) (.inl (placed hD x)) (withForms (D.line c) ℓ) := by
  subst hy
  have h1 (t : ℝ) := carriesTerm_add_normalTerm g x h0 (f t)
  simp only [← h.term] at h1
  obtain ⟨C, hC⟩ := c.map_bounded'
  let c' : ℝ →ᵇ D.ZeroTerm :=
    ⟨⟨fun t => D.pointTerm (g • x).1 + f t • D.normalTerm (g • x).1,
      continuous_const.add (h.continuous.smul continuous_const)⟩, C, fun s t => by
        rw [dist_eq_norm]
        exact ((h1 s).norm_sub_le (h1 t)).trans ((dist_eq_norm _ _).ge.trans (hC s t))⟩
  refine ⟨c', ℓ ∘L ((D.jetTurns g).symm : D.spinc.pairs.jets →L[ℝ] D.spinc.pairs.jets),
    { h with
      late := (rate_smul g x).symm ▸ h.late
      term := fun t => rfl
      form := fun v i => ?_ }, ?_⟩
  · have h2 : (fun t => (0, (0, fun y => χ t • (g • x).1.spinor y)) : ExtendedPath D.Slice) =
        gaugePath (e := D.frame) D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ))
          fun t => (0, (0, fun y => χ t • x.1.spinor y)) := funext fun t =>
      Prod.ext rfl (Prod.ext rfl (funext fun y => (SeibergWitten.spinorSMul_smul _ _ _ _).symm))
    have h3 : D.lpTurns g (D.spinc.pairs.jetValue ((D.jetTurns g).symm v)) =
        D.spinc.pairs.jetValue v :=
      (jetValue_jetTurns g _).symm.trans (congrArg _ ((D.jetTurns g).apply_symm_apply v))
    refine (h.form _ i).trans (((turnLp (D.constantTurn g)).inner_map_map _ _).symm.trans ?_)
    exact congrArg₂ (⟪·, ·⟫) ((pathLp_gaugePath g _).symm.trans (congrArg D.pathLp h2.symm)) h3
  · have h2 := hρ.isKept g (.inl (raised hD x h0)) (.inl (placed hD x)) (withForms (D.line c) ℓ)
      (h.mem_lines hD h0) (h.isInvertible hD h0 hr)
    have h3 : raised hD (g • x) h0' = g • raised hD x h0 := raised_smul hD g x h0
    rw [← carried_withForms (line_jetTurns g h1), h3, placed_smul]
    exact h2.trans (one_mul _)

end IsCrossing

/-- **Crossings have a sign**, and gauge transformations keep it. -/
theorem exists_isCrossingSign {ρ} (hρ : D.IsLimitLine ρ) (x : D.Point) (h0 : x.1.radius = 0)
    (hr : rate D.isLocalFrameOn D.field D.perturbation x.1 < 0) :
    ∃ κ : ℤ, κ * κ = 1 ∧ ∀ g : D.turns, IsCrossingSign hD ρ (g • x) h0 κ := by
  obtain ⟨κ, hκ, h⟩ : ∃ κ : ℤ, κ * κ = 1 ∧ ∀ f χ c ℓ, IsCrossing x f χ c ℓ →
      ρ (.inl (raised hD x h0)) (.inl (placed hD x)) (withForms (D.line c) ℓ) = κ := by
    by_cases h : ∃ f χ c ℓ, IsCrossing x f χ c ℓ
    · obtain ⟨f, χ, c, ℓ, h⟩ := h
      exact ⟨_, (hρ.orients _ _).mul_self (h.mem_lines hD h0) (h.isInvertible hD h0 hr),
        fun _ _ _ _ h' => h.sign_eq hD h0 hr h' hρ⟩
    · exact ⟨1, one_mul 1, fun f χ c ℓ h' => (h ⟨f, χ, c, ℓ, h'⟩).elim⟩
  refine ⟨κ, hκ, fun g => ?_⟩
  intro f χ c ℓ hf h₀ h₁ hc hχ hχc hχ0 hχ1 hℓ
  have h1 : IsCrossing (g • x) f χ c ℓ := ⟨hf, h₀, h₁, hc, hχ, hχc, hχ0, hχ1, hℓ⟩
  have hr' := (rate_smul g x).trans_lt hr
  obtain ⟨c', ℓ', h2, h3⟩ := h1.exists_smul hD h0 hr' g⁻¹ hρ (inv_smul_smul g x) h0
  exact ⟨h1.isInvertible hD h0 hr', h3.symm.trans (h _ _ _ _ h2)⟩

end FurtherProofs.MonopoleKnot.SliceDatum
