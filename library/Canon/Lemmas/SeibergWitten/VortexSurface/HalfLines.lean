/-
Signs of the linearised monopole equations over half a line at gauge transforms of a monopole.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexBorders
import Canon.Lemmas.SeibergWitten.VortexSurface.SwitchedLine

/-!
# Half lines of gauge transforms

The linearised monopole equations at a monopole are made complex linear at early times. Gauge
transformations of the monopole keep the signs of these equations.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.sign_half_smul`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology UniformSpace WithLp
open SeibergWitten.VortexSurface (FunctionBorder borderField)
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
  WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
  (hG : IsComplexField D.pairs slicePairSymbol (structureOf G))

/-- Isometries which commute with a complex structure carry complex linear parts. -/
private theorem carriesTerm_of_eq {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {A : Module.End ℝ S} {U J : S ≃ₗᵢ[ℝ] S} (hU : Commute U J)
    {b b' c c' P : Completion S →L[ℝ] Completion S} (h : CarriesTerm A U b b') {δ : ℝ}
    (hP : ∀ v : S, P (U v) = completionCongr U (P v))
    (hc : ∀ v : S, c v + A v = (1 / 2 : ℝ) • (b v + A v - completionCongr J (b (J v) + A (J v))) -
      δ • P v)
    (hc' : ∀ v : S, c' v + A v = (1 / 2 : ℝ) • (b' v + A v -
      completionCongr J (b' (J v) + A (J v))) - δ • P v) : CarriesTerm A U c c' := fun v => by
  have h1 : J (U v) = U (J v) := (DFunLike.congr_fun hU.eq v).symm
  have h2 (x : Completion S) : completionCongr J (completionCongr U x) =
      completionCongr U (completionCongr J x) := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v =>
      rw [completionCongr_coe, completionCongr_coe, completionCongr_coe, completionCongr_coe]
      exact congrArg _ (DFunLike.congr_fun hU.eq v).symm
  rw [hc', hc, h1, h, h, h2, hP, ← map_sub, map_sub _ (_ • _), map_smul, map_smul]

private theorem spinorTerm_completionCongr (g : D.turns) (v : SmoothSection D.pairs) :
    D.spinorTerm (D.turnSection g v) = completionCongr (D.turnSection g) (D.spinorTerm v) := by
  obtain ⟨w, hw, h1⟩ := exists_spinorTerm_coe v
  obtain ⟨w', hw', h2⟩ := exists_spinorTerm_coe (D.turnSection g v)
  rw [hw, hw', completionCongr_coe]
  exact congrArg _ (DFunLike.ext _ _ fun y => (h2 y).trans
    (Eq.trans (ofLp_injective 2 (Prod.ext rfl rfl)) (congrArg (turnTriple (g.1 y)) (h1 y)).symm))

private theorem deformedTerm_add_operator (δ : ℝ) (β : D.ZeroTerm) (v : SmoothSection D.pairs) :
    deformedTerm hG δ β v + D.isParallelSymbol_slicePairSymbol.operator v = (1 / 2 : ℝ) • (β v +
      D.isParallelSymbol_slicePairSymbol.operator v - hG.term (β (hG.sections v) +
        D.isParallelSymbol_slicePairSymbol.operator (hG.sections v))) - δ • D.spinorTerm v := by
  obtain ⟨b₀, hb₀, hb⟩ : ∃ b₀, hG.IsLinearTerm D.isParallelSymbol_slicePairSymbol b₀ ∧
      deformedTerm hG δ β = hG.linearPart b₀ β - δ • D.spinorTerm := by
    refine ⟨_, ?_, by rw [deformedTerm]⟩
    exact Exists.choose_spec _
  exact (congrArg (fun c : D.ZeroTerm => c v + _) hb).trans ((sub_add_eq_add_sub _ _ _).trans
    (congrArg (· - δ • D.spinorTerm v) (hG.linearPart_add_operator hb₀ β v)))

/-- **Gauge transformations carry deformed terms** to such terms. -/
theorem carriesTerm_deformedTerm {g : D.turns} {β β' : D.ZeroTerm}
    (h : CarriesTerm D.isParallelSymbol_slicePairSymbol.operator (D.turnSection g) β β') (δ : ℝ) :
    CarriesTerm D.isParallelSymbol_slicePairSymbol.operator (D.turnSection g)
      (deformedTerm hG δ β) (deformedTerm hG δ β') :=
  carriesTerm_of_eq (commute_sections hG g) h (spinorTerm_completionCongr g)
    (deformedTerm_add_operator hG δ β) (deformedTerm_add_operator hG δ β')

/-- Gauge transformations keep variations without spinors. -/
private theorem lpTurns_quaternionLp (g : D.turns) {V : ℝ → D.Slice → SpinorPair}
    (hV : ∀ t y, (V t y).snd = 0) : D.lpTurns g (D.quaternionLp V) = D.quaternionLp V := by
  rw [quaternionLp]
  split_ifs with h
  · refine Lp.ext ?_
    filter_upwards [coeFn_lpTurns g h.toLp, h.coeFn_toLp] with p h1 h2
    rw [h1, h2]
    refine ofLp_injective 2 (Prod.ext rfl ((phase_toSpinor _ _ _ _).trans
      (congrArg (toSpinor _ _ _ · p.2) (funext fun y => ?_))))
    change SeibergWitten.spinorSMul _ _ (V p.1 y).snd = (V p.1 y).snd
    rw [hV, SeibergWitten.spinorSMul, zero_mul]
  · exact map_zero _

/-- Operators with further unknowns and equations are carried to such operators. -/
private theorem borderedBy_eq_carried {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'} {L : E →L[ℝ] F}
    {L' : E' →L[ℝ] F'} (h : ∀ v, L' (a v) = b (L v)) {p q : ℕ} {u : Fin p → F} {u' : Fin p → F'}
    (hu : ∀ i, b (u i) = u' i) {w : Fin q → E →L[ℝ] ℝ} {w' : Fin q → E' →L[ℝ] ℝ}
    (hw : ∀ j v, w' j (a v) = w j v) (M : Matrix (Fin q) (Fin p) ℝ) :
    borderedBy L' u' w' M = carried a b (borderedBy L u w M) := by
  refine ContinuousLinearMap.ext fun ⟨v, s⟩ => ?_
  obtain ⟨v, rfl⟩ := a.surjective v
  simp [carried, borderedBy_apply, h, hu, hw]

/-- The equations over half a line at a gauge transform. -/
private theorem vortexLine_eq_carried (g : D.turns) {b b' : ℝ →ᵇ D.ZeroTerm}
    (hb : ∀ t, CarriesTerm D.isParallelSymbol_slicePairSymbol.operator (D.turnSection g) (b t)
      (b' t)) (r a : ℝ) (φ : ℝ → D.Slice → ℍ[ℝ]) (F : FunctionBorder D.Slice) :
    D.vortexLine r a b' φ F 0 =
      carried (D.jetTurns g) (D.lpTurns g) (D.vortexLine r a b φ F 0) := by
  have h1 (h : ℝ → D.Slice → ℍ[ℝ]) : D.lpTurns g (a • D.quaternionLp (borderField r φ h)) =
      a • D.quaternionLp (borderField r φ h) := by
    rw [map_smul, lpTurns_quaternionLp g fun t y => rfl]
  have h2 (f f' : Lp PairSpace 2 D.metric.cylinder.volume) :
      inner ℝ (D.lpTurns g f) (D.lpTurns g f') = inner ℝ f f' :=
    (turnLp (D.constantTurn g)).inner_map_map f f'
  exact borderedBy_eq_carried (line_jetTurns g hb) (fun i => h1 _) (fun j K =>
    (congrArg (inner ℝ _) (jetValue_jetTurns g K)).trans
      ((congrArg (inner ℝ · _) (h1 _).symm).trans (h2 _ _))) 0

private theorem carriesTerm_add_smul {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {A : Module.End ℝ S} {U : S ≃ₗᵢ[ℝ] S} {b b' c c' : Completion S →L[ℝ] Completion S}
    (h : CarriesTerm A U b b') (h' : CarriesTerm A U c c') (θ : ℝ) :
    CarriesTerm A U (b + θ • (c - b)) (b' + θ • (c' - b')) := fun v => by
  have h1 (x y r : Completion S) : x + θ • (y - x) + r = x + r + θ • (y + r - (x + r)) := by module
  have h2 (b c : Completion S →L[ℝ] Completion S) (v : Completion S) :
      (b + θ • (c - b)) v = b v + θ • (c v - b v) := rfl
  rw [h2, h2, h1, h, h', h1, map_add _ (b v + _), map_smul, map_sub]

/-- Terms which are made complex linear at early times. -/
private theorem halfPath_apply (δ : ℝ) (b : D.ZeroTerm) (t : ℝ) :
    deformedPath hG δ (fun t => Real.smoothTransition (1 - t)) (.const ℝ b) t =
      b + Real.smoothTransition (1 - t) • (deformedTerm hG δ b - b) :=
  deformedPath_apply hG (θ := fun t => Real.smoothTransition (1 - t))
    (Real.smoothTransition.continuous.comp (continuous_const.sub continuous_id)) (fun _ =>
      abs_le.2 ⟨neg_one_lt_zero.le.trans (Real.smoothTransition.nonneg _),
        Real.smoothTransition.le_one _⟩) _ t

private theorem line_halfPath_mem (δ : ℝ) (b : D.ZeroTerm) :
    D.line (deformedPath hG δ (fun t => Real.smoothTransition (1 - t)) (.const ℝ b)) ∈
      D.lines (-1) (by norm_num) b (deformedTerm hG δ b) := by
  refine ⟨_, tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_, rfl⟩
  · filter_upwards [eventually_le_atBot (-1)] with t ht
    refine ((halfPath_apply hG δ b (-1 * t)).trans ?_).symm
    have h : Real.smoothTransition (1 - -1 * t) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    exact (congrArg (fun s : ℝ => b + s • (deformedTerm hG δ b - b)) h).trans
      ((congrArg (b + ·) (zero_smul ℝ _)).trans (add_zero b))
  · filter_upwards [eventually_ge_atTop 0] with t ht
    refine ((halfPath_apply hG δ b (-1 * t)).trans ?_).symm
    have h : Real.smoothTransition (1 - -1 * t) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    exact (congrArg (fun s : ℝ => b + s • (deformedTerm hG δ b - b)) h).trans
      ((congrArg (b + ·) (one_smul ℝ _)).trans (add_sub_cancel b _))

private theorem half_smul (r δ a : ℝ) (φ : D.Slice → ℍ[ℝ]) (F : FunctionBorder D.Slice)
    (x : D.Monopole) (g : D.turns) :
    let half (x : D.Monopole) := D.vortexLine r a (deformedPath hG δ
      (fun t => Real.smoothTransition (1 - t)) (.const ℝ (D.limitTerm x.2.smooth))) (fun _ => φ) F 0
    half (g • x) = carried (D.jetTurns g) (D.lpTurns g) (half x) := by
  have h1 : CarriesTerm D.isParallelSymbol_slicePairSymbol.operator (D.turnSection g)
      (D.limitTerm x.2.smooth) (D.limitTerm (g • x).2.smooth) :=
    carriesTerm_limitTerm g x.2.smooth (g • x).2.smooth
  exact vortexLine_eq_carried g (fun t => by
    rw [halfPath_apply, halfPath_apply]
    exact carriesTerm_add_smul h1 (carriesTerm_deformedTerm hG h1 δ) _) r a _ F

/-- **Gauge transformations** keep the signs of the equations over half a line. -/
theorem sign_half_smul {τ : FieldLabel hG → FieldLabel hG →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hτ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : FieldLabel hG => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
      (range .inr) (fun _ _ => complexSigns (fieldJetsI hG) (fieldLpI hG)) τ) (r δ a : ℝ)
    (φ : D.Slice → ℍ[ℝ]) (F : FunctionBorder D.Slice) (x : D.Monopole) (g : D.turns) :
    let β (x : D.Monopole) := deformedTerm hG δ (D.limitTerm x.2.smooth)
    let half (x : D.Monopole) := D.vortexLine r a (deformedPath hG δ
      (fun t => Real.smoothTransition (1 - t)) (.const ℝ (D.limitTerm x.2.smooth))) (fun _ => φ) F 0
    (half (g • x)).IsInvertible → ∀ hx' : (D.line (.const ℝ (β (g • x)))).IsInvertible,
      ∃ hx : (D.line (.const ℝ (β x))).IsInvertible,
        τ (.inl (g • x)) (.inr ⟨β (g • x), isLinearTerm_deformedTerm hG δ _, hx'⟩) (half (g • x)) =
          τ (.inl x) (.inr ⟨β x, isLinearTerm_deformedTerm hG δ _, hx⟩) (half x) := by
  intro β half
  obtain ⟨y, rfl⟩ : ∃ y, g⁻¹ • y = x := ⟨g • x, inv_smul_smul g x⟩
  rw [smul_inv_smul]
  intro hi hy
  have h1 := carriesTerm_deformedTerm hG
    (carriesTerm_limitTerm g⁻¹ y.2.smooth (g⁻¹ • y).2.smooth) δ
  have hx := isInvertible_line_of_carriesTerm g⁻¹ h1 hy
  have h2 : g⁻¹ • (.inr ⟨β y, isLinearTerm_deformedTerm hG δ _, hy⟩ : FieldLabel hG) =
      .inr ⟨β (g⁻¹ • y), isLinearTerm_deformedTerm hG δ _, hx⟩ :=
    congrArg Sum.inr (Subtype.ext ((FieldTerm.carriesTerm_smul hG g⁻¹ _).eq h1))
  have h3 := hτ.isKept g⁻¹ (.inl y) (.inr ⟨β y, isLinearTerm_deformedTerm hG δ _, hy⟩) (half y)
    (Eq.mpr (congrArg (· ∈ D.lines (-1) (by norm_num) _ _) (corner_borderedBy (D.line _) _ _ _))
      (line_halfPath_mem hG δ _)) hi
  rw [h2] at h3
  exact ⟨hx, ((congrArg _ (half_smul hG r δ a φ F y g⁻¹)).trans (h3.trans (one_mul _))).symm⟩

end FurtherProofs.MonopoleKnot.SliceDatum
