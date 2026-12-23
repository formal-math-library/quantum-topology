/-
The residual gauge group as a lattice action on the slice.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.LatticeAction
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.Invariance.ResidualEquivalence
import Canon.Lemmas.SeibergWitten.Invariance.ResidualMove

/-!
# The action of the residual gauge group

The residual gauge group acts on the slice and on its closure in square mean by affine
isometries.  The pairings with a basis of the harmonic forms are translated by a lattice, the
phases are the constants of the group, and on the slice the orbits are the classes of gauge
equivalence.

## Main results

* `SeibergWitten.exists_harmonicPairing`: the pairings, as coordinates on the closure.
* `SeibergWitten.exists_residualAction`: the action and its properties.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.FrameHodge
open SymmetricFamilyCount
open scoped Manifold ContDiff ENNReal RealInnerProductSpace ComplexConjugate

noncomputable section

namespace SeibergWitten

theorem spinorRightMul_translation (q : ℍ[ℝ]) (a : Fin 3 → ℝ) :
    spinorRightMul q (tripleEquiv (0, a, 0)) = tripleEquiv (0, a, 0) := by
  simp [spinorRightMul_tripleEquiv]

/-- A rotation and a translation of triples, seen by a triple without spinor. -/
theorem inner_translation_rotation {q : ℍ[ℝ]} (hq : normSq q = 1) (a b : Fin 3 → ℝ)
    (y : TripleSpace) :
    ⟪tripleEquiv (0, a, 0), spinorRightMul q y + tripleEquiv (0, b, 0)⟫ =
      ⟪tripleEquiv (0, a, 0), y⟫ + ∑ i, b i * a i := by
  have h1 : ⟪tripleEquiv (0, a, 0), spinorRightMul q y⟫ = ⟪tripleEquiv (0, a, 0), y⟫ := by
    conv_lhs => rw [← spinorRightMul_translation q a]
    rw [inner_spinorRightMul hq]
  rw [inner_add_right, h1, inner_tripleEquiv (fun _ => 0)]
  simp [spinorInner, dotProduct, mul_comm]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [T2Space M] in
/-- **The pairings with harmonic forms**, as coordinates on the closure of the slice. -/
theorem exists_harmonicPairing (he : IsLocalFrameOn I E ∞ e univ) {m : ℕ}
    {h : Fin m → M → Fin 3 → ℝ} (hh : ∀ k, h k ∈ harmonicForms he) :
    ∃ π : sliceTarget he →L[ℝ] (Fin m → ℝ), ∀ y k, π y k = ∫ x,
      ⟪tripleEquiv (0, h k x, 0), (y : Lp TripleSpace 2 (frameVolume e)) x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hc : ∀ k, Continuous fun x => tripleEquiv ((0 : ℍ[ℝ]), h k x, (0 : ℝ)) := fun k =>
    tripleEquiv.continuous.comp (continuous_const.prodMk
      ((contMDiff_and_signature_eq_zero (hh k)).1.continuous.prodMk continuous_const))
  set Z : Fin m → Lp TripleSpace 2 (frameVolume e) := fun k =>
    ((hc k).memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace _)).toLp _
  refine ⟨ContinuousLinearMap.pi fun k => (innerSL ℝ (Z k)).comp (sliceTarget he).subtypeL,
    fun y k => ?_⟩
  change ⟪Z k, y.1⟫ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [((hc k).memLp_of_hasCompactSupport (p := 2) (μ := frameVolume e)
    (HasCompactSupport.of_compactSpace _)).coeFn_toLp] with x hx
  rw [hx]

omit [T2Space M] in
/-- The pairings of a rotated and translated triple field. -/
theorem harmonicPairing_move (he : IsLocalFrameOn I E ∞ e univ) {m : ℕ}
    {h : Fin m → M → Fin 3 → ℝ} (hh : ∀ k, h k ∈ harmonicForms he)
    {π : sliceTarget he →L[ℝ] (Fin m → ℝ)}
    (hπ : ∀ y k, π y k = ∫ x,
      ⟪tripleEquiv (0, h k x, 0), (y : Lp TripleSpace 2 (frameVolume e)) x⟫ ∂frameVolume e)
    {q : M → ℍ[ℝ]} (hq : ∀ x, normSq (q x) = 1) {b : M → Fin 3 → ℝ}
    (hb : b ∈ harmonicForms he) {y y' : sliceTarget he}
    (hy : ⇑(y' : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] fun x =>
      spinorRightMul (q x) ((y : Lp TripleSpace 2 (frameVolume e)) x) +
        tripleEquiv (0, (2 : ℝ) • b x, 0)) (k : Fin m) :
    π y' k = π y k + 2 * ∫ x, ∑ i, b x i * h k x i ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he
  have hhc := (contMDiff_and_signature_eq_zero (hh k)).1.continuous
  have hbc := (contMDiff_and_signature_eq_zero hb).1.continuous
  have hT : Continuous fun x => tripleEquiv ((0 : ℍ[ℝ]), h k x, (0 : ℝ)) :=
    tripleEquiv.continuous.comp (continuous_const.prodMk (hhc.prodMk continuous_const))
  have hint : Integrable (fun x => ⟪tripleEquiv ((0 : ℍ[ℝ]), h k x, (0 : ℝ)),
      (y : Lp TripleSpace 2 (frameVolume e)) x⟫) (frameVolume e) :=
    (L2.integrable_inner (𝕜 := ℝ) ((hT.memLp_of_hasCompactSupport (p := 2)
      (HasCompactSupport.of_compactSpace _)).toLp _) y.1).congr
      ((hT.memLp_of_hasCompactSupport (p := 2) (μ := frameVolume e)
        (HasCompactSupport.of_compactSpace _)).coeFn_toLp.mono fun x hx => by
          show ⟪_, _⟫ = ⟪_, _⟫
          rw [hx])
  have hint' : Integrable (fun x => 2 * ∑ i, b x i * h k x i) (frameVolume e) :=
    (continuous_const.mul (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hbc).mul
      ((continuous_apply i).comp hhc))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [hπ, hπ, ← integral_const_mul, ← integral_add hint hint']
  refine integral_congr_ae ?_
  filter_upwards [hy] with x hx
  rw [hx, inner_translation_rotation (hq x), Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

section Laws

variable (he : IsLocalFrameOn I E ∞ e univ) {n : M → Fin 3 → ℝ} (hn1 : ∀ x, ∑ j, n x j ^ 2 = 1)
  {R : residualGauge he → sliceTarget he → sliceTarget he}
  (hR : ∀ g y, ⇑(R g y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] fun x =>
    spinorRightMul (gaugeQuaternion (n x) ((g : M → Circle) x : ℂ))
        ((y : Lp TripleSpace 2 (frameVolume e)) x) +
      tripleEquiv (0, (2 : ℝ) • gaugeForm e (fun z => ((g : M → Circle) z : ℂ)) x, 0))

include hn1 hR

omit [T2Space M] [CompactSpace M] in
/-- The moves form an action. -/
theorem residualMove_laws :
    (∀ y, R 1 y = y) ∧ ∀ g g' y, R (g * g') y = R g (R g' y) := by
  refine ⟨fun y => Subtype.ext (Lp.ext ?_), fun g g' y => Subtype.ext (Lp.ext ?_)⟩
  · filter_upwards [hR 1 y] with x hx
    rw [hx]
    simp [gaugeQuaternion_one, spinorRightMul_one, gaugeForm_one]
  · filter_upwards [hR (g * g') y, hR g (R g' y), hR g' y] with x h1 h2 h3
    rw [h1, h2, h3]
    simp only [Subgroup.coe_mul, Pi.mul_apply, Circle.coe_mul, map_add,
      spinorRightMul_spinorRightMul, spinorRightMul_translation, gaugeQuaternion_mul (hn1 x), add_assoc]
    rw [gaugeForm_mul (g.2.1.mdifferentiable (by simp)) (g'.2.1.mdifferentiable (by simp))
      (fun _ => Circle.norm_coe _) (fun _ => Circle.norm_coe _), ← map_add]
    simp [smul_add, add_comm]

omit [T2Space M] [CompactSpace M] in
/-- The constants act as the phases, and nothing else keeps the pairings. -/
theorem residualMove_phases [ConnectedSpace M] {m : ℕ} {h : Fin m → M → Fin 3 → ℝ}
    (hexp : ∀ b ∈ harmonicForms he,
      b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k)
    {J : sliceTarget he →L[ℝ] sliceTarget he}
    (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] fun x =>
      phaseAt (n x) ((y : Lp TripleSpace 2 (frameVolume e)) x)) :
    (∀ θ, ∃ g, ∀ y, R g y = phaseRot J θ y) ∧
      ∀ g : residualGauge he, residualShift e h (fun x => ((g : M → Circle) x : ℂ)) = 0 →
        ∃ θ, ∀ y, R g y = phaseRot J θ y := by
  have key : ∀ (g : residualGauge he) (θ : ℝ), (∀ x, (g : M → Circle) x = Circle.exp (-θ)) →
      ∀ y, R g y = phaseRot J θ y := fun g θ hg y => by
    refine Subtype.ext (Lp.ext ?_)
    rw [phaseRot_apply, Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_smul]
    filter_upwards [hR g y, hJ y, hJ (J y),
      Lp.coeFn_add (y.1 + Real.sin θ • (J y).1) ((1 - Real.cos θ) • (J (J y)).1),
      Lp.coeFn_add y.1 (Real.sin θ • (J y).1), Lp.coeFn_smul (Real.sin θ) (J y).1,
      Lp.coeFn_smul (1 - Real.cos θ) (J (J y)).1] with x h1 h2 h3 h4 h5 h6 h7
    have hc : gaugeForm e (fun z => ((g : M → Circle) z : ℂ)) x = 0 := by
      funext i
      simp [gaugeForm, hg, Manifold.frameDeriv_fun_const]
    rw [h1, h4, Pi.add_apply, h5, Pi.add_apply, h6, h7, Pi.smul_apply, Pi.smul_apply, h3, h2,
      hc, smul_zero, hg x, phaseRot_phaseAt (hn1 x)]
    simp [tripleEquiv]
  refine ⟨fun θ => ⟨⟨_, const_mem_residualGauge he (Circle.exp (-θ))⟩, key _ θ fun _ => rfl⟩,
    fun g h0 => ?_⟩
  obtain ⟨θ, hθ⟩ := exists_eq_exp_of_residualShift_eq_zero hexp h0
  exact ⟨-θ, key g (-θ) fun x => by rw [neg_neg, hθ x]⟩

omit [T2Space M] [CompactSpace M] hn1 in
/-- The direction of the phases is carried by the linear parts. -/
theorem residualMove_skew {J : sliceTarget he →L[ℝ] sliceTarget he}
    (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] fun x =>
      phaseAt (n x) ((y : Lp TripleSpace 2 (frameVolume e)) x))
    {U : residualGauge he → sliceTarget he → sliceTarget he}
    (hU : ∀ g y, ⇑(U g y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] fun x =>
      spinorRightMul (gaugeQuaternion (n x) ((g : M → Circle) x : ℂ))
        ((y : Lp TripleSpace 2 (frameVolume e)) x))
    (g : residualGauge he) (y : sliceTarget he) : J (R g y) = U g (J y) := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [hJ (R g y), hR g y, hU g (J y), hJ y] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, phaseAt_spinorRightMul_add]

end Laws

/-- A family of moves with these values is the gauge action, and its orbits are the classes of
gauge equivalence. -/
theorem gaugeImage_and_orbits_of_value (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {S : residualGauge he → coclosedSlice he → coclosedSlice he}
    (hS : ∀ g f, ∀ᵐ x ∂frameVolume e, ((S g f).1.1 x).1 =
      (spinorSMul (direction he u x) (conj ((g : M → Circle) x : ℂ)) (f.1.1 x).1.1,
        (f.1.1 x).1.2 + (2 : ℝ) • gaugeForm e (fun y => ((g : M → Circle) y : ℂ)) x)) :
    (∀ (g : residualGauge he) (f : coclosedSlice he),
        IsGaugeImage he u (fun x => ((g : M → Circle) x : ℂ)) f.1 (S g f).1) ∧
      ∀ f f' : coclosedSlice he,
        GaugeEquivalent he u f.1 f'.1 ↔ ∃ g : residualGauge he, S g f = f' := by
  refine ⟨fun g f => ⟨fun i => frameDeriv e i fun y => ((g : M → Circle) y : ℂ),
    fun i => isWeakFrameDeriv_frameDeriv he i (g.2.1.of_le (by simp)), ?_⟩, fun f f' => ?_⟩
  · filter_upwards [hS g f] with x hx
    rw [hx, Complex.inv_eq_conj (Circle.norm_coe _)]
    exact ⟨rfl, fun i => rfl⟩
  · rw [gaugeEquivalent_iff_exists_residualGauge hE hu f f']
    refine exists_congr fun g => ⟨fun hg => sliceValue_injective he ?_, fun hg => hg ▸ hS g f⟩
    filter_upwards [hg, hS g f] with x h1 h2
    exact h2.trans h1.symm

/-- The hypotheses of a lattice action for given moves. -/
theorem isLatticeAction_of_move [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    {n : M → Fin 3 → ℝ} (hn1 : ∀ x, ∑ j, n x j ^ 2 = 1)
    {m : ℕ} {h : Fin m → M → Fin 3 → ℝ} (hh : ∀ k, h k ∈ harmonicForms he)
    (horth : ∀ k l, ∫ x, ∑ i, h k x i * h l x i ∂frameVolume e = if k = l then (1 : ℝ) else 0)
    (hexp : ∀ b ∈ harmonicForms he,
      b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k)
    [MulAction (residualGauge he) (coclosedSlice he)]
    [MulAction (residualGauge he) (sliceTarget he)]
    {J : sliceTarget he →L[ℝ] sliceTarget he} (hskew : ∀ y y', ⟪J y, y'⟫ = -⟪y, J y'⟫)
    (hcube : ∀ y, J (J (J y)) = -J y)
    (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] fun x =>
      phaseAt (n x) ((y : Lp TripleSpace 2 (frameVolume e)) x))
    {π : sliceTarget he →L[ℝ] (Fin m → ℝ)}
    (hπ : ∀ y k, π y k = ∫ x,
      ⟪tripleEquiv (0, h k x, 0), (y : Lp TripleSpace 2 (frameVolume e)) x⟫ ∂frameVolume e)
    {U : residualGauge he → sliceTarget he ≃ₗᵢ[ℝ] sliceTarget he}
    (hincl : ∀ (g : residualGauge he) (f : coclosedSlice he),
      sliceIncl he (g • f) = g • sliceIncl he f)
    (hd : ∀ (g : residualGauge he) (y : sliceTarget he), HasFDerivAt (g • ·)
      ((U g).toContinuousLinearEquiv : sliceTarget he →L[ℝ] sliceTarget he) y)
    (hy : ∀ (g : residualGauge he) (y : sliceTarget he),
      ⇑(g • y : sliceTarget he).1 =ᵐ[frameVolume e] fun x =>
        spinorRightMul (gaugeQuaternion (n x) ((g : M → Circle) x : ℂ))
            ((y : Lp TripleSpace 2 (frameVolume e)) x) +
          tripleEquiv (0, (2 : ℝ) • gaugeForm e (fun z => ((g : M → Circle) z : ℂ)) x, 0)) :
    IsLatticeAction (sliceIncl he) J U π
      (fun g => residualShift e h fun x => ((g : M → Circle) x : ℂ)) :=
  ⟨hskew, hcube, hd, hincl, fun g y => funext fun k => harmonicPairing_move he hh hπ
      (fun x => normSq_gaugeQuaternion (hn1 x) (Circle.norm_coe _)) g.2.2 (hy g y) k,
    fun r => finite_range_residualShift_inter_closedBall hexp hh horth r,
    (residualMove_phases he hn1 hy hexp hJ).1, (residualMove_phases he hn1 hy hexp hJ).2⟩

/-- The moves of all elements, on the slice and on its closure. -/
theorem exists_residualMoves (he : IsLocalFrameOn I E ∞ e univ) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, ∑ j, n x j ^ 2 = 1) :
    ∃ (R : residualGauge he → sliceTarget he → sliceTarget he)
      (S : residualGauge he → coclosedSlice he → coclosedSlice he)
      (U : residualGauge he → sliceTarget he ≃ₗᵢ[ℝ] sliceTarget he)
      (A : residualGauge he → coclosedSlice he ≃L[ℝ] coclosedSlice he),
      (∀ g f, sliceIncl he (S g f) = R g (sliceIncl he f)) ∧
      (∀ g y, HasFDerivAt (R g)
        ((U g).toContinuousLinearEquiv : sliceTarget he →L[ℝ] sliceTarget he) y) ∧
      (∀ g f, HasFDerivAt (S g) (A g : coclosedSlice he →L[ℝ] coclosedSlice he) f) ∧
      (∀ g f, sliceIncl he (A g f) = U g (sliceIncl he f)) ∧
      (∀ g y, ⇑(U g y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] fun x =>
        spinorRightMul (gaugeQuaternion (n x) ((g : M → Circle) x : ℂ))
          ((y : Lp TripleSpace 2 (frameVolume e)) x)) ∧
      (∀ g y, ⇑(R g y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] fun x =>
        spinorRightMul (gaugeQuaternion (n x) ((g : M → Circle) x : ℂ))
            ((y : Lp TripleSpace 2 (frameVolume e)) x) +
          tripleEquiv (0, (2 : ℝ) • gaugeForm e (fun z => ((g : M → Circle) z : ℂ)) x, 0)) ∧
      ∀ g f, ∀ᵐ x ∂frameVolume e, ((S g f).1.1 x).1 =
        (spinorSMul (n x) (conj ((g : M → Circle) x : ℂ)) (f.1.1 x).1.1,
          (f.1.1 x).1.2 + (2 : ℝ) • gaugeForm e (fun y => ((g : M → Circle) y : ℂ)) x) := by
  choose A U b hAU hf hU hy using fun g : residualGauge he =>
    exists_residualMove he hn hn1 g.2.1 (fun x => Circle.norm_coe _) g.2.2
  refine ⟨fun g y => U g y + sliceIncl he (b g), fun g f => A g f + b g, U, A,
    fun g f => ((sliceIncl he).map_add (A g f) (b g)).trans
      (congrArg (· + sliceIncl he (b g)) (hAU g f)),
    fun g y => ((U g).toContinuousLinearEquiv.hasFDerivAt (x := y)).add_const (sliceIncl he (b g)),
    fun g f => ((A g).hasFDerivAt (x := f)).add_const (b g), hAU, hU, hy, hf⟩

/-- **The action of the residual gauge group**: a lattice action for the phases `J`, lifted to
the slice, whose orbits there are the classes of gauge equivalence. -/
theorem exists_residualAction [ConnectedSpace M] (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {m : ℕ} {h : Fin m → M → Fin 3 → ℝ} (hh : ∀ k, h k ∈ harmonicForms he)
    (horth : ∀ k l, ∫ x, ∑ i, h k x i * h l x i ∂frameVolume e = if k = l then (1 : ℝ) else 0)
    (hexp : ∀ b ∈ harmonicForms he,
      b = ∑ k, (∫ x, ∑ i, b x i * h k x i ∂frameVolume e) • h k)
    {J : sliceTarget he →L[ℝ] sliceTarget he} (hskew : ∀ y y', ⟪J y, y'⟫ = -⟪y, J y'⟫)
    (hcube : ∀ y, J (J (J y)) = -J y)
    (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] fun x =>
      phaseAt (direction he u x) ((y : Lp TripleSpace 2 (frameVolume e)) x)) :
    ∃ (_ : MulAction (residualGauge he) (coclosedSlice he))
      (_ : MulAction (residualGauge he) (sliceTarget he))
      (U : residualGauge he → sliceTarget he ≃ₗᵢ[ℝ] sliceTarget he)
      (A : residualGauge he → coclosedSlice he ≃L[ℝ] coclosedSlice he)
      (π : sliceTarget he →L[ℝ] (Fin m → ℝ)),
      IsLatticeAction (sliceIncl he) J U π
          (fun g => residualShift e h fun x => ((g : M → Circle) x : ℂ)) ∧
        (∀ g f, HasFDerivAt (g • ·) (A g : coclosedSlice he →L[ℝ] coclosedSlice he) f) ∧
        (∀ g f, sliceIncl he (A g f) = U g (sliceIncl he f)) ∧
        (∀ g f, J (sliceIncl he (g • f)) = U g (J (sliceIncl he f))) ∧
        (∀ g y, ⇑(U g y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] fun x =>
          spinorRightMul (gaugeQuaternion (direction he u x) ((g : M → Circle) x : ℂ))
            ((y : Lp TripleSpace 2 (frameVolume e)) x)) ∧
        (∀ (g : residualGauge he) (f : coclosedSlice he),
          IsGaugeImage he u (fun x => ((g : M → Circle) x : ℂ)) f.1 (g • f).1) ∧
        (∀ f f' : coclosedSlice he,
          GaugeEquivalent he u f.1 f'.1 ↔ ∃ g : residualGauge he, g • f = f') ∧
        ∀ y k, π y k = ∫ x,
          ⟪tripleEquiv (0, h k x, 0), (y : Lp TripleSpace 2 (frameVolume e)) x⟫
            ∂frameVolume e := by
  have hn1 : ∀ x, ∑ j, direction he u x j ^ 2 = 1 := fun x =>
    (Fin.sum_univ_three fun j => direction he u x j ^ 2).trans
      (direction_sq_add_sq_add_sq he u (hu.2 x))
  obtain ⟨R, S, U, A, hRS, hdU, hdA, hAU, hU, hy, hS⟩ :=
    exists_residualMoves he (contMDiff_direction he u hu.1 hu.2) hn1
  have hlaw := residualMove_laws (R := R) he hn1 hy
  let actH : MulAction (residualGauge he) (sliceTarget he) :=
    { smul := R, one_smul := hlaw.1, mul_smul := hlaw.2 }
  let actD : MulAction (residualGauge he) (coclosedSlice he) :=
    { smul := S
      one_smul := fun f => injective_sliceIncl he ((hRS 1 f).trans (hlaw.1 _))
      mul_smul := fun g g' f => injective_sliceIncl he ((hRS _ f).trans ((hlaw.2 g g' _).trans
        ((congrArg (R g) (hRS g' f).symm).trans (hRS g _).symm))) }
  obtain ⟨π, hπ⟩ := exists_harmonicPairing he hh
  have hval := gaugeImage_and_orbits_of_value (S := S) hE he hu hS
  exact ⟨actD, actH, U, A, π, isLatticeAction_of_move he hn1 hh horth hexp hskew hcube hJ hπ hRS
      hdU hy, hdA, hAU,
    fun g f => (congrArg J (hRS g f)).trans (residualMove_skew (R := R) he hy hJ hU g _),
    hU, hval.1, hval.2, hπ⟩

end SeibergWitten
