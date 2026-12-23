/-
The sign of the linearised equations near an exact solution.
-/
import Canon.Lemmas.MonopoleFloer.Signs.MovingTerms
import Canon.Lemmas.MonopoleFloer.Signs.TurnedPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockForms
import Canon.Lemmas.SeibergWitten.VortexSurface.LineClock
import Canon.Lemmas.SeibergWitten.VortexSurface.NearPhases
import Canon.Lemmas.SeibergWitten.VortexSurface.NearSolutions
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivatives

/-!
# Signs near an exact solution

An exact solution of the monopole equations on a cylinder is isolated for given means of the
curvature.  We add small further terms to the equations.  At a solution near the exact one the
linearised equations are invertible, and their sign is that of the exact solution, times the signs
of the two ends.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.eventually_exists_hasEndSign`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set UniformSpace
open SeibergWitten SeibergWitten.VortexSurface
open Real
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace Topology Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

/-- Gauge transformations carry the parts of order zero along. -/
private theorem IsPairTerm.turnTerm {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) {x : MonopoleFloer.Field D.Slice} {β : D.ZeroTerm}
    (h : D.IsPairTerm q x β) (g : D.turns) :
    D.IsPairTerm q (gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) x)
      (SliceDatum.turnTerm g β) := by
  have hx := h.2.1
  have hgx := isSmoothField_gaugeField (SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field
    D.contMDiff_field D.field_ne_zero) (coe_mem_gaugeGroup g) hx
  obtain rfl : β = (D.perturb hq).limitTerm hx :=
    h.eq (isPairTerm_limitTerm (D := D.perturb hq) hx) fun _ _ => rfl
  rw [(carriesTerm_turnTerm g _).eq (carriesTerm_limitTerm (N := D.perturb hq) g hx hgx)]
  exact isPairTerm_limitTerm (D := D.perturb hq) hgx

section Terms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Q : TameFamily D.isLocalFrameOn D.field E)

/-- One-forms do not change the parts of order zero. -/
private theorem IsPairTerm.of_add {ε : E} {w : MonopoleFloer.Field D.Slice}
    (hw : IsSmoothMap fun _ => w) {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : ∀ x, q x = w + Q.map ε x) {x : MonopoleFloer.Field D.Slice} {β : D.ZeroTerm}
    (h : D.IsPairTerm q x β) : D.IsPairTerm (Q.map ε) x β := by
  refine h.congr (Q.isTame ε).smooth fun v hv => ?_
  rw [funext hq]
  have h1 := fieldDerivative_fun_add hw (Q.isTame ε).smooth h.2.1 hv
  exact h1.trans ((congrArg (· + _) (fieldDerivative_const_succ _ _ _)).trans (zero_add _))

/-- The parameter of the further terms at the time `t`. -/
private def parameterAt (S : ℝ) (ε : E × E) (t : ℝ) : E :=
  smoothTransition (-t - S) • ε.1 + smoothTransition (t - S) • ε.2

private theorem norm_parameterAt_le (S : ℝ) (ε : E × E) (t : ℝ) :
    ‖parameterAt S ε t‖ ≤ 2 * ‖ε‖ := by
  have h1 (s : ℝ) (v : E) : ‖smoothTransition s • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (smoothTransition.nonneg s)]
    exact mul_le_of_le_one_left (norm_nonneg v) (smoothTransition.le_one s)
  rw [two_mul]
  exact norm_add_le_of_le ((h1 _ _).trans (norm_fst_le ε)) ((h1 _ _).trans (norm_snd_le ε))

private theorem continuous_parameterAt (S : ℝ) (ε : E × E) : Continuous (parameterAt S ε) := by
  have h1 := smoothTransition.continuous
  unfold parameterAt
  fun_prop

private theorem tendsto_parameterAt (S : ℝ) (ε : E × E) :
    Tendsto (parameterAt S ε) atBot (𝓝 ε.1) ∧ Tendsto (parameterAt S ε) atTop (𝓝 ε.2) := by
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_le_atBot (min (-S - 1) S)] with t ht
    rw [parameterAt, smoothTransition.one_of_one_le (by linarith [min_le_left (-S - 1) S]),
      smoothTransition.zero_of_nonpos (by linarith [min_le_right (-S - 1) S]), one_smul, zero_smul,
      add_zero]
  · filter_upwards [eventually_ge_atTop (max (S + 1) (-S))] with t ht
    rw [parameterAt, smoothTransition.zero_of_nonpos (by linarith [le_max_right (S + 1) (-S)]),
      smoothTransition.one_of_one_le (by linarith [le_max_left (S + 1) (-S)]), one_smul, zero_smul,
      zero_add]

private theorem isSmoothFamily_fieldDerivative_map (S : ℝ) (ε : E × E)
    {z κ : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) (hκ : IsSmoothFamily κ) :
    IsSmoothFamily fun t => fieldDerivative (Q.map (parameterAt S ε t)) ![κ t] (z t) := by
  have h1 (e : E) : IsSmoothFamily fun t => fieldDerivative (Q.map e) ![κ t] (z t) := by
    have h2 := isSmoothFamily_fieldDerivative (Q.isTame e).smooth (h := ![κ]) (fun i => by simpa) hz
    have h3 (t : ℝ) : (fun i => ![κ] i t) = ![κ t] := funext fun i => by simp
    simpa only [h3] using h2
  have hf : ContDiff ℝ ∞ fun t => smoothTransition (-t - S) :=
    smoothTransition.contDiff.comp (by fun_prop)
  have hg : ContDiff ℝ ∞ fun t => smoothTransition (t - S) :=
    smoothTransition.contDiff.comp (by fun_prop)
  refine (congrArg IsSmoothFamily (funext fun t => ?_)).mpr
    (isSmoothFamily_add (isSmoothFamily_smul (h1 ε.1) hf) (isSmoothFamily_smul (h1 ε.2) hg))
  rw [parameterAt, map_add, fieldDerivative_add (Q.isTame _).smooth (Q.isTame _).smooth
    (isSmoothField_slice hz t) (isSmoothField_slice hκ t), map_smul, map_smul,
    MonopoleFloer.fieldDerivative_smul, MonopoleFloer.fieldDerivative_smul]

/-- **The linearised equations with small further terms** along a path with limits, as operators
over the cylinder. -/
private theorem exists_line_eq [CompleteSpace E] (S : ℝ) (ε : E × E)
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsSmoothFamily z) (hx : TendsToField D.frame atBot z x)
    (hy : TendsToField D.frame atTop z y) {βx βy : D.ZeroTerm} (hβx : D.IsPairTerm (Q.map ε.1) x βx)
    (hβy : D.IsPairTerm (Q.map ε.2) y βy) : ∃ B : ℝ →ᵇ D.ZeroTerm,
      Tendsto B atBot (𝓝 βx) ∧ Tendsto B atTop (𝓝 βy) ∧
      (∀ t, D.IsPairTerm (Q.map (parameterAt S ε t)) (z t) (B t)) ∧
      ∀ {Φ : Type} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem D.spinc.theory Unit Φ}
        {v : ℝ → MonopoleFloer.Field D.Slice}, P.metric () = 1 → (∀ u, D.spinc.theory.IsField u →
          P.term () u = D.pathEquiv (0, fun t => v t + Q.map (parameterAt S ε t)
            ((D.pathEquiv.symm u).2 t))) →
        ∀ {L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × Φ},
          P.IsLinearization ((), D.pathEquiv (0, z)) L →
            .fst ℝ _ Φ ∘L L ∘L .inr ℝ Unit _ = D.line B := by
  have he := D.isLocalFrameOn
  have hs := isSmoothField_slice hz
  obtain ⟨h0, h1⟩ := tendsto_parameterAt S ε
  obtain ⟨B, hB⟩ := exists_forall_isPairTerm Q (continuous_parameterAt S ε) h0 h1 hz hx hy
  refine ⟨B, tendsto_of_isPairTerm_map Q h0 ((tendsToField_iff he hs hβx.2.1).1 hx 2) hB hβx,
    tendsto_of_isPairTerm_map Q h1 ((tendsToField_iff he hs hβy.2.1).1 hy 2) hB hβy, hB,
    fun {Φ _ _ P v} hP hPv {L} hL => ContinuousLinearMap.ext fun J => ?_⟩
  exact fst_linearization_eq_line (fun t => (Q.isTame _).smooth) hB hP hPv
    (D.isField_pathEquiv hz hx hy)
    (fun κ hκ => isSmoothFamily_fieldDerivative_map Q S ε hz hκ) hL J

/-- Slow gauge transformations carry the parts of order zero along a nearby path near those along
the path `z`. -/
private theorem exists_forall_norm_turnTerm_sub_le [CompleteSpace E]
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsSmoothFamily z) (hx : TendsToField D.frame atBot z x)
    (hy : TendsToField D.frame atTop z y) {δ : ℝ} (hδ : 0 < δ) : ∃ r > 0,
    ∀ {x' y' : MonopoleFloer.Field D.Slice} {z' : ℝ → MonopoleFloer.Field D.Slice},
      TendsToField D.frame atBot z' x' →
      TendsToField D.frame atTop z' y' →
      IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) z' z → (∀ t, ∃ g ∈ gaugeGroup D.Slice,
        fieldNorm D.frame 2 (gaugeField D.isLocalFrameOn D.field g (z' t) - z t) ≤ r) →
      ∃ (g : D.turns) (γ : D.Phase), ∀ t, (∀ p, |deriv (fun s => γ.toFun s p) t| ≤ δ) ∧
        ∀ {e : E} {β β' : D.ZeroTerm}, ‖e‖ ≤ r → D.IsPairTerm (Q.map e) (z' t) β →
          D.IsPairTerm (Q.map 0) (z t) β' → ‖turnTerm (γ.turn t) (turnTerm g β) - β'‖ ≤ δ := by
  obtain ⟨C, hC, h1⟩ := D.exists_norm_isPairTerm_sub_le
  obtain ⟨K, hK, h2⟩ := D.exists_phase_of_isNearWithin
  have hδC : 0 < δ / (C + 1) := by positivity
  obtain ⟨r₂, hr₂, h3⟩ := Q.exists_forall_fieldNorm_fieldDerivative_le hz hx hy hδC
  obtain ⟨r, hr, hrδ, hrC, hr2⟩ : ∃ r > 0, K * r ≤ δ ∧ K * r ≤ δ / (C + 1) ∧ r ≤ r₂ := by
    have h4 : K * min (min δ (δ / (C + 1)) / K) r₂ ≤ min δ (δ / (C + 1)) :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le).trans_eq (mul_div_cancel₀ _ hK.ne')
    exact ⟨min (min δ (δ / (C + 1)) / K) r₂, by positivity, h4.trans (min_le_left _ _),
      h4.trans (min_le_right _ _), min_le_right _ _⟩
  refine ⟨r, hr, fun {x' y' z'} hx' hy' h4 h5 => ?_⟩
  obtain ⟨g, γ, h6⟩ := h2 hx hy hx' hy' hr h4
  refine ⟨g, γ, fun t => ⟨fun p => (h6 t p).1.trans hrδ, fun {e β β'} he hβ hβ' => ?_⟩⟩
  have h7 := (hβ.turnTerm (Q.isTame e) g).turnTerm (Q.isTame e) (γ.turn t)
  have hu0 := D.field_ne_zero
  have h8 : gaugeField D.isLocalFrameOn D.field (fun y => ((γ.turn t).1 y : ℂ))
      (gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z' t)) =
        gaugeField D.isLocalFrameOn D.field (fun y => ((γ.turn t * g).1 y : ℂ)) (z' t) :=
    (gaugeField_gaugeField hu0 (coe_mem_gaugeGroup _) (coe_mem_gaugeGroup _) _).trans
      (congrArg (gaugeField _ _ · _) (funext fun y =>
        (mul_comm _ _).trans (Circle.coe_mul _ _).symm))
  rw [h8] at h7
  refine (h1 h7 hβ' hδC.le (fun p => ?_) fun v hv => ?_).trans ?_
  · exact ⟨(h6 t p).2.1.trans hrC, (h6 t p).2.2.trans hrC⟩
  · obtain ⟨k, hk, h9⟩ := h5 t
    have hG := coe_mem_gaugeGroup (γ.turn t * g)
    have h10 := (gaugeField_gaugeField (he := D.isLocalFrameOn) hu0 hk (inv_mem_gaugeGroup hG)
      _).symm.trans (congrArg _ (gaugeField_inv_gaugeField hu0 hG (z' t)))
    have h11 : fieldDerivative (0 : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) ![v]
      (z t) = 0 := fieldDerivative_const_succ _ _ _
    rw [map_zero, h11, sub_zero]
    exact h3 e (he.trans hr2) t _ h7.2.1 ⟨_, mul_mem_gaugeGroup (inv_mem_gaugeGroup hG) hk,
      (h10 ▸ h9).trans hr2⟩ v hv
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

/-- **Signs of the operators along paths near the path `z`.** -/
private theorem exists_forall_hasEndSign_of_isNearWithin [CompleteSpace E]
    {ρ : D.Limit → D.Limit →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hρ : D.IsLimitLine ρ) {σ : D.LimitPath → ℤ} (hσ : IsPathSign ρ σ)
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsSmoothFamily z) (hx : TendsToField D.frame atBot z x)
    (hy : TendsToField D.frame atTop z y) {T₀ T₁ : D.PlacedTerm} {B : ℝ →ᵇ D.ZeroTerm}
    (h₀ : Tendsto B atBot (𝓝 T₀.1.2)) (h₁ : Tendsto B atTop (𝓝 T₁.1.2))
    (hB : ∀ t, D.IsPairTerm (Q.map 0) (z t) (B t)) {k : ℕ}
    {ℓ : D.spinc.pairs.jets →L[ℝ] Fin k → ℝ} (hℓ : ∀ g J, ℓ (turnJets D.spinc g J) = ℓ J)
    (hi : (withForms (D.line B) ℓ).IsInvertible) {r : ℝ} (hr : 0 < r) : ∃ δ > 0,
    ∀ {c c' : D.Change} (hc : c.datum.HasRegularLines) (hc' : c'.datum.HasRegularLines)
      {x' : c.datum.Monopole} {y' : c'.datum.Monopole} {z' : ℝ → MonopoleFloer.Field D.Slice}
      {e : ℝ → E} {a : ℝ →ᵇ D.ZeroTerm}, TendsToField D.frame atBot z' x'.1 →
      TendsToField D.frame atTop z' y'.1 →
      IsNearWithin D.isLocalFrameOn D.field (fun _ _ => δ) z' z → (∀ t, ∃ g ∈ gaugeGroup D.Slice,
        fieldNorm D.frame 2 (gaugeField D.isLocalFrameOn D.field g (z' t) - z t) ≤ δ) →
      (∀ t, ‖e t‖ ≤ δ) → (∀ t, D.IsPairTerm (Q.map (e t)) (z' t) (a t)) →
      Tendsto a atBot (𝓝 (c.toLimit hc (.inl x')).term) →
      Tendsto a atTop (𝓝 (c'.toLimit hc' (.inl y')).term) →
      (withForms (D.line a) ℓ).IsInvertible ∧ ∃ E₀ E₁,
        c.HasEndSign hc σ (fun _ => 1) r (.inl T₀) x'.toClass E₀ ∧
        c'.HasEndSign hc' σ (fun _ => 1) r (.inl T₁) y'.toClass E₁ ∧
        ρ (c'.toLimit hc' (.inl y')) (c.toLimit hc (.inl x')) (withForms (D.line a) ℓ) =
          E₀ * E₁ * ρ (.inl T₁) (.inl T₀) (withForms (D.line B) ℓ) := by
  obtain ⟨δ, hδ, h2⟩ := hρ.exists_forall_hasEndSign hσ h₁ h₀ hℓ hi hr
  obtain ⟨r₁, hr₁, h3⟩ := exists_forall_norm_turnTerm_sub_le Q hz hx hy hδ
  refine ⟨r₁, hr₁, fun {c c'} hc hc' {x' y' z' e a} hx' hy' h4 h5 he ha ha₀ ha₁ => ?_⟩
  obtain ⟨g, γ, h6⟩ := h3 hx' hy' h4 h5
  exact h2 hc hc' ha₀ ha₁ g γ fun t => ⟨(h6 t).1, (h6 t).2 (he t) (ha t) (hB t)⟩

end Terms


namespace IsRigidLine

variable {m : ℕ} {b : Fin m → ℝ → ℝ} {η : Fin m → D.Slice → Fin 3 → ℝ}
  {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
  {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ}

section Lines

variable (h : D.IsRigidLine w S b η x y z) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (Q : TameFamily D.isLocalFrameOn D.field E)
include h

/-- The linearised equations at the exact solution, as an operator over the cylinder. -/
private theorem exists_line_eq_of_isLimitAt {d₀ : D.Slice → Fin 3 → ℝ}
    (hD : D.perturbation = fun _ => (d₀, 0)) {s₀ s₁ : D.Limit} (h₀ : D.IsLimitAt (w (-S)) x s₀)
    (h₁ : D.IsLimitAt (w S) y s₁) : ∃ (T₀ T₁ : D.PlacedTerm) (B : ℝ →ᵇ D.ZeroTerm), s₀ = .inl T₀ ∧
      s₁ = .inl T₁ ∧ Tendsto B atBot (𝓝 T₀.1.2) ∧ Tendsto B atTop (𝓝 T₁.1.2) ∧
      (∀ t, D.IsPairTerm (Q.map 0) (z t) (B t)) ∧
      ∀ {Φ : Type} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
        {c : Unit → (ℝ × D.Slice → PairSpace) → Φ}
        {L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × Φ},
        ((D.family Unit).problem c).IsLinearization ((), D.pathEquiv (0, z)) L →
          .fst ℝ _ Φ ∘L L ∘L .inr ℝ Unit _ = D.line B := by
  obtain ⟨ht₀, hx₀, T₀, hT₀, rfl⟩ := h₀
  obtain ⟨ht₁, hy₀, T₁, hT₁, rfl⟩ := h₁
  have hq₀ {q : MonopoleFloer.Field D.Slice} (x : MonopoleFloer.Field D.Slice) :
      q = q + Q.map 0 x := by
    rw [map_zero]
    exact (add_zero q).symm
  obtain ⟨B, hB₀, hB₁, hB, hBL⟩ := exists_line_eq Q S 0
    h.isMovingLine.smooth h.isMovingLine.tendsto_atBot h.tendsto_atTop (βx := T₀.1.2) (βy := T₁.1.2)
    (.of_add Q ht₀.smooth hq₀ (hT₀ ▸ isPairTerm_limitTerm (D := D.perturb ht₀) hx₀))
    (.of_add Q ht₁.smooth hq₀ (hT₁ ▸ isPairTerm_limitTerm (D := D.perturb ht₁) hy₀))
  have h1 (t : ℝ) : parameterAt S (0 : E × E) t = 0 := by simp [parameterAt]
  simp only [h1] at hB hBL
  refine ⟨T₀, T₁, B, rfl, rfl, hB₀, hB₁, hB, fun {Φ _ _ c L} hL =>
    hBL rfl (v := fun _ => (d₀, 0)) (fun u _ => ?_) hL⟩
  refine (D.family_term () u).trans (congrArg D.pathEquiv (Prod.ext rfl (funext fun t => ?_)))
  exact (congrFun hD _).trans (hq₀ _)

variable {Q} in
/-- The linearised equations at a solution with further terms, as an operator over the cylinder. -/
private theorem exists_line_eq_of_isPerturbedLine {ε : E × E} {θ : ℝ → D.Slice → Fin 3 → ℝ}
    {c c' : D.Change} (hc : ∀ x, c.perturbation x = (w (-S), 0) + Q.map ε.1 x)
    (hc' : ∀ x, c'.perturbation x = (w S, 0) + Q.map ε.2 x) (hr : c.datum.HasRegularLines)
    (hr' : c'.datum.HasRegularLines) {x' : c.datum.Monopole} {y' : c'.datum.Monopole}
    {z' : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsPerturbedLine D.isLocalFrameOn D.field (smallChange Q w θ S ε) x'.1 y'.1 z')
    (hy : TendsToField D.frame atTop z' y'.1) {F : Problem D.spinc.theory Unit (Fin m → ℝ)}
    (hF : F.metric () = 1)
    (hF' : ∀ v, D.spinc.theory.IsField v → F.term () v = D.pathEquiv (0, fun t =>
      smallChange Q w θ S ε t ((D.pathEquiv.symm v).2 t))) : ∃ a : ℝ →ᵇ D.ZeroTerm,
      Tendsto a atBot (𝓝 (c.toLimit hr (.inl x')).term) ∧
      Tendsto a atTop (𝓝 (c'.toLimit hr' (.inl y')).term) ∧
      (∀ t, D.IsPairTerm (Q.map (parameterAt S ε t)) (z' t) (a t)) ∧
      ∀ {L : Unit × D.spinc.pairs.jets →L[ℝ]
          Lp PairSpace 2 D.metric.cylinder.volume × (Fin m → ℝ)},
        F.IsLinearization ((), D.pathEquiv (0, z')) L →
          .fst ℝ _ (Fin m → ℝ) ∘L L ∘L .inr ℝ Unit _ = D.line a := by
  obtain ⟨a, ha₀, ha₁, ha, haL⟩ := exists_line_eq Q S ε hz.smooth hz.tendsto_atBot hy
    (βx := Label.term (N := c.datum) (.inl x')) (βy := Label.term (N := c'.datum) (.inl y'))
    (.of_add Q (h.isTame (-S)).smooth hc (isPairTerm_limitTerm (D := c.datum) _))
    (.of_add Q (h.isTame S).smooth hc' (isPairTerm_limitTerm (D := c'.datum) _))
  exact ⟨a, ha₀, ha₁, ha, haL hF hF'⟩

end Lines

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hρ : D.IsLimitLine ρ) {σ : D.LimitPath → ℤ} (hσ : IsPathSign ρ σ) {d₀ : D.Slice → Fin 3 → ℝ}
  (hD : D.perturbation = fun _ => (d₀, 0)) {s₀ s₁ : D.Limit} {n₀ : ℤ}
  (hn : D.HasClockSign ρ b η s₀ s₁ z n₀) (h : D.IsRigidLine w S b η x y z)
  (h₀ : D.IsLimitAt (w (-S)) x s₀) (h₁ : D.IsLimitAt (w S) y s₁)
include hρ hσ hD hn h h₀ h₁

/-- **The sign of the linearised equations near an exact solution.** -/
theorem eventually_exists_hasEndSign {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Q : TameFamily D.isLocalFrameOn D.field E) {ε : ℕ → E × E}
    (hε : Tendsto ε atTop (𝓝 0)) {θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ}
    (hθ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × D.Slice => θ n p.1 p.2)
    (hθS : ∀ n t, S ≤ |t| → θ n t = 0)
    (hθ0 : TendsToPath D.frame univ (fun n t => (θ n t, 0)) 0) {c c' : ℕ → D.Change}
    (hc : ∀ n x, (c n).perturbation x = (w (-S), 0) + Q.map (ε n).1 x)
    (hc' : ∀ n x, (c' n).perturbation x = (w S, 0) + Q.map (ε n).2 x)
    (hr : ∀ n, (c n).datum.HasRegularLines) (hr' : ∀ n, (c' n).datum.HasRegularLines)
    {x' : ∀ n, (c n).datum.Monopole} {y' : ∀ n, (c' n).datum.Monopole}
    {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    (hz : ∀ n, IsPerturbedLine D.isLocalFrameOn D.field (smallChange Q w (θ n) S (ε n)) (x' n).1
      (y' n).1 (z' n))
    (hy : ∀ n, TendsToField D.frame atTop (z' n) (y' n).1)
    (hzz : ∀ r > 0, ∀ᶠ n in atTop, IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) (z' n) z)
    {F : ℕ → Problem D.spinc.theory Unit (Fin m → ℝ)} (hF : ∀ n, (F n).metric () = 1)
    (hF' : ∀ n v, D.spinc.theory.IsField v → (F n).term () v = D.pathEquiv (0, fun t =>
      smallChange Q w (θ n) S (ε n) t ((D.pathEquiv.symm v).2 t)))
    (hFc : ∀ n v i, (F n).condition () v i =
      curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 -
        curvatureMean D.isLocalFrameOn D.field (b i) (η i) z) {r : ℝ} (h0 : 0 < r) :
    ∀ᶠ n in atTop, ∀ L, (F n).IsLinearization ((), D.pathEquiv (0, z' n)) L → L.IsInvertible ∧
      corner (bordered L) ∈ D.lines (-1) (by norm_num)
        (Label.term (N := (c' n).datum) (.inl (y' n)))
        (Label.term (N := (c n).datum) (.inl (x' n))) ∧
      ∃ E₀ E₁,
        (c n).HasEndSign (hr n) σ (fun _ => 1) r s₀ (x' n).toClass E₀ ∧
        (c' n).HasEndSign (hr' n) σ (fun _ => 1) r s₁ (y' n).toClass E₁ ∧
        ρ ((c' n).toLimit (hr' n) (.inl (y' n))) ((c n).toLimit (hr n) (.inl (x' n)))
          (bordered L) = E₀ * E₁ * n₀ := by
  obtain ⟨L₀, hL₀, hLi, rfl⟩ := hn
  obtain ⟨T₀, T₁, B, rfl, rfl, hB₀, hB₁, hB, hBL⟩ := h.exists_line_eq_of_isLimitAt Q hD h₀ h₁
  obtain ⟨k, ℓ, hℓ, hb⟩ := exists_forall_bordered_eq (D := D)
    (fun i => (h.contDiff_weight i).continuous) h.hasCompactSupport_weight h.contMDiff_test
  have h2 := hb (k := 0) (fun v i => (sub_zero _).symm) h.isMovingLine.smooth hL₀
  rw [hBL hL₀] at h2
  obtain ⟨δ, hδ, h4⟩ := exists_forall_hasEndSign_of_isNearWithin Q hρ hσ h.isMovingLine.smooth
    h.isMovingLine.tendsto_atBot h.tendsto_atTop hB₀ hB₁ hB hℓ (h2.1.1 hLi) h0
  have h6 := h.eventually_exists_fieldNorm_le Q hε hθ hθS hθ0
    (.of_forall fun n => ⟨_, _, hz n⟩) hzz 2 hδ
  have h7 := hε.norm.const_mul 2
  rw [norm_zero, mul_zero] at h7
  filter_upwards [hzz δ hδ, h6, h7.eventually_le_const hδ] with n h8 h9 h10 L hL
  obtain ⟨a, ha₀, ha₁, ha, haL⟩ := h.exists_line_eq_of_isPerturbedLine (hc n) (hc' n) (hr n) (hr' n)
    (hz n) (hy n) (hF n) (hF' n)
  have h12 := hb (hFc n) (hz n).smooth hL
  have h13 : corner (bordered L) = D.line a := (corner_bordered L).trans (haL hL)
  rw [haL hL] at h12
  have h14 := h4 (hr n) (hr' n) (hz n).tendsto_atBot (hy n) h8 h9
    (fun t => (norm_parameterAt_le _ _ t).trans h10) ha ha₀ ha₁
  refine ⟨h12.1.2 h14.1, h13 ▸ line_mem_lines_of_tendsto ha₀ ha₁, ?_⟩
  rw [h12.2, h2.2]
  exact h14.2

end IsRigidLine

end FurtherProofs.MonopoleKnot.SliceDatum
