/-
Gauge transformations between trajectories near each other.
-/
import Canon.Lemmas.MonopoleFloer.Push.GaugeSequences
import Canon.Lemmas.MonopoleFloer.Push.NearbyLines

/-!
# Gauge transformations between nearby trajectories

The triples of two gauge equivalent trajectories in Coulomb gauge differ by a harmonic gauge
transformation.  If both triples are near the same one, this is constant.

## Main result

* `MonopoleFloer.IsCoulombFlow.eventually_exists_rotate`: their triples differ by rotations.
-/

open scoped Manifold ContDiff Topology
open Filter Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (rotate)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}

/-- Gauge transformations `exp (i η)` which keep a Coulomb gauge are constant. -/
private theorem IsCoulombGauge.exists_eq_const [ConnectedSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) {γ : ℝ → BlownUp Y}
    {θ : ℝ → Y → ℝ} {η : Y → ℝ} (h : IsCoulombGauge e.isFrame u γ θ)
    (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (γ 0).form) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η)
    (h' : IsCoulombGauge e.isFrame u (fun t => (γ t).gauge e.isFrame u
      fun y => Complex.exp (η y * Complex.I)) θ) : ∃ r, η = fun _ => r := by
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h1 := isSmoothField_orbitDirection (he := e.isFrame) hη hn h0
  have h2 : IsSmoothField ((fun y k => (γ 0).form y k - 2 * frameDeriv e.toFun k (θ 0) y, 0) :
      Field Y) := ⟨contMDiff_pi_space.2 fun k => (contMDiff_pi_space.1 hγ k).sub
        (contMDiff_const.mul (FarTopology.InstantonClosed.contMDiff_frameDeriv' e.isFrame k
          (contMDiff_slice h.contMDiff 0))), contMDiff_const⟩
  have h3 (y : Y) : orbitAdjoint e.isFrame u 0 (orbitDirection e.isFrame u 0 η) y = 0 := by
    have h3 := orbitAdjoint_add hn h0 h2 h1 y
    rw [← h.iteratedDeriv_two, h'.iteratedDeriv_two] at h3
    refine left_eq_add.1 (Eq.trans (congrArg (orbitAdjoint e.isFrame u 0 · y) ?_) h3)
    refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
    · have h4 : ((γ 0).gauge e.isFrame u fun y => Complex.exp (η y * Complex.I)).form y k =
          (γ 0).form y k - 2 * frameDeriv e.toFun k η y := congrFun (congrFun
        (gaugeField_exp_fst (he := e.isFrame) (u := u) hη ((γ 0).form, (γ 0).spinor)) y) k
      simp only [h4, orbitDirection, Prod.fst_add, Pi.add_apply]
      ring
    · simp [orbitDirection, SeibergWitten.spinorSMul]
  refine MonopoleFloer.exists_eq_const e.isFrame hη (congrArg Prod.fst
    (eq_zero_of_fieldInner_self e.isFrame h1 ?_))
  rw [fieldInner_orbitDirection hn h0 h1 hη]
  simp [h3]

variable {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

/-- Points with triples which are near one triple, up to rotations, tend to its point, up to
constant gauge transformations. -/
private theorem IsCoulombFlow.exists_tendsToPair (h : IsCoulombFlow hT b lam J s q N)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {f : Y → ℝ}
    {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (f, c.toPair))
    {d : ℕ → BlownUp Y} (hd : ∀ i, IsConfiguration e.toFun (d i)) {k : ℕ → Y → ℝ}
    {y : ℕ → FrameFields e.isFrame SpinorPair}
    (hy : ∀ i, ⇑(y i) = extendedSection (k i, (d i).toPair))
    (hl : ∀ m r, 0 < r → ∀ᶠ i in atTop, ∃ α,
      ‖hT.embed m (y i) - rotate J α (hT.embed m x)‖ < r) :
    ∃ α : ℕ → ℝ, TendsToPair e.toFun
      (fun i => (d i).gauge e.isFrame u fun _ => Complex.exp (α i * Complex.I)) c := by
  have hJ := h.isCircleAction_phase hu0
  have hp {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {f : Y → ℝ}
      {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (f, c.toPair)) :
      pairPoint e.toFun (extendedSection.symm ⇑x).2 = c := by
    rw [hx, LinearEquiv.symm_apply_apply, pairPoint_toPair hc]
  obtain ⟨α, hα⟩ := exists_forall_eventually (A := fun m i (α : ℝ) => ∀ j ≤ m,
    ‖hT.embed j (y i) - rotate J α (hT.embed j x)‖ ≤ 1 / ((m : ℝ) + 1))
    (fun {m m' i x} hm hx j hj => (hx j (hj.trans hm)).trans
      (one_div_le_one_div_of_le (by positivity) (by gcongr))) fun m => by
    obtain ⟨C, hC, hC'⟩ := h.exists_norm_sub_rotate_le m
    filter_upwards [hl m (1 / ((m : ℝ) + 1) / C) (by positivity)] with i ⟨α, hα⟩
    exact ⟨α, fun j hj => (hC' _ _ α j hj).trans ((mul_le_mul_of_nonneg_left hα.le hC.le).trans_eq
      (mul_div_cancel₀ _ hC.ne'))⟩
  have hg (i : ℕ) := const_mem_gaugeGroup (Y := Y) (Complex.norm_exp_ofReal_mul_I (-α i))
  have h1 (i : ℕ) : ⇑(turnFields hn hu0 (hg i) (y i)) = extendedSection (k i,
      ((d i).gauge e.isFrame u fun _ => Complex.exp ((-α i : ℝ) * Complex.I)).toPair) := by
    rw [coe_turnFields, hy, LinearEquiv.symm_apply_apply, toPair_gauge, gaugeField_const]
  have h2 (i : ℕ) := (hd i).gauge hn (hg i) hu0
  refine ⟨fun i => -α i, ?_⟩
  have h3 := tendsToPair_pairPoint (isJetScale_freeOperator hu hu0 hn hT)
    (x := fun i => turnFields hn hu0 (hg i) (y i)) (z := x) (fun m => ?_)
    (fun i => by rw [hp (h2 i) (h1 i)]; exact (h2 i).2.1) (by rw [hp hc hx]; exact hc.2.1)
  · simpa only [hp hc hx, hp (h2 _) (h1 _)] using h3
  · refine Metric.tendsto_nhds.2 fun r hr => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    filter_upwards [hα (max m k)] with i hi
    rw [dist_eq_norm, ← rotate_embed hu0 h.exists_phase, ← hJ.norm_rotate (α i), map_sub,
      hJ.rotate_rotate_neg]
    refine (hi m (le_max_left m k)).trans_lt (lt_of_le_of_lt ?_ hk)
    gcongr
    exact le_max_right m k

/-- **Gauge equivalent trajectories near one point** have the same triples in Coulomb gauge, up to
rotations. -/
theorem IsCoulombFlow.eventually_exists_rotate [ConnectedSpace Y]
    (h : IsCoulombFlow hT b lam J s q N)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {γ γ' : ℕ → ℝ → BlownUp Y} (hγ : ∀ i t, IsConfiguration e.toFun (γ i t)) {g : ℕ → Y → ℂ}
    (hg : ∀ i, g i ∈ gaugeGroup Y)
    (hγ' : ∀ i, γ' i = fun t => (γ i t).gauge e.isFrame u (g i)) {θ θ' : ℕ → ℝ → Y → ℝ}
    (hθ : ∀ i, IsCoulombGauge e.isFrame u (γ i) (θ i))
    (hθ' : ∀ i, IsCoulombGauge e.isFrame u (γ' i) (θ' i))
    {w w' : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hw : ∀ i, IsCoulombPath u (γ i) (θ i) (w i)) (hw' : ∀ i, IsCoulombPath u (γ' i) (θ' i) (w' i))
    {c : BlownUp Y} (hc : IsConfiguration e.toFun c) {f : Y → ℝ}
    {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (f, c.toPair))
    (hl : ∀ m r, 0 < r → ∀ᶠ i in atTop, ∃ α, ‖hT.embed m (w i 0) - rotate J α (hT.embed m x)‖ < r)
    (hl' : ∀ m r, 0 < r → ∀ᶠ i in atTop, ∃ α,
      ‖hT.embed m (w' i 0) - rotate J α (hT.embed m x)‖ < r) :
    ∀ᶠ i in atTop, ∃ α, ∀ m t, hT.embed m (w' i t) = rotate J α (hT.embed m (w i t)) := by
  obtain rfl := funext hγ'
  have hG (α : ℝ) := const_mem_gaugeGroup (Y := Y) (Complex.norm_exp_ofReal_mul_I α)
  have hγg (i : ℕ) (t : ℝ) := (hγ i t).gauge hn (hg i) hu0
  have hd (i : ℕ) := (hγ i 0).gauge hn ((hw i).mem_gaugeGroup 0) hu0
  have hd' (i : ℕ) := (hγg i 0).gauge hn ((hw' i).mem_gaugeGroup 0) hu0
  obtain ⟨α, hα⟩ := h.exists_tendsToPair hu hu0 hc hx hd (fun i => (hw i).coe_eq 0) hl
  obtain ⟨α', hα'⟩ := h.exists_tendsToPair hu hu0 hc hx hd' (fun i => (hw' i).coe_eq 0) hl'
  choose k hk hdk hθk hk' using fun i =>
    (hθ i).exists_mem_gaugeGroup hu0 hn (fun t => (hγ i t).1) (hg i) (hθ' i)
  have hK (i : ℕ) := mul_mem_gaugeGroup (hG (-α' i)) (mul_mem_gaugeGroup (hk i) (hG (α i)))
  -- the gauge transformations between the points tend to one
  have h1 := hα'.isSupClose_one (he := e.isFrame) hu hu0 (g := fun i y =>
    Complex.exp ((-α' i : ℝ) * Complex.I) * (k i y * Complex.exp (α i * Complex.I))) (by
      convert hα using 2 with i
      rw [gauge_gauge_point hu0 (hK i) (hG _), gauge_gauge_point hu0
        (mul_mem_gaugeGroup (hG _) (hK i)) ((hw' i).mem_gaugeGroup 0), gauge_gauge_point hu0
        (mul_mem_gaugeGroup ((hw' i).mem_gaugeGroup 0) (mul_mem_gaugeGroup (hG _) (hK i))) (hg i),
        gauge_gauge_point hu0 (hG _) ((hw i).mem_gaugeGroup 0)]
      congr 1
      funext y
      rw [← hθk i 0 y, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
      have h1 := Complex.exp_ne_zero (α' i * Complex.I)
      field_simp) hc (.of_forall fun i => ⟨((hd' i).gauge hn (hG _) hu0).1, hK i⟩)
  obtain ⟨κ, hκ, -, h2⟩ := exists_phase_of_isSupClose (he := e.isFrame) (.of_forall hK) h1
  filter_upwards [h2] with i hi
  have h3 (y : Y) : Complex.exp ((κ i y + (α' i - α i) : ℝ) * Complex.I) = k i y := by
    have h3 := Complex.exp_ne_zero (α' i * Complex.I)
    have h4 := Complex.exp_ne_zero (α i * Complex.I)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hi, Complex.ofReal_sub, sub_mul,
      Complex.exp_sub, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    field_simp
  obtain ⟨r, hr⟩ := (hθ' i).exists_eq_const hn (η := fun y => κ i y + (α' i - α i)) (hγg i 0).1.1
    ((hκ i).add contMDiff_const) (by
      rw [funext h3]
      exact hk' i _ _ (fun t => (hγg i t).1) (hθ' i))
  obtain ⟨z, hz, hz'⟩ := (hw i).exists_rotate hu0 h (-r)
  obtain rfl : z = w' i := funext fun t => FrameFields.ext' <| by
    rw [hz.coe_eq, (hw' i).coe_eq, gauge_gauge_point hu0 ((hw' i).mem_gaugeGroup t) (hg i)]
    refine congrArg extendedSection (Prod.ext (funext fun y => congrArg Neg.neg
      ((deriv_add_const (-r)).trans (hdk i t y)))
      (congrArg (fun g => ((γ i t).gauge e.isFrame u g).toPair) (funext fun y => ?_)))
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← hθk i t y, ← h3, congrFun hr y,
      Complex.ofReal_neg, neg_mul, Complex.exp_neg, mul_assoc,
      mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
  exact ⟨-r, hz'⟩

end MonopoleFloer
