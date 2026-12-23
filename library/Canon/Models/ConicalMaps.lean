/-
Conically smooth maps between the examples.
-/
import Canon.Lemmas.Topology.Conical.Locus
import Canon.Lemmas.Topology.Conical.Examples
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue

/-!
# Conically smooth maps between the examples

Smooth maps of Euclidean spaces with one stratum are conically smooth, and so is the map of a
cone on a finite set to the line which is linear of unit speed on each leg. Among them are the
cube of the line and the homeomorphism of the line cut at a point with the line.

## Main definitions

* `Topology.Conical.lineCube`, `Topology.Conical.toLine s`, `Topology.Conical.lineSign`.
-/

open Set Filter OpenPartialHomeomorph
open scoped NNReal Topology ContDiff

noncomputable section

namespace Topology.Conical

/-! ### Euclidean spaces with one stratum -/

/-- The ball chart of `ℝⁿ`, its link with a structure. -/
abbrev euclideanBall (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    BasicChart ConicallySmoothStructure (euclidean n).toStratifiedSpace :=
  BasicChart.mapStr (fun _ => ConicalLevel.toStructure 1) (ballChart n c r)

theorem euclideanBall_mem {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    euclideanBall n c r ∈ (euclidean n).charts :=
  mem_image_of_mem _ ((exists_euclidean n).choose_spec ⟨c, r, hr, rfl⟩)

theorem euclideanBall_map {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.carrier) :
    (euclideanBall n c r).map x = univBall c r x.1 :=
  rfl

variable {m n : ℕ}

/-- A continuous map of Euclidean spaces, over the point of the posets. -/
def euclideanHom (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (hu : Continuous u) :
    StratifiedHom (euclidean m).toStratifiedSpace.strat (euclidean n).toStratifiedSpace.strat :=
  ⟨⟨u, hu⟩, ⟨fun _ => WithUpper.toUpper PUnit.unit, continuous_const⟩, fun _ => rfl⟩

theorem isConicallySmoothMap_euclidean {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ ∞ u) :
    IsConicallySmoothMap (X := euclidean m) (Y := euclidean n) u := by
  refine isConicallySmoothMap_of_cover (euclideanHom u hu.continuous) rfl
    fun (x : EuclideanSpace ℝ (Fin m)) => ?_
  obtain ⟨δ, hδ, hsub⟩ := Metric.continuousAt_iff.1
    (hu.continuous.continuousAt (x := x)) 1 one_pos
  have hmem : ∀ v, u (univBall x δ v) ∈ Metric.ball (u x) 1 := fun v =>
    hsub (range_univBall x hδ ▸ mem_range_self v :)
  refine ⟨euclideanBall m x δ, euclideanBall_mem x hδ, euclideanBall n (u x) 1,
    euclideanBall_mem _ one_pos, ⟨(0, OpenCone.apex), univBall_apply_zero x δ⟩,
    fun z => ((univBall (u x) 1).symm (u (univBall x δ z.1)), OpenCone.apex), funext fun z => ?_, ?_⟩
  · exact (univBall (u x) 1).right_inv (univBall_target (u x) one_pos ▸ hmem z.1)
  · have : IsEmpty (euclideanBall m x δ).link.carrier := inferInstanceAs (IsEmpty PEmpty)
    have : IsEmpty (euclideanBall n (u x) 1).link.carrier := inferInstanceAs (IsEmpty PEmpty)
    exact smoothOn_of_contDiffOn _ _ isOpen_univ
      (contDiffOn_univBall_symm.comp (hu.comp contDiff_univBall).contDiffOn fun v _ => hmem v)

/-- The cube of the line. -/
def lineCube (v : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (v 0 ^ 3)

theorem contDiff_lineCube : ContDiff ℝ ∞ lineCube := by
  refine (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi' fun i => ?_)
  fin_cases i
  simpa using (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.pow 3

theorem isHomeomorph_lineCube : IsHomeomorph lineCube := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have hm : StrictMono fun t : ℝ => t ^ 3 := (show Odd 3 by decide).strictMono_pow
  have hs : Function.Surjective fun t : ℝ => t ^ 3 :=
    (continuous_pow 3).surjective (tendsto_pow_atTop three_ne_zero)
      (hm.monotone.tendsto_atBot_atBot fun b => ⟨min b (-1), by
        show min b (-1) ^ 3 ≤ b
        nlinarith [min_le_left b (-1), min_le_right b (-1), sq_nonneg (min b (-1) + 1)]⟩)
  let c := (hm.orderIsoOfSurjective _ hs).toHomeomorph
  have : lineCube = e.symm ∘ c ∘ e := funext fun v => e.injective <| by
    simp [lineCube, e, c, StrictMono.coe_orderIsoOfSurjective]
  exact this ▸ (e.symm.isHomeomorph.comp c.isHomeomorph).comp e.isHomeomorph

/-! ### Cones on finite sets -/

variable {K : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]

/-- The map of the cone on `K` that is linear on the legs with values `w` at radius one. -/
def legsMap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : K → F) : OpenCone K → F :=
  Quotient.lift (Sum.elim (fun _ => 0) fun p => (p.1 : ℝ) • w p.2) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · rcases a with _ | ⟨t, x⟩ <;> rcases b with _ | ⟨s, y⟩ <;> simp_all

section legs

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : K → F)

omit [TopologicalSpace K] [DiscreteTopology K] [Finite K] in
theorem legsMap_apex : legsMap w OpenCone.apex = 0 := rfl

omit [TopologicalSpace K] [DiscreteTopology K] [Finite K] in
theorem legsMap_mk (t : ℝ≥0) (k : K) : legsMap w (OpenCone.mk t k) = (t : ℝ) • w k := rfl

omit [TopologicalSpace K] [DiscreteTopology K] [Finite K] in
theorem legsMap_scale (r : ℝ≥0) (c : OpenCone K) :
    legsMap w (OpenCone.scale r c) = (r : ℝ) • legsMap w c := by
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, k, -, rfl⟩
  · simp [legsMap_apex]
  · simp [legsMap_mk, mul_smul]

omit [Finite K] in
theorem continuous_legsMap : Continuous (legsMap w) :=
  OpenCone.continuous_iff.2 <| (NNReal.continuous_coe.comp continuous_fst).smul
    (continuous_of_discreteTopology.comp continuous_snd)

end legs

omit [Finite K] in
theorem along_legsMap {k : ℕ} : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set (E × OpenCone K)) (A : E →L[ℝ] F)
    (w : K → F),
    ConicallyContDiffAlong k E F U fun x =>
      (A x.1 + legsMap w x.2, (OpenCone.apex : OpenCone PEmpty)) := by
  have hcont : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] (A : E →L[ℝ] F) (w : K → F),
      Continuous fun x : E × OpenCone K =>
        (A x.1 + legsMap w x.2, (OpenCone.apex : OpenCone PEmpty)) := fun A w =>
    ((A.continuous.comp continuous_fst).add ((continuous_legsMap w).comp continuous_snd)).prodMk
      continuous_const
  induction k with
  | zero => exact fun U A w => (hcont A w).continuousOn
  | succ k ih =>
    intro E F _ _ _ _ U A w
    refine ⟨(hcont A w).continuousOn, fun _ _ => rfl,
      fun x => ((A x.1.1, A x.1.2 + legsMap w x.2), OpenCone.apex),
      (ih {x | (x.1.1, OpenCone.apex) ∈ U} (A.prodMap A) fun k => (0, w k)).congr fun x _ => ?_,
      fun x _ => ⟨by simp [legsMap_apex], ?_⟩⟩
    · have hl : legsMap (fun k => ((0 : F), w k)) x.2 = (0, legsMap w x.2) := by
        rcases OpenCone.eq_apex_or_eq_mk x.2 with h | ⟨t, k, -, h⟩
        · rw [h, legsMap_apex, legsMap_apex, Prod.mk_zero_zero]
        · rw [h, legsMap_mk, legsMap_mk, Prod.smul_mk, smul_zero]
      show ((A x.1.1, A x.1.2 + legsMap w x.2), (OpenCone.apex : OpenCone PEmpty)) =
        ((A x.1.1, A x.1.2) + legsMap (fun k => ((0 : F), w k)) x.2, OpenCone.apex)
      rw [hl, Prod.mk_add_mk, add_zero]
    · have hlim : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone K) =>
          (A q.2.1.2 + legsMap w q.2.2, (OpenCone.apex : OpenCone PEmpty))) (𝓝 (0, x))
          (𝓝 (A x.1.2 + legsMap w x.2, OpenCone.apex)) :=
        ((((A.continuous.comp continuous_snd.fst.snd).add
          ((continuous_legsMap w).comp continuous_snd.snd))).prodMk continuous_const).tendsto' _ _ rfl
      refine (hlim.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun q hq => ?_)
      have ht : (q.1 : ℝ) ≠ 0 := (NNReal.coe_pos.2 hq.1).ne'
      simp [coneQuotient, coneRay, legsMap_apex, legsMap_scale, smul_add, smul_sub, smul_smul, ht]
      abel

theorem smoothOn_legsMap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (w : K → F)
    (a : ConicallySmoothStructure StratifiedSpace.empty) :
    conicallySmoothLevel.SmoothOn (finiteSet K).str a E F univ
      fun x => (A x.1 + legsMap w x.2, OpenCone.apex) := by
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨(along_legsMap (k := 0) univ A w).continuousOn,
    fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k => (along_legsMap _ A w).mono subset_rfl⟩,
    fun ψ hψ => ?_, fun χ hχ => absurd (show χ ∈ a.charts from hχ) (by simp [a.charts_eq_empty])⟩
  have := isEmpty_link_of_mem hψ
  refine smoothOn_of_contDiffOn _ _ isOpen_univ ?_
  have hconst : ∀ v, ψ.map (v, OpenCone.apex) = ψ.map (0, OpenCone.apex) := fun v =>
    haveI : DiscreteTopology (finiteSet K).toStratifiedSpace.carrier := ‹DiscreteTopology K›
    PreconnectedSpace.constant inferInstance
      (((finiteSet K).str.isOpenEmbedding_map hψ).continuous.comp
        (continuous_id.prodMk continuous_const))
  refine ContDiff.contDiffOn ?_
  have heq : ∀ p : E × ℝ × EuclideanSpace ℝ (Fin ψ.dim),
      A p.1 + legsMap w (OpenCone.mk (Real.toNNReal (Real.exp p.2.1))
        (ψ.map (p.2.2, OpenCone.apex))) =
      A p.1 + Real.exp p.2.1 • w (ψ.map (0, OpenCone.apex)) := fun p =>
    congrArg (A p.1 + ·) ((legsMap_mk w _ _).trans (congrArg₂ (· • w ·)
      (Real.coe_toNNReal _ (Real.exp_pos _).le) (hconst _)))
  exact contDiffOn_univ.1 (((A.contDiff.comp contDiff_fst).add
    ((Real.contDiff_exp.comp contDiff_snd.fst).smul contDiff_const)).contDiffOn.congr
      fun p _ => heq p)

/-- The chart of a cone on a finite set at its point, its link with a structure. -/
abbrev coneBall (K : Type) [TopologicalSpace K] [DiscreteTopology K] [Finite K] (ε : ℝ) :
    BasicChart ConicallySmoothStructure (coneFiniteSet K).toStratifiedSpace :=
  BasicChart.mapStr (fun _ => ConicalLevel.toStructure 2) (coneBallChart K ε)

theorem coneBall_mem {ε : ℝ} (hε : 0 < ε) : coneBall K ε ∈ (coneFiniteSet K).charts :=
  mem_image_of_mem _ ((exists_coneFiniteSet K).choose_spec (Or.inl ⟨ε, hε, rfl⟩))

/-- The map of the cone on `K` to the line with the legs along the unit vectors `s k`. -/
def toLine (s : K → ℝ) : OpenCone K → EuclideanSpace ℝ (Fin 1) :=
  legsMap fun k => EuclideanSpace.single 0 (s k)

omit [TopologicalSpace K] [DiscreteTopology K] [Finite K] in
theorem toLine_mk (s : K → ℝ) (t : ℝ≥0) (k : K) :
    toLine s (OpenCone.mk t k) = EuclideanSpace.single 0 ((t : ℝ) * s k) := by
  rw [toLine, legsMap_mk]
  ext i
  fin_cases i
  simp

omit [TopologicalSpace K] [DiscreteTopology K] [Finite K] in
theorem norm_toLine {s : K → ℝ} (hs : ∀ k, |s k| = 1) (c : OpenCone K) :
    ‖toLine s c‖ = OpenCone.radius c := by
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, k, -, rfl⟩
  · simp [toLine, legsMap_apex]
  · rw [toLine_mk, PiLp.norm_single, Real.norm_eq_abs, abs_mul, hs, mul_one,
      NNReal.abs_eq, OpenCone.radius_mk]

theorem isConicallySmoothMap_toLine {s : K → ℝ} (hs : ∀ k, |s k| = 1) :
    IsConicallySmoothMap (X := coneFiniteSet K) (Y := euclidean 1) (toLine s) := by
  refine isConicallySmoothMap_of_cover
    ⟨⟨toLine s, continuous_legsMap (F := EuclideanSpace ℝ (Fin 1)) _⟩,
      ⟨fun _ => WithUpper.toUpper PUnit.unit, continuous_const⟩, fun _ => rfl⟩ rfl fun (x : OpenCone K) => ?_
  let ε : ℝ := OpenCone.radius (X := K) x + 1
  have hε : 0 < ε := by positivity
  have hmem : ∀ c : OpenCone K,
      toLine s (shrink ε c) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ε := fun c => by
    rw [mem_ball_zero_iff, norm_toLine hs]
    exact radius_shrink_lt hε c
  refine ⟨coneBall K ε, coneBall_mem hε,
    euclideanBall 1 (0 : EuclideanSpace ℝ (Fin 1)) ε, euclideanBall_mem 0 hε,
    ⟨(0, expand ε x), shrink_expand (show (OpenCone.radius (X := K) x : ℝ) < ε by simp [ε])⟩,
    fun z => ((univBall (0 : EuclideanSpace ℝ (Fin 1)) ε).symm (toLine s (shrink ε z.2)), OpenCone.apex), funext fun z => ?_, ?_⟩
  · exact (univBall (0 : EuclideanSpace ℝ (Fin 1)) ε).right_inv (univBall_target (0 : EuclideanSpace ℝ (Fin 1)) hε ▸ hmem z.2)
  · let b : ConicallySmoothStructure StratifiedSpace.empty := (euclideanBall 1 0 ε).str
    have hrad : conicallySmoothLevel.SmoothOn (finiteSet K).str (finiteSet K).str
        (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) univ
        fun z => (z.1, OpenCone.scale (Real.toNNReal (ε / (1 + OpenCone.radius z.2))) z.2) := by
      refine smoothOn_radial (finiteSet K).str (q := fun r => Real.toNNReal (ε / (1 + r)))
        isOpen_univ ?_ (fun r _ _ => (Real.toNNReal_pos.2 (by positivity)).ne') ?_ (mapsTo_univ _ _)
      · exact (continuous_real_toNNReal.comp (continuous_const.div
          (continuous_const.add NNReal.continuous_coe)
          fun r : ℝ≥0 => (show (0 : ℝ) < 1 + r by positivity).ne')).continuousOn
      · refine ContDiff.contDiffOn ?_
        simp only [Real.coe_toNNReal _ (Real.exp_pos _).le]
        simp only [Real.coe_toNNReal _ (div_nonneg hε.le (add_pos one_pos (Real.exp_pos _)).le)]
        refine ((contDiff_const.div (contDiff_const.add Real.contDiff_exp)
          fun r => (add_pos one_pos (Real.exp_pos r)).ne').mul Real.contDiff_exp).log fun r => ?_
        exact (mul_pos (div_pos hε (add_pos one_pos (Real.exp_pos r))) (Real.exp_pos r)).ne'
    have hlin := smoothOn_legsMap (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (fun k => EuclideanSpace.single 0 (s k)) b
    have hb : conicallySmoothLevel.SmoothOn b b (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1)) {y | y.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ε}
        fun y => ((univBall 0 ε).symm y.1, y.2) :=
      smoothOn_base b Metric.isOpen_ball contDiffOn_univBall_symm fun _ h => h
    refine (hb.comp (hlin.comp hrad (mapsTo_univ _ _)) fun z _ => ?_).congr fun z _ => ?_
    · show (0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 1)) z.1 +
        toLine s (shrink ε z.2) ∈ Metric.ball 0 ε
      rw [zero_apply, zero_add]
      exact hmem z.2
    · show _ = ((univBall (0 : EuclideanSpace ℝ (Fin 1)) ε).symm
        ((0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 1)) z.1 +
          toLine s (shrink ε z.2)), OpenCone.apex)
      rw [zero_apply, zero_add]
      rfl

/-- The signs of the two legs of the line cut at a point. -/
def lineSign (b : Bool) : ℝ :=
  if b then 1 else -1

theorem abs_lineSign (b : Bool) : |lineSign b| = 1 := by cases b <;> simp [lineSign]

theorem isHomeomorph_toLine_lineSign : IsHomeomorph (toLine lineSign) := by
  let back : EuclideanSpace ℝ (Fin 1) → OpenCone Bool := fun v =>
    OpenCone.mk (Real.toNNReal |v 0|) (decide (0 ≤ v 0))
  have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous
  have habs : Continuous fun v : EuclideanSpace ℝ (Fin 1) => Real.toNNReal |v 0| :=
    continuous_real_toNNReal.comp h0.abs
  have hback : Continuous back := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    rcases lt_trichotomy (v 0) 0 with hv | hv | hv
    · refine ContinuousAt.congr_of_eventuallyEq (f := fun w => OpenCone.mk (Real.toNNReal |w 0|) false) ?_ ?_
      · exact (OpenCone.continuous_mk.comp (habs.prodMk continuous_const)).continuousAt
      · filter_upwards [(isOpen_lt h0 continuous_const).mem_nhds hv] with w hw
        exact congrArg (OpenCone.mk _) (decide_eq_false (not_le.2 hw))
    · have hv' : back v = OpenCone.apex := by simp [back, hv]
      rw [ContinuousAt, hv']
      refine OpenCone.tendsto_nhds_apex ?_
      simpa [back, hv] using habs.tendsto v
    · refine ContinuousAt.congr_of_eventuallyEq (f := fun w => OpenCone.mk (Real.toNNReal |w 0|) true) ?_ ?_
      · exact (OpenCone.continuous_mk.comp (habs.prodMk continuous_const)).continuousAt
      · filter_upwards [(isOpen_lt continuous_const h0).mem_nhds hv] with w hw
        exact congrArg (OpenCone.mk _) (decide_eq_true hw.le)
  have hl : Function.LeftInverse back (toLine lineSign) := fun c => by
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, b, ht, rfl⟩
    · simp [back, toLine, legsMap_apex]
    · have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
      cases b
      · simp [back, toLine_mk, lineSign, ht', not_le.2]
        exact congrArg (OpenCone.mk · _) (NNReal.eq (by simp))
      · simp [back, toLine_mk, lineSign]
  have hr : Function.RightInverse back (toLine lineSign) := fun v => by
    ext i
    fin_cases i
    by_cases hv : 0 ≤ v 0
    · simp [back, toLine_mk, lineSign, hv]
    · simp [back, toLine_mk, lineSign, hv, abs_of_neg (not_le.1 hv)]
  exact ({ toFun := toLine lineSign, invFun := back, left_inv := hl, right_inv := hr,
           continuous_toFun := continuous_legsMap _, continuous_invFun := hback } :
    OpenCone Bool ≃ₜ EuclideanSpace ℝ (Fin 1)).isHomeomorph

end Topology.Conical
