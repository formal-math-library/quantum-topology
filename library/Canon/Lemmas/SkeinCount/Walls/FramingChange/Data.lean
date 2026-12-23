/-
Lemmas only: the data of a framing change and the boundary of its model.
-/
import Canon.Lemmas.SkeinCount.Walls.Direction
import Canon.Lemmas.SkeinCount.Walls.FramingChangeModel
import Canon.Lemmas.SkeinCount.WeightedScheme

/-!
# The data of a framing change

The data asserted by `SkeinsOnBranes.IsFramingChange`, with the nearby curve at
each time of the interval (`SkeinsOnBranes.FramingChangeData`).  On the real axis of the model the
boundary of a nearby curve has the direction `(2a, 3 a² + g, e)`, so the point of tangency is the
origin of the coordinates (`SkeinsOnBranes.FramingChangeData.exists_pos_smul_point`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- The tangency model on the real axis. -/
theorem tangencyCurve_ofReal (e g a : ℝ) :
    tangencyCurve e g (a : ℂ) = fun i => ((tangencyArc e g a i : ℝ) : ℂ) := by
  funext i
  fin_cases i <;> simp [tangencyCurve, tangencyArc, pow_succ]
  ring

/-- The boundary of the tangency model has the direction `(2a, 3 a² + g, e)`. -/
theorem hasDerivAt_tangencyCurve_ofReal (e g a : ℝ) :
    HasDerivAt (fun x : ℝ => tangencyCurve e g (x : ℂ))
      ![((2 * a : ℝ) : ℂ), ((3 * a ^ 2 + g : ℝ) : ℂ), (e : ℂ)] a := by
  simp only [tangencyCurve_ofReal]
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i <;> simp [tangencyArc]
  · simpa using ((hasDerivAt_id' a).pow 2).ofReal_comp
  · have h := ((((hasDerivAt_id' a).pow 3).add ((hasDerivAt_id' a).const_mul g)).ofReal_comp)
    simpa using h
  · simpa using ((hasDerivAt_id' a).const_mul e).ofReal_comp

/-- **The direction of a boundary arc.**  At every point of the boundary in the chart the boundary
runs, in the coordinates, along the direction of the arc. -/
theorem NodalMap.IsBoundaryArc.exists_pos_smul_partialDeriv {u : NodalMap E X} {U : Set X}
    {Φ : X → Fin 3 → ℂ} {f f' : ℝ → Fin 3 → ℂ} (h : u.IsBoundaryArc U Φ f)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hU : IsOpen U)
    (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ Φ U) {q : u.carrier}
    (hq : q ∈ (𝓡∂ 2).boundary u.carrier) (hqU : u.toFun q ∈ U) :
    ∃ a l : ℝ, 0 < l ∧ Φ (u.toFun q) = f a ∧
      (show E →L[ℝ] (Fin 3 → ℂ) from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (u.toFun q))
        (u.partialDeriv q 1) = l • f' a := by
  obtain ⟨δ, hδ, hbij, hall⟩ := h
  obtain ⟨a, -, rfl⟩ := hbij.surjOn ⟨hq, hqU⟩
  obtain ⟨l, hl, hdir⟩ := NodalMap.exists_pos_smul_partialDeriv
    ((hΦ.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)) hδ
    (fun x => (hbij.mapsTo (mem_univ x)).1) (hall a).1 (funext (fun x => (hall x).2) ▸ hf a)
  exact ⟨a, l, hl, (hall a).2, hdir⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}

/-- The data of a framing change along the path `γ` at the time `t₀` at the curve `c`: the sign `e`,
the parameter `g`, the charts and the nearby curve at each time. -/
structure FramingChangeData (S : WeightedScheme B) (γ : ℝ → S.Param) (t₀ : ℝ)
    (c : S.Point) where
  /-- The sign `e` of the model. -/
  sgn : ℝ
  /-- The sign as an integer. -/
  idx : ℤ
  /-- The times. -/
  times : Set ℝ
  /-- The weight of the nearby curves. -/
  weight : ℤ
  /-- The parameter `g` of the model at each time. -/
  param : ℝ → ℝ
  /-- The domains of the charts. -/
  dom : ℝ → Set X
  /-- The charts. -/
  coord : ℝ → X → Fin 3 → ℂ
  /-- The domains as one open set. -/
  region : Set (ℝ × X)
  /-- The open set of the nearby curves. -/
  near : Set S.Point
  /-- The nearby curve at each time. -/
  curveAt : ℝ → S.Point
  /-- The point of tangency. -/
  point : (S.curve c).carrier
  sgn_eq : sgn = 1 ∨ sgn = -1
  cast_idx : (idx : ℝ) = sgn
  isEmbedded : (S.curve c).IsEmbedded
  point_mem_boundary : point ∈ (𝓡∂ 2).boundary (S.curve c).carrier
  isTransverseOff : (S.curve c).IsTransverseOff B (S.time (γ t₀)) {point}
  dependent : ∃ m, B.map (S.time (γ t₀)) m = (S.curve c).toFun point ∧
    ¬ LinearIndependent ℝ ![(S.curve c).partialDeriv point 1,
      (show E from mfderiv IM 𝓘(ℝ, E) (B.map (S.time (γ t₀))) m
        (B.vectorField (S.time (γ t₀)) m))]
  times_mem : times ∈ 𝓝[Icc 0 1] t₀
  mem_times : t₀ ∈ times
  continuousOn_param : ContinuousOn param times
  param_zero : param t₀ = 0
  param_mono : StrictMonoOn param times ∨ StrictAntiOn param times
  point_mem : (S.curve c).toFun point ∈ dom t₀
  isOpen_region : IsOpen region
  mem_dom_iff : ∀ t ∈ times, ∀ x, x ∈ dom t ↔ (t, x) ∈ region
  continuousOn_coord : ContinuousOn (fun q : ℝ × TangentBundle 𝓘(ℝ, E) X => (coord q.1 q.2.proj,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (coord q.1) q.2.proj q.2.2 : Fin 3 → ℂ)))
    {q | q.1 ∈ times ∧ (q.1, q.2.proj) ∈ region}
  isAdaptedChart : ∀ t ∈ times, B.IsAdaptedChart (S.time (γ t)) (dom t) (coord t)
  isBoundaryArc : ∀ t ∈ times, (S.curve (curveAt t)).IsBoundaryArc (dom t) (coord t)
    fun x => tangencyCurve sgn (param t) x
  isOpen_near : IsOpen near
  mem_near : c ∈ near
  inter_moduli : ∀ t ∈ times, near ∩ S.moduli (γ t) = {curveAt t}
  weight_eq : ∀ t ∈ times, t ≠ t₀ → S.weight (γ t) (curveAt t) = weight
  tendsto_curveAt : Tendsto curveAt (𝓝[times] t₀) (𝓝 c)
  curveAt_zero : curveAt t₀ = c

variable {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- A framing change has its data, the weight being the local one. -/
theorem IsFramingChange.nonempty_data (h : IsFramingChange B S.time S.curve S.moduli γ t₀ c)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hw : ∃ w, S.HasLocalWeight γ (Icc 0 1 \ {t₀}) t₀ c w) :
    Nonempty (FramingChangeData S γ t₀ c) := by
  obtain ⟨hemb, p, hp, ⟨htr, -⟩, hdep, a, e, Ωu, T, g, U, Φ, ha0, hac, hΩ, he,
    ⟨hT, hTt, hg, hmono, hg0, -⟩, ⟨hΦ, hU, hΦc⟩, hpU, hall⟩ := h
  have hcΩ : c ∈ Ωu := ((hall t₀ hTt).1.symm.subset (ha0 ▸ rfl)).1
  obtain ⟨w, hw⟩ := hw
  obtain ⟨O, hO, hcO, hOΩ, -, hev⟩ := hw Ωu (hΩ.mem_nhds hcΩ)
  set T' : Set ℝ := {t ∈ T ∩ Icc 0 1 | t ≠ t₀ → S.weight (γ t) (a t) = w}
  have hT' : T' ∈ 𝓝[Icc 0 1] t₀ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hT.mem_nhds hTt), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 hev),
      mem_nhdsWithin_of_mem_nhds (hac.preimage_mem_nhds (hO.mem_nhds (ha0 ▸ hcO)))] with t htT htI
      ht htO
    refine ⟨⟨htT, htI⟩, fun hne => ?_⟩
    have heq : O ∩ S.moduli (γ t) = {a t} :=
      Subset.antisymm (fun x hx => (hall t htT).1.subset ⟨hOΩ hx.1, hx.2⟩)
        (singleton_subset_iff.2 ⟨htO, ((hall t htT).1.symm.subset rfl).2⟩)
    rw [← (ht ⟨htI, hne⟩).2, heq, finsum_mem_singleton]
  refine ⟨⟨e, if e = 1 then 1 else -1, T', w, g, U, Φ, _, Ωu, a, p, he, ?_, hemb, hp, htr, hdep,
    hT', mem_of_mem_nhdsWithin ht₀ hT', hg.mono fun t ht => ht.1.1, hg0,
    hmono.imp (·.mono fun t ht => ht.1.1) (·.mono fun t ht => ht.1.1), hpU, hU,
    fun t ht x => ⟨fun hx => ⟨ht.1.1, hx⟩, fun hx => hx.2⟩, hΦc.mono fun r hr => hr.2,
    fun t ht => hΦ t ht.1.1, fun t ht => (hall t ht.1.1).2, hΩ, hcΩ, fun t ht => (hall t ht.1.1).1,
    fun t ht => ht.2, ?_, ha0⟩⟩
  · rcases he with rfl | rfl <;> norm_num
  · exact (ha0 ▸ hac : Tendsto a (𝓝 t₀) (𝓝 c)).mono_left nhdsWithin_le_nhds

namespace FramingChangeData

variable (d : FramingChangeData S γ t₀ c)

/-- The nearby curve is a curve of its time. -/
theorem curveAt_mem {t : ℝ} (ht : t ∈ d.times) :
    d.curveAt t ∈ d.near ∩ S.moduli (γ t) :=
  (d.inter_moduli t ht).ge rfl

/-- The parameter vanishes at the time of the framing change only. -/
theorem param_ne (t : ℝ) (ht : t ∈ d.times) (hne : t ≠ t₀) : d.param t ≠ 0 := fun h0 =>
  hne ((d.param_mono.elim StrictMonoOn.injOn StrictAntiOn.injOn) ht d.mem_times
    (h0.trans d.param_zero.symm))

/-- The sign is not zero. -/
theorem sgn_ne_zero : d.sgn ≠ 0 := by
  rcases d.sgn_eq with h | h <;> rw [h] <;> norm_num

/-- The square of the sign is one. -/
theorem sgn_mul_self : d.sgn * d.sgn = 1 := by
  rcases d.sgn_eq with h | h <;> rw [h] <;> norm_num

/-- Where the boundary of a nearby curve is in the chart, it is on the arc and runs along it. -/
theorem exists_pos_smul_partialDeriv {t : ℝ} (ht : t ∈ d.times)
    {q : (S.curve (d.curveAt t)).carrier} (hq : q ∈ (𝓡∂ 2).boundary (S.curve (d.curveAt t)).carrier)
    (hqU : (S.curve (d.curveAt t)).toFun q ∈ d.dom t) :
    ∃ a l : ℝ, 0 < l ∧ d.coord t ((S.curve (d.curveAt t)).toFun q) =
        tangencyCurve d.sgn (d.param t) a ∧
      (show E →L[ℝ] (Fin 3 → ℂ) from
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t) ((S.curve (d.curveAt t)).toFun q))
          ((S.curve (d.curveAt t)).partialDeriv q 1) =
        l • ![((2 * a : ℝ) : ℂ), ((3 * a ^ 2 + d.param t : ℝ) : ℂ), (d.sgn : ℂ)] :=
  (d.isBoundaryArc t ht).exists_pos_smul_partialDeriv (hasDerivAt_tangencyCurve_ofReal _ _)
    (d.isAdaptedChart t ht).1 (d.isAdaptedChart t ht).2.2.1 hq hqU

/-- The point of tangency is the origin of the coordinates, and there the boundary runs along the
third axis. -/
theorem exists_pos_smul_point : d.coord t₀ ((S.curve c).toFun d.point) = 0 ∧
    ∃ l : ℝ, 0 < l ∧ (show E →L[ℝ] (Fin 3 → ℂ) from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t₀) ((S.curve c).toFun d.point))
        ((S.curve c).partialDeriv d.point 1) = l • ![0, 0, (d.sgn : ℂ)] := by
  have hch := d.isAdaptedChart t₀ d.mem_times
  have harc := d.isBoundaryArc t₀ d.mem_times
  rw [d.param_zero, d.curveAt_zero] at harc
  obtain ⟨a, l, hl, hpt, hdir⟩ := harc.exists_pos_smul_partialDeriv
    (hasDerivAt_tangencyCurve_ofReal d.sgn 0) hch.1 hch.2.2.1 d.point_mem_boundary d.point_mem
  obtain ⟨m, hm, hdep⟩ := d.dependent
  have hmU : B.map (S.time (γ t₀)) m ∈ d.dom t₀ := hm.symm ▸ d.point_mem
  obtain ⟨r, hr, hξ⟩ := hch.2.2.2.2.2.1 m hmU
  set v : E := (S.curve c).partialDeriv d.point 1
  set w : E := mfderiv IM 𝓘(ℝ, E) (B.map (S.time (γ t₀))) m (B.vectorField (S.time (γ t₀)) m)
  let L : E →L[ℝ] (Fin 3 → ℂ) :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t₀) ((S.curve c).toFun d.point)
  have hLv : L v = l • ![((2 * a : ℝ) : ℂ), ((3 * a ^ 2 + 0 : ℝ) : ℂ), (d.sgn : ℂ)] := hdir
  have hLw : L w = Pi.single 2 (r : ℂ) := by
    have key : ∀ x : X, x = (S.curve c).toFun d.point → ∀ y : E,
        (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (d.coord t₀) x y) = L y := by
      rintro x rfl y
      rfl
    refine Eq.trans ?_ hξ
    rw [show (fun m' => d.coord t₀ (B.map (S.time (γ t₀)) m')) =
      d.coord t₀ ∘ B.map (S.time (γ t₀)) from rfl,
      mfderiv_comp m (hch.2.2.1.contMDiffAt (hch.1.mem_nhds hmU) |>.mdifferentiableAt (by simp))
        ((B.isLagrangian (S.time (γ t₀))).1.contMDiff.mdifferentiableAt (by simp))]
    exact (key _ hm w).symm
  rw [LinearIndependent.pair_iff] at hdep
  push Not at hdep
  obtain ⟨q, q', hq, hne⟩ := hdep
  have e1 : q • L v + q' • L w = 0 := by
    rw [← map_smul, ← map_smul, ← map_add, hq, map_zero]
  rw [hLv, hLw] at e1
  have c0 := congrArg Complex.re (congrFun e1 0)
  have c2 := congrArg Complex.re (congrFun e1 2)
  simp at c0 c2
  have ha : a = 0 := by
    rcases c0 with h0 | h0
    · subst h0
      simp at c2
      exact absurd (c2.resolve_right hr) (hne rfl)
    · rcases h0 with h0 | h0
      · exact absurd h0 hl.ne'
      · exact h0
  subst ha
  refine ⟨hpt.trans ?_, l, hl, hLv.trans (by simp)⟩
  funext i
  fin_cases i <;> simp [tangencyCurve]

end FramingChangeData

end SkeinsOnBranes

end
