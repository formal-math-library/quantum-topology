/-
Radial maps and changes of the Euclidean coordinate of a basic.
-/
import Canon.Lemmas.Topology.Conical.Atlas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Radial maps and changes of the Euclidean coordinate

A smooth map of the Euclidean coordinate, and a positive rescaling of the radius, give
conically smooth maps of basics with any link.

## Main definitions

* `Topology.Conical.shrink ε`, `Topology.Conical.expand ε`: a homeomorphism of the cone onto the
  points of radius less than `ε`, and its inverse.

## Main results

* `Topology.Conical.smoothOn_base`: a smooth change of the Euclidean coordinate.
* `Topology.Conical.smoothOn_radialFamily`, `Topology.Conical.smoothOn_radial`: a smooth positive
  rescaling of the radius, with or without dependence on the Euclidean coordinate.
* `Topology.Conical.smoothOn_shrink`, `Topology.Conical.smoothOn_expand`: its examples.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology.Conical

/-- The scaling of a cone on a compact space is jointly continuous. -/
theorem continuous_scale₂ {X : Type} [TopologicalSpace X] [CompactSpace X] :
    Continuous fun q : ℝ≥0 × OpenCone X => OpenCone.scale q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨r, c⟩ => ?_
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, x, ht, rfl⟩
  · rw [ContinuousAt, OpenCone.scale_apex]
    refine OpenCone.tendsto_nhds_apex ?_
    have h : Continuous fun q : ℝ≥0 × OpenCone X => q.1 * OpenCone.radius q.2 :=
      continuous_fst.mul (OpenCone.continuous_radius.comp continuous_snd)
    exact (h.tendsto' _ _ (by simp)).congr fun q => (OpenCone.radius_scale _ _).symm
  · have hf : IsOpenEmbedding fun q : ℝ≥0 × (Ioi (0 : ℝ≥0) × X) =>
        (q.1, OpenCone.mk (q.2.1 : ℝ≥0) q.2.2) :=
      IsOpenEmbedding.id.prodMap OpenCone.isOpenEmbedding_mk
    refine (hf.continuousAt_iff (x := (r, (⟨t, ht⟩, x)))).1 ?_
    exact ((OpenCone.continuous_mk (X := X)).comp ((continuous_fst.mul
      (continuous_subtype_val.comp continuous_snd.fst)).prodMk continuous_snd.snd)).continuousAt

/-- A radial map `(p, c) ↦ (p, q(p, |c|) c)` with `q` continuous on the coordinates and radii
that occur is `C^k` along the cone-locus for every `k`. -/
theorem along_radialFamily {X : Type} [TopologicalSpace X] [CompactSpace X] {k : ℕ} :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (E × OpenCone X)}
      {S : Set (E × ℝ≥0)} {q : E × ℝ≥0 → ℝ≥0}, ContinuousOn q S →
      MapsTo (fun x => (x.1, OpenCone.radius x.2)) U S →
        ConicallyContDiffAlong k E E U
          fun x => (x.1, OpenCone.scale (q (x.1, OpenCone.radius x.2)) x.2) := by
  have hcont : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (E × OpenCone X)}
      {S : Set (E × ℝ≥0)} {q : E × ℝ≥0 → ℝ≥0}, ContinuousOn q S →
      MapsTo (fun x => (x.1, OpenCone.radius x.2)) U S →
      ContinuousOn (fun x : E × OpenCone X =>
        (x.1, OpenCone.scale (q (x.1, OpenCone.radius x.2)) x.2)) U := by
    intro E _ _ U S q hq hU
    exact continuousOn_fst.prodMk (continuous_scale₂.comp_continuousOn
      ((hq.comp (continuous_fst.prodMk
        (OpenCone.continuous_radius.comp continuous_snd)).continuousOn hU).prodMk continuousOn_snd))
  induction k with
  | zero => exact fun hq hU => hcont hq hU
  | succ k ih =>
    intro E _ _ U S q hq hU
    refine ⟨hcont hq hU, fun p _ => by simp,
      fun x => (x.1, OpenCone.scale (q (x.1.1, 0)) x.2),
      ih (q := fun y : (E × E) × ℝ≥0 => q (y.1.1, 0)) (S := {y : (E × E) × ℝ≥0 | (y.1.1, 0) ∈ S})
        (hq.comp (continuous_fst.fst.prodMk continuous_const).continuousOn fun y hy => hy)
        (fun x hx => by simpa using hU hx), fun x hx => ⟨rfl, ?_⟩⟩
    have hrad : Tendsto (fun w : ℝ≥0 × ((E × E) × OpenCone X) =>
        ((coneRay w).1, OpenCone.radius (coneRay w).2)) (𝓝[quotientDomain U] (0, x))
        (𝓝[S] (x.1.1, 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hU hw.2.2⟩
      have h := ((continuous_fst.prodMk (OpenCone.continuous_radius.comp continuous_snd)).tendsto
        (x.1.1, (OpenCone.apex : OpenCone X))).comp (tendsto_coneRay x)
      simpa [Function.comp_def] using h.mono_left nhdsWithin_le_nhds
    have h0 : (x.1.1, (0 : ℝ≥0)) ∈ S := by simpa using hU hx
    have hscale : Tendsto (fun w : ℝ≥0 × ((E × E) × OpenCone X) =>
        OpenCone.scale (q ((coneRay w).1, OpenCone.radius (coneRay w).2)) w.2.2)
        (𝓝[quotientDomain U] (0, x)) (𝓝 (OpenCone.scale (q (x.1.1, 0)) x.2)) :=
      (continuous_scale₂.tendsto (q (x.1.1, 0), x.2)).comp
        (((hq _ h0).tendsto.comp hrad).prodMk_nhds
          ((continuous_snd.snd.tendsto' _ _ rfl).mono_left inf_le_left))
    have hv : Tendsto (fun w : ℝ≥0 × ((E × E) × OpenCone X) => w.2.1.2)
        (𝓝[quotientDomain U] (0, x)) (𝓝 x.1.2) :=
      (continuous_snd.fst.snd.tendsto' _ _ rfl).mono_left inf_le_left
    refine (hv.prodMk_nhds hscale).congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    refine Prod.ext ?_ ?_
    · simp only [coneQuotient, coneRay, add_sub_cancel_left]
      rw [inv_smul_smul₀ (NNReal.coe_pos.2 hw.1).ne']
    · simp only [coneQuotient, coneRay]
      rw [OpenCone.scale_scale, OpenCone.scale_scale]
      congr 1
      rw [mul_comm (w.1⁻¹) _, mul_assoc, inv_mul_cancel₀ hw.1.ne', mul_one]

/-- A radial map `(p, c) ↦ (p, q(|c|) c)` with `q` continuous on the radii that occur is `C^k`
along the cone-locus for every `k`. -/
theorem along_radial {X : Type} [TopologicalSpace X] [CompactSpace X] {k : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (E × OpenCone X)} {S : Set ℝ≥0}
    {q : ℝ≥0 → ℝ≥0} (hq : ContinuousOn q S) (hU : MapsTo (fun x => OpenCone.radius x.2) U S) :
    ConicallyContDiffAlong k E E U fun x => (x.1, OpenCone.scale (q (OpenCone.radius x.2)) x.2) :=
  along_radialFamily (q := fun y => q y.2) (S := Prod.snd ⁻¹' S)
    (hq.comp continuousOn_snd fun y hy => hy) fun x hx => hU hx

/-! ### Reparametrising the radius -/

/-- The map `c ↦ ε |c| / (1 + |c|)` of radii, read on a cone: it is onto the points of radius
less than `ε`. -/
def shrink {X : Type} (ε : ℝ) (c : OpenCone X) : OpenCone X :=
  OpenCone.scale (Real.toNNReal (ε / (1 + OpenCone.radius c))) c

/-- The inverse of `shrink ε` on the points of radius less than `ε`. -/
def expand {X : Type} (ε : ℝ) (c : OpenCone X) : OpenCone X :=
  OpenCone.scale (Real.toNNReal (1 / (ε - OpenCone.radius c))) c

variable {X : Type}

theorem radius_shrink {ε : ℝ} (hε : 0 < ε) (c : OpenCone X) :
    (OpenCone.radius (shrink ε c) : ℝ) =
      ε * OpenCone.radius c / (1 + OpenCone.radius c) := by
  rw [shrink, OpenCone.radius_scale, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
  ring

theorem radius_shrink_lt {ε : ℝ} (hε : 0 < ε) (c : OpenCone X) :
    (OpenCone.radius (shrink ε c) : ℝ) < ε := by
  rw [radius_shrink hε, div_lt_iff₀ (by positivity)]
  nlinarith

theorem radius_expand {ε : ℝ} {c : OpenCone X} (hc : (OpenCone.radius c : ℝ) < ε) :
    (OpenCone.radius (expand ε c) : ℝ) = OpenCone.radius c / (ε - OpenCone.radius c) := by
  have : 0 < ε - OpenCone.radius c := sub_pos.2 hc
  rw [expand, OpenCone.radius_scale, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
  ring

theorem expand_shrink {ε : ℝ} (hε : 0 < ε) (c : OpenCone X) : expand ε (shrink ε c) = c := by
  have h := radius_shrink hε c
  have hlt := sub_pos.2 (radius_shrink_lt hε c)
  rw [expand, shrink, OpenCone.scale_scale]
  rw [show OpenCone.radius (OpenCone.scale (Real.toNNReal (ε / (1 + OpenCone.radius c))) c) =
    OpenCone.radius (shrink ε c) from rfl, ← Real.toNNReal_mul (by positivity)]
  rw [show 1 / (ε - OpenCone.radius (shrink ε c)) * (ε / (1 + OpenCone.radius c)) = 1 by
    rw [h]; field_simp; ring, Real.toNNReal_one, OpenCone.scale_one]

theorem shrink_expand {ε : ℝ} {c : OpenCone X} (hc : (OpenCone.radius c : ℝ) < ε) :
    shrink ε (expand ε c) = c := by
  have h := radius_expand hc
  have hlt := sub_pos.2 hc
  have hε : 0 < ε := lt_of_le_of_lt (OpenCone.radius c).coe_nonneg hc
  rw [shrink, expand, OpenCone.scale_scale]
  rw [show OpenCone.radius (OpenCone.scale (Real.toNNReal (1 / (ε - OpenCone.radius c))) c) =
    OpenCone.radius (expand ε c) from rfl, ← Real.toNNReal_mul (by positivity)]
  rw [show ε / (1 + OpenCone.radius (expand ε c)) * (1 / (ε - OpenCone.radius c)) = 1 by
    rw [h]; field_simp; ring, Real.toNNReal_one, OpenCone.scale_one]

theorem expand_apex (ε : ℝ) : expand ε (OpenCone.apex : OpenCone X) = OpenCone.apex := by
  simp [expand]

theorem shrink_apex (ε : ℝ) : shrink ε (OpenCone.apex : OpenCone X) = OpenCone.apex := by
  simp [shrink]

variable [TopologicalSpace X] [CompactSpace X]

theorem continuous_shrink (ε : ℝ) : Continuous (shrink ε : OpenCone X → OpenCone X) := by
  refine continuous_scale₂.comp (Continuous.prodMk ?_ continuous_id)
  refine continuous_real_toNNReal.comp (continuous_const.div ?_ fun c => by positivity)
  exact continuous_const.add (NNReal.continuous_coe.comp OpenCone.continuous_radius)

theorem continuousOn_expand (ε : ℝ) :
    ContinuousOn (expand ε) {c : OpenCone X | (OpenCone.radius c : ℝ) < ε} := by
  refine continuous_scale₂.comp_continuousOn (ContinuousOn.prodMk ?_ continuousOn_id)
  refine continuous_real_toNNReal.comp_continuousOn
    (continuousOn_const.div ?_ fun c hc => (sub_pos.2 hc).ne')
  exact continuousOn_const.sub (NNReal.continuous_coe.comp OpenCone.continuous_radius).continuousOn

theorem isOpenEmbedding_shrink {ε : ℝ} (hε : 0 < ε) :
    IsOpenEmbedding (shrink ε : OpenCone X → OpenCone X) := by
  let e : OpenPartialHomeomorph (OpenCone X) (OpenCone X) :=
    { toFun := shrink ε
      invFun := expand ε
      source := univ
      target := {c | (OpenCone.radius c : ℝ) < ε}
      map_source' := fun c _ => radius_shrink_lt hε c
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun c _ => expand_shrink hε c
      right_inv' := fun _ hc => shrink_expand hc
      open_source := isOpen_univ
      open_target :=
        isOpen_lt (NNReal.continuous_coe.comp OpenCone.continuous_radius) continuous_const
      continuousOn_toFun := (continuous_shrink ε).continuousOn
      continuousOn_invFun := continuousOn_expand ε }
  exact e.to_isOpenEmbedding rfl

/-- A smooth change of the Euclidean coordinate is `C^k` along the cone-locus for every `k`. -/
theorem along_base {X : Type} [TopologicalSpace X] [CompactSpace X] {k : ℕ} :
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] {U : Set (E × OpenCone X)} {u : E → F} {V : Set E},
      IsOpen V → ContDiffOn ℝ (⊤ : ℕ∞) u V → MapsTo Prod.fst U V →
        ConicallyContDiffAlong k E F U fun x => (u x.1, x.2) := by
  have hcont : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] {U : Set (E × OpenCone X)} {u : E → F} {V : Set E},
      ContDiffOn ℝ (⊤ : ℕ∞) u V → MapsTo Prod.fst U V →
        ContinuousOn (fun x : E × OpenCone X => (u x.1, x.2)) U :=
    fun hu hU => (hu.continuousOn.comp continuousOn_fst hU).prodMk continuousOn_snd
  induction k with
  | zero => exact fun _ hu hU => hcont hu hU
  | succ k ih =>
    intro E F _ _ _ _ U u V hV hu hU
    have hm : MapsTo (fun y : E × E => y.1) {y : E × E | y.1 ∈ V} V := fun y hy => hy
    refine ⟨hcont hu hU, fun _ _ => rfl, fun x => ((u x.1.1, fderiv ℝ u x.1.1 x.1.2), x.2),
      ih (u := fun y : E × E => (u y.1, fderiv ℝ u y.1 y.2)) (hV.preimage continuous_fst)
        ((hu.comp contDiffOn_fst hm).prodMk
          (((hu.fderiv_of_isOpen hV (by simp)).comp contDiffOn_fst hm).clm_apply contDiffOn_snd))
        fun x hx => hU hx, fun x hx => ⟨rfl, ?_⟩⟩
    have hc : Tendsto (fun w : ℝ≥0 × ((E × E) × OpenCone X) => w.2.2)
        (𝓝[quotientDomain U] (0, x)) (𝓝 x.2) :=
      (continuous_snd.snd.tendsto' _ _ rfl).mono_left inf_le_left
    have hs := tendsto_smul_sub_smul
      ((hu.contDiffAt (hV.mem_nhds (hU hx))).hasStrictFDerivAt (by simp)) U x.1.2 x.2
    refine (hs.prodMk_nhds hc).congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    refine Prod.ext ?_ ?_
    · rfl
    · simp only [coneQuotient, coneRay]
      rw [OpenCone.scale_scale, inv_mul_cancel₀ hw.1.ne', OpenCone.scale_one]

/-- A smooth change of the Euclidean coordinate is conically smooth. -/
theorem smoothOn_base {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)
    [CompactSpace X.carrier] {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (E × OpenCone X.carrier)} {u : E → F}
    {V : Set E} (hV : IsOpen V) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u V) (hU : MapsTo Prod.fst U V) :
    conicallySmoothLevel.SmoothOn a a E F U fun x => (u x.1, x.2) := by
  induction hm : a.1 using WellFoundedLT.induction generalizing X a E F with
  | _ m ih =>
  have hlift : ∀ ψ ∈ a.charts, conicallySmoothLevel.SmoothOn ψ.str ψ.str
      (E × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) (F × ℝ × EuclideanSpace ℝ (Fin ψ.dim))
      (ψ.coneChart E ⁻¹' U) fun y => ((u y.1.1, y.1.2.1, y.1.2.2), y.2) := by
    intro ψ hψ
    have := (a.isConicallySmoothAtlas_charts.2.1.1 ψ hψ).1
    exact ih ψ.str.1 (hm ▸ a.rank_lt_of_mem hψ) ψ.str
      (u := fun q : E × ℝ × EuclideanSpace ℝ (Fin ψ.dim) => (u q.1, q.2.1, q.2.2))
      (hV.preimage continuous_fst)
      ((hu.comp contDiffOn_fst fun q hq => hq).prodMk
        (contDiffOn_snd.fst.prodMk contDiffOn_snd.snd))
      (fun y hy => hU hy) rfl
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨(hu.continuousOn.comp continuousOn_fst hU).prodMk continuousOn_snd,
    fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k =>
      along_base hV hu fun x hx => hU hx.1⟩, fun ψ hψ => ?_, fun χ hχ h hh => ?_⟩
  · exact ((smoothOn_coneChart a hψ F univ).comp (hlift ψ hψ) (mapsTo_univ _ _)).congr
      fun y _ => rfl
  · have hemb := isOpenEmbedding_coneChart χ (a.isOpenEmbedding_map hχ) F
    refine ConicalLevel.SmoothOn.of_source (hemb.toIsEmbedding.continuousOn_iff.2
      ((((hu.continuousOn.comp continuousOn_fst hU).prodMk continuousOn_snd).mono
        inter_subset_left).congr hh))
      (fun p hp => χ.apex_notMem_range_coneChart _ hp.2) fun ψ hψ => ?_
    refine (((smoothOn_coneCoordinates a hψ hχ F (coneCoordinates χ (ψ.coneChart F))
      {w | ψ.coneChart F w ∈ range (χ.coneChart F)}
      fun w hw => eqOn_coneCoordinates χ _ hw).comp
      ((hlift ψ hψ).mono (preimage_mono inter_subset_left)) fun y hy => hy.2)).congr
      fun y hy => hemb.injective ?_
    refine (hh hy).trans ?_
    exact (eqOn_coneCoordinates χ (ψ.coneChart F)
      (show ((u y.1.1, y.1.2.1, y.1.2.2), y.2) ∈ ψ.coneChart F ⁻¹' range (χ.coneChart F) from
        hy.2)).symm

/-- A rescaling of the radius which depends on the Euclidean coordinate, is positive off the
cone-locus and is smooth in the coordinate and the logarithm of the radius is conically smooth. -/
theorem smoothOn_radialFamily {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)
    [CompactSpace X.carrier] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (E × OpenCone X.carrier)} {S : Set (E × ℝ≥0)} {q : E × ℝ≥0 → ℝ≥0} (hS : IsOpen S)
    (hq : ContinuousOn q S) (hq0 : ∀ y ∈ S, y.2 ≠ 0 → q y ≠ 0)
    (hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ =>
      Real.log ((q (p.1, Real.toNNReal (Real.exp p.2)) : ℝ) * Real.exp p.2))
      {p | (p.1, Real.toNNReal (Real.exp p.2)) ∈ S})
    (hU : MapsTo (fun x => (x.1, OpenCone.radius x.2)) U S) :
    conicallySmoothLevel.SmoothOn a a E E U
      fun x => (x.1, OpenCone.scale (q (x.1, OpenCone.radius x.2)) x.2) := by
  let u : ∀ n, E × ℝ × EuclideanSpace ℝ (Fin n) → E × ℝ × EuclideanSpace ℝ (Fin n) := fun n p =>
    (p.1, Real.log ((q (p.1, Real.toNNReal (Real.exp p.2.1)) : ℝ) * Real.exp p.2.1), p.2.2)
  have hVo : ∀ n, IsOpen {p : E × ℝ × EuclideanSpace ℝ (Fin n) |
      (p.1, Real.toNNReal (Real.exp p.2.1)) ∈ S} := fun n =>
    hS.preimage (continuous_fst.prodMk
      (continuous_real_toNNReal.comp (Real.continuous_exp.comp continuous_snd.fst)))
  have hu : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (u n) {p | (p.1, Real.toNNReal (Real.exp p.2.1)) ∈ S} :=
    fun n => contDiffOn_fst.prodMk
      ((hd.comp (contDiffOn_fst.prodMk contDiffOn_snd.fst) fun p hp => hp).prodMk
        contDiffOn_snd.snd)
  have hkey : ∀ ψ ∈ a.charts, ∀ y ∈ ψ.coneChart E ⁻¹' U,
      ψ.coneChart E (u ψ.dim y.1, y.2) = ((ψ.coneChart E y).1,
        OpenCone.scale (q ((ψ.coneChart E y).1, OpenCone.radius (ψ.coneChart E y).2))
          (ψ.coneChart E y).2) := by
    intro ψ _ y hy
    have hy' : (y.1.1, Real.toNNReal (Real.exp y.1.2.1)) ∈ S := hU hy
    refine Prod.ext rfl ?_
    simp only [BasicChart.coneChart, u, OpenCone.radius_mk, OpenCone.scale_mk]
    congr 1
    rw [Real.exp_log (mul_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2
        (hq0 _ hy' (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'))) (Real.exp_pos _)),
      Real.toNNReal_mul (NNReal.coe_nonneg _), Real.toNNReal_coe]
  have hlift : ∀ ψ ∈ a.charts, conicallySmoothLevel.SmoothOn ψ.str ψ.str
      (E × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) (E × ℝ × EuclideanSpace ℝ (Fin ψ.dim))
      (ψ.coneChart E ⁻¹' U) fun y => (u ψ.dim y.1, y.2) := fun ψ hψ => by
    have := (a.isConicallySmoothAtlas_charts.2.1.1 ψ hψ).1
    exact smoothOn_base ψ.str (hVo _) (hu _) fun y hy => hU hy
  have hcont := (along_radialFamily (k := 0) (E := E) hq hU).continuousOn
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨hcont, fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k =>
    along_radialFamily hq fun x hx => hU hx.1⟩, fun ψ hψ => ?_, fun χ hχ h hh => ?_⟩
  · exact ((smoothOn_coneChart a hψ E univ).comp (hlift ψ hψ) (mapsTo_univ _ _)).congr
      fun y hy => (hkey ψ hψ y hy).symm
  · have hemb := isOpenEmbedding_coneChart χ (a.isOpenEmbedding_map hχ) E
    refine ConicalLevel.SmoothOn.of_source (hemb.toIsEmbedding.continuousOn_iff.2
      ((hcont.mono inter_subset_left).congr hh)) (fun p hp => ?_) fun ψ hψ => ?_
    · refine χ.apex_notMem_range_coneChart p ?_
      simpa using hp.2
    · refine (((smoothOn_coneCoordinates a hψ hχ E (coneCoordinates χ (ψ.coneChart E))
        {w | ψ.coneChart E w ∈ range (χ.coneChart E)}
        fun w hw => eqOn_coneCoordinates χ _ hw).comp
        ((hlift ψ hψ).mono (preimage_mono inter_subset_left)) fun y hy => ?_)).congr
        fun y hy => hemb.injective ?_
      · show ψ.coneChart E _ ∈ range (χ.coneChart E)
        rw [hkey ψ hψ y hy.1]
        exact hy.2
      · refine (hh hy).trans ((hkey ψ hψ y hy.1).symm.trans ?_)
        refine (eqOn_coneCoordinates χ (ψ.coneChart E) ?_).symm
        show ψ.coneChart E _ ∈ range (χ.coneChart E)
        rw [hkey ψ hψ y hy.1]
        exact hy.2

/-- A rescaling of the radius which is positive off the cone-locus and smooth in the logarithm
of the radius is conically smooth. -/
theorem smoothOn_radial {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)
    [CompactSpace X.carrier] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (E × OpenCone X.carrier)} {S : Set ℝ≥0} {q : ℝ≥0 → ℝ≥0} (hS : IsOpen S)
    (hq : ContinuousOn q S) (hq0 : ∀ s ∈ S, s ≠ 0 → q s ≠ 0)
    (hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.log ((q (Real.toNNReal (Real.exp s)) : ℝ) *
      Real.exp s)) {s | Real.toNNReal (Real.exp s) ∈ S})
    (hU : MapsTo (fun x => OpenCone.radius x.2) U S) :
    conicallySmoothLevel.SmoothOn a a E E U
      fun x => (x.1, OpenCone.scale (q (OpenCone.radius x.2)) x.2) :=
  smoothOn_radialFamily a (q := fun y => q y.2) (S := Prod.snd ⁻¹' S) (hS.preimage continuous_snd)
    (hq.comp continuousOn_snd fun y hy => hy) (fun y hy => hq0 y.2 hy)
    (hd.comp contDiffOn_snd fun p hp => hp) fun x hx => hU hx

/-- Shrinking the radii below `ε` is conically smooth. -/
theorem smoothOn_shrink {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)
    [CompactSpace X.carrier] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ}
    (hε : 0 < ε) :
    conicallySmoothLevel.SmoothOn a a E E univ fun z => (z.1, shrink ε z.2) := by
  refine smoothOn_radial a (S := univ)
    (q := fun s => Real.toNNReal (ε / (1 + s))) isOpen_univ
    (continuous_real_toNNReal.comp (continuous_const.div
      (continuous_const.add NNReal.continuous_coe)
      fun s => (show (0 : ℝ) < 1 + s by positivity).ne')).continuousOn
    (fun s _ _ => (Real.toNNReal_pos.2 (by positivity)).ne') ?_ (mapsTo_univ _ _)
  refine ContDiff.contDiffOn ?_
  have h : (fun s : ℝ => Real.log ((Real.toNNReal (ε / (1 + Real.toNNReal (Real.exp s))) : ℝ) *
      Real.exp s)) = fun s => Real.log (ε / (1 + Real.exp s) * Real.exp s) := by
    funext s
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (Real.exp_pos s).le]
  rw [h]
  exact (((contDiff_const.div (contDiff_const.add Real.contDiff_exp)
    fun s => (add_pos one_pos (Real.exp_pos s)).ne').mul Real.contDiff_exp).log
    fun s => (mul_pos (div_pos hε (add_pos one_pos (Real.exp_pos s))) (Real.exp_pos s)).ne')

/-- The inverse of shrinking is conically smooth on the radii less than `ε`. -/
theorem smoothOn_expand {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)
    [CompactSpace X.carrier] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : ℝ) :
    conicallySmoothLevel.SmoothOn a a E E {z | (OpenCone.radius z.2 : ℝ) < ε}
      fun z => (z.1, expand ε z.2) := by
  refine smoothOn_radial a (S := {s | (s : ℝ) < ε})
    (q := fun s => Real.toNNReal (1 / (ε - s))) (isOpen_lt NNReal.continuous_coe continuous_const)
    (continuous_real_toNNReal.comp_continuousOn (continuousOn_const.div
      (continuousOn_const.sub NNReal.continuous_coe.continuousOn) fun s hs => (sub_pos.2 hs).ne'))
    (fun s hs _ => (Real.toNNReal_pos.2 (one_div_pos.2 (sub_pos.2 hs))).ne') ?_ fun z hz => hz
  have hS : ∀ s ∈ {s : ℝ | Real.toNNReal (Real.exp s) ∈ {s : ℝ≥0 | (s : ℝ) < ε}},
      0 < ε - Real.exp s := fun s hs => by
    have hs' : ((Real.toNNReal (Real.exp s) : ℝ≥0) : ℝ) < ε := hs
    rw [Real.coe_toNNReal _ (Real.exp_pos s).le] at hs'
    exact sub_pos.2 hs'
  refine ContDiffOn.congr ?_ fun s hs => (show _ = Real.log (1 / (ε - Real.exp s) * Real.exp s) by
    rw [Real.coe_toNNReal (Real.exp s) (Real.exp_pos s).le,
      Real.coe_toNNReal _ (one_div_pos.2 (hS s hs)).le])
  exact ((contDiffOn_const.div (contDiffOn_const.sub Real.contDiff_exp.contDiffOn)
    fun s hs => (hS s hs).ne').mul Real.contDiff_exp.contDiffOn).log
    fun s hs => (mul_pos (one_div_pos.2 (hS s hs)) (Real.exp_pos s)).ne'

end Topology.Conical
