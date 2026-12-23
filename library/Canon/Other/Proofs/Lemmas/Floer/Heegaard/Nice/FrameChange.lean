import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy

/-!
# The map of a system does not depend on the frame

Two frames of one system pass each circle by monotone changes of the time. A dart is fixed by the
half of the axis into which its edge leaves and by its parity, so the change carries the darts
at a time to those at the new time, and the edge involutions are the same.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_timeChange`: the change of time;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.edgeStep_congr`: the edge involutions are equal.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  (F G : H.CurveFrame o)

/-- The signs in a quadrant along an axis. -/
theorem sgn_mul_axisMap_of_mem {a σ v : Bool} {x : EuclideanSpace ℝ (Fin 2)}
    (h : x ∈ openQuadrant (quad a σ v)) : 0 < sgn σ * axisMap a x 0 := by
  obtain ⟨h0, h1⟩ := h
  cases a <;> cases σ <;> cases v <;> simp [quad, quadrant, axisMap] at h0 h1 ⊢ <;>
    linarith

variable {F} in
/-- Just after a dart the core is on the half axis of its quadrant. -/
theorem DartAt.eventually_axisMap {a : Bool} {i : Fin m} {t : ℝ} {σ v σ₀ v₀ : Bool} {d : H.Dart}
    (h : F.DartAt a i t σ v d) (hq : quad a σ₀ v₀ = d.2) :
    ∀ᶠ u in 𝓝[≠] 0, 0 < sgn σ * u →
      0 < sgn σ₀ * axisMap a ((dartChart F.isTransverse d.1).chart (F.core a i (t + u))) 0 := by
  set c := dartChart F.isTransverse d.1
  have hband : Continuous fun u : ℝ => F.core a i (t + u) :=
    ((F.continuous_band a i).comp (Continuous.prodMk_left 0)).comp (by fun_prop)
  have hsrc : ∀ᶠ u in 𝓝[≠] 0, F.core a i (t + u) ∈ c.chart.source :=
    nhdsWithin_le_nhds (hband.continuousAt.eventually_mem
      (c.chart.open_source.mem_nhds (by simpa [← h.1] using c.mem_source)))
  have hone : ∀ᶠ u in 𝓝[≠] (0 : ℝ), |u| < 1 := nhdsWithin_le_nhds
    (continuous_abs.continuousAt.eventually_mem (Iio_mem_nhds (by norm_num)))
  filter_upwards [h.2, hsrc, hone, self_mem_nhdsWithin] with u hu hs hu1 hu0 hpos
  set z := F.core a i (t + u) with hz
  set g : ℝ → ℝ := fun w => sgn σ₀ * axisMap a (c.chart (F.band a i (t + u, w))) 0
  have hg : Tendsto (fun w => g (sgn v * w)) (𝓝[>] 0) (𝓝 (g 0)) := by
    refine Tendsto.comp (g := g) (f := fun w : ℝ => sgn v * w) (ContinuousAt.tendsto ?_)
      (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)))
    refine continuousAt_const.mul (((PiLp.continuous_apply 2 _ 0).comp
      (axisMap a).continuous).continuousAt.comp ?_)
    exact ContinuousAt.comp (f := fun w => F.band a i (t + u, w)) (c.chart.continuousAt hs)
      ((F.continuous_band a i).comp (Continuous.prodMk_right _)).continuousAt
  have hge : 0 ≤ g 0 := ge_of_tendsto hg (by
    filter_upwards [(tendsto_sgn_mul v).eventually hu, eventually_sgn_mul_pos v] with w hw hwp
    exact (sgn_mul_axisMap_of_mem (hq ▸ (hw hpos hwp).2)).le)
  refine lt_of_le_of_ne hge fun he => ?_
  have h0 : axisMap a (c.chart z) 0 = 0 := by
    cases σ₀ <;> simpa [g, hz] using he.symm
  have hzc : c.chart z = c.chart d.1 := by
    rw [c.apply_eq_zero]
    ext l
    cases a
    · have h1 := (c.beta_iff _ hs).1 (F.core_mem_circleUnion false i _)
      rw [(axisMap_false_apply _).1] at h0
      fin_cases l <;> simp [h0, h1]
    · have h1 := (c.alpha_iff _ hs).1 (F.core_mem_circleUnion true i _)
      simp only [axisMap, ContinuousLinearMap.id_apply] at h0
      fin_cases l <;> simp [h0, h1]
  obtain ⟨-, n, hn⟩ := F.eq_of_core_eq (h.1.symm.trans
    (c.chart.injOn hs c.mem_source hzc).symm)
  have hn' : (n : ℝ) = u := by linarith
  have hn0 : n = 0 := by
    have h1 : |(n : ℝ)| < 1 := hn' ▸ hu1
    rw [abs_lt] at h1
    have h2 : ((-1 : ℤ) : ℝ) < n ∧ (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; exact h1
    rw [Int.cast_lt, Int.cast_lt] at h2
    omega
  exact hu0 (by simp [← hn', hn0])

/-- The change of time `φ` from the frame `F` to the frame `G` along a circle, increasing when
`ε` is true. -/
structure IsTimeChange (a : Bool) (i : Fin m) (φ : ℝ → ℝ) (ε : Bool) : Prop where
  continuous : Continuous φ
  strictMono : StrictMono fun x => sgn ε * φ x
  surjective : Surjective φ
  core_eq : ∀ x, G.core a i (φ x) = F.core a i x

/-- Two frames differ by a change of time. -/
theorem exists_timeChange [T2Space S] (a : Bool) (i : Fin m) :
    ∃ φ ε, F.IsTimeChange G a i φ ε := by
  let γ : (H.CurveFrame o) → SimpleClosedCurve (𝓡 2) S := fun K =>
    { toFun := fun t => K.band a i (t, 0)
      contMDiff_toFun := (K.isOrientedBand a i).1.contMDiff.comp
        (contDiff_id.prodMk contDiff_const).contMDiff
      periodic := fun t => (K.isOrientedBand a i).1.periodic t 0
      injective_mod := fun s t h => (K.eq_of_band_eq h).2
      immersion := fun t h => by
        have hc := mfderiv_comp (g := K.band a i) (f := fun s : ℝ => (s, (0 : ℝ))) t
          ((K.isOrientedBand a i).1.contMDiff.mdifferentiableAt (by simp))
          (((contDiff_id.prodMk contDiff_const).contMDiff :
            ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => (s, (0 : ℝ))).mdifferentiableAt (by simp))
        have hd : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (s, (0 : ℝ))) t (1 : ℝ) = (1, 0) := by
          rw [mfderiv_eq_fderiv,
            ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ))).hasFDerivAt.fderiv]
          exact one_smul ℝ _
        rw [show (fun s => K.band a i (s, (0 : ℝ))) = K.band a i ∘ fun s : ℝ => (s, (0 : ℝ))
          from rfl, hc] at h
        have h' := ((K.isOrientedBand a i).1.bijective_mfderiv _).1 (h.trans (map_zero _).symm)
        exact one_ne_zero (congrArg Prod.fst (hd.symm.trans h')) }
  obtain ⟨φ, hφ, he⟩ := SimpleClosedCurve.exists_eq_reparam (γ := γ F) (δ := γ G) (by
    rintro _ ⟨t, rfl⟩
    show F.core a i t ∈ range fun s => G.core a i s
    rw [G.range_core]
    exact F.core_mem_circle a i t)
  obtain ⟨n, hn, hφn⟩ := hφ.exists_shift
  have hc := hφ.contDiff.continuous
  obtain ⟨ε, hε⟩ : ∃ ε : Bool, StrictMono fun x => sgn ε * φ x := by
    rcases hc.strictMono_of_inj hφ.injective with h | h
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simpa using h.neg⟩
  refine ⟨φ, ε, hc, hε, fun w => ?_, fun x => congrFun he x⟩
  obtain ⟨t, l, hl⟩ := hφ.exists_eq_add_int w
  obtain ⟨d, hd, hdl⟩ := hφ.apply_add_int
  refine ⟨t + ((l * d : ℤ) : ℝ), ?_⟩
  rw [hdl, hl]
  rcases hd with rfl | rfl <;> simp

variable {F G} {a : Bool} {i : Fin m} {φ : ℝ → ℝ} {ε : Bool}

namespace IsTimeChange

/-- A change of time keeps the times of crossings. -/
theorem mem_times_iff (h : F.IsTimeChange G a i φ ε) (x : ℝ) :
    φ x ∈ G.times a i ↔ x ∈ F.times a i := by
  simp only [times, mem_ofPred_eq, h.core_eq]

/-- A change of time turns directions by its sign. -/
theorem sgn_mul_sub (h : F.IsTimeChange G a i φ ε) {σ : Bool} {x y : ℝ} :
    0 < sgn (ε == σ) * (φ y - φ x) ↔ 0 < sgn σ * (y - x) := by
  have h1 := h.strictMono.lt_iff_lt (a := x) (b := y)
  have h2 := h.strictMono.lt_iff_lt (a := y) (b := x)
  cases σ <;> cases ε <;> simp at h1 h2 ⊢ <;> constructor <;> intro h3 <;>
    first
      | linarith [h1.1 (by linarith)]
      | linarith [h2.1 (by linarith)]
      | linarith [h1.2 (by linarith)]
      | linarith [h2.2 (by linarith)]

/-- The change of time carries the darts at a time to those at the new one. -/
theorem dartAt (h : F.IsTimeChange G a i φ ε) {t : ℝ} {σ v : Bool} {d : H.Dart}
    (hd : F.DartAt a i t σ v d) : G.DartAt a i (φ t) (ε == σ) (ε == v) d := by
  obtain ⟨i', s, τ, w, hs⟩ := G.exists_dartAt a d
  obtain ⟨rfl, n, hn⟩ := G.eq_of_core_eq ((hs.1.symm.trans hd.1).trans (h.core_eq t).symm)
  replace hs : G.DartAt a i' (φ t) τ w d := hn ▸ hs.add_int n
  obtain ⟨σ₀, v₀, hq⟩ := exists_quad_eq a d.2
  have hτ : τ = (ε == σ) := by
    by_contra hne
    have hf := hs.flip_direction
    rw [show (!τ) = (ε == σ) by cases τ <;> cases ε <;> cases σ <;> simp_all] at hf
    have hq' : quad a (!σ₀) v₀ = (H.flipDart (!a) d).2 := by
      simp only [flipDart, quad_not_left, hq]
    have hφ : Tendsto (fun u => φ (t + u) - φ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (((h.continuous.comp (continuous_const.add continuous_id)).sub
          continuous_const).tendsto' 0 0 (by simp)), eventually_nhdsWithin_of_forall
            fun u hu he => hu ?_⟩
      have he' : φ (t + u) = φ t := sub_eq_zero.1 he
      simpa using h.strictMono.injective (a₁ := t + u) (a₂ := t) (by simp [he'])
    obtain ⟨u, ⟨h1, h2⟩, hu⟩ := (((tendsto_sgn_mul σ).eventually
      ((hd.eventually_axisMap hq).and
        (hφ.eventually (hf.eventually_axisMap hq')))).and (eventually_sgn_mul_pos σ)).exists
    have h3 := h1 hu
    have h4 := h2 (h.sgn_mul_sub.2 (by simpa using hu))
    rw [add_sub_cancel, h.core_eq] at h4
    change 0 < _ * axisMap a ((dartChart G.isTransverse d.1).chart _) 0 at h4
    cases σ₀ <;> simp at h3 h4 <;> linarith
  subst hτ
  have hw : w = (ε == v) := by
    have := hd.parity.symm.trans hs.parity
    revert this
    cases a <;> cases ε <;> cases σ <;> cases v <;> cases w <;> simp
  exact hw ▸ hs

/-- A change of time keeps intervals free of crossings. -/
theorem freeBetween (h : F.IsTimeChange G a i φ ε) {σ : Bool} {t t' : ℝ}
    (hf : F.FreeBetween a i σ t t') : G.FreeBetween a i (ε == σ) (φ t) (φ t') := fun x h1 h2 => by
  obtain ⟨y, rfl⟩ := h.surjective x
  rw [h.mem_times_iff]
  exact hf y (h.sgn_mul_sub.1 h1) (h.sgn_mul_sub.1 h2)

/-- The change of time carries edges to edges. -/
theorem onEdge (h : F.IsTimeChange G a i φ ε) {u : ℝ} {v : Bool} {d : H.Dart}
    (hd : F.OnEdge a i u v d) : G.OnEdge a i (φ u) (ε == v) d := by
  obtain ⟨hu, t, σ, hlt, hfree, hdt⟩ := hd
  exact ⟨(h.mem_times_iff u).not.2 hu, φ t, ε == σ, h.sgn_mul_sub.2 hlt, h.freeBetween hfree,
    h.dartAt hdt⟩

end IsTimeChange

variable [T2Space S]

/-- Darts joined in one frame are joined in every frame. -/
theorem Joined.of_frame (G : H.CurveFrame o) {d d' : H.Dart} (h : F.Joined a d d') :
    G.Joined a d d' := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd'⟩ := h
  obtain ⟨φ, ε, hφ⟩ := F.exists_timeChange G a i
  refine ⟨i, φ t, φ t', ε == σ, ε == v, hφ.sgn_mul_sub.2 hlt, hφ.freeBetween hfree,
    hφ.dartAt hd, ?_⟩
  rw [show (!(ε == σ)) = (ε == !σ) by cases ε <;> cases σ <;> rfl]
  exact hφ.dartAt hd'

/-- The edge involutions are the same in every frame. -/
theorem edgeStep_congr (F G : H.CurveFrame o) (a : Bool) : F.edgeStep a = G.edgeStep a :=
  funext fun d => (edgeStep_eq ((joined_edgeStep (F := F) a d).of_frame G)).symm

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
