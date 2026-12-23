import Canon.Surface.TrainTrack.DoubleCover
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Covering.Basic

/-!
# The orientation cover of a train track is a double covering

Each point of the track has two orientations, exchanged by the involution, and near each point the
tangent line has a continuous direction, so that the projection is a covering map.
-/

open Filter Set Topology
open scoped Manifold InnerProductSpace

universe u

noncomputable section

namespace Surface.TrainTrack

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace ModelPlane S] [IsManifold (𝓡 2) 1 S] {τ : TrainTrack S}

/-- The tangent vectors at a point of the track are the multiples of any one non-zero of them. -/
theorem isTangent_iff_mem_span {x : S} (hx : x ∈ τ.carrier) {v w : ModelPlane} (hv : v ≠ 0)
    (hvt : τ.IsTangent x v) : τ.IsTangent x w ↔ w ∈ Submodule.span ℝ {v} := by
  obtain ⟨u, hu, hline⟩ := τ.exists_posTangentConeAt_eq hx
  have h (z : ModelPlane) : τ.IsTangent x z ↔ z ∈ Submodule.span ℝ {u} := by
    rw [IsTangent, hline]; rfl
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ((h v).1 hvt)
  rw [h w, Submodule.span_singleton_smul_eq (IsUnit.mk0 a (smul_ne_zero_iff.1 hv).1)]

/-- Every point of the track has a non-zero tangent vector. -/
theorem exists_isTangent {x : S} (hx : x ∈ τ.carrier) : ∃ v : ModelPlane, v ≠ 0 ∧ τ.IsTangent x v := by
  obtain ⟨u, hu, hline⟩ := τ.exists_posTangentConeAt_eq hx
  exact ⟨u, hu, by rw [IsTangent, hline]; exact Submodule.mem_span_singleton_self u⟩

/-- A vector on the ray of its negative is zero. -/
theorem eq_zero_of_sameRay_neg {v : ModelPlane} (h : SameRay ℝ v (-v)) : v = 0 := by
  rcases h with h | h | ⟨a, b, ha, hb, h⟩
  · exact h
  · exact neg_eq_zero.1 h
  · rw [smul_neg, eq_neg_iff_add_eq_zero, ← add_smul] at h
    exact (smul_eq_zero.1 h).resolve_left (by linarith)

namespace OrientationCover

/-- Two tangent vectors give the same orientation exactly when they lie on one ray at one point. -/
theorem mk_eq_mk_iff {p q : τ.tangentVectors} :
    (Quot.mk _ p : τ.OrientationCover) = Quot.mk _ q ↔
      p.1.proj = q.1.proj ∧ SameRay ℝ (p.1.2 : ModelPlane) q.1.2 := by
  refine Quot.eq.trans ⟨fun h => ?_, fun h => Relation.EqvGen.rel _ _ h⟩
  induction h with
  | rel _ _ h => exact h
  | refl x => exact ⟨rfl, SameRay.refl _⟩
  | symm _ _ _ h => exact ⟨h.1.symm, h.2.symm⟩
  | trans _ y _ _ _ h h' =>
    exact ⟨h.1.trans h'.1, h.2.trans h'.2 fun e => absurd e y.2.2.1⟩

/-- The projection is onto the track. -/
theorem proj_surjective : Function.Surjective (proj : τ.OrientationCover → τ.carrier) := by
  rintro ⟨x, hx⟩
  obtain ⟨v, hv, hvt⟩ := exists_isTangent hx
  exact ⟨Quot.mk _ ⟨⟨x, v⟩, hx, hv, hvt⟩, rfl⟩

/-- The involution has no fixed point. -/
theorem involution_ne (ξ : τ.OrientationCover) : involution ξ ≠ ξ := by
  induction ξ using Quot.ind with
  | mk p =>
    intro h
    exact p.2.2.1 (eq_zero_of_sameRay_neg (mk_eq_mk_iff.1 h).2.symm)

/-- Over a point of the track lie an orientation and its opposite, and nothing else. -/
theorem eq_or_eq_involution {ξ η : τ.OrientationCover} (h : proj ξ = proj η) :
    η = ξ ∨ η = involution ξ := by
  induction ξ using Quot.ind with
  | mk p =>
    induction η using Quot.ind with
    | mk q =>
      obtain ⟨⟨x, v⟩, hx, hv, hvt⟩ := p
      obtain ⟨⟨y, w⟩, hy, hw, hwt⟩ := q
      obtain rfl : x = y := congrArg Subtype.val h
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((isTangent_iff_mem_span hx hv hvt).1 hwt)
      have ha : a • (v : ModelPlane) = w := ha
      rcases lt_trichotomy a 0 with ha0 | rfl | ha0
      · refine Or.inr (mk_eq_mk_iff.2 ⟨rfl, ?_⟩)
        show SameRay ℝ w (-v)
        rw [← ha, show a • v = (-a) • -v by rw [neg_smul_neg]]
        exact SameRay.sameRay_pos_smul_left _ (neg_pos.2 ha0)
      · exact absurd (ha.symm.trans (zero_smul ℝ (v : ModelPlane))) hw
      · refine Or.inl (mk_eq_mk_iff.2 ⟨rfl, ?_⟩)
        show SameRay ℝ w v
        rw [← ha]
        exact SameRay.sameRay_pos_smul_left _ ha0

end OrientationCover

/-- The change of tangent coordinates from the chart at `x` to the chart at `y`, at `y`. -/
abbrev toFibre (x y : S) : ModelPlane →L[ℝ] ModelPlane := tangentCoordChange (𝓡 2) x y y

/-- An arc of the track, read in the chart at `x`, has tangent velocity. -/
theorem isTangent_toFibre {x y : S} (hy : y ∈ (chartAt ModelPlane x).source) {f : ℝ → ModelPlane} {w : ModelPlane} {t : ℝ}
    (hf : HasDerivAt f w t) (hft : f t = chartAt ModelPlane x y)
    (hmem : ∀ᶠ s in 𝓝[>] t, f s ∈ chartAt ModelPlane x '' (τ.carrier ∩ (chartAt ModelPlane x).source)) :
    τ.IsTangent y (toFibre x y w) := by
  have hchange : HasFDerivAt (chartAt ModelPlane y ∘ (chartAt ModelPlane x).symm) (toFibre x y) (f t) := by
    have := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 2) (x := x) (y := y) (z := y)
      (by simpa using hy)
    simpa [Function.comp_def, hft] using this
  have hg : HasDerivAt (fun s => chartAt ModelPlane y ((chartAt ModelPlane x).symm (f s))) (toFibre x y w) t :=
    hchange.comp_hasDerivAt t hf
  have hnear : ∀ᶠ s in 𝓝[>] t, chartAt ModelPlane y ((chartAt ModelPlane x).symm (f s)) ∈
      chartAt ModelPlane y '' (τ.carrier ∩ (chartAt ModelPlane y).source) := by
    have hc : Tendsto (fun s => (chartAt ModelPlane x).symm (f s)) (𝓝[>] t) (𝓝 y) := by
      have h := ((chartAt ModelPlane x).continuousAt_symm ((chartAt ModelPlane x).map_source hy)).tendsto
      rw [(chartAt ModelPlane x).left_inv hy] at h
      exact h.comp ((hft ▸ hf.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
    filter_upwards [hmem, hc.eventually ((chartAt ModelPlane y).open_source.mem_nhds (mem_chart_source ModelPlane y))]
      with s ⟨z, ⟨hz, hzs⟩, hzf⟩ hs
    refine ⟨_, ⟨?_, hs⟩, rfl⟩
    rw [← hzf, (chartAt ModelPlane x).left_inv hzs]
    exact hz
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hnear
  have hpos : 0 < δ - t := sub_pos.2 hδ
  have hh : HasDerivAt (fun s => chartAt ModelPlane y ((chartAt ModelPlane x).symm (f (t + (δ - t) * s))))
      ((δ - t) • toFibre x y w) 0 := by
    have hlin : HasDerivAt (fun s => t + (δ - t) * s) (δ - t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (δ - t)).const_add t
    exact HasDerivAt.scomp (h := fun s => t + (δ - t) * s) (0 : ℝ)
      (show HasDerivAt _ (toFibre x y w) (t + (δ - t) * 0) by rw [mul_zero, add_zero]; exact hg) hlin
  have := smul_deriv_mem_posTangentConeAt hh (s := chartAt ModelPlane y '' (τ.carrier ∩ (chartAt ModelPlane y).source))
    (fun s hs => hsub (a := t + (δ - t) * s) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
    (inv_nonneg.2 hpos.le)
  rwa [mul_zero, add_zero, hft, (chartAt ModelPlane x).left_inv hy, smul_smul, inv_mul_cancel₀ hpos.ne',
    one_smul] at this

/-- Near each point of a track there is a continuous tangent direction, read in the chart there
and normalised against a fixed vector. -/
theorem exists_direction (τ : TrainTrack S) {x : S} (hx : x ∈ τ.carrier) :
    ∃ (W : Set S) (u : ModelPlane) (w : S → ModelPlane), IsOpen W ∧ x ∈ W ∧ W ⊆ (chartAt ModelPlane x).source ∧
      ContinuousOn w (τ.carrier ∩ W) ∧
      ∀ y ∈ τ.carrier ∩ W, ⟪u, w y⟫_ℝ = 1 ∧ τ.IsTangent y (toFibre x y (w y)) := by
  obtain ⟨U, n, c, v, hU, hxU, hUs, -, heq, harc, hdisj, ⟨i, -, -⟩, -⟩ := τ.isGraph.2.1 x hx
  set e := chartAt ModelPlane x
  have hv : v ≠ 0 := fun h => by
    obtain ⟨a, ha⟩ := (harc i).2.2.2.2
    exact (harc i).2.2.1 0 (by rw [ha, h, smul_zero])
  let u : ModelPlane := (‖v‖ ^ 2)⁻¹ • v
  have huv : ⟪u, v⟫_ℝ = 1 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hv))]
  let g (m : Fin n) (t : ℝ) : ModelPlane := (⟪u, deriv (c m) t⟫_ℝ)⁻¹ • deriv (c m) t
  have hg0 (m : Fin n) : ⟪u, deriv (c m) 0⟫_ℝ ≠ 0 ∧ g m 0 = v := by
    obtain ⟨a, ha⟩ := (harc m).2.2.2.2
    have ha0 : a ≠ 0 := fun h => (harc m).2.2.1 0 (by rw [ha, h, zero_smul])
    constructor
    · rwa [ha, real_inner_smul_right, huv, mul_one]
    · show (⟪u, deriv (c m) 0⟫_ℝ)⁻¹ • deriv (c m) 0 = v
      rw [ha, real_inner_smul_right, huv, mul_one, inv_smul_smul₀ ha0]
  have hinner (m : Fin n) : Continuous fun t => ⟪u, deriv (c m) t⟫_ℝ :=
    continuous_const.inner (ContDiff.continuous_deriv_one (harc m).2.1)
  obtain ⟨δ, hδ, hne⟩ : ∃ δ ∈ Ioo (0 : ℝ) 1,
      ∀ m, ∀ t ∈ Icc (0 : ℝ) δ, ⟪u, deriv (c m) t⟫_ℝ ≠ 0 := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 ∧ ∀ m, ⟪u, deriv (c m) t⟫_ℝ ≠ 0 :=
      (gt_mem_nhds one_pos).and (eventually_all.2 fun m =>
        (hinner m).continuousAt.eventually_ne (hg0 m).1)
    obtain ⟨η, hη, hsub⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨η / 2, ⟨by linarith, (hsub ?_).1⟩, fun m t ht => (hsub ?_).2 m⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]; linarith
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2]
  let K (m : Fin n) : Set ModelPlane := c m '' Icc 0 δ
  have hI : Icc (0 : ℝ) δ ⊆ Icc 0 1 := Icc_subset_Icc_right hδ.2.le
  have hagree : ∀ m m', ∀ t ∈ Icc (0 : ℝ) δ, ∀ t' ∈ Icc (0 : ℝ) δ, c m t = c m' t' →
      g m t = g m' t' := by
    intro m m' t ht t' ht' h
    rcases ht.1.eq_or_lt with rfl | htp
    · rw [(harc m).1, ← (harc m').1] at h
      rw [← (harc m').2.2.2.1 (left_mem_Icc.2 zero_le_one) (hI ht') h, (hg0 m).2, (hg0 m').2]
    rcases ht'.1.eq_or_lt with rfl | htp'
    · rw [(harc m').1, ← (harc m).1] at h
      rw [(harc m).2.2.2.1 (hI ht) (left_mem_Icc.2 zero_le_one) h, (hg0 m).2, (hg0 m').2]
    obtain rfl : m = m' := by
      by_contra hne'
      exact Set.disjoint_left.1 (hdisj hne') ⟨t, ⟨htp, ht.2.trans_lt hδ.2⟩, rfl⟩
        ⟨t', ⟨htp', ht'.2.trans_lt hδ.2⟩, h.symm⟩
    rw [(harc m).2.2.2.1 (hI ht) (hI ht') h]
  classical
  let w0 : ModelPlane → ModelPlane := fun z =>
    if h : ∃ p : Fin n × ℝ, p.2 ∈ Icc 0 δ ∧ c p.1 p.2 = z then g h.choose.1 h.choose.2 else 0
  have hw0 : ∀ m, ∀ t ∈ Icc (0 : ℝ) δ, w0 (c m t) = g m t := fun m t ht => by
    have h : ∃ p : Fin n × ℝ, p.2 ∈ Icc 0 δ ∧ c p.1 p.2 = c m t := ⟨(m, t), ht, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    exact hagree _ _ _ h.choose_spec.1 t ht h.choose_spec.2
  have hK : ∀ m, ContinuousOn w0 (K m) := fun m => by
    have hemb : IsClosedEmbedding fun t : Icc (0 : ℝ) δ => c m t :=
      ((harc m).2.1.continuous.comp continuous_subtype_val).isClosedEmbedding fun s t h =>
        Subtype.ext ((harc m).2.2.2.1 (hI s.2) (hI t.2) h)
    have hr : K m = range fun t : Icc (0 : ℝ) δ => c m t := image_eq_range (c m) (Icc 0 δ)
    rw [hr, continuousOn_iff_continuous_domRestrict, ← hemb.isEmbedding.toHomeomorph.comp_continuous_iff']
    refine Continuous.congr ?_ fun t => (hw0 m t.1 t.2).symm
    exact continuousOn_iff_continuous_domRestrict.1 (((hinner m).continuousOn.inv₀ (hne m)).smul
      (ContDiff.continuous_deriv_one (harc m).2.1).continuousOn)
  have hKc : ∀ m, IsClosed (K m) := fun m =>
    (isCompact_Icc.image (harc m).2.1.continuous).isClosed
  let F : Set ModelPlane := ⋃ m, c m '' Icc δ 1
  have hF : IsClosed F :=
    isClosed_iUnion_of_finite fun m => (isCompact_Icc.image (harc m).2.1.continuous).isClosed
  have hxF : e x ∉ F := by
    simp only [F, mem_iUnion, not_exists]
    rintro m ⟨t, ht, h⟩
    rw [← (harc m).1] at h
    have := (harc m).2.2.2.1 ⟨hδ.1.le.trans ht.1, ht.2⟩ (left_mem_Icc.2 zero_le_one) h
    linarith [ht.1, hδ.1]
  refine ⟨U ∩ (e.source ∩ e ⁻¹' Fᶜ), u, fun y => w0 (e y),
    hU.inter (e.continuousOn.isOpen_inter_preimage e.open_source hF.isOpen_compl),
    ⟨hxU, mem_chart_source ModelPlane x, hxF⟩, fun y hy => hy.2.1, ?_, ?_⟩
  · have hmap : MapsTo e (τ.carrier ∩ (U ∩ (e.source ∩ e ⁻¹' Fᶜ))) (⋃ m, K m) := by
      rintro y ⟨hy, hyU, -, hyF⟩
      have : e y ∈ e '' (τ.carrier ∩ U) := mem_image_of_mem e ⟨hy, hyU⟩
      rw [heq] at this
      rcases this with h | h
      · exact mem_iUnion.2 ⟨i, 0, ⟨le_rfl, hδ.1.le⟩, by rw [(harc i).1, h]⟩
      · obtain ⟨m, t, ht, h⟩ := mem_iUnion.1 h
        refine mem_iUnion.2 ⟨m, t, ⟨ht.1.le, ?_⟩, h⟩
        by_contra hlt
        exact hyF (mem_iUnion.2 ⟨m, t, ⟨(not_le.1 hlt).le, ht.2.le⟩, h⟩)
    exact ((locallyFinite_of_finite K).continuousOn_iUnion hKc hK).comp
      (e.continuousOn.mono fun y hy => hy.2.2.1) hmap
  · rintro y ⟨hy, hyU, hys, hyF⟩
    obtain ⟨m, t, ht, h⟩ : ∃ m, ∃ t ∈ Icc (0 : ℝ) δ, c m t = e y := by
      have : e y ∈ e '' (τ.carrier ∩ U) := mem_image_of_mem e ⟨hy, hyU⟩
      rw [heq] at this
      rcases this with h | h
      · exact ⟨i, 0, ⟨le_rfl, hδ.1.le⟩, by rw [(harc i).1, h]⟩
      · obtain ⟨m, t, ht, h⟩ := mem_iUnion.1 h
        refine ⟨m, t, ⟨ht.1.le, ?_⟩, h⟩
        by_contra hlt
        exact hyF (mem_iUnion.2 ⟨m, t, ⟨(not_le.1 hlt).le, ht.2.le⟩, h⟩)
    show ⟪u, w0 (e y)⟫_ℝ = 1 ∧ τ.IsTangent y (toFibre x y (w0 (e y)))
    rw [← h, hw0 m t ht]
    refine ⟨by rw [real_inner_smul_right, inv_mul_cancel₀ (hne m t ht)], ?_⟩
    have hmem : ∀ᶠ s in 𝓝[>] t, c m s ∈ e '' (τ.carrier ∩ e.source) := by
      filter_upwards [Ioo_mem_nhdsGT (show t < 1 from ht.2.trans_lt hδ.2)] with s hs
      have : c m s ∈ e '' (τ.carrier ∩ U) := by
        rw [heq]
        exact mem_insert_of_mem _ (mem_iUnion.2 ⟨m, s, ⟨ht.1.trans_lt hs.1, hs.2⟩, rfl⟩)
      exact image_mono (inter_subset_inter_right _ hUs) this
    have h0 := isTangent_toFibre hys ((harc m).2.1.differentiable one_ne_zero t).hasDerivAt h hmem
    have hw : τ.IsTangent y ((⟪u, deriv (c m) t⟫_ℝ)⁻¹ • toFibre x y (deriv (c m) t)) := by
      obtain ⟨z, -, hline⟩ := τ.exists_posTangentConeAt_eq hy
      rw [IsTangent, hline] at h0 ⊢
      exact Submodule.smul_mem _ _ h0
    simpa only [g, map_smul] using hw

namespace OrientationCover

/-- The projection of the orientation cover is a covering map, with two sheets. -/
theorem isCoveringMap_proj : IsCoveringMap (proj : τ.OrientationCover → τ.carrier) := by
  intro x
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Bool) ?_
  obtain ⟨W, u, w, hW, hxW, hWs, hwc, hw⟩ := τ.exists_direction x.2
  let T := trivializationAt ModelPlane (TangentSpace (𝓡 2) : S → Type _) (x : S)
  let A : Set τ.tangentVectors := {p | p.1.proj ∈ W}
  let Φ : τ.tangentVectors → ℝ := fun p => ⟪u, (T p.1).2⟫_ℝ
  have hcomp : ∀ {y : S}, y ∈ W → ∀ a : ModelPlane,
      tangentCoordChange (𝓡 2) y (x : S) y (toFibre (x : S) y a) = a := fun {y} hy a => by
    rw [toFibre, tangentCoordChange_comp (by simp [hWs hy]), tangentCoordChange_self]
    simp [hWs hy]
  have hne : ∀ {y : S}, y ∈ τ.carrier ∩ W → toFibre (x : S) y (w y) ≠ 0 := fun {y} hy h => by
    have := hcomp hy.2 (w y)
    rw [h, map_zero] at this
    simpa [← this] using (hw y hy).1
  have hΦ : ∀ p ∈ A, Φ p ≠ 0 ∧ (p.1.2 : ModelPlane) = Φ p • toFibre (x : S) p.1.proj (w p.1.proj) := by
    rintro p hp
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((isTangent_iff_mem_span p.2.1
      (hne ⟨p.2.1, hp⟩) (hw _ ⟨p.2.1, hp⟩).2).1 p.2.2.2)
    have h : Φ p = a := by
      show ⟪u, tangentCoordChange (𝓡 2) p.1.proj (x : S) p.1.proj p.1.2⟫_ℝ = a
      rw [← ha, map_smul, hcomp hp, real_inner_smul_right, (hw _ ⟨p.2.1, hp⟩).1, mul_one]
    exact ⟨fun h0 => p.2.2.1 (ha.symm.trans (by rw [← h, h0]; exact zero_smul ℝ _)), by rw [h, ha]⟩
  let N : Set τ.carrier := Subtype.val ⁻¹' W
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  let σ : N × Bool → proj (τ := τ) ⁻¹' N := fun q =>
    ⟨Quot.mk _ ⟨⟨q.1.1.1, toFibre (x : S) q.1.1.1 (sgn q.2 • w q.1.1.1)⟩, q.1.1.2, by
      rw [map_smul]
      exact smul_ne_zero (by cases q.2 <;> simp [sgn]) (hne ⟨q.1.1.2, q.1.2⟩), by
      rw [map_smul, isTangent_iff_mem_span q.1.1.2 (hne ⟨q.1.1.2, q.1.2⟩)
        (hw _ ⟨q.1.1.2, q.1.2⟩).2]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩, q.1.2⟩
  have hσmk : ∀ (p : τ.tangentVectors) (hp : p ∈ A) (b : Bool), (0 < sgn b * Φ p) →
      (σ (⟨⟨p.1.proj, p.2.1⟩, hp⟩, b)).1 = Quot.mk _ p := fun p hp b hb => by
    refine mk_eq_mk_iff.2 ⟨rfl, ?_⟩
    show SameRay ℝ (toFibre (x : S) p.1.proj (sgn b • w p.1.proj)) (p.1.2 : ModelPlane)
    rw [(hΦ p hp).2, map_smul]
    have hs : sgn b ≠ 0 := by cases b <;> simp [sgn]
    conv_rhs => rw [show Φ p = (Φ p / sgn b) * sgn b from (div_mul_cancel₀ _ hs).symm, ← smul_smul]
    exact SameRay.sameRay_pos_smul_right _ (by cases b <;> simp [sgn] at hb ⊢ <;> linarith)
  have hσb : Function.Bijective σ := by
    constructor
    · rintro ⟨y, b⟩ ⟨y', b'⟩ h
      have h := mk_eq_mk_iff.1 (congrArg Subtype.val h)
      obtain rfl : y = y' := Subtype.ext (Subtype.ext h.1)
      refine Prod.ext rfl ?_
      by_contra hb
      have h2 := h.2
      simp only [map_smul] at h2
      cases b <;> cases b'
      · exact hb rfl
      · simp only [sgn, Bool.false_eq_true, if_false, if_true, neg_smul, one_smul] at h2
        exact hne ⟨y.1.2, y.2⟩ (eq_zero_of_sameRay_neg h2.symm)
      · simp only [sgn, Bool.false_eq_true, if_false, if_true, neg_smul, one_smul] at h2
        exact hne ⟨y.1.2, y.2⟩ (eq_zero_of_sameRay_neg h2)
      · exact hb rfl
    · rintro ⟨ξ, hξ⟩
      induction ξ using Quot.ind with
      | mk p =>
        rcases lt_or_gt_of_ne (hΦ p hξ).1 with h | h
        · exact ⟨(⟨⟨p.1.proj, p.2.1⟩, hξ⟩, false), Subtype.ext (hσmk p hξ false (by simp [sgn, h]))⟩
        · exact ⟨(⟨⟨p.1.proj, p.2.1⟩, hξ⟩, true), Subtype.ext (hσmk p hξ true (by simp [sgn, h]))⟩
  have hσc : Continuous σ := by
    refine (continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)).subtype_mk _
    have hb : Continuous fun q : N × Bool => (q.1.1.1, sgn q.2 • w q.1.1.1) := by
      refine ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).prodMk
        (((continuous_of_discreteTopology (f := sgn)).comp continuous_snd).smul ?_)
      exact hwc.comp_continuous ((continuous_subtype_val.comp continuous_subtype_val).comp
        continuous_fst) fun q => ⟨q.1.1.2, q.1.2⟩
    refine (T.continuousOn_symm.comp_continuous hb fun q => ⟨hWs q.1.2, trivial⟩).congr fun q => ?_
    refine T.injOn ?_ (hWs q.1.2) ?_
    · exact T.map_target (x := (_, _)) ⟨hWs q.1.2, trivial⟩
    · show T ⟨q.1.1.1, T.symm q.1.1.1 _⟩ = _
      rw [T.apply_mk_symm (hWs q.1.2)]
      exact Prod.ext rfl (hcomp q.1.2 _).symm
  have hσo : IsOpenMap σ := by
    refine IsOpenMap.of_sections fun q => ?_
    let ψ : proj (τ := τ) ⁻¹' N → N × Bool := (Equiv.ofBijective σ hσb).symm
    refine ⟨ψ, Continuous.continuousAt ?_, (Equiv.ofBijective σ hσb).symm_apply_apply q,
      (Equiv.ofBijective σ hσb).apply_symm_apply⟩
    have hq : IsQuotientMap ((proj (τ := τ) ⁻¹' N).restrictPreimage (Quot.mk _)) :=
      isQuotientMap_quot_mk.restrictPreimage_isOpen
        ((hW.preimage continuous_subtype_val).preimage proj.continuous)
    rw [hq.continuous_iff]
    have heqψ : ∀ p : Quot.mk _ ⁻¹' (proj (τ := τ) ⁻¹' N),
        ψ ⟨Quot.mk _ p.1, p.2⟩ = (⟨⟨p.1.1.proj, p.1.2.1⟩, p.2⟩, decide (0 < Φ p.1)) := fun p => by
      refine hσb.1 (((Equiv.ofBijective σ hσb).apply_symm_apply _).trans (Subtype.ext ?_))
      refine (hσmk p.1 p.2 _ ?_).symm
      rcases lt_or_gt_of_ne (hΦ p.1 p.2).1 with h | h
      · simp [sgn, h.not_gt, h]
      · simp [sgn, h]
    refine Continuous.congr ?_ fun p => (heqψ p).symm
    refine Continuous.prodMk (((((FiberBundle.continuous_proj ModelPlane (TangentSpace (𝓡 2) : S → Type _)).comp
      continuous_subtype_val).comp continuous_subtype_val).subtype_mk _).subtype_mk _) ?_
    have hΦc : Continuous fun p : Quot.mk _ ⁻¹' (proj (τ := τ) ⁻¹' N) => Φ p.1 :=
      continuous_const.inner (continuous_snd.comp (T.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun p => T.mem_source.2 (hWs p.2)))
    rw [continuous_discrete_rng]
    intro b
    cases b
    · convert isOpen_lt hΦc (continuous_const (y := (0 : ℝ))) using 1
      ext p
      have := (hΦ p.1 p.2).1
      simp only [mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, not_lt, mem_setOf_eq]
      exact ⟨fun h => lt_of_le_of_ne h this, le_of_lt⟩
    · convert isOpen_lt (continuous_const (y := (0 : ℝ))) hΦc using 1
      ext p
      simp
  refine ⟨inferInstance, N, hxW, hW.preimage continuous_subtype_val,
    (hW.preimage continuous_subtype_val).preimage proj.continuous,
    ((Equiv.ofBijective σ hσb).toHomeomorphOfContinuousOpen hσc hσo).symm, fun ξ => ?_⟩
  conv_rhs => rw [← (Equiv.ofBijective σ hσb).apply_symm_apply ξ]
  rfl

end OrientationCover

end Surface.TrainTrack
