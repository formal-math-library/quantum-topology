/-
Every loop at a marked point has the classes of a loop with straight ends in a chart.
-/
import Canon.Lemmas.Skein.EdgeClass.StraightLoop

/-!
# Existence of the standard loop of a loop at a marked point

Turn the germs fully, change the parameter so that near the ends it is a multiple of the distance
from the marked point, and scale the chart down: the loop becomes a standard loop of the boundary
skein relation.  The classes of the bands over it do not change.

## Main results

* `Skein.EdgeClass.exists_isBendRoom`: room to turn the germs;
* `Skein.EdgeClass.exists_reparam`: the change of the parameter;
* `Skein.EdgeClass.exists_isStandardLoop`: the standard loop.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.EdgeClass

open HalfPlaneBand Real LoopExchange

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
  {z : S → EuclideanSpace ℝ (Fin 2)} {P : Set S} {γ : ℝ → S}
  {q q₀ q₁ : ℝ → EuclideanSpace ℝ (Fin 2)} {G G₀ G₁ : ℝ → ℝ} {w w₀ w₁ δ : ℝ}

/-- **There is room to turn the germs** of a loop whose first germ is below its second. -/
theorem exists_isBendRoom [T2Space S] (hψ : IsOrientedHalfDisc o ψ) (h0 : γ 0 = ψ 0)
    (hγ : LoopCurve (𝓡∂ 2) P γ) (hg₀ : IsGerm ψ z γ q₀ G₀ w₀)
    (hg₁ : IsGerm ψ z (fun t => γ (1 - t)) q₁ G₁ w₁) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hord : ∀ r ∈ Ioc 0 r₀, G₀ r < G₁ r) :
    ∃ δ, IsBendRoom ψ z γ q₀ q₁ G₀ G₁ w₀ w₁ δ := by
  obtain ⟨a, b, c, d⟩ : 0 < w₀ ∧ 0 < w₁ ∧ w₀ ≤ 1 / 8 ∧ w₁ ≤ 1 / 8 :=
    ⟨hg₀.pos, hg₁.pos, hg₀.le, hg₁.le⟩
  have hK : IsClosed (ψ ⁻¹' (γ '' Icc w₀ (1 - w₁))) :=
    ((isCompact_Icc.image_of_continuousOn (hγ.smooth.continuousOn.mono
      (Icc_subset_Icc a.le (by linarith)))).isClosed).preimage hψ.1.continuous
  have h0K : (0 : EuclideanHalfSpace 2) ∉ ψ ⁻¹' (γ '' Icc w₀ (1 - w₁)) := by
    rintro ⟨t, ht, e⟩
    exact hγ.apply_ne_of_mem_Ioo ⟨a.trans_le ht.1, by linarith [ht.2]⟩ (e.trans h0.symm)
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ x : EuclideanHalfSpace 2, ‖x.val‖ < ε →
      ψ x ∉ γ '' Icc w₀ (1 - w₁) := by
    obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype _ (0 : EuclideanHalfSpace 2) _).1
      (hK.isOpen_compl.mem_nhds h0K)
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    refine ⟨ε, hε, fun x hx => hts (hεt ?_)⟩
    show dist x.val (0 : EuclideanHalfSpace 2).val < ε
    rw [show (0 : EuclideanHalfSpace 2).val = 0 from rfl, dist_zero_right]
    exact hx
  have p₀ : 0 < radius q₀ (w₀ / 2) := mul_pos (by linarith)
    (norm_pos_iff.2 (HalfPolar.ne_zero (hg₀.eq _ ⟨by linarith, by linarith⟩).2))
  have p₁ : 0 < radius q₁ (w₁ / 2) := mul_pos (by linarith)
    (norm_pos_iff.2 (HalfPolar.ne_zero (hg₁.eq _ ⟨by linarith, by linarith⟩).2))
  set R := min (min (radius q₀ (w₀ / 2)) (radius q₁ (w₁ / 2))) (min (min r₀ 1) (ε / 2))
  have hR : 0 < R := lt_min (lt_min p₀ p₁) (lt_min (lt_min hr₀ one_pos) (by linarith))
  have e8 : 8 * (R / 8) = R := by ring
  refine ⟨R / 8, hg₀, hg₁, by linarith, ?_, ?_, ?_, fun r hr => ?_, fun t ht => ?_⟩
  · rw [e8]
    linarith [(min_le_right (min (radius q₀ (w₀ / 2)) (radius q₁ (w₁ / 2)))
      (min (min r₀ 1) (ε / 2))).trans ((min_le_left _ _).trans (min_le_right r₀ 1))]
  · rw [e8]; exact (min_le_left _ _).trans (min_le_left _ _)
  · rw [e8]; exact (min_le_left _ _).trans (min_le_right _ _)
  · rw [e8] at hr
    exact hord r ⟨hr.1,
      hr.2.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
  · rw [e8]
    rintro ⟨x, hx, e⟩
    refine hball x ?_ ⟨t, ht, e.symm⟩
    have : R ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [show ‖x.val‖ ≤ R from hx]

/-- The parameter at which the germ has the distance `c t`, for `c t` up to its length. -/
theorem exists_radius_inverse (h : IsGerm ψ z γ q G w) {c : ℝ} (hc : 0 < c)
    (hle : c * (5 / 16) ≤ radius q w) :
    ∃ A : ℝ → ℝ, ContDiffOn ℝ ∞ A (Icc 0 (5 / 16)) ∧ A 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) (5 / 16), A t ∈ Icc 0 w ∧ radius q (A t) = c * t) ∧
      ∀ t ∈ Icc (0 : ℝ) (5 / 16), 0 < derivWithin A (Icc 0 (5 / 16)) t := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) (5 / 16), c * t ∈ Icc 0 (radius q w) := fun t ht =>
    ⟨mul_nonneg hc.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hc.le).trans hle⟩
  choose! g hg hgr using h.surj
  have hrs : ContDiffOn ℝ ∞ (radius q) (Icc 0 w) := fun t ht =>
    contDiffWithinAt_id.mul
      ((contDiffAt_norm ℝ (HalfPolar.ne_zero (h.eq t ht).2)).comp_contDiffWithinAt t
        (h.smooth t ht))
  have hgc : ContinuousOn g (Icc 0 (radius q w)) := by
    have hgI : MapsTo g (Icc 0 (radius q w)) (Icc 0 w) := fun r hr => hg r hr
    have hemb := ((continuousOn_iff_continuous_domRestrict.1 hrs.continuousOn).isClosedEmbedding
      fun a b e => Subtype.ext (h.mono.injOn a.2 b.2 e)).isEmbedding
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_subtype_val.comp (f := hgI.restrict g _ _) (hemb.continuous_iff.2 ?_)
    exact continuous_subtype_val.congr fun r => (hgr r r.2).symm
  have hRw : 0 < radius q w :=
    mul_pos h.pos (norm_pos_iff.2 (HalfPolar.ne_zero (h.eq w ⟨h.pos.le, le_rfl⟩).2))
  have hgs : ContDiffOn ℝ ∞ g (Icc 0 (radius q w)) := by
    refine Surface.contDiffOn_of_leftInverse (uniqueDiffOn_Icc h.pos) (uniqueDiffOn_Icc hRw) hrs
      hgc (fun r hr => hg r hr) hgr fun x hx => ?_
    refine ⟨(ContinuousLinearEquiv.unitsEquivAut ℝ)
      (Units.mk0 _ (h.deriv_pos x hx).ne'), ?_⟩
    refine ContinuousLinearMap.ext_ring ?_
    simp [derivWithin]
  have hA : ContDiffOn ℝ ∞ (fun t => g (c * t)) (Icc 0 (5 / 16)) :=
    hgs.comp (contDiff_const.mul contDiff_id).contDiffOn hmem
  have h0 : g (c * 0) = 0 := h.mono.injOn (hg _ (hmem 0 ⟨le_rfl, by norm_num⟩))
    ⟨le_rfl, h.pos.le⟩ (by rw [hgr _ (hmem 0 ⟨le_rfl, by norm_num⟩)]; simp [radius])
  refine ⟨fun t => g (c * t), hA, h0, fun t ht => ⟨hg _ (hmem t ht), hgr _ (hmem t ht)⟩,
    fun t ht => ?_⟩
  have hmaps : MapsTo (fun t => g (c * t)) (Icc 0 (5 / 16)) (Icc 0 w) := fun t ht =>
    hg _ (hmem t ht)
  have h1 := ((hrs.differentiableOn (by simp) _ (hmaps ht)).hasDerivWithinAt.comp t
    (hA.differentiableOn (by simp) t ht).hasDerivWithinAt hmaps)
  have h2 : HasDerivWithinAt (fun s => radius q (g (c * s))) c (Icc 0 (5 / 16)) t := by
    refine (((hasDerivAt_id t).const_mul c).hasDerivWithinAt.congr_deriv (mul_one c)).congr
      (fun s hs => hgr _ (hmem s hs)) (hgr _ (hmem t ht))
  have he := (uniqueDiffOn_Icc (by norm_num) t ht).eq_deriv _ h1 h2
  have hp := h.deriv_pos _ (hmaps ht)
  nlinarith

/-- **The change of the parameter**: it follows two increasing functions below the identity at
the two ends of `[0, 1]`, and is the identity in the middle. -/
theorem exists_reparam {A B : ℝ → ℝ} (hA : ContDiffOn ℝ ∞ A (Icc 0 (5 / 16)))
    (hB : ContDiffOn ℝ ∞ B (Icc 0 (5 / 16))) (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hA' : ∀ t ∈ Icc (0 : ℝ) (5 / 16), A t ≤ 1 / 8 ∧ 0 < derivWithin A (Icc 0 (5 / 16)) t)
    (hB' : ∀ t ∈ Icc (0 : ℝ) (5 / 16), B t ≤ 1 / 8 ∧ 0 < derivWithin B (Icc 0 (5 / 16)) t) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Icc 0 1) ∧ StrictMonoOn θ (Icc 0 1) ∧
      BijOn θ (Icc 0 1) (Icc 0 1) ∧ θ 0 = 0 ∧ θ 1 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, derivWithin θ (Icc 0 1) t ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) (3 / 16), θ t = A t ∧ θ (1 - t) = 1 - B t := by
  set χ : ℝ → ℝ := fun t => smoothTransition (16 * t - 3) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hχ1 : ∀ t, 1 / 4 ≤ t → χ t = 1 := fun t ht => smoothTransition.one_of_one_le (by linarith)
  have hχ0 : ∀ t, t ≤ 3 / 16 → χ t = 0 := fun t ht => smoothTransition.zero_of_nonpos (by linarith)
  have blend : ∀ {C : ℝ → ℝ}, ContDiffOn ℝ ∞ C (Icc 0 (5 / 16)) →
      (∀ t ∈ Icc (0 : ℝ) (5 / 16), C t ≤ 1 / 8 ∧ 0 < derivWithin C (Icc 0 (5 / 16)) t) →
      ∀ t ∈ Icc (0 : ℝ) (5 / 16), ∃ d > 0,
        HasDerivWithinAt (fun s => (1 - χ s) * C s + χ s * s) d (Icc 0 (5 / 16)) t := by
    intro C hC hC' t ht
    have hd := (hχs.differentiable (by simp) t).hasDerivAt
    have h := ((hd.const_sub 1).hasDerivWithinAt (s := Icc 0 (5 / 16))).mul
      (hC.differentiableOn (by simp) t ht).hasDerivWithinAt |>.add
        (hd.hasDerivWithinAt.mul (hasDerivWithinAt_id t _))
    refine ⟨_, ?_, h⟩
    obtain ⟨h1, h2⟩ := hC' t ht
    have hχd : 0 ≤ deriv χ t :=
      (smoothTransition.monotone.comp fun a b hab => by linarith).deriv_nonneg
    have hm : χ t ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have hprod : 0 ≤ deriv χ t * (t - C t) := by
      rcases lt_or_ge t (3 / 16) with ht3 | ht3
      · have : deriv χ t = 0 := ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Iio_mem_nhds ht3) fun s hs => hχ0 s (le_of_lt hs))).deriv
        rw [this, zero_mul]
      · exact mul_nonneg hχd (by linarith)
    simp only [id, mul_one]
    rcases hm.2.eq_or_lt with e | e
    · rw [e]
      linarith
    · nlinarith [mul_pos (sub_pos.2 e) h2, hm.1]
  set fA : ℝ → ℝ := fun s => (1 - χ s) * A s + χ s * s with hfA
  set fB : ℝ → ℝ := fun s => (1 - χ s) * B s + χ s * s with hfB
  set θ : ℝ → ℝ := fun t => if t ≤ 1 / 4 then fA t else if t < 3 / 4 then t else 1 - fB (1 - t)
  have eA : ∀ t, t < 3 / 4 → 1 / 4 ≤ t → θ t = t := fun t h1 h2 => by
    show ite _ _ _ = t
    split_ifs with h
    · simp only [hfA, hχ1 t h2]; ring
    · rfl
  have eA' : ∀ t, t ≤ 5 / 16 → θ t = fA t := fun t ht => by
    show ite _ _ _ = fA t
    split_ifs with h h'
    · rfl
    · simp only [hfA, hχ1 t (le_of_lt (not_le.1 h))]; ring
    · linarith
  have eB : ∀ t, 11 / 16 ≤ t → θ t = 1 - fB (1 - t) := fun t ht => by
    show ite _ _ _ = _
    split_ifs with h h'
    · linarith
    · simp only [hfB, hχ1 (1 - t) (by linarith)]; ring
    · rfl
  have hfAs : ContDiffOn ℝ ∞ fA (Icc 0 (5 / 16)) :=
    ((contDiff_const.sub hχs).contDiffOn.mul hA).add (hχs.mul contDiff_id).contDiffOn
  have hfBs : ContDiffOn ℝ ∞ (fun t => 1 - fB (1 - t)) (Icc (11 / 16) 1) :=
    contDiffOn_const.sub ((((contDiff_const.sub hχs).contDiffOn.mul hB).add
      (hχs.mul contDiff_id).contDiffOn).comp (contDiff_const.sub contDiff_id).contDiffOn
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have local3 : ∀ t ∈ Icc (0 : ℝ) 1,
      (t < 5 / 16 ∧ 𝓝[Icc 0 1] t = 𝓝[Icc 0 (5 / 16)] t ∧ θ =ᶠ[𝓝[Icc 0 1] t] fA) ∨
      (t ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ θ =ᶠ[𝓝[Icc 0 1] t] id) ∨
      (11 / 16 < t ∧ 𝓝[Icc 0 1] t = 𝓝[Icc (11 / 16) 1] t ∧
        θ =ᶠ[𝓝[Icc 0 1] t] fun t => 1 - fB (1 - t)) := by
    intro t ht
    rcases lt_or_ge t (5 / 16) with h1 | h1
    · refine Or.inl ⟨h1, le_antisymm (nhdsWithin_le_iff.2 ?_)
        (nhdsWithin_mono _ (Icc_subset_Icc le_rfl (by norm_num))), ?_⟩
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h1)] with s hs hs'
        exact ⟨hs.1, le_of_lt hs'⟩
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with s hs using eA' s (le_of_lt hs)
    rcases le_or_gt t (11 / 16) with h2 | h2
    · refine Or.inr (Or.inl ⟨⟨by linarith, by linarith⟩, ?_⟩)
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show (1 / 4 : ℝ) < t by linarith)
        (show t < 3 / 4 by linarith))] with s hs using eA s hs.2 hs.1.le
    · refine Or.inr (Or.inr ⟨h2, le_antisymm (nhdsWithin_le_iff.2 ?_)
        (nhdsWithin_mono _ (Icc_subset_Icc (by norm_num) le_rfl)), ?_⟩)
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h2)] with s hs hs'
        exact ⟨le_of_lt hs', hs.2⟩
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h2)] with s hs using eB s (le_of_lt hs)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d > 0, HasDerivWithinAt θ d (Icc 0 1) t := by
    intro t ht
    rcases local3 t ht with ⟨h1, hn, he⟩ | ⟨h1, he⟩ | ⟨h1, hn, he⟩
    · obtain ⟨d, hd, hdd⟩ := blend hA hA' t ⟨ht.1, h1.le⟩
      refine ⟨d, hd, HasDerivWithinAt.congr_of_eventuallyEq ?_ he (eA' t h1.le)⟩
      exact hdd.mono_of_mem_nhdsWithin (hn ▸ self_mem_nhdsWithin)
    · exact ⟨1, one_pos, (hasDerivWithinAt_id t _).congr_of_eventuallyEq he
        (eA t h1.2 h1.1.le)⟩
    · obtain ⟨d, hd, hdd⟩ := blend hB hB' (1 - t) ⟨by linarith [ht.2], by linarith⟩
      refine ⟨d, hd, HasDerivWithinAt.congr_of_eventuallyEq ?_ he (eB t h1.le)⟩
      have hs := hdd.comp t (((hasDerivAt_id t).const_sub 1).hasDerivWithinAt
        (s := Icc (11 / 16) 1)) fun s hs =>
          ⟨by linarith [hs.2], by linarith [hs.1]⟩
      refine ((hs.const_sub 1).congr_deriv (by simp)).mono_of_mem_nhdsWithin
        (hn ▸ self_mem_nhdsWithin)
  choose d hd hdd using hderiv
  have hθs : ContDiffOn ℝ ∞ θ (Icc 0 1) := by
    intro t ht
    rcases local3 t ht with ⟨h1, hn, he⟩ | ⟨h1, he⟩ | ⟨h1, hn, he⟩
    · exact ((hfAs t ⟨ht.1, h1.le⟩).mono_of_mem_nhdsWithin (hn ▸ self_mem_nhdsWithin))
        |>.congr_of_eventuallyEq he (eA' t h1.le)
    · exact contDiffWithinAt_id.congr_of_eventuallyEq he (eA t h1.2 h1.1.le)
    · exact ((hfBs t ⟨h1.le, ht.2⟩).mono_of_mem_nhdsWithin (hn ▸ self_mem_nhdsWithin))
        |>.congr_of_eventuallyEq he (eB t h1.le)
  have hmono : StrictMonoOn θ (Icc 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) hθs.continuousOn
      (f' := fun t => derivWithin θ (Icc 0 1) t) (fun t ht => ?_) fun t ht => ?_
    · exact (hθs.differentiableOn (by simp) t (interior_subset ht)).hasDerivWithinAt.mono
        interior_subset
    · rw [(hdd t (interior_subset ht)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one t (interior_subset ht))]
      exact hd t _
  have h00 : θ 0 = 0 := by
    rw [eA' 0 (by norm_num), hfA]; simp [hA0]
  have h11 : θ 1 = 1 := by
    rw [eB 1 (by norm_num), hfB]; simp [hB0]
  refine ⟨θ, hθs, hmono, ⟨fun t ht => ⟨?_, ?_⟩, hmono.injOn, fun y hy => ?_⟩, h00, h11,
    fun t ht => ?_, fun t ht => ⟨?_, ?_⟩⟩
  · exact h00 ▸ hmono.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1
  · exact h11 ▸ hmono.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2
  · exact intermediate_value_Icc zero_le_one hθs.continuousOn (by rwa [h00, h11])
  · rw [(hdd t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    exact (hd t ht).ne'
  · rw [eA' t (by linarith [ht.2]), hfA]; simp [hχ0 t ht.2]
  · rw [eB (1 - t) (by linarith [ht.2]), hfB]; simp [hχ0 t ht.2]

/-- The chart scaled by `δ` is an oriented half-disc chart. -/
theorem exists_scaled (hψ : IsOrientedHalfDisc o ψ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ ψ' : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ' ∧
      ∀ x : EuclideanHalfSpace 2, ψ' x = ψ (pt (δ * x.1 0) (δ * x.1 1)) := by
  let g : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun x =>
    ⟨δ • x.1, by show 0 ≤ δ * x.1 0; exact mul_nonneg hδ.le x.2⟩
  have hgc : Continuous g := (continuous_subtype_val.const_smul δ).subtype_mk _
  have hgdiff : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => δ • y := contDiff_const_smul δ
  have hgmodel : ∀ y ∈ range (𝓡∂ 2), (𝓡∂ 2) (g ((𝓡∂ 2).symm y)) = δ • y := by
    rintro _ ⟨x, rfl⟩
    rw [(𝓡∂ 2).left_inv]
    rfl
  have hgs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ g := by
    rw [Manifold.contMDiff_modelSpace_iff]
    exact hgdiff.contDiffOn.congr fun y hy => hgmodel y hy
  have hgp : halfPlaneOrientation.Preserves halfPlaneOrientation g := by
    refine (Manifold.Orientation.preserves_ofModel_iff _ hgc (hgdiff.differentiable (by simp))
      hgmodel).2 fun x => ?_
    rw [((hasFDerivAt_id (𝕜 := ℝ) ((𝓡∂ 2) x)).const_smul δ).fderiv (f := fun y => δ • y),
      ContinuousLinearMap.toLinearMap_smul,
      LinearMap.det_smul, finrank_euclideanSpace_fin]
    simp [pow_pos hδ 2]
  have hgpt : ∀ x, g x = pt (δ * x.1 0) (δ * x.1 1) := fun x => by
    refine PuncturedHalfPlane.ext_val ?_ ?_
    · rw [pt_val_zero, max_eq_left (mul_nonneg hδ.le x.2)]; rfl
    · rw [pt_val_one]; rfl
  refine ⟨fun x => ψ (g x), ⟨hψ.1.comp hgs, fun x => (hψ.2.1 (g x)).comp (hgp x)
    (hψ.1.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp)), ?_, fun x => ?_⟩,
    fun x => by simp only [hgpt]⟩
  · have hg : ∀ x ∈ standardHalfDisc, g x ∈ standardHalfDisc := fun x hx k => by
      show |δ * x.1 k| ≤ 3
      rw [abs_mul, abs_of_pos hδ]
      exact (mul_le_of_le_one_left (abs_nonneg _) hδ1).trans (hx k)
    intro x hx y hy e
    have h := congrArg Subtype.val (hψ.2.2.1 (hg x hx) (hg y hy) e)
    exact Subtype.ext (smul_right_injective _ hδ.ne' h)
  · rw [hψ.2.2.2]
    show δ * x.1 0 = 0 ↔ _
    simp [hδ.ne']

/-- **The standard loop** of a loop whose first germ is below its second: the bands over it have
the same classes. -/
theorem exists_isStandardLoop [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hzψ : ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) → z (ψ x) = x.val)
    (hzW : ∀ y ∈ ψ '' {x | ∀ k, |x.val k| < 2}, 0 ≤ z y 0 ∧ ψ (pt (z y 0) (z y 1)) = y ∧
      (y ∈ (𝓡∂ 2).boundary S ↔ z y 0 = 0))
    (h0 : γ 0 = ψ 0) (hγ : LoopCurve (𝓡∂ 2) P γ) (hg₀ : IsGerm ψ z γ q₀ G₀ w₀)
    (hg₁ : IsGerm ψ z (fun t => γ (1 - t)) q₁ G₁ w₁) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hord : ∀ r ∈ Ioc 0 r₀, G₀ r < G₁ r) :
    ∃ (ψ' : EuclideanHalfSpace 2 → S) (γ' : ℝ → S) (h' : LoopCurve (𝓡∂ 2) P γ'),
      IsOrientedHalfDisc o ψ' ∧ IsStandardLoop ψ' γ' P ∧
      ∀ (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|),
        (Quot.mk _ (arcTangle (hγ.isTangleParam_band hh) () ()) :
            StatedTangle.Class (𝓡∂ 2) P Unit) =
          Quot.mk _ (arcTangle (h'.isTangleParam_band hh) () ()) := by
  obtain ⟨δ, hr⟩ := exists_isBendRoom hψ h0 hγ hg₀ hg₁ hr₀ hord
  obtain ⟨a, b, c, d⟩ := hr.bounds
  obtain ⟨hs0, hs1⟩ := straightSlope_mem
  have hδ := hr.pos
  set κ : ℝ := 8 * √2 * δ with hκ
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2p : 0 < √2 := by positivity
  have h2b : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hκp : 0 < κ := by positivity
  have hκle : κ * (5 / 16) ≤ 8 * δ := by rw [hκ]; nlinarith
  have hRw : ∀ {q : ℝ → EuclideanSpace ℝ (Fin 2)} {G : ℝ → ℝ} {w : ℝ} {γ : ℝ → S},
      IsGerm ψ z γ q G w → 8 * δ ≤ radius q (w / 2) → κ * (5 / 16) ≤ radius q w := fun h h' =>
    hκle.trans (h'.trans (h.mono.monotoneOn ⟨by linarith [h.pos], by linarith [h.pos]⟩
      ⟨h.pos.le, le_rfl⟩ (by linarith [h.pos])))
  obtain ⟨A, hA, hA0, hA1, hA2⟩ := exists_radius_inverse hg₀ hκp (hRw hg₀ hr.le₀)
  obtain ⟨B, hB, hB0, hB1, hB2⟩ := exists_radius_inverse hg₁ hκp (hRw hg₁ hr.le₁)
  obtain ⟨θ, hθ, hθm, hθb, hθ0, hθ1, hθd, hθe⟩ := exists_reparam hA hB hA0 hB0
    (fun t ht => ⟨(hA1 t ht).1.2.trans c, hA2 t ht⟩) fun t ht => ⟨(hB1 t ht).1.2.trans d, hB2 t ht⟩
  set β := bendCurve ψ γ q₀ q₁ w₀ w₁ δ 1 with hβ
  have hloop : LoopCurve (𝓡∂ 2) P β := loopCurve_bendCurve hψ hzψ hzW hr h0 hγ 1
  have hIoo : MapsTo θ (Ioo 0 1) (Ioo 0 1) := fun t ht =>
    ⟨hθ0 ▸ hθm (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1,
      hθ1 ▸ hθm (Ioo_subset_Icc_self ht) (right_mem_Icc.2 zero_le_one) ht.2⟩
  have hcomp : LoopCurve (𝓡∂ 2) P (β ∘ θ) := by
    refine ⟨hloop.smooth.comp hθ.contMDiffOn hθb.mapsTo, fun t ht h => ?_,
      hloop.injOn.comp (hθb.injOn.mono Ioo_subset_Icc_self) hIoo, fun t ht => ?_, ?_, ?_⟩
    · have hm := (hθ.differentiableOn (by simp) t ht).hasDerivWithinAt.hasFDerivWithinAt
      have hd := (hloop.smooth.mdifferentiableOn (by simp) (θ t) (hθb.mapsTo ht))
      have hc := hd.hasMFDerivWithinAt.comp t hm.hasMFDerivWithinAt hθb.mapsTo
      rw [hc.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_Icc zero_lt_one t ht))] at h
      refine hloop.immersed (θ t) (hθb.mapsTo ht) (ContinuousLinearMap.ext fun (v : ℝ) => ?_)
      set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) β (Icc 0 1) (θ t)
      have e : L (derivWithin θ (Icc 0 1) t) = 0 := by
        have h' := (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) h :)
        change L ((ContinuousLinearMap.toSpanSingleton ℝ (derivWithin θ (Icc 0 1) t)) 1) = 0 at h'
        simpa using h'
      show L v = 0
      have hv : (v : ℝ) = ((v : ℝ) / derivWithin θ (Icc 0 1) t) • derivWithin θ (Icc 0 1) t := by
        rw [smul_eq_mul, div_mul_cancel₀ _ (hθd t ht)]
      rw [hv, map_smul, e, smul_zero]
    · rw [Function.comp_apply, hloop.boundary_iff _ (hθb.mapsTo ht)]
      refine or_congr ⟨fun e => hθb.injOn ht (left_mem_Icc.2 zero_le_one) (e.trans hθ0.symm),
        fun e => e ▸ hθ0⟩ ⟨fun e => hθb.injOn ht (right_mem_Icc.2 zero_le_one) (e.trans hθ1.symm),
        fun e => e ▸ hθ1⟩
    · show β (θ 0) ∈ P
      rw [hθ0]
      exact hloop.mem
    · show β (θ 1) = β (θ 0)
      rw [hθ0, hθ1]
      exact hloop.closed
  obtain ⟨ψ', hψ', hψ'e⟩ := exists_scaled hψ hδ (by linarith [hr.small])
  have hpt : ∀ r : ℝ, 0 ≤ r →
      pt (HalfPolar.point r straightSlope 0) (HalfPolar.point r straightSlope 1) =
        pt (r / √2) (r / √2) ∧
      pt (HalfPolar.point r (-straightSlope) 0) (HalfPolar.point r (-straightSlope) 1) =
        pt (r / √2) (-(r / √2)) := fun r hr => by
    constructor <;> simp [(point_straightSlope r).1, (point_straightSlope r).2]
  have hscale : ∀ t : ℝ, 0 ≤ t → κ * t / √2 = δ * (8 * t) := fun t _ => by
    rw [hκ, div_eq_iff h2p.ne']; ring
  have hturn : ∀ {q : ℝ → EuclideanSpace ℝ (Fin 2)} {σ s : ℝ}, radius q s ≤ 5 * δ →
      turnedPoint q σ δ 1 s = HalfPolar.point (radius q s) σ := fun hs => by
    rw [turnedPoint, turnedSlope, turnAmount_of_le hδ hs, smoothTransition.one]
    simp
  refine ⟨ψ', β ∘ θ, hcomp, hψ', ?_, fun h₀ h₁ hh => ?_⟩
  · refine ⟨hcomp.smooth, hcomp.immersed, hcomp.injOn, hcomp.boundary_iff, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ?_, hcomp.mem⟩
    · have ht' : t ∈ Icc (0 : ℝ) (5 / 16) := ⟨ht.1, by linarith [ht.2]⟩
      obtain ⟨hm, he⟩ := hA1 t ht'
      have h5 : radius q₀ (A t) ≤ 5 * δ := by rw [he, hκ]; nlinarith [ht.1, ht.2]
      rw [Function.comp_apply, (hθe t ht).1, hβ, hr.bendCurve_start 1 hm, endCurve, hturn h5, he,
        (hpt _ (mul_nonneg hκp.le ht.1)).2, hψ'e, pt_val_zero, pt_val_one,
        max_eq_left (by linarith [ht.1]), hscale t ht.1, mul_neg]
    · have ht' : t ∈ Icc (0 : ℝ) (5 / 16) := ⟨ht.1, by linarith [ht.2]⟩
      obtain ⟨hm, he⟩ := hB1 t ht'
      have h5 : radius q₁ (B t) ≤ 5 * δ := by rw [he, hκ]; nlinarith [ht.1, ht.2]
      rw [Function.comp_apply, (hθe t ht).2, hβ,
        hr.bendCurve_stop 1 (t := 1 - B t) (by rwa [sub_sub_cancel]), sub_sub_cancel, endCurve,
        hturn h5, he, (hpt _ (mul_nonneg hκp.le ht.1)).1, hψ'e, pt_val_zero, pt_val_one,
        max_eq_left (by linarith [ht.1]), hscale t ht.1]
    · rintro ⟨x, ⟨hx0, hx1⟩, hxe⟩
      have hx00 : 0 ≤ x.1 0 := x.2
      set y : EuclideanHalfSpace 2 := pt (δ * x.1 0) (δ * x.1 1) with hy
      have hy0 : y.1 0 = δ * x.1 0 := by rw [hy, pt_val_zero, max_eq_left (mul_nonneg hδ.le hx00)]
      have hy1 : y.1 1 = δ * x.1 1 := by rw [hy, pt_val_one]
      have hyn : ‖y.val‖ < 5 * δ := by
        have h1 := abs_le.1 hx1
        refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
        rw [HalfPolar.norm_sq, hy0, hy1, mul_pow, mul_pow, mul_pow]
        have hxx : x.1 0 ^ 2 + x.1 1 ^ 2 < 5 ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.2 h1.1) (sub_nonneg.2 h1.2)]
        nlinarith [mul_lt_mul_of_pos_left hxx (pow_pos hδ 2)]
      have hy2 : ∀ k, |y.val k| < 2 := fun k =>
        lt_of_le_of_lt (PiLp.norm_apply_le y.val k) (by linarith [hr.small])
      rw [hψ'e, Function.comp_apply] at hxe
      have hs : θ t ∈ Ioo (0 : ℝ) 1 := hIoo ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h316 : (3 / 16 : ℝ) ∈ Icc (0 : ℝ) (3 / 16) := ⟨by norm_num, le_rfl⟩
      have h516 : (3 / 16 : ℝ) ∈ Icc (0 : ℝ) (5 / 16) := ⟨by norm_num, by norm_num⟩
      have hlo : A (3 / 16) < θ t := by
        rw [← (hθe _ h316).1]
        exact hθm ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1
      have hhi : θ t < 1 - B (3 / 16) := by
        rw [← (hθe _ h316).2]
        exact hθm ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩
          (by linarith [ht.2])
      have hgerm : ∀ {q : ℝ → EuclideanSpace ℝ (Fin 2)} {G : ℝ → ℝ} {w σ s : ℝ} {γ' : ℝ → S},
          IsGerm ψ z γ' q G w → (σ = straightSlope ∨ σ = -straightSlope) → s ∈ Icc 0 w →
          κ * (3 / 16) < radius q s →
          ψ y ≠ endCurve ψ q σ δ 1 s := by
        intro q G w σ s γ' h hσ hs hlt e
        have hσ1 : |σ| < 1 := by
          rcases hσ with rfl | rfl <;> exact abs_lt.2 ⟨by linarith, by linarith⟩
        obtain ⟨hn, hn0, -⟩ := turnedPoint_props (l := 1) (δ := δ) h hσ1 hs
        have hv : y.val = turnedPoint q σ δ 1 s := by
          rcases le_or_gt (radius q s) (7 * δ) with h7 | h7
          · have hval : (pt (turnedPoint q σ δ 1 s 0) (turnedPoint q σ δ 1 s 1)).val =
                turnedPoint q σ δ 1 s := by
              rw [pt_val, max_eq_left hn0]
              ext i
              fin_cases i <;> rfl
            rw [← hzψ y hy2, e, endCurve, hzψ _ fun k => ?_, hval]
            rw [hval]
            exact lt_of_le_of_lt ((PiLp.norm_apply_le _ k).trans hn.le) (by linarith [hr.small])
          · have h0 := mul_eq_zero_of_right (smoothTransition 1) (turnAmount_of_ge hδ h7.le)
            rw [endCurve_eq h hzW hs h0] at e
            rw [← hzψ y hy2, e, turnedPoint_eq h hs h0]
        have hr5 : radius q s ≤ 5 * δ := by rw [← hn, ← hv]; exact hyn.le
        rw [hturn hr5] at hv
        have hx0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
        simp only [hy0] at hx0'
        have hp0 : HalfPolar.point (radius q s) σ 0 = radius q s / √2 := by
          rcases hσ with rfl | rfl <;> simp [(point_straightSlope _).1, (point_straightSlope _).2]
        rw [hp0, eq_div_iff h2p.ne'] at hx0'
        rw [hκ] at hlt
        nlinarith [mul_le_mul_of_nonneg_left hx0 (mul_pos hδ h2p).le]
      rcases le_or_gt (θ t) w₀ with h1 | h1
      · rw [hβ, hr.bendCurve_start 1 ⟨hs.1.le, h1⟩] at hxe
        refine hgerm hg₀ (Or.inr rfl) ⟨hs.1.le, h1⟩ ?_ hxe
        rw [← (hA1 _ h516).2]
        exact hg₀.mono (hA1 _ h516).1 ⟨hs.1.le, h1⟩ hlo
      rcases lt_or_ge (θ t) (1 - w₁) with h3 | h3
      · rw [hβ, hr.bendCurve_middle hzW 1 ⟨by linarith, by linarith⟩] at hxe
        exact hr.far _ ⟨h1.le, h3.le⟩ ⟨y, le_of_lt (hyn.trans (by linarith)), hxe⟩
      · have hm : 1 - θ t ∈ Icc 0 w₁ := ⟨by linarith [hs.2], by linarith⟩
        rw [hβ, hr.bendCurve_stop 1 hm] at hxe
        refine hgerm hg₁ (Or.inl rfl) hm ?_ hxe
        rw [← (hB1 _ h516).2]
        exact hg₁.mono (hB1 _ h516).1 hm (by linarith)
  · have hfam : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
        (fun p : ℝ × ℝ => bendCurve ψ γ q₀ q₁ w₀ w₁ δ p.1 p.2) (univ ×ˢ Icc 0 1) :=
      hr.contMDiffOn_bendCurve hψ hzW hγ.smooth contDiff_fst contDiff_snd fun p hp => hp.2
    have e1 := LoopCurve.class_band_eq_of_family hfam
      (fun u _ => loopCurve_bendCurve hψ hzψ hzW hr h0 hγ u) hh
    have e2 := hloop.class_band_comp hθ hθb hθ0 hθ1 hcomp hh
    refine Eq.trans ?_ (e1.trans e2)
    refine congrArg _ (StatedTangle.ext_of_fst_eq ?_)
    rw [arcTangle_bands, arcTangle_bands]
    refine image_congr fun p hp => ?_
    show (γ p.1, _) = (bendCurve ψ γ q₀ q₁ w₀ w₁ δ 0 p.1, _)
    have hz0 : ∀ r, smoothTransition 0 * turnAmount δ r = 0 := fun r => by
      rw [smoothTransition.zero, zero_mul]
    congr 1
    rcases le_or_gt p.1 w₀ with h1 | h1
    · rw [hr.bendCurve_start 0 ⟨hp.1.1, h1⟩, endCurve_eq hg₀ hzW ⟨hp.1.1, h1⟩ (hz0 _)]
    rcases lt_or_ge p.1 (1 - w₁) with h3 | h3
    · rw [hr.bendCurve_middle hzW 0 ⟨by linarith, by linarith⟩]
    · have hm : 1 - p.1 ∈ Icc 0 w₁ := ⟨by linarith [hp.1.2], by linarith⟩
      rw [hr.bendCurve_stop 0 hm, endCurve_eq hg₁ hzW hm (hz0 _), sub_sub_cancel]

end Skein.EdgeClass
