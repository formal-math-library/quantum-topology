/-
The absolute value of the value of a crossingless arc.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcFamily
import Canon.Lemmas.Skein.RogerYang.Classical.BandProduct
import Canon.Lemmas.Skein.RogerYang.Span.IdealArc
import Canon.Lemmas.Teichmuller.ArcCusps
import Canon.Skein.RogerYang.Simple

/-!
# The value of a crossingless arc up to sign

The end vectors of a lift of an arc are, up to sign, the vectors of cusp coordinates in which the
two ends of the lift rise to infinity.  For a simple arc their determinant vanishes exactly when
the arc bounds a disc free of punctures with its puncture, and otherwise its absolute value is
the lambda length.  So the value of a crossingless arc is its classical value up to the sign of
the product of the sign of its band and this determinant.

## Main statements

* `Skein.RogerYang.Classical.EndModel.HasEndVec.exists_cuspCoordinate`: the coordinate at an end.
* `Skein.RogerYang.Classical.abs_vecDet_eq_arcValue`: the determinant of a simple arc.
* `Skein.RogerYang.Classical.arcBandValue_eq_arcValue_of_nonneg`: the value from its sign.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {genus n : ℕ}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}

omit [TopologicalSpace S] in
/-- The determinant of two horocycle vectors. -/
theorem vecDet_cuspVec (g g' : SL(2, ℝ)) (h h' : ℝ) :
    vecDet (cuspVec g h) (cuspVec g' h') = (√h)⁻¹ * (√h')⁻¹ * (g⁻¹ * g') 1 0 := by
  conv_lhs => rw [← mul_inv_cancel_left g g', cuspVec_mul]
  rw [cuspVec, vecDet_mobVec, cuspVec]
  simp only [vecDet, mobVec]
  ring

/-- **The coordinate at an end.**  The end vector of a lifted curve that runs to the puncture is
up to sign the vector of a cusp coordinate in which the curve rises to infinity. -/
theorem EndModel.HasEndVec.exists_cuspCoordinate {v : Puncture ι} {h : ℝ}
    {E : EndModel ι j N p Γ v h} {α : ℝ → ℍ} {φ a : ℝ} {u : ℝ × ℝ} (hu : E.HasEndVec α φ a u)
    (hU : IsUniformization Γ p) (hα : Tendsto (fun t => ι (p (α t))) (𝓝[>] 0) (𝓝 v.1)) :
    ∃ g, IsCuspCoordinate ι p v g ∧ (u = cuspVec g h ∨ u = -cuspVec g h) ∧
      Tendsto (fun t => g⁻¹ • α t) (𝓝[>] 0) atImInfty := by
  obtain ⟨δ, θ, w, M, hδ, hM, -, -, hwα, rfl⟩ := hu
  obtain ⟨g, hg, hv, -, hlift⟩ := E.exists_coord
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) v.1
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 δ := Ioc_mem_nhdsGT hδ
  have hexp : Tendsto (fun t => Complex.exp (w t)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((e.continuousAt (mem_chart_source _ v.1)).tendsto.comp hα).sub_const (e v.1)
    rw [sub_self] at h1
    have h2 : Tendsto (fun t => E.coord (Complex.exp (w t))) (𝓝[>] 0) (𝓝 0) := by
      refine h1.congr' (hev.mono fun t ht => ?_)
      obtain ⟨hr, hw⟩ := hwα t ht
      have hmem : e v.1 + E.coord (Complex.exp (w t)) ∈ e.target := E.ball_subset_target <| by
        rw [mem_ball_iff_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map, Complex.norm_exp,
          ← Real.exp_log E.radius_pos]
        exact Real.exp_lt_exp.2 hr
      simp only [Function.comp_apply]
      rw [hw, hU.apply_smul hM, E.proj_lift _ hr, chartPoint, e.right_inv hmem,
        add_sub_cancel_left]
    have h3 := (E.coord.symm.continuous.tendsto 0).comp h2
    rw [map_zero] at h3
    exact h3.congr fun t => E.coord.symm_apply_apply _
  have hre : Tendsto w (𝓝[>] 0) (comap Complex.re atBot) :=
    tendsto_comap_iff.2 (Complex.tendsto_exp_nhds_zero_iff.1 hexp)
  refine ⟨M * g, isCuspCoordinate_mul hU hM hg, ?_, (hlift.comp hre).congr' (hev.mono fun t ht => ?_)⟩
  · rw [cuspVec_mul, ← hv]
    rcases Int.units_eq_one_or (punctureSign j N v.1 E.coord (θ + φ) a) with e | e <;> simp [e]
  · simp only [Function.comp_apply]
    rw [(hwα t ht).2, mul_inv_rev, mul_smul, inv_smul_smul]

/-- **The coordinates at the ends of an arc.**  A lift of the core of an arc rises at its two
ends in cusp coordinates whose vectors are the end vectors up to sign. -/
theorem IsArcData.exists_cuspCoordinates {h : Puncture ι → ℝ}
    {E : ∀ v, EndModel ι j N p Γ v (h v)} {β : ℝ × ℝ → Sbar × ℝ} {u : (ℝ × ℝ) × (ℝ × ℝ)}
    (hu : IsArcData E β u) (hU : IsUniformization Γ p)
    (hc : ContinuousOn (fun t => (β (t, 0)).1) (Icc 0 1)) :
    ∃ (α : ℝ → ℍ) (v₀ v₁ : Puncture ι) (g₀ g₁ : SL(2, ℝ)),
      v₀.1 = (β (0, 0)).1 ∧ v₁.1 = (β (1, 0)).1 ∧ ContinuousOn α (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ι (p (α t)) = (β (t, 0)).1) ∧
      IsCuspCoordinate ι p v₀ g₀ ∧ IsCuspCoordinate ι p v₁ g₁ ∧
      (u.1 = cuspVec g₀ (h v₀) ∨ u.1 = -cuspVec g₀ (h v₀)) ∧
      (u.2 = cuspVec g₁ (h v₁) ∨ u.2 = -cuspVec g₁ (h v₁)) ∧
      Tendsto (fun t => g₀⁻¹ • α t) (𝓝[>] 0) atImInfty ∧
      Tendsto (fun t => g₁⁻¹ • α t) (𝓝[<] 1) atImInfty := by
  obtain ⟨α, v₀, v₁, e₀, e₁, hα, hp, h₀, h₁⟩ := hu
  have hk0 : Tendsto (fun t => (β (t, 0)).1) (𝓝[>] 0) (𝓝 v₀.1) := by
    rw [e₀, ← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    exact (hc 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left
      (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hk1 : Tendsto (fun t => (β (t, 0)).1) (𝓝[<] 1) (𝓝 v₁.1) := by
    rw [e₁, ← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    exact (hc 1 (right_mem_Icc.2 zero_le_one)).tendsto.mono_left
      (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hrev : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht =>
      sub_lt_self (1 : ℝ) ht⟩
    exact (((continuous_const (y := (1 : ℝ))).sub continuous_id).tendsto' 0 1
      (sub_zero _)).mono_left nhdsWithin_le_nhds
  have hrev' : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun t ht =>
      sub_pos.2 (show t < 1 from ht)⟩
    exact (((continuous_const (y := (1 : ℝ))).sub continuous_id).tendsto' 1 0
      (sub_self _)).mono_left nhdsWithin_le_nhds
  obtain ⟨g₀, hg₀, hu₀, hl₀⟩ := h₀.exists_cuspCoordinate hU (hk0.congr' (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (hp t ht).symm))
  obtain ⟨g₁, hg₁, hu₁, hl₁⟩ := h₁.exists_cuspCoordinate hU ((hk1.comp hrev).congr' (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (hp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).symm))
  exact ⟨α, v₀, v₁, g₀, g₁, e₀, e₁, hα, hp, hg₀, hg₁, hu₀, hu₁, hl₀,
    (hl₁.comp hrev').congr fun t => by simp⟩

variable [T2Space Sbar]

/-- **The determinant of a simple arc.**  For an arc that is simple in the surface the absolute
value of the determinant of the end vectors of a lift is its classical value. -/
theorem abs_vecDet_eq_arcValue (hS : Surface.IsPuncturedSurface ι genus n)
    (hU : IsUniformization Γ p) {x : DecoratedSpace ι} {hpA : IsFiniteAreaUniformization p}
    (hx : FiniteAreaSpace.mk p hpA = x.forget)
    {E : ∀ v, EndModel ι j N p Γ v (x.horocycleLength v : ℝ)} {β : ℝ × ℝ → Sbar × ℝ}
    (hc : ContinuousOn (fun t => (β (t, 0)).1) (Icc 0 1))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, (β (t, 0)).1 ∈ range ι ↔ t ≠ 0 ∧ t ≠ 1)
    (hinj : InjOn (fun t => (β (t, 0)).1) (Ioo 0 1))
    {u : (ℝ × ℝ) × (ℝ × ℝ)} (hu : IsArcData E β u) :
    ((|vecDet u.1 u.2| : ℝ) : ℂ) = arcValue x fun t => (β (t, 0)).1 := by
  have hι := hS.2.1.isEmbedding
  obtain ⟨α, v₀, v₁, g₀, g₁, e₀, e₁, hα, hp, hg₀, hg₁, hu₀, hu₁, hl₀, hl₁⟩ :=
    hu.exists_cuspCoordinates hU hc
  set k : ℝ → Sbar := fun t => (β (t, 0)).1
  have hk0 : Tendsto k (𝓝[>] 0) (𝓝 v₀.1) :=
    ((hg₀.1.comp hl₀).congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      simp only [Function.comp_apply, smul_inv_smul]
      exact hp t ht))
  have hk1 : Tendsto k (𝓝[<] 1) (𝓝 v₁.1) :=
    ((hg₁.1.comp hl₁).congr' (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      simp only [Function.comp_apply, smul_inv_smul]
      exact hp t ht))
  -- the open arc as a line
  have hσ : ∀ t : ℝ, Real.sigmoid t ∈ Ioo (0 : ℝ) 1 := fun t =>
    ⟨Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩
  have hσ0 : Tendsto Real.sigmoid atBot (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_sigmoid_atBot, Eventually.of_forall fun t => (hσ t).1⟩
  have hσ1 : Tendsto Real.sigmoid atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_sigmoid_atTop, Eventually.of_forall fun t => (hσ t).2⟩
  let l : C(ℝ, ℍ) := ⟨fun t => α (Real.sigmoid t),
    hα.comp_continuous continuous_sigmoid hσ⟩
  let a : C(ℝ, S) := ⟨fun t => p (l t), hU.2.1.continuous.comp l.continuous⟩
  have ha : ∀ t, ι (a t) = k (Real.sigmoid t) := fun t => hp _ (hσ t)
  have hlim₀ : Tendsto (fun t => g₀⁻¹ • l t) atBot atImInfty := hl₀.comp hσ0
  have hlim₁ : Tendsto (fun t => g₁⁻¹ • l t) atTop atImInfty :=
    hl₁.comp hσ1
  have ha₀ : Tendsto (fun t => ι (a t)) atBot (𝓝 v₀.1) :=
    (hk0.comp hσ0).congr fun t => (ha t).symm
  have ha₁ : Tendsto (fun t => ι (a t)) atTop (𝓝 v₁.1) :=
    (hk1.comp hσ1).congr fun t => (ha t).symm
  have hai : Function.Injective a := fun s t e => Real.sigmoid_injective
    (hinj (hσ s) (hσ t) (by show k _ = k _; rw [← ha, ← ha, e]))
  have hac : IsClosedMap a := fun C hC => by
    have hsub : closure (Real.sigmoid '' C) ⊆ Icc (0 : ℝ) 1 := closure_minimal
      (image_subset_iff.2 fun s _ => Ioo_subset_Icc_self (hσ s)) isClosed_Icc
    have e : a '' C = ι ⁻¹' (k '' closure (Real.sigmoid '' C)) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨_, subset_closure (mem_image_of_mem _ ht), (ha t).symm⟩
      · rintro y ⟨t, ht, hy⟩
        have htI : t ∈ Icc (0 : ℝ) 1 := hsub ht
        obtain ⟨h0, h1⟩ := (hin t htI).1 ⟨y, hy.symm⟩
        obtain ⟨s, rfl⟩ : t ∈ range Real.sigmoid := by
          rw [Real.range_sigmoid]
          exact ⟨htI.1.lt_of_ne' h0, htI.2.lt_of_ne h1⟩
        refine ⟨s, ?_, hι.injective ((ha s).trans hy)⟩
        have hσe : IsEmbedding Real.sigmoid :=
          IsEmbedding.subtypeVal.comp Topology.isEmbedding_sigmoid
        rw [← hC.closure_eq, hσe.closure_eq_preimage_closure_image]
        exact ht
    rw [e]
    exact ((isCompact_Icc.of_isClosed_subset isClosed_closure hsub).image_of_continuousOn
      (hc.mono hsub)).isClosed.preimage hι.continuous
  have hae : IsEmbedding a :=
    (IsClosedEmbedding.of_continuous_injective_isClosedMap a.continuous hai hac).isEmbedding
  have hrange : range a = ι ⁻¹' (k '' Ioo 0 1) := by
    rw [← Real.range_sigmoid, ← range_comp, show k ∘ Real.sigmoid = ι ∘ a from
      funext fun t => (ha t).symm, range_comp, preimage_image_eq _ hι.injective]
  have hh : ∀ v : Puncture ι, (√(x.horocycleLength v : ℝ))⁻¹ ≠ 0 := fun v =>
    (inv_pos.2 (Real.sqrt_pos.2 (x.horocycleLength v).2)).ne'
  have habs : |vecDet u.1 u.2| = |vecDet (cuspVec g₀ (x.horocycleLength v₀ : ℝ))
      (cuspVec g₁ (x.horocycleLength v₁ : ℝ))| := by
    have hneg : ∀ X Y : ℝ × ℝ, vecDet (-X) Y = -vecDet X Y ∧ vecDet X (-Y) = -vecDet X Y :=
      fun X Y => by constructor <;> simp only [vecDet, Prod.fst_neg, Prod.snd_neg] <;> ring
    rcases hu₀ with e | e <;> rcases hu₁ with e' | e' <;> rw [e, e'] <;>
      simp only [hneg, abs_neg]
  rw [habs, arcValue, ← hrange]
  by_cases hK : (g₀⁻¹ * g₁) 1 0 = 0
  · have hl₁' : Tendsto (fun t => g₀⁻¹ • l t) atTop atImInfty :=
      ((tendsto_smul_atImInfty hK).comp hlim₁).congr fun t => by
        simp only [Function.comp_apply, mul_smul, smul_inv_smul]
    obtain ⟨d, hd, hb, hi⟩ := exists_disc_of_tendsto_cusp hU hι hg₀ hai (fun t => rfl) hlim₀ hl₁'
    rw [if_neg, vecDet_cuspVec, hK, mul_zero, abs_zero, Complex.ofReal_zero]
    rintro ⟨-, -, -, -, -, hno⟩
    exact hno ⟨d, hd, hb, hi⟩
  · have hne : vecDet (cuspVec g₀ (x.horocycleLength v₀ : ℝ))
        (cuspVec g₁ (x.horocycleLength v₁ : ℝ)) ≠ 0 := by
      rw [vecDet_cuspVec]
      exact mul_ne_zero (mul_ne_zero (hh _) (hh _)) hK
    have hideal : IsIdealArc ι (range a) := by
      refine ⟨a, hae, rfl, ⟨v₀.1, v₀.2, ha₀⟩, ⟨v₁.1, v₁.2, ha₁⟩, ?_⟩
      rintro ⟨d, hd, hb, hi⟩
      by_cases hv : v₀.1 = v₁.1
      · obtain ⟨G, hG₀, hG₁⟩ := exists_tendsto_of_disc hS hU hpA (a := a) (l := l) (fun t => rfl)
          ha₀ (hv ▸ ha₁) hd hb hi
        refine hK ?_
        rw [show g₀⁻¹ * g₁ = (g₀⁻¹ * G) * (G⁻¹ * g₁) by simp [mul_assoc]]
        exact lower_left_mul (lower_left_eq_zero_of_tendsto hlim₀ hG₀)
          (lower_left_eq_zero_of_tendsto hG₁ hlim₁)
      · have hkI : InjOn k (Icc 0 1) := by
          intro s hs t ht e
          by_cases hk : k s ∈ range ι
          · obtain ⟨s0, s1⟩ := (hin s hs).1 hk
            obtain ⟨t0, t1⟩ := (hin t ht).1 (show k t ∈ range ι from e ▸ hk)
            exact hinj ⟨hs.1.lt_of_ne' s0, hs.2.lt_of_ne s1⟩
              ⟨ht.1.lt_of_ne' t0, ht.2.lt_of_ne t1⟩ e
          · have hk' : k t ∉ range ι := e ▸ hk
            rw [hin s hs, not_and_or, not_not, not_not] at hk
            rw [hin t ht, not_and_or, not_not, not_not] at hk'
            rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl
            exacts [rfl, absurd (e₀.trans (e.trans e₁.symm)) hv,
              absurd (e₀.trans (e.symm.trans e₁.symm)) hv, rfl]
        refine Span.no_embedded_circle_interval hc hkI d hd (hb.trans ?_)
        rw [hrange, image_preimage_eq_of_subset (s := k '' Ioo 0 1) (by
            rintro _ ⟨t, ht, rfl⟩
            exact (hin t (Ioo_subset_Icc_self ht)).2 ⟨ht.1.ne', ht.2.ne⟩),
          ← image_closure_of_isCompact (by rw [closure_Ioo zero_ne_one]; exact isCompact_Icc)
            (by rw [closure_Ioo zero_ne_one]; exact hc), closure_Ioo zero_ne_one]
    rw [if_pos hideal, exp_signedLength_div_two hS hx hae (fun t => rfl) hg₀ hg₁ hlim₀ hlim₁ hne]

variable [IsManifold (𝓡 2) ∞ Sbar]

/-- **The value of a crossingless arc from its sign.**  The value of an arc of a crossingless
link is its classical value as soon as it is a nonnegative real number. -/
theorem arcBandValue_eq_arcValue_of_nonneg (hS : Surface.IsPuncturedSurface ι genus n)
    (hΓ : IsSpinGroup ι j N p Γ) {x : DecoratedSpace ι} {hpA : IsFiniteAreaUniformization p}
    (hx : FiniteAreaSpace.mk p hpA = x.forget)
    (hj : ∀ z, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j z))
    (hN : ∀ z, N z ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j z))
    {E : ∀ v, EndModel ι j N p Γ v (x.horocycleLength v : ℝ)}
    {L : Link ((range ι)ᶜ)} {p' q : ℕ} {c : Fin p' → ℝ × ℝ → Sbar × ℝ}
    {a : Fin q → ℝ × ℝ → Sbar × ℝ} (hL : L.IsCrossingless c a) (i : Fin q)
    (hsign : ∃ r : ℝ, 0 ≤ r ∧ arcBandValue E (a i) = (r : ℂ)) :
    arcBandValue E (a i) = arcValue x fun t => (a i (t, 0)).1 := by
  obtain ⟨hP, -, -, -, hsimple⟩ := hL
  have hA := hP.isArcParam i
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, (a i (t, 0)).1 ∈ range ι ↔ t ≠ 0 ∧ t ≠ 1 := fun t ht => by
    rw [← not_or, ← hA.mem_iff _ (core_mem_bandRect ht)]
    exact not_not.symm
  have hc : ContinuousOn (fun t => (a i (t, 0)).1) (Icc 0 1) :=
    (continuous_fst.comp_continuousOn hA.contMDiffOn.continuousOn).comp
      (continuous_id.prodMk continuous_const).continuousOn fun t ht => core_mem_bandRect ht
  have hinj : InjOn (fun t => (a i (t, 0)).1) (Ioo 0 1) := fun s hs t ht e => by
    have hs' := Ioo_subset_Icc_self hs
    have he : a i (s, 0) = a i (t, 0) :=
      hsimple _ (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hs'⟩))
        _ (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (Ioo_subset_Icc_self ht)⟩)) e
        fun hn => hn ((hin s hs').2 ⟨hs.1.ne', hs.2.ne⟩)
    exact congrArg Prod.fst (hA.injOn (core_mem_bandRect hs')
      (core_mem_bandRect (Ioo_subset_Icc_self ht)) he)
  have hcase : ∀ u, IsArcData E (a i) u →
      arcBandValue E (a i) = arcValue x fun t => (a i (t, 0)).1 := fun u hu => by
    obtain ⟨r, hr, e⟩ := hsign
    rw [← abs_vecDet_eq_arcValue hS hΓ.isUniformization hx hc hin hinj hu, e]
    rw [arcBandValue_eq hΓ hS.2.1.injective hj hN hu, ← Complex.ofReal_intCast,
      ← Complex.ofReal_mul, Complex.ofReal_inj] at e
    rw [Complex.ofReal_inj, ← abs_of_nonneg hr, ← e, abs_mul]
    rcases Int.units_eq_one_or (seg (fun t =>
      rectFrame (thickenedParallelization (𝓡 2) j N) (a i) (t, 0)) 0 1) with e' | e' <;> simp [e']
  exact (exists_isArcData hS.2.1.isEmbedding hS.2.2.1 hΓ (IsLinkParam.single_rect hP i)).elim hcase

end Skein.RogerYang.Classical

end
