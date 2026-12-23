/-
Points of a coupon are moved off a ribbon graph.
-/
import Canon.Lemmas.Manifold.SupportedPerturbation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.TileIsotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.HeightChange

/-!
# Moving a point off a ribbon graph

A point of a coupon is moved off the ribbon graph by an isotopy near this point that moves the
points of the thickened arcs along these arcs only.

## Main results

* `Supplements.GraphHQFT.exists_shift`: isotopies along a vector.
* `Supplements.GraphHQFT.exists_isotopy_off`: the isotopy that moves a point off the graph.
-/

open Set Function Filter Metric Topology Clasper RibbonGraphB
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheorems.GraphHQFT (exists_isLocalDiffeomorphAt)
open FurtherTheorems.GraphHQFT.Thickening (exists_isotopy_of_family)
open FieldTheoryResults.SurgeryHQFT (box)

/-- **Moving a point along a vector**, by an isotopy that moves no point against this vector. -/
theorem exists_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {O : Set E} (hO : IsOpen O) {q : E} (hq : q ∈ O) (v : E) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, E) E, ψ.support ⊆ O ∧ (∃ a > (0 : ℝ), ψ.toFun 1 q = q + a • v) ∧
      ∀ u p, ∃ a ≥ (0 : ℝ), ψ.toFun u p = p + a • v := by
  obtain ⟨R, hR, hRO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hq)
  let β : ContDiffBump q := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  obtain ⟨δ, hδ, H⟩ := Manifold.exists_forall_isSupportedFamily_add (O := O) (C := closedBall q R)
    (G := fun (s : ℝ) p => (s * β p) • v)
    ((contDiff_fst.mul (β.contDiff.comp contDiff_snd)).smul contDiff_const) (by simp)
    (isCompact_closedBall q R) hRO fun s p hp => by
      rw [β.zero_of_le_dist (not_le.1 hp).le, mul_zero, zero_smul]
  have hs : ∀ t, 0 ≤ δ / 2 * Real.smoothTransition t := fun t =>
    mul_nonneg (half_pos hδ).le (Real.smoothTransition.nonneg t)
  obtain ⟨ψ, hψ, hψΘ⟩ := exists_isotopy_of_family (H (fun t => δ / 2 * Real.smoothTransition t)
    (contDiff_const.mul Real.smoothTransition.contDiff) (by simp) fun t => by
      rw [Real.norm_of_nonneg (hs t)]
      nlinarith [Real.smoothTransition.le_one t])
  refine ⟨ψ, hψ, ⟨δ / 2, half_pos hδ, ?_⟩,
    fun u p => ⟨_, mul_nonneg (hs u) (β.nonneg (x := p)), ?_⟩⟩
  · simp [hψΘ, β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)]
  · rw [hψΘ]

variable {W : HQFT.Cobordism.{0} 2}

/-- A point of a thickened stratum off the ends on the boundary is moved along a vector in the
coordinates of this stratum. -/
theorem exists_isotopy_shift {F : Set Bool} {f : ℝ × ℝ × ℝ → W.W} (hf : IsThick W F f)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ box) (hqF : ∀ e ∈ F, q.2.1 ≠ level e) {O : Set (ℝ × ℝ × ℝ)}
    (hO : IsOpen O) (hqO : q ∈ O) {N : Set W.W} (hN : IsOpen N) (hqN : f q ∈ N) {v : ℝ × ℝ × ℝ}
    (hv : v ≠ 0) : ∃ Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) W.W, Ψ.support ⊆ N ∧
      (∃ a > (0 : ℝ), q + a • v ∈ O ∧ Ψ.toFun 1 (f q) = f (q + a • v)) ∧
        ∀ p ∈ box, ∃ a ≥ (0 : ℝ), Ψ.toFun 1 (f (p - a • v)) = f p ∧
          (a = 0 ∨ p ∈ O ∧ p - a • v ∈ O) := by
  obtain ⟨V, hV, hbV, hi, hd⟩ := exists_isLocalDiffeomorphAt hf
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f V := fun p hp =>
    (hd p hp).contMDiffAt.contMDiffWithinAt
  obtain ⟨ψ, hψ, ⟨a, ha, hqa⟩, h⟩ := exists_shift
    ((hs.continuousOn.isOpen_inter_preimage hV hN).inter hO) ⟨⟨hbV q hq hqF, hqN⟩, hqO⟩ v
  obtain ⟨Ψ, hΨ, hΨψ, -⟩ := ψ.exists_push hV (fun _ _ => BoundarylessManifold.isInteriorPoint)
    hs hi (fun p hp => ((hd p hp).mfderivToContinuousLinearEquiv (by simp)).bijective)
    fun p hp => (hψ hp).1.1
  have hqψ : q ∈ ψ.support := by_contra fun h => smul_ne_zero ha.ne' hv <|
    left_eq_add.1 ((ψ.fixed 1 q h).symm.trans hqa)
  refine ⟨Ψ, ?_, ⟨a, ha, hqa ▸ (hψ (ψ.mapsTo_support 1 hqψ)).2, hqa ▸ hΨψ 1 q (hψ hqψ).1.1⟩,
    fun p hp => ?_⟩
  · rw [hΨ]
    exact image_subset_iff.2 fun p hp => (hψ hp).1.2
  · by_cases hpψ : p ∈ ψ.support
    · obtain ⟨a, ha, hpa⟩ := h 1 (ψ.invFun 1 p)
      have hp' : ψ.invFun 1 p = p - a • v := eq_sub_of_add_eq (hpa.symm.trans (ψ.right_inv 1 p))
      have hpψ' := hψ (ψ.mapsTo_support_inv 1 hpψ)
      rw [hp'] at hpψ'
      refine ⟨a, ha, ?_, .inr ⟨(hψ hpψ).2, hpψ'.2⟩⟩
      rw [hΨψ 1 _ hpψ'.1.1, ← hp', ψ.right_inv]
    · refine ⟨0, le_rfl, ?_, .inl rfl⟩
      rw [zero_smul, sub_zero]
      by_cases hpV : p ∈ V
      · rw [hΨψ 1 p hpV, ψ.fixed 1 p hpψ]
      · obtain ⟨U, -, hU, -, -, H⟩ := hf
        refine Ψ.fixed_of_mem_boundary 1
          ((H p ⟨hU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩).2.1.2 ?_)
        by_contra! h
        exact hpV (hbV p hp h)

variable {Γ : RibbonGraph W} {c : Fin Γ.coupons} {q : ℝ × ℝ × ℝ} {N : Set W.W}

theorem isClosed_image_arc (Γ : RibbonGraph W) (r : Fin Γ.arcs) : IsClosed (Γ.arc r '' box) :=
  ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
    (Γ.continuousOn_thick (.inl r))).isClosed

/-- A point of a coupon that is on no thickened arc is moved off the graph. -/
theorem exists_isotopy_off_of_notMem (hq : q ∈ box) (hz : q.2.2 = 0) (hN : IsOpen N)
    (hqN : Γ.coupon c q ∈ N) (hr : ∀ r, Γ.coupon c q ∉ Γ.arc r '' box) :
    ∃ Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) W.W, Ψ.support ⊆ N ∧
      (∀ r, Disjoint Ψ.support (Γ.arc r '' box)) ∧ Ψ.toFun 1 (Γ.coupon c q) ∉ Γ.support := by
  obtain ⟨Ψ, hΨ, ⟨a, ha, haO, hq'⟩, -⟩ := exists_isotopy_shift (Γ.isThick_coupon c) hq (by simp)
    (isOpen_lt (continuous_snd.comp continuous_snd) (continuous_const (y := (1 : ℝ))))
    (hz.trans_lt one_pos) (hN.inter (isOpen_iInter_of_finite fun r =>
      (isClosed_image_arc Γ r).isOpen_compl)) ⟨hqN, mem_iInter.2 hr⟩ (v := (0, 0, 1)) (by simp)
  refine ⟨Ψ, fun w hw => (hΨ hw).1, fun r => disjoint_left.2 fun w hw =>
    mem_iInter.1 (hΨ hw).2 r, ?_⟩
  have ha₁ : a < 1 := by simpa [hz] using haO
  rw [hq']
  refine Γ.thick_notMem (.inr c) (p := q + a • (0, 0, 1)) ⟨?_, ?_, ?_⟩ ?_
  · simpa using hq.1
  · simpa using hq.2.1
  · simp only [Prod.snd_add, Prod.smul_snd, hz, smul_eq_mul]
    constructor <;> linarith
  · simpa [hz] using ha.ne'

/-- A point strictly between the bases of a coupon is on no thickened arc. -/
theorem coupon_notMem_image_arc (hq : q ∈ box) (ht : q.2.1 ∈ Ioo (0 : ℝ) 1) (r : Fin Γ.arcs) :
    Γ.coupon c q ∉ Γ.arc r '' box := by
  rintro ⟨p, hp, h⟩
  obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon r c p hp q hq h
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  have h' := Γ.arc_level c top i hp.1 hp.2.2
  rw [hi, ← he] at h'
  have h₁ := Γ.injOn_thick (.inr c) hq (RibbonGraph.joint_mem i _ top hp.1 hp.2.2) (h.symm.trans h')
  have h₂ : q.2.1 = level top := by
    rw [h₁, joint]
    split_ifs <;> simp
  rw [h₂] at ht
  cases top
  exacts [ht.1.ne rfl, ht.2.ne rfl]

/-- **A point of a coupon is moved off the graph**, by an isotopy near this point that moves the
points of the thickened arcs on this coupon along their arcs only. -/
theorem exists_isotopy_off (hq : q ∈ box) (hz : q.2.2 = 0) (hN : IsOpen N)
    (hqN : Γ.coupon c q ∈ N) :
    ∃ Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) W.W, Ψ.support ⊆ N ∧
      Ψ.toFun 1 (Γ.coupon c q) ∉ Γ.support ∧ ∀ r, ∀ p ∈ box, ∃ t ∈ Icc (0 : ℝ) 1,
        Ψ.toFun 1 (Γ.arc r (p.1, t, p.2.2)) = Γ.arc r p ∧ (t = p.2.1 ∨ ∃ top e,
          (r, e) ∈ Γ.legs c top ∧ |p.2.1 - level e| < 1 / 2 ∧ |t - level e| < 1 / 2) := by
  by_cases hr : ∃ r, Γ.coupon c q ∈ Γ.arc r '' box
  · obtain ⟨r, p₀, hp₀, h₀⟩ := hr
    obtain ⟨e, top, hm, he⟩ := Γ.arc_coupon r c p₀ hp₀ q hq h₀
    have hz₀ : p₀.2.2 = 0 := (Γ.height_eq hp₀ hq h₀).trans hz
    obtain ⟨i, hi⟩ := List.get_of_mem hm
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c top i
    rw [hi] at H
    -- the point is moved into the coupon along the arc
    let σ : ℝ := if e then 1 else -1
    obtain ⟨Ψ, hΨ, ⟨a, ha, haO, hqa⟩, hΨr⟩ := exists_isotopy_shift (Γ.isThick_arc r) hp₀
      (fun e' he' h => he' c top (by
        obtain rfl : e = e' := by
          rw [he] at h
          cases e <;> cases e' <;> simp [level] at h ⊢
        exact hm))
      (O := {p | |p.2.1 - level e| < min δ (1 / 3)})
      (isOpen_lt (by fun_prop) continuous_const) (by simp [he, hδ])
      (hN.inter (isOpen_iInter_of_finite fun r' : {r' // r' ≠ r} =>
        (isClosed_image_arc Γ r').isOpen_compl)) ⟨h₀ ▸ hqN, mem_iInter.2 fun r' h' =>
          (disjoint_left.1 (Γ.arc_disjoint r' r r'.2) h' (mem_image_of_mem _ hp₀))⟩
      (v := (0, σ, 0)) (by cases e <;> simp [σ])
    have hpa : p₀ + a • (0, σ, 0) = (p₀.1, level e + a * σ, 0) :=
      Prod.ext (by simp) (Prod.ext (by simp [he]) (by simp [hz₀]))
    rw [hpa] at haO hqa
    have haσ : |a * σ| < min δ (1 / 3) := by simpa using haO
    rw [h₀, H p₀.1 hp₀.1 0 (by norm_num) _ (haσ.trans_le (min_le_left _ _))] at hqa
    have ha₃ : a < 1 / 3 := by
      have h := haσ.trans_le (min_le_right _ _)
      cases e <;> simpa [σ, abs_of_pos ha] using h
    have ht : (joint (Γ.legs c top).length i e top p₀.1 (a * σ) 0).2.1 ∈ Ioo (0 : ℝ) 1 := by
      rw [joint]
      cases e <;> cases top <;> norm_num [σ, level] <;> constructor <;> linarith
    have hq₁ : joint (Γ.legs c top).length i e top p₀.1 (a * σ) 0 ∈ box := by
      refine ⟨?_, Ioo_subset_Icc_self ht, ?_⟩
      · have h := (RibbonGraph.joint_mem i e top hp₀.1 (z := 0) (by norm_num)).1
        rw [joint] at h ⊢
        split_ifs at h ⊢ <;> exact h
      · rw [joint]
        split_ifs <;> norm_num
    have hN₁ : Ψ.toFun 1 (Γ.coupon c q) ∈ N := by
      by_cases h : Γ.coupon c q ∈ Ψ.support
      · exact (hΨ (Ψ.mapsTo_support 1 h)).1
      · rwa [Ψ.fixed 1 _ h]
    -- and then off the coupon
    obtain ⟨Ψ', hΨ', hΨr', h'⟩ := exists_isotopy_off_of_notMem hq₁
      (by rw [joint]; split_ifs <;> rfl) hN (hqa ▸ hN₁) (coupon_notMem_image_arc hq₁ ht)
    refine ⟨Ψ.trans Ψ', union_subset (fun w hw => (hΨ hw).1) hΨ', ?_, fun r' p hp => ?_⟩
    · rwa [SupportedIsotopy.trans_toFun, hqa]
    · have hf : Ψ'.toFun 1 (Γ.arc r' p) = Γ.arc r' p :=
        Ψ'.fixed 1 _ fun h => disjoint_left.1 (hΨr' r') h (mem_image_of_mem _ hp)
      by_cases hr : r' = r
      · subst hr
        obtain ⟨a, ha, h, hO⟩ := hΨr p hp
        have hpa : p - a • (0, σ, 0) = (p.1, p.2.1 - a * σ, p.2.2) :=
          Prod.ext (by simp) (Prod.ext (by simp) (by simp))
        rw [hpa] at h hO
        simp only [mem_ofPred_eq, lt_min_iff] at hO
        refine ⟨p.2.1 - a * σ, ?_, by rw [SupportedIsotopy.trans_toFun, h, hf], ?_⟩
        · obtain rfl | ⟨-, hO⟩ := hO
          · simpa using hp.2.1
          · have h := abs_lt.1 hO.2
            have h₁ := hp.2.1
            cases e <;> norm_num [σ, level] at h h₁ ⊢ <;> constructor <;> linarith
        · refine hO.imp (fun h => by simp [h]) fun ⟨h₁, h₂⟩ => ⟨top, e, hm, ?_, ?_⟩
          exacts [h₁.2.trans (by norm_num), h₂.2.trans (by norm_num)]
      · refine ⟨p.2.1, hp.2.1, ?_, .inl rfl⟩
        rw [SupportedIsotopy.trans_toFun, Ψ.fixed 1 (Γ.arc r' p) fun h =>
          mem_iInter.1 (hΨ h).2 ⟨r', hr⟩ (mem_image_of_mem _ hp), hf]
  · push Not at hr
    obtain ⟨Ψ, hΨ, hΨr, h⟩ := exists_isotopy_off_of_notMem hq hz hN hqN hr
    exact ⟨Ψ, hΨ, h, fun r p hp => ⟨p.2.1, hp.2.1, Ψ.fixed 1 _ fun h =>
      disjoint_left.1 (hΨr r) h (mem_image_of_mem _ hp), .inl rfl⟩⟩

end Supplements.GraphHQFT

end
