import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MovingCuts
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.ShiftLimits

/-!
# Slices over a disc under small shifts

Cuts of a cobordism by functions that depend on parameters keep their shape under small shifts
and small changes of the parameters. In particular a regular slice over a disc crossed
transversally at the rim is carried by a map near the identity onto the moved slices at nearby
times, rim to rim.

## Main statements

* `LinkCobordism.exists_moved_cut`, `LinkCobordism.exists_moved_slice`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- A shift and a change of parameters move a smooth function little along the surface. -/
private lemma exists_moved_le {F : SpaceTime × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ k : ℝ × ℝ, ‖k‖ ≤ ε →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ T.carrier,
        |fderiv ℝ (fun q : ℝ × SpaceTime => F (q.2 + q.1 • w q.2, q.1 • k)) (s, x) (1, 0)| ≤ ε₀ ∧
          ∀ v, |fderiv ℝ (fun q : ℝ × SpaceTime => F (q.2 + q.1 • w q.2, q.1 • k)) (s, x) (0, v) -
            fderiv ℝ (fun y => F (y, 0)) x v| ≤ ε₀ * ‖v‖ := by
  set B : Set (SpaceTime × (ℝ × ℝ)) := cthickening 1 (T.carrier ×ˢ {0})
  have hB : IsCompact B := (T.isCompact.prod isCompact_singleton).cthickening
  have hDF : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn hDF.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.1
    (hB.uniformContinuousOn_of_continuous hDF.continuousOn) (ε₀ / 2) (by linarith)
  set ε := min (min (1 / 2) (δ / 2)) (ε₀ / (2 * (|M| + 1)))
  have hε : 0 < ε := lt_min (lt_min (by norm_num) (by linarith)) (by positivity)
  have hεM : |M| * ε ≤ ε₀ / 2 := by
    have h : ε ≤ ε₀ / (2 * (|M| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  refine ⟨ε, hε, fun w hw k hk s hs x hx => ?_⟩
  set z : SpaceTime × (ℝ × ℝ) := (x + s • w x, s • k)
  have hzx : dist z (x, 0) ≤ ε := by
    have hs' : ‖s‖ ≤ 1 := by rw [Real.norm_of_nonneg hs.1]; exact hs.2
    simp only [z, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left,
      sub_zero, norm_smul]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) hs').trans (hw.norm_le x))
      ((mul_le_of_le_one_left (norm_nonneg _) hs').trans hk)
  have hxB : ((x, 0) : SpaceTime × (ℝ × ℝ)) ∈ B := self_subset_cthickening _ ⟨hx, rfl⟩
  have hzB : z ∈ B := mem_cthickening_of_dist_le z (x, 0) 1 _ ⟨hx, rfl⟩
    (hzx.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num))))
  have hd : dist (fderiv ℝ F z) (fderiv ℝ F (x, 0)) < ε₀ / 2 := hclose z hzB _ hxB
    ((hzx.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (by linarith))
  have hMz : ‖fderiv ℝ F z‖ ≤ |M| := (hM z hzB).trans (le_abs_self M)
  have hG : HasFDerivAt (fun q : ℝ × SpaceTime => F (q.2 + q.1 • w q.2, q.1 • k))
      ((fderiv ℝ F z).comp ((ContinuousLinearMap.snd ℝ ℝ SpaceTime +
        (s • (fderiv ℝ w x).comp (ContinuousLinearMap.snd ℝ ℝ SpaceTime) +
          (ContinuousLinearMap.fst ℝ ℝ SpaceTime).smulRight (w x))).prod
        ((ContinuousLinearMap.fst ℝ ℝ SpaceTime).smulRight k))) (s, x) := by
    have hw' : HasFDerivAt (fun q : ℝ × SpaceTime => w q.2)
        ((fderiv ℝ w x).comp (ContinuousLinearMap.snd ℝ ℝ SpaceTime)) (s, x) :=
      HasFDerivAt.comp (f := Prod.snd) (s, x)
        (hw.contDiff.differentiable (by simp) x).hasFDerivAt hasFDerivAt_snd
    exact ((hF.differentiable (by simp) z).hasFDerivAt).comp (s, x)
      ((hasFDerivAt_snd.add ((hasFDerivAt_fst (p := (s, x))).smul hw')).prodMk
        (hasFDerivAt_fst.smul_const k))
  have hg : HasFDerivAt (fun y => F (y, 0))
      ((fderiv ℝ F (x, 0)).comp (ContinuousLinearMap.inl ℝ SpaceTime (ℝ × ℝ))) x :=
    ((hF.differentiable (by simp) _).hasFDerivAt).comp x (hasFDerivAt_prodMk_left x (0 : ℝ × ℝ))
  rw [hG.fderiv, hg.fderiv]
  refine ⟨?_, fun v => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.smulRight_apply, map_zero, smul_zero, one_smul, zero_add,
      ← Real.norm_eq_abs]
    refine ((fderiv ℝ F z).le_of_opNorm_le hMz _).trans (le_trans ?_ (hεM.trans (by linarith)))
    exact mul_le_mul_of_nonneg_left (max_le (hw.norm_le x) hk) (abs_nonneg M)
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.smulRight_apply, zero_smul, add_zero, ContinuousLinearMap.inl_apply,
      ← Real.norm_eq_abs]
    have hsplit : fderiv ℝ F z (v + s • fderiv ℝ w x v, 0) - fderiv ℝ F (x, 0) (v, 0) =
        (fderiv ℝ F z - fderiv ℝ F (x, 0)) (v, 0) +
          fderiv ℝ F z (s • fderiv ℝ w x v, 0) := by
      rw [sub_apply, show ((v + s • fderiv ℝ w x v, (0 : ℝ × ℝ)) :
        SpaceTime × (ℝ × ℝ)) = (v, 0) + (s • fderiv ℝ w x v, 0) by simp, map_add]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(fderiv ℝ F z - fderiv ℝ F (x, 0)) (v, (0 : ℝ × ℝ))‖ ≤ ε₀ / 2 * ‖v‖ := by
      refine (ContinuousLinearMap.le_of_opNorm_le _ (by simpa [dist_eq_norm] using hd.le) _).trans
        ?_
      simp
    have h2 : ‖((s • fderiv ℝ w x v, 0) : SpaceTime × (ℝ × ℝ))‖ ≤ ε * ‖v‖ := by
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg (s • fderiv ℝ w x v)),
        norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
        ((fderiv ℝ w x).le_of_opNorm_le (hw.norm_fderiv_le x) v)
    have h3 := ((fderiv ℝ F z).le_of_opNorm_le hMz _).trans
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg M))
    have h4 : |M| * (ε * ‖v‖) ≤ ε₀ / 2 * ‖v‖ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hεM (norm_nonneg v)
    linarith

/-- A cut by functions of parameters keeps its shape under small shifts and changes of the
parameters. -/
theorem exists_moved_cut {F : Fin 2 → SpaceTime × (ℝ × ℝ) → ℝ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    {C : Fin 2 → Set ℝ} (hC : ∀ i, IsClosed (C i))
    (hint : ∀ p ∈ T.carrier, (∀ i, F i (p, 0) ∈ C i) → p.2 ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ p ∈ T.carrier, (∀ i, F i (p, 0) ∈ C i) → ∀ c : Fin 2 → ℝ,
      ∃ v ∈ tangentSpan T.carrier p, ∀ i, F i (p, 0) ∈ frontier (C i) →
        fderiv ℝ (fun y => F i (y, 0)) p v = c i)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ k : ℝ × ℝ, ‖k‖ ≤ ε →
      ∃ H : SpaceTime → SpaceTime, Continuous H ∧
        InjOn H {p ∈ T.carrier | ∀ i, F i (p, 0) ∈ C i} ∧
        H '' {p ∈ T.carrier | ∀ i, F i (p, 0) ∈ C i} =
          {p ∈ T.carrier | ∀ i, F i (p + w p, k) ∈ C i} ∧
        ∀ x ∈ T.carrier, (∀ i, F i (x, 0) ∈ C i) → ‖H x - x‖ ≤ η ∧
          ∀ i, F i (x, 0) ∈ frontier (C i) ↔ F i (H x + w (H x), k) ∈ frontier (C i) := by
  obtain ⟨ε₀, hε₀, hcut⟩ := T.exists_stable_cut (g := fun i y => F i (y, 0))
    (fun i => (hF i).comp (contDiff_id.prodMk contDiff_const)) hC hint hreg hη
  choose ε hε hle using fun i => T.exists_moved_le (hF i) hε₀
  refine ⟨min (ε 0) (ε 1), lt_min (hε 0) (hε 1), fun w hw k hk => ?_⟩
  have hi : ∀ i, min (ε 0) (ε 1) ≤ ε i := fun i => by fin_cases i <;> simp
  obtain ⟨H, h1, h2, h3, h4⟩ := hcut (fun i q => F i (q.2 + q.1 • w q.2, q.1 • k))
    (fun i => (hF i).comp ((contDiff_snd.add (contDiff_fst.smul (hw.contDiff.comp contDiff_snd)
      )).prodMk (contDiff_fst.smul contDiff_const)))
    (fun i x => by simp) fun i => hle i w (hw.mono (hi i)) k (hk.trans (hi i))
  simp only [one_smul] at h3 h4
  exact ⟨H, h1, h2, h3, h4⟩

/-- Two linear functions independent on a tangent plane take all pairs of values there. -/
theorem exists_mem_tangentSpan_eq {p : SpaceTime} (hp : p ∈ T.carrier)
    {L : SpaceTime →L[ℝ] ℝ × ℝ} (hL : ∀ v ∈ tangentSpan T.carrier p, L v = 0 → v = 0)
    (c : ℝ × ℝ) : ∃ v ∈ tangentSpan T.carrier p, L v = c := by
  obtain ⟨v₀, v₁, hli, heq, -⟩ := T.exists_curves hp
  have hfin : Module.finrank ℝ (tangentSpan T.carrier p) = Module.finrank ℝ (ℝ × ℝ) := by
    rw [heq, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli]
    simp
  have hinj : Injective (L.toLinearMap.comp (tangentSpan T.carrier p).subtype) :=
    (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (hL v v.2 hv)
  obtain ⟨v, hv⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj c
  exact ⟨v, v.2, hv⟩

/-- A regular slice over a disc, transversal to the rim, is carried onto the moved slices at
nearby times by a map near the identity, rim to rim. -/
theorem exists_moved_slice {centre : ℝ × ℝ} {radius a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ p ∈ T.carrier, p.2 = a → shadowPoint p ∈ roundDisc centre radius →
      ¬ T.IsCriticalPoint p)
    (hrim : ∀ p ∈ T.carrier, p.2 = a →
      (p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 = radius ^ 2 →
      ∀ v ∈ tangentSpan T.carrier p, radialTime centre p v = 0 → v = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ a', |a' - a| ≤ ε →
      ∃ H : SpaceTime → SpaceTime, Continuous H ∧
        InjOn H {p ∈ T.carrier | p.2 = a ∧ shadowPoint p ∈ roundDisc centre radius} ∧
        H '' {p ∈ T.carrier | p.2 = a ∧ shadowPoint p ∈ roundDisc centre radius} =
          {p ∈ T.carrier | (p + w p).2 = a' ∧ shadowPoint (p + w p) ∈ roundDisc centre radius} ∧
        ∀ x ∈ T.carrier, x.2 = a → shadowPoint x ∈ roundDisc centre radius → ‖H x - x‖ ≤ η ∧
          ((x.1 0 - centre.1) ^ 2 + (x.1 1 - centre.2) ^ 2 = radius ^ 2 →
            ((H x + w (H x)).1 0 - centre.1) ^ 2 + ((H x + w (H x)).1 1 - centre.2) ^ 2 =
              radius ^ 2) := by
  set F : Fin 2 → SpaceTime × (ℝ × ℝ) → ℝ := ![fun q => q.1.2 - a - q.2.1,
    fun q => (q.1.1 0 - centre.1) ^ 2 + (q.1.1 1 - centre.2) ^ 2 - radius ^ 2]
  set C : Fin 2 → Set ℝ := ![{0}, Iic 0]
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i => by
    fin_cases i <;> simp [F] <;> fun_prop
  have hX : ∀ p : SpaceTime, ∀ k : ℝ × ℝ, (∀ i, F i (p, k) ∈ C i) ↔
      p.2 = a + k.1 ∧ shadowPoint p ∈ roundDisc centre radius := fun p k => by
    simp [Fin.forall_fin_two, F, C, roundDisc, shadowPoint, sub_eq_iff_eq_add',
      add_comm]
  have hD : ∀ p v, fderiv ℝ (fun y : SpaceTime => F 0 (y, 0)) p v = v.2 ∧
      fderiv ℝ (fun y : SpaceTime => F 1 (y, 0)) p v =
        2 * ((p.1 0 - centre.1) * v.1 0 + (p.1 1 - centre.2) * v.1 1) := fun p v => by
    have h0 : HasFDerivAt (fun y : SpaceTime => F 0 (y, 0)) (ContinuousLinearMap.snd ℝ _ ℝ) p := by
      simpa [F] using (hasFDerivAt_snd (p := p)).sub_const a
    have hc : ∀ i : Fin 3, ∀ c : ℝ, HasFDerivAt (fun y : SpaceTime => y.1 i - c)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ ℝ)) p := fun i c =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hasFDerivAt_fst).sub_const c
    have h1 := (((hc 0 centre.1).pow 2).add ((hc 1 centre.2).pow 2)).sub_const (radius ^ 2)
    refine ⟨by rw [h0.fderiv]; rfl, ?_⟩
    rw [show (fun y : SpaceTime => F 1 (y, 0)) = fun y => (y.1 0 - centre.1) ^ 2 +
      (y.1 1 - centre.2) ^ 2 - radius ^ 2 from rfl]
    simp only [Pi.add_apply] at h1
    rw [h1.fderiv]
    simp
    ring
  obtain ⟨ε, hε, hcut⟩ := T.exists_moved_cut hF (C := C)
    (fun i => by fin_cases i <;> simp [C, isClosed_Iic])
    (fun p _ hp => by rw [((hX p 0).1 hp).1]; simpa using ha)
    (fun p hp hpX c => by
      obtain ⟨hpa, hpd⟩ := (hX p 0).1 hpX
      simp only [Prod.fst_zero, add_zero] at hpa
      by_cases hr : (p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 = radius ^ 2
      · obtain ⟨v, hv, hvc⟩ := T.exists_mem_tangentSpan_eq hp (hrim p hp hpa hr) (c 1 / 2, c 0)
        simp only [radialTime_apply, Prod.mk.injEq] at hvc
        refine ⟨v, hv, Fin.forall_fin_two.2 ⟨fun _ => (hD p v).1.trans hvc.2, fun _ => ?_⟩⟩
        rw [(hD p v).2, hvc.1]
        ring
      · have hc := hreg p hp hpa hpd
        simp only [IsCriticalPoint, not_and, not_forall, exists_prop] at hc
        obtain ⟨v, hv, hv2⟩ := hc hp
        refine ⟨(c 0 / v.2) • v, Submodule.smul_mem _ _ hv,
          Fin.forall_fin_two.2 ⟨fun _ => ?_, fun hf => absurd ?_ hr⟩⟩
        · rw [(hD p _).1, Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ hv2]
        · simpa [F, C, sub_eq_zero] using hf) hη
  refine ⟨ε, hε, fun w hw a' ha' => ?_⟩
  obtain ⟨H, h1, h2, h3, h4⟩ := hcut w hw (a' - a, 0) (by
    simpa [Prod.norm_def] using ha')
  simp only [hX, Prod.fst_zero, add_zero, add_sub_cancel] at h2 h3
  refine ⟨H, h1, h2, h3, fun x hx hxa hxd => ?_⟩
  obtain ⟨h5, h6⟩ := h4 x hx ((hX x 0).2 ⟨by simpa using hxa, hxd⟩)
  refine ⟨h5, fun hr => ?_⟩
  have := (h6 1).1 (by simpa [F, C, sub_eq_zero] using hr)
  simpa [F, C, sub_eq_zero] using this

end Canon.LinkCobordism
