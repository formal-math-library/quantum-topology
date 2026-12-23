import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDiscNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.HomotopyCrossings
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Basic

/-!
# The bigon criterion for curves of a level on the edge of a piece

A curve of a level that crosses the sutures transversally, and with them cuts no bigon from the
edge off the filled sutures, crosses the sutures no more often than any move of it. The move is
compared on each interval between two crossings of filled sutures, or on a period if there are
none, in the universal covering of a part of the edge.

## Main results

* `Canon.Sutured.Piece.ncard_le_of_isMovedCurve`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff Real unitInterval

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
variable {P : Piece N} {z : N → ℝ} {r : ℝ}

/-- Along a curve of a transversal level the sign changes at each of its isolated zeros. -/
theorem eventually_crossing (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    {c₀ : ℝ → N} (hc₀ : Continuous c₀) (hmem : ∀ t, c₀ t ∈ P.edge ∩ z ⁻¹' {r})
    (hinj : ∀ a, InjOn c₀ (Ico a (a + 1))) {τ : ℝ} (hτ : P.sign (c₀ τ) = 0) :
    (∀ᶠ t in 𝓝[≠] τ, P.sign (c₀ t) ≠ 0) ∧
      ((∀ᶠ t in 𝓝[≠] τ, (P.sign (c₀ t) < 0 ↔ t < τ)) ∨
        ∀ᶠ t in 𝓝[≠] τ, (P.sign (c₀ t) < 0 ↔ τ < t)) := by
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have := hι.isManifold
  set w : ℝ → {y : N // P.height y = 0} := fun t => ⟨c₀ t, (hmem t).1⟩
  have hwc : Continuous w := hc₀.subtype_mk _
  set g : N → ℝ × ℝ := fun y => (P.sign y, z y - r)
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ g :=
    P.contMDiff_sign.prodMk_space (hz.sub contMDiff_const)
  have hd : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, g y)) (c₀ τ)) := by
    have hF := ((P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hz))
      (c₀ τ)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h := ((hasFDerivAt_id (𝕜 := ℝ) _).sub_const
      ((0 : ℝ), (0 : ℝ), r)).hasMFDerivAt.comp (c₀ τ) hF.hasMFDerivAt
    rw [show (fun y => (P.height y, g y)) =
      (fun p : ℝ × ℝ × ℝ => id p - (0, 0, r)) ∘ fun y => (P.height y, P.sign y, z y) from
      funext fun y => by simp [g], h.mfderiv]
    exact hs _ (hmem τ).1 hτ (hmem τ).2
  obtain ⟨e, -, hwe, -, -, he⟩ := exists_chart_axes_of_surjective (hg.comp hι.contMDiff)
    (z := w τ) (Prod.ext hτ (sub_eq_zero.2 (hmem τ).2) : g (c₀ τ) = 0)
    ((hι.surjective_mfderiv_comp_iff (z := w τ)
      ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp)) (fun v => v.2)
      (P.isCompactSide.regular _ (hmem τ).1) ((hg _).mdifferentiableAt (by simp))).2 hd)
    isOpen_univ (mem_univ _)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (hwc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hwe))
  set η := min (δ / 2) (1 / 4)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hsub : ∀ t ∈ Icc (τ - η) (τ + η), w t ∈ e.source := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - τ| ≤ η).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  have hz0 : ∀ t, z (c₀ t) - r = 0 := fun t => sub_eq_zero.2 (hmem t).2
  have hi : InjOn (fun t => P.sign (c₀ t)) (Icc (τ - η) (τ + η)) := fun s hs' t ht hst => by
    have hst' : w s = w t := e.injOn (hsub s hs') (hsub t ht) (by
      obtain ⟨hs1, hs0⟩ := he _ (hsub s hs')
      obtain ⟨ht1, ht0⟩ := he _ (hsub t ht)
      ext i
      fin_cases i
      · exact hs0.trans ((hz0 s).trans ((hz0 t).symm.trans ht0.symm))
      · exact hs1.trans (hst.trans ht1.symm))
    have hη4 : η ≤ 1 / 4 := min_le_right _ _
    exact hinj (τ - η) ⟨hs'.1, by linarith [hs'.2]⟩ ⟨ht.1, by linarith [ht.2]⟩
      (congrArg Subtype.val hst')
  have hev : ∀ᶠ t in 𝓝[≠] τ, t ∈ Icc (τ - η) (τ + η) ∧ t ≠ τ :=
    (eventually_nhdsWithin_of_eventually_nhds
      (Icc_mem_nhds (by linarith) (by linarith))).and self_mem_nhdsWithin
  have hτI : τ ∈ Icc (τ - η) (τ + η) := ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hev] with t ht h0
    exact ht.2 (hi ht.1 hτI (h0.trans hτ.symm))
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith)
    (P.continuous_sign.comp hc₀).continuousOn hi with hm | hm
  · refine .inl ?_
    filter_upwards [hev] with t ht
    rw [← hτ]
    exact hm.lt_iff_lt ht.1 hτI
  · refine .inr ?_
    filter_upwards [hev] with t ht
    rw [← hτ]
    exact hm.lt_iff_gt ht.1 hτI

/-- Along a curve of a transversal level the zeros of the sign are finite in bounded intervals. -/
theorem finite_zeros (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    {c₀ : ℝ → N} (hc₀ : Continuous c₀) (hmem : ∀ t, c₀ t ∈ P.edge ∩ z ⁻¹' {r})
    (hinj : ∀ a, InjOn c₀ (Ico a (a + 1))) (a b : ℝ) :
    {t ∈ Icc a b | P.sign (c₀ t) = 0}.Finite := by
  have hloc : ∀ τ : ℝ, ∀ᶠ t in 𝓝 τ, P.sign (c₀ t) = 0 → t = τ := fun τ => by
    by_cases h0 : P.sign (c₀ τ) = 0
    · filter_upwards [eventually_nhdsWithin_iff.1
        (eventually_crossing hz hs hc₀ hmem hinj h0).1] with t ht h
      by_contra hne
      exact ht hne h
    · filter_upwards [((P.continuous_sign.comp hc₀).continuousAt).eventually_ne h0] with t ht h
      exact absurd h ht
  obtain ⟨s, -, hcov⟩ := isCompact_Icc.elim_nhds_subcover
    (fun τ => {t | P.sign (c₀ t) = 0 → t = τ}) fun τ _ => hloc τ
  refine s.finite_toSet.subset fun t ht => ?_
  obtain ⟨τ, hτ, h⟩ := mem_iUnion₂.1 (hcov ht.1)
  exact (h ht.2 : t = τ) ▸ hτ

/-- A connected family of points of the edge off the filled sutures lies in a connected surface on
which the sign has flat zeros. -/
private theorem exists_component {α : Type*} [TopologicalSpace α] [PreconnectedSpace α]
    {f : α → N} (hf : Continuous f) (hfU : ∀ a, f a ∈ P.edge \ P.filled) (a₀ : α) :
    ∃ S : Set {y : N // P.height y = 0}, (∀ a, (⟨f a, (hfU a).1⟩ : {y // P.height y = 0}) ∈ S) ∧
      (∀ w ∈ S, w.1 ∉ P.filled) ∧ HasPlaneCharts S ∧ PathConnectedSpace S ∧
      IsFlatZero fun w : S => P.sign w.1.1 := by
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have := hι.isManifold
  have hZ : HasPlaneCharts {y : N // P.height y = 0} := hasPlaneCharts_of_chartedSpace_euclidean
  have := hZ.locallyPathConnectedSpace
  set W : Set {y : N // P.height y = 0} := Subtype.val ⁻¹' P.filledᶜ
  have hW : IsOpen W := P.isClosed_filled.isOpen_compl.preimage continuous_subtype_val
  set f' : α → {y : N // P.height y = 0} := fun a => ⟨f a, (hfU a).1⟩
  set S := connectedComponentIn W (f' a₀)
  have hSo : IsOpen S := hW.connectedComponentIn
  have := hSo.locallyPathConnectedSpace
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1
    (isConnected_connectedComponentIn_iff.2 (hfU a₀).2)
  have hflat : IsFlatZero fun w : {y : N // P.height y = 0} => P.sign w.1 := fun w hw => by
    obtain ⟨e, -, hwe, -, -, he⟩ := exists_chart_axis_of_surjective
      (P.contMDiff_sign.comp hι.contMDiff) (z := w) hw
      ((hι.surjective_mfderiv_comp_iff
        ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp)) (fun v => v.2)
        (P.isCompactSide.regular _ w.2) ((P.contMDiff_sign _).mdifferentiableAt (by simp))).2
          (P.transverse w w.2 (by simp [show P.sign w.1 = 0 from hw])))
      isOpen_univ (mem_univ _)
    refine ⟨e.transHomeomorph Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, hwe,
      fun y hy => ?_⟩
    simp [Complex.orthonormalBasisOneI_repr_symm_apply, show e y 1 = P.sign y.1 from he y hy]
  exact ⟨S, fun a => (isPreconnected_range (hf.subtype_mk fun a => (hfU a).1))
      |>.subset_connectedComponentIn (mem_range_self a₀)
        (range_subset_iff.2 fun a => (hfU a).2) (mem_range_self a),
    fun w hw => connectedComponentIn_subset W _ hw, hZ.subtype hSo,
    pathConnectedSpace_iff_connectedSpace.2 inferInstance,
    hflat.comp_isLocalHomeomorph hSo.isOpenEmbedding_subtypeVal.isLocalHomeomorph⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- Bigons in a surface of the edge off the filled sutures between the level and the zeros of the
sign are bigons of the level and the sutures that are not filled. -/
private theorem not_hasBigon_subtype
    (hno : ∀ f : ℂ → N, IsDiscMap f → MapsTo f (closedBall 0 1) (P.edge \ P.filled) →
      MapsTo f {w | ‖w‖ = 1 ∧ 0 ≤ w.im} (P.sutures \ P.filled) →
      ¬ MapsTo f {w | ‖w‖ = 1 ∧ w.im ≤ 0} (P.edge ∩ z ⁻¹' {r}))
    {S : Set {y : N // P.height y = 0}} (hS : ∀ w ∈ S, w.1 ∉ P.filled) {A : Set S}
    (hA : ∀ w ∈ A, z w.1.1 = r) :
    ¬ HasBigon univ A ((fun w : S => P.sign w.1.1) ⁻¹' {0}) := by
  rintro ⟨g, hg, -⟩
  set i : S → N := fun w => w.1.1
  have hic : Continuous i := continuous_subtype_val.comp continuous_subtype_val
  have hi : Injective i := Subtype.val_injective.comp Subtype.val_injective
  have hf : IsBigon (P.edge ∩ z ⁻¹' {r}) (P.sutures \ P.filled) (i ∘ g) :=
    ⟨⟨hic.comp_continuousOn hg.isDiscMap.continuousOn, hi.comp_injOn hg.isDiscMap.injOn⟩,
      fun w hw => ⟨(g w).1.2, hA _ (hg.upper hw)⟩,
      fun w hw => ⟨⟨(g w).1.2, hg.lower hw⟩, hS _ (g w).2⟩⟩
  exact hno _ hf.symm.isDiscMap (fun w _ => ⟨(g _).1.2, hS _ (g _).2⟩) hf.symm.upper hf.symm.lower

variable [T2Space N] [SigmaCompactSpace N] {F : ℝ × ℝ → N}

/-- A closed curve off the filled sutures crosses in a period no more than a move of it. -/
private theorem ncard_period_le (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hno : ∀ f : ℂ → N, IsDiscMap f → MapsTo f (closedBall 0 1) (P.edge \ P.filled) →
      MapsTo f {w | ‖w‖ = 1 ∧ 0 ≤ w.im} (P.sutures \ P.filled) →
      ¬ MapsTo f {w | ‖w‖ = 1 ∧ w.im ≤ 0} (P.edge ∩ z ⁻¹' {r}))
    (hF : Continuous F) (hedge : ∀ v, F v ∈ P.edge) (hlev : ∀ t, z (F (0, t)) = r)
    (hinj : ∀ a, InjOn (fun t => F (0, t)) (Ico a (a + 1)))
    (hper : ∀ u t, F (u, t + 1) = F (u, t))
    (hfill : ∀ u t, F (u, t) ∈ P.filled ↔ F (0, t) ∈ P.filled)
    (hno0 : ∀ t, F (0, t) ∉ P.filled)
    (hfin1 : ∀ a b, {t ∈ Icc a b | P.sign (F (1, t)) = 0}.Finite) :
    ∃ t₀, {t ∈ Ico t₀ (t₀ + 1) | P.sign (F (0, t)) = 0}.ncard ≤
      {t ∈ Ico t₀ (t₀ + 1) | P.sign (F (1, t)) = 0}.ncard := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : SecondCountableTopology {y : N // P.height y = 0} :=
    IsEmbedding.subtypeVal.secondCountableTopology
  set c₀ : ℝ → N := fun t => F (0, t)
  have hc₀ : Continuous c₀ := hF.comp (by fun_prop)
  have hmem : ∀ t, c₀ t ∈ P.edge ∩ z ⁻¹' {r} := fun t => ⟨hedge _, hlev t⟩
  have hU : ∀ v, F v ∈ P.edge \ P.filled := fun v =>
    ⟨hedge v, fun h => hno0 _ ((hfill v.1 v.2).1 h)⟩
  obtain ⟨S, hFS, hSf, hSc, _, hflat⟩ := exists_component hF hU (0, 0)
  obtain ⟨t₀, ht₀, h0⟩ := ((Ioo_infinite zero_lt_one).sdiff
    ((finite_zeros hz hs hc₀ hmem hinj 0 1).union (hfin1 0 1))).nonempty
  simp only [mem_union, mem_ofPred_eq, not_or, not_and] at h0
  have h0' := h0.1 (Ioo_subset_Icc_self ht₀)
  have h1' := h0.2 (Ioo_subset_Icc_self ht₀)
  have hp : ∀ u : ℝ, P.sign (F (u, t₀ + 1)) = P.sign (F (u, t₀)) := fun u => by rw [hper]
  have key := ncard_zeros_le_of_periodic hSc
    (P.continuous_sign.comp (continuous_subtype_val.comp continuous_subtype_val)) hflat
    (G := fun v => (⟨⟨F v, hedge v⟩, hFS v⟩ : S))
    ((hF.subtype_mk hedge).subtype_mk hFS) (fun u t => Subtype.ext (Subtype.ext (hper u t)))
    (fun a b => (finite_zeros hz hs hc₀ hmem hinj a b).subset
      fun t ht => ⟨Ioo_subset_Icc_self ht.1, ht.2⟩)
    (fun τ hτ => (eventually_crossing hz hs hc₀ hmem hinj hτ).2) ?_
    (not_hasBigon_subtype hno hSf (by rintro _ ⟨t, rfl⟩; exact hlev t)) (t₀ := t₀) h0' h1'
    ((hfin1 t₀ (t₀ + 1)).subset fun t ht => ⟨Ioc_subset_Icc_self ht.1, ht.2⟩)
  · refine ⟨t₀, ?_⟩
    have hset : ∀ u, P.sign (F (u, t₀)) ≠ 0 → {t ∈ Ico t₀ (t₀ + 1) | P.sign (F (u, t)) = 0} =
        {t ∈ Ioc t₀ (t₀ + 1) | P.sign (F (u, t)) = 0} := fun u hu => by
      ext t
      exact ⟨fun ⟨h, h'⟩ => ⟨⟨h.1.lt_of_ne fun e => hu (e ▸ h'), h.2.le⟩, h'⟩,
        fun ⟨h, h'⟩ => ⟨⟨h.1.le, h.2.lt_of_ne fun e => hu (by rw [← hp u, ← e]; exact h')⟩, h'⟩⟩
    rw [hset 0 h0', hset 1 h1']
    exact key
  intro a b hab ha hb hmid
  suffices hlt : b < a + 1 from fun s hs' t ht e => hinj a ⟨hs'.1, hs'.2.trans_lt hlt⟩
    ⟨ht.1, ht.2.trans_lt hlt⟩ (congrArg (fun w : S => w.1.1) e)
  by_contra hle
  have hmid' : ∀ t ∈ Ioo a (a + 1), P.sign (c₀ t) ≠ 0 :=
    fun t ht => hmid t ⟨ht.1, ht.2.trans_le (not_lt.1 hle)⟩
  obtain ⟨hne, hsign⟩ := eventually_crossing hz hs hc₀ hmem hinj (τ := a) ha
  rcases hsign with h | h
  all_goals
    obtain ⟨x, ⟨hx, hxne⟩, hxa⟩ := (((h.and hne).filter_mono (nhdsLT_le_nhdsNE a)).and
      (Ioo_mem_nhdsLT (show a - 1 < a by linarith))).exists
    obtain ⟨y, ⟨hy, hyne⟩, hya⟩ := (((h.and hne).filter_mono (nhdsGT_le_nhdsNE a)).and
      (Ioo_mem_nhdsGT (show a < a + 1 by linarith))).exists
    have hx1 : x + 1 ∈ Ioo a (a + 1) := ⟨by linarith [hxa.1], by linarith [hxa.2]⟩
    simp only [hxa.2, hya.1, not_lt.2 hxa.2.le, not_lt.2 hya.1.le, iff_true, iff_false,
      not_lt] at hx hy
    rw [← show c₀ (x + 1) = c₀ x from hper 0 x] at hx hxne
    obtain ⟨s, hs', hs0⟩ : ∃ s ∈ Ioo a (a + 1), P.sign (c₀ s) = 0 := by
      first
        | exact isPreconnected_Ioo.intermediate_value₂ hx1 hya
            (P.continuous_sign.comp hc₀).continuousOn continuousOn_const hx.le hy
        | exact isPreconnected_Ioo.intermediate_value₂ hya hx1
            (P.continuous_sign.comp hc₀).continuousOn continuousOn_const hy.le hx
    exact hmid' s hs' hs0

/-- Between two crossings of filled sutures a curve crosses no more than a move of it. -/
private theorem ncard_segment_le (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hno : ∀ f : ℂ → N, IsDiscMap f → MapsTo f (closedBall 0 1) (P.edge \ P.filled) →
      MapsTo f {w | ‖w‖ = 1 ∧ 0 ≤ w.im} (P.sutures \ P.filled) →
      ¬ MapsTo f {w | ‖w‖ = 1 ∧ w.im ≤ 0} (P.edge ∩ z ⁻¹' {r}))
    (hF : Continuous F) (hedge : ∀ v, F v ∈ P.edge) (hlev : ∀ t, z (F (0, t)) = r)
    (hinj : ∀ a, InjOn (fun t => F (0, t)) (Ico a (a + 1)))
    (hfill : ∀ u t, F (u, t) ∈ P.filled ↔ F (0, t) ∈ P.filled)
    (hfin1 : ∀ a b, {t ∈ Icc a b | P.sign (F (1, t)) = 0}.Finite)
    {α β : ℝ} (hαβ : α < β) (hβ : β ≤ α + 1) (hα₀ : F (0, α) ∈ P.filled)
    (hβ₀ : F (0, β) ∈ P.filled) (hmid : ∀ t ∈ Ioo α β, F (0, t) ∉ P.filled) :
    {t ∈ Ioo α β | P.sign (F (0, t)) = 0}.ncard ≤
      {t ∈ Ioo α β | P.sign (F (1, t)) = 0}.ncard := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : SecondCountableTopology {y : N // P.height y = 0} :=
    IsEmbedding.subtypeVal.secondCountableTopology
  set c₀ : ℝ → N := fun t => F (0, t)
  have hc₀ : Continuous c₀ := hF.comp (by fun_prop)
  have hmem : ∀ t, c₀ t ∈ P.edge ∩ z ⁻¹' {r} := fun t => ⟨hedge _, hlev t⟩
  -- near the ends the move meets no suture
  have hev : ∀ γ, F (0, γ) ∈ P.filled →
      ∀ᶠ t in 𝓝 γ, ∀ u ∈ Icc (0 : ℝ) 1, F (u, t) ∉ P.sutures \ P.filled := fun γ hγ =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun u _ =>
      ((hF.comp continuous_swap).continuousAt (x := (γ, u))).preimage_mem_nhds
        (P.isCurve_sutures_diff_filled.isClosed.isOpen_compl.mem_nhds
          fun h => h.2 ((hfill u γ).2 hγ))
  set m := (α + β) / 2
  obtain ⟨a₀, ha₀, hsa⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (mem_nhdsWithin_of_mem_nhds (hev α hα₀) : _ ∈ 𝓝[>] α)
  obtain ⟨b₀, hb₀, hsb⟩ := mem_nhdsLT_iff_exists_Ico_subset.1
    (mem_nhdsWithin_of_mem_nhds (hev β hβ₀) : _ ∈ 𝓝[<] β)
  set a := min a₀ m
  set b := max b₀ m
  have hab : a ≤ b := (min_le_right _ _).trans (le_max_right _ _)
  have hαa : α < a := lt_min ha₀ (by show α < (α + β) / 2; linarith)
  have hbβ : b < β := max_lt hb₀ (by show (α + β) / 2 < β; linarith)
  have hin : ∀ t ∈ Icc a b, t ∈ Ioo α β := fun t ht =>
    ⟨hαa.trans_le ht.1, ht.2.trans_lt hbβ⟩
  have hout : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo α β, (t ≤ a ∨ b ≤ t) → P.sign (F (u, t)) ≠ 0 :=
    fun u hu t ht hor h0 => by
      have hnf : F (u, t) ∉ P.filled := fun h => hmid t ht ((hfill u t).1 h)
      rcases hor with h | h
      · exact hsa ⟨ht.1, h.trans (min_le_left _ _)⟩ u hu ⟨⟨hedge _, h0⟩, hnf⟩
      · exact hsb ⟨(le_max_left _ _).trans h, ht.2⟩ u hu ⟨⟨hedge _, h0⟩, hnf⟩
  set π₀ : ℝ → ℝ := fun t => projIcc a b hab t
  have hπc : Continuous π₀ := continuous_subtype_val.comp continuous_projIcc
  have hπ : ∀ t, π₀ t ∈ Icc a b := fun t => (projIcc a b hab t).2
  have hπid : ∀ t ∈ Icc a b, π₀ t = t := fun t ht => by simp [π₀, projIcc_of_mem hab ht]
  have hFπ : Continuous fun v : ℝ × ℝ => F (v.1, π₀ v.2) := hF.comp (by fun_prop)
  have hU : ∀ v : ℝ × ℝ, F (v.1, π₀ v.2) ∈ P.edge \ P.filled := fun v =>
    ⟨hedge _, fun h => hmid _ (hin _ (hπ _)) ((hfill _ _).1 h)⟩
  obtain ⟨S, hFS, hSf, hSc, _, hflat⟩ := exists_component hFπ hU (0, 0)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hπzero : ∀ t, P.sign (F (0, π₀ t)) = 0 → t ∈ Ioo a b := fun t h => by
    have hat : a < t := lt_of_not_ge fun hle => hout 0 h01 _ (hin _ (hπ t))
      (.inl (by simp [π₀, projIcc_of_le_left hab hle])) h
    have htb : t < b := lt_of_not_ge fun hle => hout 0 h01 _ (hin _ (hπ t))
      (.inr (by simp [π₀, projIcc_of_right_le hab hle])) h
    exact ⟨hat, htb⟩
  have key := ncard_zeros_le_of_ends hSc
    (P.continuous_sign.comp (continuous_subtype_val.comp continuous_subtype_val)) hflat
    (G := fun v => (⟨⟨F (v.1, π₀ v.2), hedge _⟩, hFS v⟩ : S))
    ((hFπ.subtype_mk fun v => hedge _).subtype_mk hFS) (a := a) (b := b)
    (fun a' b' => (finite_zeros hz hs hc₀ hmem hinj a b).subset fun t ht => by
      have hI := hπzero t ht.2
      exact ⟨Ioo_subset_Icc_self hI, by rw [← hπid t (Ioo_subset_Icc_self hI)]; exact ht.2⟩)
    (fun τ hτ => ?_) (fun x y hxy hx hy _ s hs' t ht e => ?_)
    (not_hasBigon_subtype hno hSf (by rintro _ ⟨t, rfl⟩; exact hlev _)) hab
    (fun u hu => by
      show P.sign (F (u, π₀ a)) ≠ 0
      rw [hπid a (left_mem_Icc.2 hab)]
      exact hout u hu a (hin a (left_mem_Icc.2 hab)) (.inl le_rfl))
    (fun u hu => by
      show P.sign (F (u, π₀ b)) ≠ 0
      rw [hπid b (right_mem_Icc.2 hab)]
      exact hout u hu b (hin b (right_mem_Icc.2 hab)) (.inr le_rfl))
    ((hfin1 a b).subset fun t ht => ⟨ht.1, by rw [← hπid t ht.1]; exact ht.2⟩)
  · have hset : ∀ u ∈ Icc (0 : ℝ) 1, {t ∈ Ioo α β | P.sign (F (u, t)) = 0} =
        {t ∈ Icc a b | P.sign (F (u, π₀ t)) = 0} := fun u hu => by
      ext t
      refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨h, h'⟩ => ⟨hin t h, by rwa [hπid t h] at h'⟩⟩
      have ht : t ∈ Icc a b :=
        ⟨le_of_not_ge fun hle => hout u hu t h (.inl hle) h',
          le_of_not_ge fun hle => hout u hu t h (.inr hle) h'⟩
      exact ⟨ht, by rwa [hπid t ht]⟩
    rw [hset 0 h01, hset 1 (right_mem_Icc.2 zero_le_one)]
    exact key
  · have hI := hπzero τ hτ
    have hτ' : P.sign (c₀ τ) = 0 := by
      show P.sign (F (0, τ)) = 0
      rw [← hπid τ (Ioo_subset_Icc_self hI)]
      exact hτ
    refine (eventually_crossing hz hs hc₀ hmem hinj hτ').2.imp (fun h => ?_) (fun h => ?_) <;>
    · filter_upwards [h, eventually_nhdsWithin_of_eventually_nhds (Icc_mem_nhds hI.1 hI.2)]
        with t ht htI
      show P.sign (F (0, π₀ t)) < 0 ↔ _
      rw [hπid t htI]
      exact ht
  · have hsI : s ∈ Icc a b := ⟨(hπzero x hx).1.le.trans hs'.1, hs'.2.trans (hπzero y hy).2.le⟩
    have htI : t ∈ Icc a b := ⟨(hπzero x hx).1.le.trans ht.1, ht.2.trans (hπzero y hy).2.le⟩
    have e' : F (0, π₀ s) = F (0, π₀ t) := congrArg (fun w : S => w.1.1) e
    rw [hπid s hsI, hπid t htI] at e'
    exact hinj α ⟨(hin s hsI).1.le, (hin s hsI).2.trans_le hβ⟩
      ⟨(hin t htI).1.le, (hin t htI).2.trans_le hβ⟩ e'

/-- The crossings from one crossing of a filled suture to another are no more than those of a move
of the curve. -/
private theorem ncard_Ico_le (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hno : ∀ f : ℂ → N, IsDiscMap f → MapsTo f (closedBall 0 1) (P.edge \ P.filled) →
      MapsTo f {w | ‖w‖ = 1 ∧ 0 ≤ w.im} (P.sutures \ P.filled) →
      ¬ MapsTo f {w | ‖w‖ = 1 ∧ w.im ≤ 0} (P.edge ∩ z ⁻¹' {r}))
    (hF : Continuous F) (hedge : ∀ v, F v ∈ P.edge) (hlev : ∀ t, z (F (0, t)) = r)
    (hinj : ∀ a, InjOn (fun t => F (0, t)) (Ico a (a + 1)))
    (hper : ∀ t, F (0, t + 1) = F (0, t))
    (hfill : ∀ u t, F (u, t) ∈ P.filled ↔ F (0, t) ∈ P.filled)
    (hfix : ∀ t, F (0, t) ∈ P.filled → F (1, t) = F (0, t))
    (hfin1 : ∀ a b, {t ∈ Icc a b | P.sign (F (1, t)) = 0}.Finite)
    {a b : ℝ} (hab : a < b) (ha : F (0, a) ∈ P.filled) (hb : F (0, b) ∈ P.filled) :
    {t ∈ Ico a b | P.sign (F (0, t)) = 0}.ncard ≤
      {t ∈ Ico a b | P.sign (F (1, t)) = 0}.ncard := by
  have hfin : ∀ a b, {t ∈ Icc a b | P.sign (F (0, t)) = 0}.Finite :=
    finite_zeros hz hs (hF.comp (by fun_prop)) (fun t => ⟨hedge _, hlev t⟩) hinj
  have hzero : ∀ u t, F (0, t) ∈ P.filled → (u = 0 ∨ u = 1) → P.sign (F (u, t)) = 0 := by
    rintro u t h (rfl | rfl)
    exacts [(P.filled_subset h).2, (hfix t h).symm ▸ (P.filled_subset h).2]
  induction hk : {t ∈ Ioo a b | F (0, t) ∈ P.filled}.ncard using Nat.strong_induction_on
    generalizing a b with
  | _ k ih =>
    rcases {t ∈ Ioo a b | F (0, t) ∈ P.filled}.eq_empty_or_nonempty with he | ⟨c, hc, hcf⟩
    · have hmid : ∀ t ∈ Ioo a b, F (0, t) ∉ P.filled :=
        fun t ht h => eq_empty_iff_forall_notMem.1 he t ⟨ht, h⟩
      have hb1 : b ≤ a + 1 :=
        le_of_not_gt fun h => hmid (a + 1) ⟨by linarith, h⟩ (by rwa [hper])
      have hins : ∀ u, (u = 0 ∨ u = 1) → {t ∈ Ico a b | P.sign (F (u, t)) = 0} =
          insert a {t ∈ Ioo a b | P.sign (F (u, t)) = 0} := fun u hu => by
        ext t
        simp only [mem_insert_iff, mem_ofPred_eq, mem_Ico, mem_Ioo]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases h1.eq_or_lt with h | h
          exacts [.inl h.symm, .inr ⟨⟨h, h2⟩, h3⟩]
        · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
          exacts [⟨⟨le_rfl, hab⟩, hzero u _ ha hu⟩, ⟨⟨h1.le, h2⟩, h3⟩]
      have hI : ∀ u, {t ∈ Ioo a b | P.sign (F (u, t)) = 0} ⊆
          {t ∈ Icc a b | P.sign (F (u, t)) = 0} := fun u t ht => ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
      rw [hins 0 (.inl rfl), hins 1 (.inr rfl),
        ncard_insert_of_notMem (fun h => lt_irrefl _ h.1.1) ((hfin a b).subset (hI 0)),
        ncard_insert_of_notMem (fun h => lt_irrefl _ h.1.1) ((hfin1 a b).subset (hI 1))]
      exact Nat.add_le_add_right
        (ncard_segment_le hz hs hno hF hedge hlev hinj hfill hfin1 hab hb1 ha hb hmid) 1
    have hsplit : ∀ u, {t ∈ Ico a b | P.sign (F (u, t)) = 0} =
        {t ∈ Ico a c | P.sign (F (u, t)) = 0} ∪ {t ∈ Ico c b | P.sign (F (u, t)) = 0} :=
      fun u => by
        ext t
        simp only [← Ico_union_Ico_eq_Ico hc.1.le hc.2.le, mem_union, mem_ofPred_eq, or_and_right]
    have hd : ∀ u, Disjoint {t ∈ Ico a c | P.sign (F (u, t)) = 0}
        {t ∈ Ico c b | P.sign (F (u, t)) = 0} :=
      fun u => disjoint_left.2 fun t ht ht' => ht.1.2.not_ge ht'.1.1
    have hfu : ∀ a b, {t ∈ Ico a b | P.sign (F (0, t)) = 0}.Finite ∧
        {t ∈ Ico a b | P.sign (F (1, t)) = 0}.Finite := fun a b =>
      ⟨(hfin a b).subset fun t ht => ⟨Ico_subset_Icc_self ht.1, ht.2⟩,
        (hfin1 a b).subset fun t ht => ⟨Ico_subset_Icc_self ht.1, ht.2⟩⟩
    have hff : {t ∈ Ioo a b | F (0, t) ∈ P.filled}.Finite :=
      (hfin a b).subset fun t ht => ⟨Ioo_subset_Icc_self ht.1, (P.filled_subset ht.2).2⟩
    rw [hsplit 0, hsplit 1, ncard_union_eq (hd 0) (hfu a c).1 (hfu c b).1,
      ncard_union_eq (hd 1) (hfu a c).2 (hfu c b).2]
    refine add_le_add (ih _ ?_ hc.1 ha hcf rfl) (ih _ ?_ hc.2 hcf hb rfl)
    · exact hk ▸ ncard_lt_ncard ⟨fun t ht => ⟨⟨ht.1.1, ht.1.2.trans hc.2⟩, ht.2⟩,
        fun h => lt_irrefl c (h ⟨hc, hcf⟩).1.2⟩ hff
    · exact hk ▸ ncard_lt_ncard ⟨fun t ht => ⟨⟨hc.1.trans ht.1.1, ht.1.2⟩, ht.2⟩,
        fun h => lt_irrefl c (h ⟨hc, hcf⟩).1.1⟩ hff

/-- The bigon criterion: without bigons between a curve of a transversal level and the sutures
that are not filled, no move of the curve has fewer crossings with the sutures. -/
theorem ncard_le_of_isMovedCurve (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (hs : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hno : ∀ f : ℂ → N, IsDiscMap f → MapsTo f (closedBall 0 1) (P.edge \ P.filled) →
      MapsTo f {w | ‖w‖ = 1 ∧ 0 ≤ w.im} (P.sutures \ P.filled) →
      ¬ MapsTo f {w | ‖w‖ = 1 ∧ w.im ≤ 0} (P.edge ∩ z ⁻¹' {r}))
    {c : Set N} (hc : c ⊆ P.edge ∩ z ⁻¹' {r}) {γ : C(Circle, N)} (hγ : P.IsMovedCurve c γ)
    (hfin : (γ ⁻¹' P.sutures).Finite) :
    (c ∩ P.sutures).ncard ≤ (γ ⁻¹' P.sutures).ncard := by
  obtain ⟨H, hH0, hHc, hH1, hH⟩ := hγ
  set e : ℝ → Circle := fun t => Circle.exp (2 * π * t)
  have he1 : ∀ t, e (t + 1) = e t := fun t => by
    simp only [e, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  have heI : ∀ a, InjOn e (Ico a (a + 1)) := fun a s hs' t ht h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have hst : s = t + m := mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans (by ring))
    have h1 : ((-1 : ℤ) : ℝ) < m ∧ (m : ℝ) < ((1 : ℤ) : ℝ) :=
      ⟨by push_cast; linarith [hs'.1, ht.2], by push_cast; linarith [hs'.2, ht.1]⟩
    have hm0 : m = 0 := by
      have h2 := h1
      norm_cast at h2
      omega
    simpa [hm0] using hst
  have heS : ∀ a θ, ∃ t ∈ Ico a (a + 1), e t = θ := fun a θ => by
    obtain ⟨x, -, rfl⟩ := exists_exp_pi_mul_eq θ
    refine ⟨toIcoMod one_pos a (x / 2), toIcoMod_mem_Ico one_pos a (x / 2), ?_⟩
    show Circle.exp _ = _
    rw [Circle.exp_eq_exp]
    refine ⟨-toIcoDiv one_pos a (x / 2), ?_⟩
    rw [← self_sub_toIcoDiv_zsmul one_pos a (x / 2), zsmul_eq_mul, mul_one]
    push_cast
    ring
  set F : ℝ × ℝ → N := fun v => H (projIcc 0 1 zero_le_one v.1, e v.2)
  have hF : Continuous F := H.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk (by fun_prop))
  have hF0 : ∀ t, F (0, t) = H (0, e t) := fun t => by simp [F]
  have hF1 : ∀ t, F (1, t) = γ (e t) := fun t => by
    rw [← hH1]
    simp [F]
  have hedge : ∀ v, F v ∈ P.edge := fun v => (hH _ _).1
  have hlev : ∀ t, z (F (0, t)) = r := fun t =>
    (hc (hHc ▸ mem_range_self (e t) : H (0, e t) ∈ c)).2 |> fun h => by rw [hF0]; exact h
  have hinj : ∀ a, InjOn (fun t => F (0, t)) (Ico a (a + 1)) := fun a s hs' t ht h => by
    simp only [hF0] at h
    exact heI a hs' ht (hH0 h)
  have hper : ∀ u t, F (u, t + 1) = F (u, t) := fun u t => by simp [F, he1]
  have hfill : ∀ u t, F (u, t) ∈ P.filled ↔ F (0, t) ∈ P.filled := fun u t => by
    rw [hF0]
    exact (hH _ _).2.1
  have hfix : ∀ t, F (0, t) ∈ P.filled → F (1, t) = F (0, t) := fun t h => by
    rw [hF0] at h
    rw [hF0, hF1, ← hH1]
    exact (hH _ _).2.2 h
  have hfin1 : ∀ a b, {t ∈ Icc a b | P.sign (F (1, t)) = 0}.Finite := fun a b => by
    refine Finite.of_finite_image (f := fun t => (⌊t⌋, e t)) (((finite_Icc ⌊a⌋ ⌊b⌋).prod
      hfin).subset ?_) fun s hs' t _ h => ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨Int.floor_le_floor ht.1.1, Int.floor_le_floor ht.1.2⟩,
        ⟨hF1 t ▸ hedge _, hF1 t ▸ ht.2⟩⟩
    · simp only [Prod.mk.injEq] at h
      exact heI (⌊s⌋ : ℝ) ⟨Int.floor_le s, Int.lt_floor_add_one s⟩
        (h.1 ▸ ⟨Int.floor_le t, Int.lt_floor_add_one t⟩) h.2
  have hcount : ∀ t₀ u, ∀ f : Circle → N, (∀ t, F (u, t) = f (e t)) →
      {t ∈ Ico t₀ (t₀ + 1) | P.sign (F (u, t)) = 0}.ncard = (f ⁻¹' P.sutures).ncard :=
    fun t₀ u f hf => by
      rw [← InjOn.ncard_image ((heI t₀).mono fun t ht => ht.1)]
      congr 1
      ext θ
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨hf t ▸ hedge _, hf t ▸ ht.2⟩
      · intro hθ
        obtain ⟨t, ht, rfl⟩ := heS t₀ θ
        exact ⟨t, ⟨ht, by rw [hf t]; exact hθ.2⟩, rfl⟩
  have hc' : (c ∩ P.sutures).ncard = ((fun θ => H (0, θ)) ⁻¹' P.sutures).ncard := by
    rw [← hHc, inter_comm, ← image_preimage_eq_inter_range, ncard_image_of_injective _ hH0]
  rw [hc']
  obtain ⟨t₀, hle⟩ : ∃ t₀, {t ∈ Ico t₀ (t₀ + 1) | P.sign (F (0, t)) = 0}.ncard ≤
      {t ∈ Ico t₀ (t₀ + 1) | P.sign (F (1, t)) = 0}.ncard := by
    by_cases hex : ∃ t, F (0, t) ∈ P.filled
    · obtain ⟨a, ha⟩ := hex
      exact ⟨a, ncard_Ico_le hz hs hno hF hedge hlev hinj (hper 0) hfill hfix hfin1
        (lt_add_one a) ha (by rwa [hper])⟩
    · exact ncard_period_le hz hs hno hF hedge hlev hinj hper hfill (not_exists.1 hex) hfin1
  rwa [hcount t₀ 0 (fun θ => H (0, θ)) hF0, hcount t₀ 1 γ hF1] at hle

end Canon.Sutured.Piece
