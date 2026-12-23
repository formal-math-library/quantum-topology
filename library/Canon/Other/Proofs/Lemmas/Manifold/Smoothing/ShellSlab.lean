import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.ShellBand
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Metrizable.Urysohn

/-!
# A slab round the zeros over the middle of a shell, and the meridian

The zeros of a shell level over the open middle have a slab in the image of the middle, along a
flow, whose middle half over a closed part is closed there; and a meridian is a homotopy
equivalence of the circle with the image of the middle.

## Main results

* `Canon.Smoothing.IsShellLevel.exists_middleSlab`: the slab;
* `Canon.Smoothing.exists_homotopyEquiv_meridian`: the meridian.
-/

noncomputable section

open Set Filter Metric Topology Function
open scoped Manifold ContDiff unitInterval

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] {e : E3 → N} {H : N → ℝ}
  (he : IsOpenEmbedding (shellCylinder.domRestrict e))
include he

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SecondCountableTopology N]

/-- The zeros over the open middle have a slab in the image of the middle, with the sign of the
height, whose middle half over a closed part is closed there. -/
theorem IsShellLevel.exists_middleSlab (h : IsShellLevel e H) :
    ∃ c : {y | y ∈ e '' shellMiddle ∧ H y = 0} × Ioo (-1 : ℝ) 1 → N,
      IsOpenEmbedding c ∧ range c ⊆ e '' shellMiddle ∧
      (∀ s (t : Ioo (-1 : ℝ) 1), ((t : ℝ) < 0 → H (c (s, t)) < 0) ∧
        (0 < (t : ℝ) → 0 < H (c (s, t)))) ∧
      (∀ s, c (s, ⟨0, by simp⟩) = s) ∧
      ∀ A : Set {y | y ∈ e '' shellMiddle ∧ H y = 0}, IsClosed A →
        closure (c '' A ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ 1 / 2}) ∩ e '' shellMiddle ⊆
          c '' A ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ 1 / 2} := by
  classical
  set S : Set N := {y | y ∈ e '' shellMiddle ∧ H y = 0}
  have hW := isOpen_image_middle he
  obtain ⟨Φ, X, δ, Ω, hc, hCΩ, hΩU, hδ⟩ := exists_isFlowCollar (isOpen_range_shell he) h.smooth
    (h.isCompact_bandZeros he) (fun y hy => hy.1.1) (fun y hy => h.regular y hy.1.1 hy.1.2)
    fun y hy => hy.1.2
  have hSΩ : ∀ s : S, (s : N) ∈ Ω := fun s => hCΩ (zeros_middle_subset_bandZeros he s.2)
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E3 N
  have := TopologicalSpace.metrizableSpace_of_t3_secondCountable N
  let := TopologicalSpace.metrizableSpaceMetric N
  -- the height of the slab
  have hinvS : Continuous fun s : S => shellInverse e s := (continuousOn_shellInverse he
    ).comp_continuous continuous_subtype_val fun s => ((mem_image_middle_iff he).1 s.2.1).1
  set bd : S → ℝ := fun s => δ / 4 * (2 - |shellInverse e s 0|)
  have hbdc : Continuous bd :=
    continuous_const.mul (continuous_const.sub ((PiLp.continuous_apply 2 _ 0).comp hinvS).abs)
  have hbd : ∀ s, 0 < bd s ∧ bd s ≤ δ / 2 := fun s =>
    ⟨mul_pos (by linarith) (sub_pos.2 ((mem_image_middle_iff he).1 s.2.1).2),
      by simp only [bd]; nlinarith [abs_nonneg (shellInverse e s 0)]⟩
  obtain ⟨ρ, hρ⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun s : S => {a : ℝ | 0 < a ∧ a ≤ bd s ∧ ∀ u, |u| ≤ a → Φ u s ∈ e '' shellMiddle})
    (fun s => by
      refine convex_iff_ordConnected.2 ⟨fun a ha b hb z hz => ⟨ha.1.trans_le hz.1,
        hz.2.trans hb.2.1, fun u hu => hb.2.2 u (hu.trans hz.2)⟩⟩)
    fun s => by
      have hmem : (fun p : ℝ × S => Φ p.1 p.2) ⁻¹' (e '' shellMiddle) ∈ 𝓝 ((0 : ℝ), s) :=
        (hW.preimage (hc.continuous_flow.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd)))).mem_nhds (by simpa [hc.zero] using s.2.1)
      obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hmem
      obtain ⟨r, hr, hru⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hu
      refine ⟨min r (bd s / 2), ?_⟩
      filter_upwards [hv, hbdc.continuousAt.eventually (lt_mem_nhds (half_lt_self (hbd s).1))]
        with s' hs' hb
      refine ⟨lt_min hr (half_pos (hbd s).1), (min_le_right _ _).trans hb.le, fun w hw => ?_⟩
      exact huv (mk_mem_prod (hru (mem_closedBall_zero_iff.2 (hw.trans (min_le_left _ _)))) hs')
  have hρ0 : ∀ s, 0 < ρ s := fun s => (hρ s).1
  have hlt : ∀ s (t : ℝ), |t| ≤ 1 → |ρ s * t| < δ := fun s t ht => by
    rw [abs_mul, abs_of_pos (hρ0 s)]
    nlinarith [(hρ s).2.1, (hbd s).2, abs_nonneg t, hρ0 s]
  let c : S × Ioo (-1 : ℝ) 1 → N := fun p => Φ (ρ p.1 * p.2) p.1
  have hcΩ : ∀ p, c p ∈ Ω ∧ H (c p) = ρ p.1 * p.2 ∧ collarProjection H Φ (c p) = p.1 := fun p =>
    hc.flow_mem (hSΩ p.1) p.1.2.2 (hlt _ _ (abs_lt.2 p.2.2).le)
  have hcW : range c ⊆ e '' shellMiddle := by
    rintro _ ⟨p, rfl⟩
    exact (hρ p.1).2.2 _ (by
      rw [abs_mul, abs_of_pos (hρ0 p.1)]
      exact mul_le_of_le_one_right (hρ0 p.1).le (abs_lt.2 p.2.2).le)
  have hπ : ContinuousOn (collarProjection H Φ) Ω := hc.contMDiffOn_projection.continuousOn
  have hΩW : IsOpen (Ω ∩ collarProjection H Φ ⁻¹' (e '' shellMiddle)) :=
    hπ.isOpen_inter_preimage hc.isOpen hW
  set O := Ω ∩ collarProjection H Φ ⁻¹' (e '' shellMiddle)
  let πS : O → S := fun y =>
    ⟨collarProjection H Φ y, y.2.2, (hc.projection_mem y.2.1).2⟩
  have hπS : Continuous πS :=
    (hπ.comp_continuous continuous_subtype_val fun y => y.2.1).subtype_mk _
  have hHO : Continuous fun y : O => H y :=
    hc.smooth.continuousOn.comp_continuous continuous_subtype_val fun y => y.2.1
  set R : Set O := {y | |H y| < ρ (πS y)}
  have hR : IsOpen R := isOpen_lt hHO.abs (ρ.continuous.comp hπS)
  have hO : ∀ p, c p ∈ O := fun p => ⟨(hcΩ p).1, by
    rw [mem_preimage, (hcΩ p).2.2]
    exact p.1.2.1⟩
  have hπc : ∀ p, πS ⟨c p, hO p⟩ = p.1 := fun p => Subtype.ext (hcΩ p).2.2
  have hcc : Continuous c := hc.continuous_flow.comp
    (((ρ.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp continuous_fst))
  have hcR : ∀ p, (⟨c p, hO p⟩ : O) ∈ R := fun p => by
    show |H (c p)| < ρ (πS ⟨c p, hO p⟩)
    rw [(hcΩ p).2.1, hπc, abs_mul, abs_of_pos (hρ0 _)]
    exact mul_lt_of_lt_one_right (hρ0 _) (abs_lt.2 p.2.2)
  let f : S × Ioo (-1 : ℝ) 1 ≃ₜ R :=
    { toFun := fun p => ⟨⟨c p, hO p⟩, hcR p⟩
      invFun := fun y => (πS y.1, ⟨H y.1 / ρ (πS y.1), abs_lt.1 (by
        rw [abs_div, abs_of_pos (hρ0 _), div_lt_one (hρ0 _)]
        exact y.2)⟩)
      left_inv := fun p => by
        refine Prod.ext (hπc p) (Subtype.ext ?_)
        show H (c p) / ρ (πS ⟨c p, hO p⟩) = p.2
        rw [(hcΩ p).2.1, hπc, mul_div_cancel_left₀ _ (hρ0 _).ne']
      right_inv := fun y => by
        refine Subtype.ext (Subtype.ext ?_)
        show Φ (ρ (πS y.1) * (H y.1 / ρ (πS y.1))) (collarProjection H Φ (y.1 : N)) = y.1
        rw [mul_div_cancel₀ _ (hρ0 _).ne', hc.flow_projection]
      continuous_toFun := (hcc.subtype_mk hO).subtype_mk hcR
      continuous_invFun := (hπS.comp continuous_subtype_val).prodMk
        (((hHO.comp continuous_subtype_val).div (ρ.continuous.comp
          (hπS.comp continuous_subtype_val)) fun y => (hρ0 _).ne').subtype_mk _) }
  refine ⟨c, (hΩW.isOpenEmbedding_subtypeVal.comp hR.isOpenEmbedding_subtypeVal).comp
    f.isOpenEmbedding, hcW, fun s t => ?_, fun s => by simp [c, hc.zero], fun A hA => ?_⟩
  · rw [(hcΩ (s, t)).2.1]
    exact ⟨fun ht => mul_neg_of_pos_of_neg (hρ0 s) ht, fun ht => mul_pos (hρ0 s) ht⟩
  · rintro y ⟨hy, hyW⟩
    -- the middle half lies in a compact set whose other points are off the middle
    set bd' : bandZeros e H → ℝ := fun s => δ / 8 * (2 - |shellInverse e s 0|)
    have hbd'c : Continuous bd' := continuous_const.mul (continuous_const.sub
      ((PiLp.continuous_apply 2 _ 0).comp ((continuousOn_shellInverse he).comp_continuous
        continuous_subtype_val fun s => s.2.1.1)).abs)
    set P : Set (ℝ × bandZeros e H) := {p | |p.1| ≤ bd' p.2}
    have : CompactSpace (bandZeros e H) :=
      isCompact_iff_compactSpace.1 (h.isCompact_bandZeros he)
    have hP : IsCompact P := by
      refine (isCompact_Icc (a := -(δ / 4)) (b := δ / 4)).prod isCompact_univ |>.of_isClosed_subset
        (isClosed_le continuous_fst.abs (hbd'c.comp continuous_snd)) fun p hp => ⟨abs_le.1 ?_,
          mem_univ _⟩
      refine le_trans hp ?_
      show δ / 8 * (2 - |shellInverse e p.2 0|) ≤ δ / 4
      nlinarith [abs_nonneg (shellInverse e p.2 0)]
    set Q : Set N := (fun p : ℝ × bandZeros e H => Φ p.1 p.2) '' P
    have hQ : IsClosed Q := (hP.image (hc.continuous_flow.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)))).isClosed
    have hsub : c '' A ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| ≤ 1 / 2} ⊆ Q := by
      rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      refine ⟨(ρ s * t, ⟨s, zeros_middle_subset_bandZeros he s.2⟩), ?_, rfl⟩
      show |ρ s * (t : ℝ)| ≤ δ / 8 * (2 - |shellInverse e s 0|)
      rw [abs_mul, abs_of_pos (hρ0 s)]
      have h1 : ρ s ≤ δ / 4 * (2 - |shellInverse e s 0|) := (hρ s).2.1
      have h2 : |(t : ℝ)| ≤ 1 / 2 := ht
      nlinarith [hρ0 s, abs_nonneg (t : ℝ)]
    obtain ⟨⟨u, s⟩, hus, rfl⟩ := closure_minimal hsub hQ hy
    have hs2 : |shellInverse e s 0| < 2 := by
      refine lt_of_le_of_ne s.2.2 fun heq => ?_
      have hu : u = 0 := by
        have : |u| ≤ δ / 8 * (2 - |shellInverse e s 0|) := hus
        rw [heq, sub_self, mul_zero, abs_nonpos_iff] at this
        exact this
      dsimp only at hyW
      rw [hu, hc.zero] at hyW
      exact (((mem_image_middle_iff he).1 hyW).2).ne heq
    have hsS : (s : N) ∈ S := ⟨mem_middle_of_mem_bandZeros he s.2 hs2, s.2.1.2⟩
    have huδ : |u| < δ := by
      have : |u| ≤ δ / 8 * (2 - |shellInverse e s 0|) := hus
      nlinarith [abs_nonneg (shellInverse e (s : N) 0)]
    obtain ⟨hyΩ, hHy, hπy⟩ := hc.flow_mem (hCΩ s.2) s.2.1.2 huδ
    have hyO : Φ u s ∈ O := ⟨hyΩ, by rw [mem_preimage, hπy]; exact hsS.1⟩
    set T : Set O := {z | πS z ∈ A ∧ |H z| ≤ 1 / 2 * ρ (πS z)}
    have hT : IsClosed T := (hA.preimage hπS).inter
      (isClosed_le hHO.abs (continuous_const.mul (ρ.continuous.comp hπS)))
    obtain ⟨hyA, hyρ⟩ : (⟨_, hyO⟩ : O) ∈ T := by
      rw [← hT.closure_eq, closure_subtype]
      refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨_, ⟨hzV, hzO⟩, ⟨⟨s', t'⟩, ⟨hs', ht'⟩, rfl⟩⟩ :=
        mem_closure_iff_nhds.1 hy _ (inter_mem hV (hΩW.mem_nhds hyO))
      refine ⟨_, hzV, ⟨c (s', t'), hzO⟩, ⟨?_, ?_⟩, rfl⟩
      · rw [hπc]; exact hs'
      · show |H (c (s', t'))| ≤ 1 / 2 * ρ (πS ⟨c (s', t'), _⟩)
        rw [(hcΩ _).2.1, hπc, abs_mul, abs_of_pos (hρ0 _), mul_comm]
        exact mul_le_mul_of_nonneg_right ht' (hρ0 _).le
    have hπs : πS ⟨_, hyO⟩ = (⟨s, hsS⟩ : S) := Subtype.ext hπy
    rw [hπs] at hyA hyρ
    simp only [hHy] at hyρ
    have ht : |u / ρ ⟨s, hsS⟩| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (hρ0 _), div_le_iff₀ (hρ0 _)]
      exact hyρ
    refine ⟨(⟨s, hsS⟩, ⟨u / ρ ⟨s, hsS⟩, abs_lt.1 (ht.trans_lt (by norm_num))⟩), ⟨hyA, ht⟩, ?_⟩
    show Φ (ρ ⟨s, hsS⟩ * (u / ρ ⟨s, hsS⟩)) s = _
    rw [mul_div_cancel₀ _ (hρ0 _).ne']

/-- The zeros over the open middle are locally path connected. -/
theorem IsShellLevel.locallyPathConnectedSpace_middle (h : IsShellLevel e H) :
    LocallyPathConnectedSpace {y | y ∈ e '' shellMiddle ∧ H y = 0} := by
  obtain ⟨c, hc, -⟩ := h.exists_middleSlab he
  have : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace E3 N
  have := hc.locallyPathConnectedSpace
  exact (isOpenMap_fst.isQuotientMap
    (f := (Prod.fst : {y | y ∈ e '' shellMiddle ∧ H y = 0} × Ioo (-1 : ℝ) 1 → _)) continuous_fst
    fun s => ⟨(s, ⟨0, by simp⟩), rfl⟩).locallyPathConnectedSpace

omit [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [SecondCountableTopology N] in
/-- A meridian is a homotopy equivalence of the circle with the image of the middle. -/
theorem exists_homotopyEquiv_meridian {t₀ : ℝ} (ht₀ : |t₀| < 2) :
    ∃ f : ContinuousMap.HomotopyEquiv Circle (e '' shellMiddle),
      ∀ z, (f.toFun z : N) = e (shellPoint t₀ (3 / 2) z) := by
  have hmem : ∀ z, shellPoint t₀ (3 / 2) z ∈ shellMiddle := fun z =>
    ⟨by show |shellPoint t₀ (3 / 2) z 0| < 2; rwa [shellPoint_apply_zero],
      shellPoint_mem z (by norm_num) (by norm_num)⟩
  let m : C(Circle, e '' shellMiddle) :=
    ⟨fun z => ⟨e (shellPoint t₀ (3 / 2) z), mem_image_of_mem e (hmem z)⟩,
      ((continuousOn_shell he).comp_continuous (continuous_shellPoint.comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
          fun z => (hmem z).2).subtype_mk _⟩
  have hin : ∀ y : e '' shellMiddle,
      shellInverse e y ∈ shellCylinder ∧ |shellInverse e y 0| < 2 := fun y =>
    ⟨(shellInverse_mem ((mem_image_middle_iff he).1 y.2).1).1,
      ((mem_image_middle_iff he).1 y.2).2⟩
  have hic : Continuous fun y : e '' shellMiddle => shellInverse e y :=
    (continuousOn_shellInverse he).comp_continuous continuous_subtype_val fun y =>
      ((mem_image_middle_iff he).1 y.2).1
  let r : C(e '' shellMiddle, Circle) :=
    ⟨fun y => shellAngle (shellInverse e y),
      continuousOn_shellAngle.comp_continuous hic fun y => pos_of_mem_shellCylinder (hin y).1⟩
  have hrm : r.comp m = ContinuousMap.id Circle := ContinuousMap.ext fun z => by
    show shellAngle (shellInverse e (e _)) = z
    rw [shellInverse_apply he (hmem z).2, shellAngle_shellPoint (by norm_num)]
  let P : I × e '' shellMiddle → E3 := fun q => shellPoint
    ((1 - (q.1 : ℝ)) * t₀ + q.1 * shellInverse e q.2 0)
    ((1 - (q.1 : ℝ)) * (3 / 2) + q.1 * cylinderRadius (shellInverse e q.2))
    (shellAngle (shellInverse e q.2))
  have hP : ∀ q, P q ∈ shellMiddle := fun q => by
    obtain ⟨h1, h2⟩ := mem_shellCylinder_of_convexComb (r := 3 / 2) (by norm_num) (hin q.2).1 q.1.2
    refine ⟨?_, shellPoint_mem _ h1 h2⟩
    show |P q 0| < 2
    rw [shellPoint_apply_zero]
    exact abs_lt.2 (convex_Ioo (-2 : ℝ) 2 (abs_lt.1 ht₀) (abs_lt.1 (hin q.2).2)
      (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _))
  have hPc : Continuous P := by
    have h0 : Continuous fun q : I × e '' shellMiddle => shellInverse e q.2 :=
      hic.comp continuous_snd
    have hu : Continuous fun q : I × e '' shellMiddle => (q.1 : ℝ) := by fun_prop
    exact continuous_shellPoint.comp ((((continuous_const.sub hu).mul continuous_const).add
      (hu.mul ((PiLp.continuous_apply 2 _ 0).comp h0))).prodMk ((((continuous_const.sub hu).mul
        continuous_const).add (hu.mul (continuous_cylinderRadius.comp h0))).prodMk
          (r.continuous.comp continuous_snd)))
  refine ⟨⟨m, r, hrm.symm ▸ ContinuousMap.Homotopic.refl _, ?_⟩, fun z => rfl⟩
  exact ⟨{ toFun := fun q => ⟨e (P q), mem_image_of_mem e (hP q)⟩
           continuous_toFun := ((continuousOn_shell he).comp_continuous hPc fun q =>
             (hP q).2).subtype_mk _
           map_zero_left := fun y => Subtype.ext (by simp [P, m, r])
           map_one_left := fun y => Subtype.ext (by
             simp [P, shellPoint_coords (pos_of_mem_shellCylinder (hin y).1),
               (shellInverse_mem ((mem_image_middle_iff he).1 y.2).1).2]) }⟩

end Canon.Smoothing
