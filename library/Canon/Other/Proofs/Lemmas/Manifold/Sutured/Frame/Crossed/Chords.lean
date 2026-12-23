import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarChords
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.OuterParts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Squares.Bottom
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcCrossing

/-!
# Chords of the bottom of a square

On a disc a component of a crossed sheet that starts at a core is an arc with both ends on the rim.
The bottom of a square is an arc of the rim, so the arcs that join two of its points are nested or
apart: what starts between the ends of one ends between them.

## Main results

* `Canon.Sutured.Frame.IsCrossed.exists_core_arc`
* `Canon.Sutured.Frame.IsCrossed.exists_bottomOrder`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff unitInterval Real

namespace Canon.Sutured.Frame.IsCrossed

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {i : Fin F.card}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- A crossed sheet meets a core above the edge of the piece. -/
theorem height_pos_of_core (h : F.IsCrossed φ) {x : N} (h0 : 0 ≤ P.height x)
    (hi : 0 ≤ F.core i x) (hx : φ x = 1) : 0 < P.height x := by
  obtain ⟨η, -, -, -, T, hT, hiff, -⟩ := h.sectioned i
  exact (hT ((hiff x h0 hi).1 hx)).1

omit [SigmaCompactSpace N] in
/-- The component of a crossed sheet on a disc at a point of a core is an arc, whose ends are its
points on the edge of the piece or a core. -/
theorem exists_core_arc (h : F.IsCrossed φ) (hφ : P.IsSheet φ) {x : N}
    (hx : x ∈ discSet P F.core F.disc) (hx1 : φ x = 1) (hxi : F.core i x = 0) :
    ∃ α : Icc (0 : ℝ) 1 ≃ₜ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x,
      (α 0 : N) = x ∧
        ∀ t, P.height (α t) = 0 ∨ F.core i (α t) = 0 ↔ t = 0 ∨ t = 1 := by
  set S := discSet P F.core F.disc
  set D := connectedComponentIn S x
  have hD : D ∈ F.discs := mem_image_of_mem _ hx
  have hxD : x ∈ D := mem_connectedComponentIn hx
  set C := D ∩ φ ⁻¹' {1}
  have hhh := P.isCompactSide.contMDiff
  have hk := (F.isStage i).isCompactSide.contMDiff
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (F.disc z).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  set f : N → ℝ := fun z => P.height z * -F.core i z
  have hneg : ∀ z ∈ C, F.core i z = 0 → 0 < P.height z := fun z hz h0 =>
    h.height_pos_of_core (F.subset_discSet hD hz.1).1.1 h0.ge hz.2
  let U := interior {z | (φ z).im = 0 → (F.disc z).im = 0 → 0 ≤ f z → z ∈ C}
  have hCU : C ⊆ U := fun z hz => mem_interior_iff_mem_nhds.2 <| by
    have hzS := F.subset_discSet hD hz.1
    have hone : ∀ j, j ≠ i → F.core j z < 0 := fun j hj =>
      F.core_neg_of_mem_square hD hxD hxi hz.1 hj
    have hev : ∀ᶠ y in 𝓝 z, 0 ≤ f y → 0 ≤ P.height y ∧
        ∀ j, F.core j z = 0 → F.core j y ≤ 0 := by
      by_cases hzi : F.core i z = 0
      · filter_upwards [P.continuous_height.continuousAt.eventually_const_lt (hneg z hz hzi)]
          with y hy hf
        refine ⟨hy.le, fun j hj => ?_⟩
        obtain rfl : j = i := by_contra fun hne => (hone j hne).ne hj
        exact neg_nonneg.1 ((mul_nonneg_iff_of_pos_left hy).1 hf)
      · filter_upwards [(F.continuous_core i).continuousAt.eventually_lt_const
          ((hzS.1.2 i).lt_of_ne hzi)] with y hy hf
        refine ⟨(mul_nonneg_iff_of_pos_right (neg_pos.2 hy)).1 hf, fun j hj => ?_⟩
        exact absurd hj (by
          rcases eq_or_ne j i with rfl | hne
          exacts [hzi, (hone j hne).ne])
    filter_upwards [F.eventually_mem_iff hD hz.1, hev,
      (Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt.eventually_const_lt
        (show (0 : ℝ) < (φ z).re by simp [show φ z = 1 from hz.2])] with y hy he hre h1 h2 h3
    exact ⟨hy.2 ⟨(he h3).1, (he h3).2, h2⟩, hφ.eq_one_of_im_eq_zero (he h3).1 h1 hre.le⟩
  have hCe : C = {z | z ∈ U ∧ (φ z).im = 0 ∧ (F.disc z).im = 0 ∧ 0 ≤ f z} := by
    ext z
    refine ⟨fun hz => ⟨hCU hz, by simp [show φ z = 1 from hz.2],
      by simp [show F.disc z = 1 from (F.subset_discSet hD hz.1).2], ?_⟩,
      fun ⟨hU, h1, h2, h3⟩ => interior_subset hU h1 h2 h3⟩
    exact mul_nonneg (F.subset_discSet hD hz.1).1.1
      (neg_nonneg.2 ((F.subset_discSet hD hz.1).1.2 i))
  have hone := oneManifoldBoundary_pairLevel hφ.contMDiff_im hd (hhh.mul hk.neg) isOpen_interior
    hCe (fun z hz => h.transverse z (F.subset_discSet hD hz.1) hz.2) fun z hz hfz => by
      have hzS := F.subset_discSet hD hz.1
      obtain ⟨η, -, hup, hlt⟩ := h.upright i
      let Dh : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height z
      let Dk : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F.core i) z
      let Dφ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) z
      let Dd : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) z
      let Df : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f z
      have hh' := hhh.mdifferentiableAt (x := z) (by simp)
      have hk' := hk.mdifferentiableAt (x := z) (by simp)
      have hφ' := hφ.contMDiff_im.mdifferentiableAt (x := z) (by simp)
      have hd' := hd.mdifferentiableAt (x := z) (by simp)
      have hDf : Df = P.height z • -Dk + (-F.core i z) • Dh :=
        (hh'.hasMFDerivAt.mul hk'.hasMFDerivAt.neg).mfderiv
      intro p
      obtain ⟨⟨c, d⟩, w⟩ := (show (ℝ × ℝ) × ℝ from p)
      suffices h' : ∃ v, Dφ v = c ∧ Dd v = d ∧ Df v = w by
        obtain ⟨v, h1, h2, h3⟩ := h'
        exact ⟨v,
          (mfderiv_pair_apply ((hφ.contMDiff_im.prodMk_space hd).mdifferentiableAt (by simp))
          ((hhh.mul hk.neg).mdifferentiableAt (by simp)) v).trans
          (Prod.ext ((mfderiv_pair_apply hφ' hd' v).trans (Prod.ext h1 h2)) h3)⟩
      by_cases hzi : F.core i z = 0
      · have h0 := hneg z hz hzi
        obtain ⟨a, ha, hda⟩ : ∃ a : ℝ, a ≠ 0 ∧ Dφ = a • Dh := by
          obtain ⟨_, -, -, -, _, -, -, hcl⟩ := h.sectioned i
          exact hcl z hzS.1.1 hzi.ge hz.2
        obtain ⟨v, hv⟩ := hup z hzS ⟨hzS.1.1, (hlt z hzS.1.1 hzi.ge hz.2).le⟩ hzi
          (show ℝ × ℝ × ℝ from (c / a, -w / P.height z, d))
        have e1 := (mfderiv_pair_apply hh' ((hk.prodMk_space hd).mdifferentiableAt (by simp))
          v).symm.trans hv
        have e2 := (mfderiv_pair_apply hk' hd' v).symm.trans (congrArg Prod.snd e1)
        have h1 : Dh v = c / a := congrArg Prod.fst e1
        have h2 : Dk v = -w / P.height z := congrArg Prod.fst e2
        have h3 : Dd v = d := congrArg Prod.snd e2
        refine ⟨v, ?_, h3, ?_⟩
        · rw [hda]
          show a * Dh v = c
          rw [h1, mul_div_cancel₀ _ ha]
        · rw [hDf]
          show P.height z * -Dk v + -F.core i z * Dh v = w
          rw [hzi, h2]
          field_simp [h0.ne']
          ring
      · have hz0 : P.height z = 0 := (mul_eq_zero.1 hfz).resolve_right (neg_ne_zero.2 hzi)
        obtain ⟨v, hv⟩ := h.transverse_edge z hzS hz0 hz.2
          (show ℝ × ℝ × ℝ from (-w / F.core i z, c, d))
        have e1 := (mfderiv_pair_apply hh' ((hφ.contMDiff_im.prodMk_space hd).mdifferentiableAt
          (by simp)) v).symm.trans hv
        have e2 := (mfderiv_pair_apply hφ' hd' v).symm.trans (congrArg Prod.snd e1)
        have h1 : Dh v = -w / F.core i z := congrArg Prod.fst e1
        refine ⟨v, congrArg Prod.fst e2, congrArg Prod.snd e2, ?_⟩
        rw [hDf]
        show P.height z * -Dk v + -F.core i z * Dh v = w
        rw [hz0, h1]
        field_simp [hzi]
        ring
  have : CompactSpace C := isCompact_iff_compactSpace.1 ((F.isCompact_of_mem_discs hD).inter_right
    (isClosed_singleton.preimage hφ.contMDiff.continuous))
  have hxC : x ∈ C := ⟨hxD, hx1⟩
  rcases hone.arc_or_circle ⟨x, hxC⟩ with ⟨α, hα⟩ | ⟨-, hpos⟩
  swap
  · exact absurd (hpos ⟨x, hxC⟩ mem_connectedComponent) (by simp [hxi])
  have hA : Subtype.val '' connectedComponent (⟨x, hxC⟩ : C) =
      connectedComponentIn (S ∩ φ ⁻¹' {1}) x := by
    rw [← connectedComponentIn_eq_image hxC]
    refine (connectedComponentIn_mono x (inter_subset_inter_left _
      (F.subset_discSet hD))).antisymm ?_
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨hx, hx1⟩) fun y hy => ⟨?_, (connectedComponentIn_subset _ _ hy).2⟩
    exact connectedComponentIn_mono x inter_subset_left hy
  let α' := α.trans ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hA))
  have hα' : ∀ t, P.height (α' t) = 0 ∨ F.core i (α' t) = 0 ↔ t = 0 ∨ t = 1 := fun t => by
    refine Iff.trans ?_ ((hα t).trans (or_congr Icc.coe_eq_zero Icc.coe_eq_one))
    exact (or_congr Iff.rfl neg_eq_zero.symm).trans mul_eq_zero.symm
  let x' : connectedComponentIn (S ∩ φ ⁻¹' {1}) x := ⟨x, mem_connectedComponentIn ⟨hx, hx1⟩⟩
  rcases (hα' (α'.symm x')).1 (.inr (by rw [α'.apply_symm_apply]; exact hxi)) with h0 | h0
  · exact ⟨α', by rw [← h0, α'.apply_symm_apply], hα'⟩
  · refine ⟨unitInterval.symmHomeomorph.trans α', ?_, fun t => ?_⟩
    · show (α' (unitInterval.symm 0) : N) = x
      rw [unitInterval.symm_zero, ← h0, α'.apply_symm_apply]
    · show P.height (α' (unitInterval.symm t)) = 0 ∨ F.core i (α' (unitInterval.symm t)) = 0 ↔ _
      rw [hα', or_comm, unitInterval.symm_eq_one, unitInterval.symm_eq_zero]

omit [SigmaCompactSpace N] in
/-- A component of a crossed sheet on a disc has two points of cores at most, and with two it
misses the edge of the piece. -/
theorem eq_or_eq_of_arc (h : F.IsCrossed φ) (hφ : P.IsSheet φ) {x y : N}
    (hx : x ∈ discSet P F.core F.disc) (hx1 : φ x = 1) (hxi : F.core i x = 0)
    (hy : y ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x)
    (hyi : F.core i y = 0) (hxy : y ≠ x) :
    Disjoint (connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x) P.edge ∧
      ∀ z ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x,
        F.core i z = 0 → z = x ∨ z = y := by
  obtain ⟨α, h0, hα⟩ := h.exists_core_arc hφ hx hx1 hxi
  obtain ⟨t, ht⟩ := α.surjective ⟨y, hy⟩
  have ht' : (α t : N) = y := congrArg Subtype.val ht
  obtain rfl : t = 1 := ((hα t).1 (.inr (ht' ▸ hyi))).resolve_left fun h' => hxy <| by
    rw [← ht', h', h0]
  have hy' := connectedComponentIn_subset _ _ hy
  have hend : ∀ z ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x,
      P.height z = 0 ∨ F.core i z = 0 → z = x ∨ z = y := fun z hz hz' => by
    obtain ⟨s, hs⟩ := α.surjective ⟨z, hz⟩
    have hs' : (α s : N) = z := congrArg Subtype.val hs
    rcases (hα s).1 (hs'.symm ▸ hz') with rfl | rfl
    exacts [.inl (hs'.symm.trans h0), .inr (hs'.symm.trans ht')]
  refine ⟨disjoint_left.2 fun z hz hze => ?_, fun z hz hzi => hend z hz (.inr hzi)⟩
  have hze' : P.height z = 0 := hze
  rcases hend z hz (.inl hze') with rfl | rfl
  · exact (h.height_pos_of_core hx.1.1 hxi.ge hx1).ne' hze'
  · exact (h.height_pos_of_core hy'.1.1.1 hyi.ge hy'.2).ne' hze'

/-- The bottom of a square is ordered so that an arc of the sheet that starts on it between the
ends of a chord ends there between them. -/
theorem exists_bottomOrder (h : F.IsCrossed φ) (hφ : P.IsSheet φ) {D : Set N} (hD : D ∈ F.discs)
    {x₀ : N} (hx₀ : x₀ ∈ D) (hk₀ : F.core i x₀ = 0) :
    ∃ θ : N → ℝ, ContinuousOn θ (D ∩ {y | F.core i y = 0}) ∧
      InjOn θ (D ∩ {y | F.core i y = 0}) ∧
      ∀ x ∈ D ∩ {y | F.core i y = 0}, φ x = 1 → ∀ y ∈ D ∩ {y | F.core i y = 0},
        y ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) x →
        ∀ z ∈ D ∩ {y | F.core i y = 0}, φ z = 1 → θ z ∈ Ioo (θ x) (θ y) →
          ∃ z' ∈ D ∩ {y | F.core i y = 0},
            z' ∈ connectedComponentIn (discSet P F.core F.disc ∩ φ ⁻¹' {1}) z ∧ z' ≠ z ∧
              θ z' ∈ Ioo (θ x) (θ y) := by
  classical
  set S := discSet P F.core F.disc
  set B := D ∩ {y | F.core i y = 0}
  obtain ⟨d, hd, hdD, hrim⟩ := F.exists_param_rim hD
  obtain ⟨β, hβ⟩ := F.exists_bottom_arc hD hx₀ hk₀
  set K := invFunOn d (closedBall (0 : ℂ) 1)
  have hK : ContinuousOn K D :=
    hdD ▸ continuousOn_invFunOn (isCompact_closedBall _ _) hd.continuousOn hd.injOn
  have hKin : ∀ y ∈ D, K y ∈ closedBall (0 : ℂ) 1 ∧ d (K y) = y := fun y hy =>
    ⟨invFunOn_mem (hdD.ge hy), invFunOn_eq (hdD.ge hy)⟩
  have hKi : InjOn K D := fun a ha b hb e => by rw [← (hKin a ha).2, e, (hKin b hb).2]
  have hKrim : ∀ y ∈ D, P.height y = 0 ∨ F.core i y = 0 → ‖K y‖ = 1 := fun y hy hy' => by
    refine (hrim _ (mem_closedBall_zero_iff.1 (hKin y hy).1)).2 ?_
    rw [(hKin y hy).2]
    exact hy'.imp_right fun h' => ⟨i, h'⟩
  set γ : ℝ → ℂ := fun t => K (β (projIcc 0 1 zero_le_one t) : N)
  have hγc : ContinuousOn γ (Icc 0 1) := hK.comp
    ((continuous_subtype_val.comp β.continuous).comp continuous_projIcc).continuousOn
    fun t _ => (β _).2.1
  have hγi : InjOn γ (Icc 0 1) := fun s hs t ht e => by
    have := β.injective (Subtype.ext (hKi (β _).2.1 (β _).2.1 e))
    simpa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] using this
  obtain ⟨w₀, hw₀⟩ := exists_angle_notMem_image hγc hγi
  obtain ⟨p, q, hwp, hpq, hqw, hBK⟩ := exists_Icc_image_anglePoint
    (isCompact_Icc.image_of_continuousOn hγc) (isPreconnected_Icc.image _ hγc)
    ⟨_, mem_image_of_mem γ (left_mem_Icc.2 zero_le_one), _,
      mem_image_of_mem γ (right_mem_Icc.2 zero_le_one), fun e => zero_ne_one
        (hγi (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e)⟩
    (by rintro _ ⟨t, -, rfl⟩; exact hKrim _ (β _).2.1 (.inr (β _).2.2)) hw₀
  have hγB : γ '' Icc 0 1 = K '' B := by
    refine Subset.antisymm (image_subset_iff.2 fun t _ => mem_image_of_mem K (β _).2) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, ht⟩ := β.surjective ⟨y, hy⟩
    exact ⟨t, t.2, by simp only [γ, projIcc_val, ht]⟩
  have hinj := injOn_anglePoint hwp hqw.le
  set θ : N → ℝ := fun y => invFunOn anglePoint (Icc p q) (K y)
  have hθB : ∀ y ∈ B, θ y ∈ Icc p q ∧ anglePoint (θ y) = K y := fun y hy => by
    have : K y ∈ anglePoint '' Icc p q := hBK ▸ hγB.ge (mem_image_of_mem K hy)
    exact ⟨invFunOn_mem this, invFunOn_eq this⟩
  have hθc : ContinuousOn θ B :=
    (continuousOn_invFunOn isCompact_Icc continuous_anglePoint.continuousOn hinj).comp
      (hK.mono inter_subset_left) fun y hy => hBK ▸ hγB.ge (mem_image_of_mem K hy)
  have hθi : InjOn θ B := fun a ha b hb e =>
    hKi ha.1 hb.1 (by rw [← (hθB a ha).2, e, (hθB b hb).2])
  refine ⟨θ, hθc, hθi, fun x hx hx1 y hy hyx z hz hz1 hzI => ?_⟩
  have hBS : ∀ {w}, w ∈ B → w ∈ S := fun hw => F.subset_discSet hD hw.1
  have hcomp : ∀ {w}, w ∈ B → φ w = 1 → connectedComponentIn (S ∩ φ ⁻¹' {1}) w ⊆ D :=
    fun {w} hw hw1 v hv => F.eq_of_mem_discs hD hw.1 ▸
      connectedComponentIn_mono _ inter_subset_left hv
  obtain ⟨α, hα0, hα⟩ := h.exists_core_arc hφ (hBS hx) hx1 hx.2
  have hyx' : y ≠ x := fun e => (hzI.1.trans hzI.2).ne (congrArg θ e.symm)
  have hα1 : (α 1 : N) = y := by
    obtain ⟨t, ht⟩ := α.surjective ⟨y, hyx⟩
    have ht' : (α t : N) = y := congrArg Subtype.val ht
    obtain rfl : t = 1 := ((hα t).1 (.inr (ht' ▸ hy.2))).resolve_left fun h' => hyx' <| by
      rw [← ht', h', hα0]
    exact ht'
  -- the arcs are apart
  have hapart : Disjoint (connectedComponentIn (S ∩ φ ⁻¹' {1}) x)
      (connectedComponentIn (S ∩ φ ⁻¹' {1}) z) := disjoint_left.2 fun v hv hv' => by
    have hzx : z ∈ connectedComponentIn (S ∩ φ ⁻¹' {1}) x := by
      rw [connectedComponentIn_eq hv, ← connectedComponentIn_eq hv']
      exact mem_connectedComponentIn ⟨hBS hz, hz1⟩
    rcases (h.eq_or_eq_of_arc hφ (hBS hx) hx1 hx.2 hyx hy.2 hyx').2 z hzx hz.2 with rfl | rfl
    exacts [lt_irrefl _ hzI.1, lt_irrefl _ hzI.2]
  set u : ℝ → ℂ := fun t => K (α (projIcc 0 1 zero_le_one t) : N)
  have hαD : ∀ t, (α t : N) ∈ D := fun t => hcomp hx hx1 (α t).2
  have hu : IsDiscArc u :=
    { continuousOn := hK.comp ((continuous_subtype_val.comp α.continuous).comp
        continuous_projIcc).continuousOn fun t _ => hαD _
      injOn := fun s hs t ht e => by
        have := α.injective (Subtype.ext (hKi (hαD _) (hαD _) e))
        simpa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] using this
      norm_zero := hKrim _ (hαD _) ((hα _).2 (.inl (by simp)))
      norm_one := hKrim _ (hαD _) ((hα _).2 (.inr (by simp)))
      mapsTo := fun t ht => mem_ball_zero_iff.2 <| by
        have hm := (hKin _ (hαD (projIcc 0 1 zero_le_one t))).1
        refine (mem_closedBall_zero_iff.1 hm).lt_of_ne fun e => ?_
        have h' := (hrim _ (mem_closedBall_zero_iff.1 hm)).1 e
        rw [(hKin _ (hαD _)).2] at h'
        rcases (hα (projIcc 0 1 zero_le_one t)).1 (h'.imp_right fun ⟨j, hj⟩ => by
          rcases eq_or_ne j i with rfl | hne
          exacts [hj, absurd hj (F.core_neg_of_mem_square hD hx.1 hx.2 (hαD _) hne).ne])
            with e' | e'
        · have := congrArg Subtype.val e'
          simp [projIcc_of_mem _ (Ioo_subset_Icc_self ht)] at this
          linarith [ht.1]
        · have := congrArg Subtype.val e'
          simp [projIcc_of_mem _ (Ioo_subset_Icc_self ht)] at this
          linarith [ht.2] }
  have hu0 : (Circle.exp (θ x) : ℂ) = u 0 := by
    simp only [u, projIcc_left, Icc.mk_zero, hα0]
    exact (Circle.coe_exp _).trans (hθB x hx).2
  have hu1 : (Circle.exp (θ y) : ℂ) = u 1 := by
    simp only [u, projIcc_right, Icc.mk_one, hα1]
    exact (Circle.coe_exp _).trans (hθB y hy).2
  -- the other end of the arc that starts between
  obtain ⟨α', hα'0, hα'⟩ := h.exists_core_arc hφ (hBS hz) hz1 hz.2
  have hwD : (α' 1 : N) ∈ D := hcomp hz hz1 (α' 1).2
  obtain ⟨t, ht, htw⟩ := exists_anglePoint_eq (θ x) (hKrim _ hwD ((hα' 1).2 (.inr rfl)))
  by_cases hty : t ≤ θ y
  · have htpq : t ∈ Icc p q := ⟨(hθB x hx).1.1.trans ht.1, hty.trans (hθB y hy).1.2⟩
    obtain ⟨v, hv, hvK⟩ := hγB.le (hBK.ge (mem_image_of_mem anglePoint htpq))
    obtain rfl : v = α' 1 := hKi hv.1 hwD (hvK.trans htw)
    have hθw : θ (α' 1 : N) = t := by
      show invFunOn anglePoint (Icc p q) (K (α' 1 : N)) = t
      rw [← htw, hinj.leftInvOn_invFunOn htpq]
    refine ⟨α' 1, hv, (α' 1).2, fun e => ?_, ?_, ?_⟩
    · exact zero_ne_one (α'.injective (Subtype.ext (hα'0.trans e.symm) : α' 0 = α' 1))
    · rw [hθw]
      refine ht.1.lt_of_ne fun e => disjoint_left.1 hapart (α 0).2 ?_
      rw [hα0, hθi hx hv (e.trans hθw.symm)]
      exact (α' 1).2
    · rw [hθw]
      refine hty.lt_of_ne fun e => disjoint_left.1 hapart (α 1).2 ?_
      rw [hα1, hθi hy hv (e.symm.trans hθw.symm)]
      exact (α' 1).2
  · -- else the arcs would cross
    exfalso
    obtain ⟨s, -, s', -, hss⟩ := exists_mem_discArc_of_separated hu hu0 hu1 (γ := θ z) (δ := t)
      hzI ⟨not_le.1 hty, ht.2⟩ (v := fun r => K (α' (projIcc 0 1 zero_le_one r) : N))
      (hK.comp ((continuous_subtype_val.comp α'.continuous).comp continuous_projIcc).continuousOn
        fun r _ => hcomp hz hz1 (α' _).2)
      (fun r _ => (hKin _ (hcomp hz hz1 (α' _).2)).1)
      (by
        simp only [projIcc_left, Icc.mk_zero, hα'0]
        exact ((Circle.coe_exp _).trans (hθB z hz).2).symm)
      (by
        simp only [projIcc_right, Icc.mk_one]
        exact ((Circle.coe_exp _).trans htw).symm)
    refine disjoint_left.1 hapart (α (projIcc 0 1 zero_le_one s')).2 ?_
    rw [hKi (hαD _) (hcomp hz hz1 (α' _).2) hss]
    exact (α' _).2

end Canon.Sutured.Frame.IsCrossed

end
