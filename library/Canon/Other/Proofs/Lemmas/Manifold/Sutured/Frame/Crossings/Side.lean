import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings

/-!
# Crossings on one side of an arc of the sheet

An arc of a transversal sheet divides a disc of a frame into two sides. The pieces into which a
thin cut divides one side are one more than the arcs there, and besides one crossing near each old
one and near each end of an arc there is one at each end of the dividing arc at which this side
is the one where the suture function and `Im φ` have the same sign.

## Main results

* `Canon.Sutured.Frame.eventually_mem_component_iff`
* `Canon.Sutured.Frame.IsTransversal.sum_pieces_index_side`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ} {D : Set N}

omit [T2Space N] in
/-- Near a point of a disc off a closed set `A` the disc stays in the component of the point in
the disc less `A`. -/
theorem eventually_mem_component_iff (hD : D ∈ F.discs) {A : Set N} (hA : IsClosed A)
    {w y : N} (hw : w ∈ D \ A) :
    ∀ᶠ z in 𝓝 w, z ∈ D →
      (z ∈ connectedComponentIn (D \ A) y ↔ w ∈ connectedComponentIn (D \ A) y) := by
  obtain ⟨W, hW, hwW, hWU, hconn, -⟩ := F.exists_disc_box (F.subset_discSet hD hw.1)
    (hA.isOpen_compl.mem_nhds hw.2)
  have hsub : W ∩ discSet P F.core F.disc ⊆ D \ A := fun z hz => ⟨by
    rw [← F.eq_of_mem_discs hD hw.1]
    exact hconn.subset_connectedComponentIn ⟨hwW, F.subset_discSet hD hw.1⟩ inter_subset_right hz,
    hWU hz.1⟩
  filter_upwards [hW.mem_nhds hwW] with z hz hzD
  have hzw := hconn.subset_connectedComponentIn
    (⟨hwW, F.subset_discSet hD hw.1⟩ : w ∈ W ∩ _) hsub ⟨hz, F.subset_discSet hD hzD⟩
  constructor <;> intro h
  · rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hzw]
    exact mem_connectedComponentIn hw
  · rw [connectedComponentIn_eq h]
    exact hzw

/-- The crossings less two of the pieces of a disc on one side of an arc of the sheet add up to
the crossings on that side and the new ones at the two ends of the arc, less two. The suture
function and `Im φ` have the same sign where a new one is on this side. -/
theorem IsTransversal.sum_pieces_index_side (hF : F.IsTransversal φ) (hφ : P.IsSheet φ)
    (hD : D ∈ F.discs) {a y : N} (ha : a ∈ D ∩ φ ⁻¹' {1})
    (hy : y ∈ D \ connectedComponentIn (D ∩ φ ⁻¹' {1}) a) :
    let A := connectedComponentIn (D ∩ φ ⁻¹' {1}) a
    let Y := connectedComponentIn (D \ A) y
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∑ᶠ E ∈ {E ∈ connectedComponentIn (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) ''
          (D ∩ {z | 0 ≤ P.cutHeight φ δ z}) | E ⊆ Y},
        (((E ∩ {z | P.cutHeight φ δ z = 0 ∧ P.cutSign φ z = 0}).ncard : ℤ) - 2) =
      ((Y ∩ P.sutures).ncard : ℤ) +
        {r ∈ A ∩ P.edge | ∃ᶠ z in 𝓝 r, z ∈ Y ∧ 0 < P.sign r * (φ z).im}.ncard - 2 := by
  intro A Y
  have hDs := F.subset_discSet hD
  have hcores := hF.off_cores
  have htr := fun x hx => hF.transverse x (hDs hx)
  have hedge := fun x hx => hF.transverse_edge x (hDs hx)
  have hcorner : ∀ x ∈ D ∩ P.sutures, φ x ≠ 1 := fun x hx => hF.off_sutures x (hDs hx.1) hx.2
  have hTfin := finite_sutures_union_rim F hφ hD hcores hcorner hedge
  set Z := D ∩ φ ⁻¹' {1}
  set R := {r ∈ A ∩ P.edge | ∃ᶠ z in 𝓝 r, z ∈ Y ∧ 0 < P.sign r * (φ z).im}
  set T := D ∩ P.sutures ∪ D ∩ P.rim φ
  have hAc : IsClosed A := by
    show IsClosed (connectedComponentIn Z a)
    rw [connectedComponentIn_eq_image ha]
    exact ((F.isCompact_of_mem_discs hD).isClosed.inter
      (isClosed_singleton.preimage hφ.contMDiff.continuous)).isClosedEmbedding_subtypeVal
        |>.isClosedMap _ isClosed_connectedComponent
  have hAZ : A ⊆ Z := connectedComponentIn_subset _ _
  have hY : Y ⊆ D \ A := connectedComponentIn_subset _ _
  -- by which old points the new crossings on this side are
  have hloc : ∀ p ∈ T, ∃ U ∈ 𝓝 p, ∀ δ > (0 : ℝ), ∀ x ∈ U, x ∈ D → P.cutHeight φ δ x = 0 →
      P.cutSign φ x = 0 → (x ∈ Y ↔ p ∈ Y ∪ R) := by
    intro p hp
    have hpD : p ∈ D := hp.elim And.left And.left
    by_cases hpA : p ∈ A
    swap
    · refine ⟨_, eventually_mem_component_iff hD hAc (y := y) ⟨hpD, hpA⟩,
        fun δ _ x hx hxD _ _ => (hx hxD).trans ⟨.inl, fun h => h.resolve_right fun h' =>
          hpA h'.1.1⟩⟩
    have hp0 : P.height p = 0 := hp.elim (fun h => h.2.1) fun h => h.2.1
    have hps : P.sign p ≠ 0 := fun h => hcorner p ⟨hpD, hp0, h⟩ (hAZ hpA).2
    obtain ⟨S, hS, hSsub, hSev, hSfr⟩ :=
      exists_preconnected_side F hφ hD hcores htr hedge hpD (hAZ hpA).2 hps
    have hSA : S ⊆ D \ A := fun z hz => ⟨(hSsub hz).1, fun h => by
      have := (hSsub hz).2
      simp [show φ z = 1 from (hAZ h).2] at this⟩
    have hSY : ∀ z ∈ S, z ∈ Y → S ⊆ Y := fun z hz hzY => by
      rw [show Y = connectedComponentIn (D \ A) z from connectedComponentIn_eq hzY]
      exact hS.subset_connectedComponentIn hz hSA
    refine ⟨_, hSev.and ((continuous_const.mul P.contMDiff_sign.continuous).continuousAt
      (x := p) |>.eventually_const_lt (mul_self_pos.2 hps)), fun δ hδ x ⟨hxS, hxs⟩ hxD hxh hxw =>
        ?_⟩
    -- a crossing near an end lies on the side where the signs agree
    have hu : Piece.cutGauge φ x * P.height x = δ := sub_eq_zero.1 hxh
    have hh : 0 < P.height x := pos_of_mul_pos_right (hu ▸ hδ) (Complex.normSq_nonneg _)
    have hg : 0 < Piece.cutGauge φ x := pos_of_mul_pos_left (hu ▸ hδ) hh.le
    have hw : Piece.cutGauge φ x * P.sign x = P.height x * (φ x).im := sub_eq_zero.1 hxw
    replace hxs : 0 < P.sign p * P.sign x := hxs
    have hsv : 0 < P.sign p * (φ x).im := by
      refine pos_of_mul_pos_right (a := P.height x) ?_ hh.le
      rw [show P.height x * (P.sign p * (φ x).im) = Piece.cutGauge φ x * (P.sign p * P.sign x) by
        linear_combination -P.sign p * hw]
      exact mul_pos hg hxs
    have hx := hxS hxD hsv
    constructor
    · intro hxY
      exact .inr ⟨⟨hpA, hp0⟩, (hSfr.and_eventually hSev).mono fun z hz =>
        ⟨hSY x hx hxY (hz.2 hz.1.1 hz.1.2), hz.1.2⟩⟩
    · rintro (h | h)
      · exact absurd hpA (hY h).2
      obtain ⟨z, ⟨hzY, hzs⟩, hz⟩ := (h.2.and_eventually hSev).exists
      exact hSY z (hz (hY hzY).1 hzs) hzY hx
  choose! U hU hUY using hloc
  -- the arcs on this side have two points on the rim each
  have hrim : (Y ∩ P.rim φ).ncard =
      2 * {C ∈ connectedComponentIn Z '' Z | C ⊆ Y}.ncard := by
    have harcfin := (finite_arcs F hφ hD hcores htr hedge).subset
      (fun C hC => hC.1 : {C ∈ connectedComponentIn Z '' Z | C ⊆ Y} ⊆ _)
    have hfin : (Y ∩ P.rim φ).Finite := hTfin.subset fun z hz => .inr ⟨(hY hz.1).1, hz.2⟩
    have hcomp : connectedComponentIn (Z ∩ Y) '' (Z ∩ Y) =
        {C ∈ connectedComponentIn Z '' Z | C ⊆ Y} :=
      image_connectedComponentIn_inter_component fun z hz w hw =>
        ⟨(connectedComponentIn_subset _ _ hw).1, fun hwA => (hY hz.2).2 (by
          have := (connectedComponentIn_eq hw).trans (connectedComponentIn_eq hwA).symm
          exact this.subset (mem_connectedComponentIn hz.1))⟩
    rw [← finsum_ncard_connectedComponentIn_inter (hcomp ▸ harcfin) hfin
        (C := Z ∩ Y) fun z hz => ⟨⟨(hY hz.1).1, hz.2.2⟩, hz.1⟩, hcomp,
      finsum_mem_eq_finite_toFinset_sum _ harcfin, ncard_eq_toFinset_card _ harcfin,
      mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun C hC => ?_
    obtain ⟨⟨x, hx, rfl⟩, hxY⟩ := harcfin.mem_toFinset.1 hC
    rw [← ncard_arc_inter_rim F hφ hD hcores htr hedge hx (hF.arcs_of_mem_discs hD hx)]
    refine congrArg Set.ncard (ext fun z => ⟨fun h => ⟨h.1, (hY h.2.1).1, h.2.2⟩,
      fun h => ⟨h.1, hxY h.1, h.2.2⟩⟩)
  filter_upwards [eventually_exists_bijOn_crossings F hφ hD hcores hcorner hedge hU,
    eventually_ncard_pieces_side F hφ hD hcores htr hedge ha hy, self_mem_nhdsWithin]
    with δ ⟨σ, hσ, hσU⟩ ⟨hP, hPcard⟩ (hδ : 0 < δ)
  set C := D ∩ {z | 0 ≤ P.cutHeight φ δ z}
  set S := {z | P.cutHeight φ δ z = 0 ∧ P.cutSign φ z = 0}
  replace hP : {E ∈ connectedComponentIn C '' C | E ⊆ Y}.Finite := hP
  replace hPcard : {E ∈ connectedComponentIn C '' C | E ⊆ Y}.ncard =
      {E ∈ connectedComponentIn Z '' Z | E ⊆ Y}.ncard + 1 := hPcard
  have hmem : ∀ p ∈ T, (σ p ∈ Y ↔ p ∈ Y ∪ R) := fun p hp =>
    hUY p hp δ hδ _ (hσU p hp) (hσ.mapsTo hp).1 (hσ.mapsTo hp).2.1 (hσ.mapsTo hp).2.2
  have hRT : R ⊆ T := fun r hr => .inr ⟨(hAZ hr.1.1).1, hr.1.2, (hAZ hr.1.1).2⟩
  have hS : Y ∩ S = σ '' (T ∩ (Y ∪ R)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨p, hp, rfl⟩ := hσ.surjOn (⟨(hY hz.1).1, hz.2⟩ : z ∈ D ∩ S)
      exact ⟨p, ⟨hp, (hmem p hp).1 hz.1⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpY⟩, rfl⟩
      exact ⟨(hmem p hp).2 hpY, (hσ.mapsTo hp).2⟩
  have hScard : (Y ∩ S).ncard = (Y ∩ P.sutures).ncard + (Y ∩ P.rim φ).ncard + R.ncard := by
    have hsplit : T ∩ Y = Y ∩ P.sutures ∪ Y ∩ P.rim φ := by
      ext z
      exact ⟨fun h => h.1.imp (fun h' => ⟨h.2, h'.2⟩) fun h' => ⟨h.2, h'.2⟩,
        fun h => h.elim (fun h' => ⟨.inl ⟨(hY h'.1).1, h'.2⟩, h'.1⟩)
          fun h' => ⟨.inr ⟨(hY h'.1).1, h'.2⟩, h'.1⟩⟩
    rw [hS, (hσ.injOn.mono inter_subset_left).ncard_image, inter_union_distrib_left,
      inter_eq_right.2 hRT, ncard_union_eq ?_ (hTfin.subset inter_subset_left) (hTfin.subset hRT),
      hsplit, ncard_union_eq ?_ (hTfin.subset fun z hz => .inl ⟨(hY hz.1).1, hz.2⟩)
        (hTfin.subset fun z hz => .inr ⟨(hY hz.1).1, hz.2⟩)]
    · exact disjoint_left.2 fun z hz hz' => hcorner z ⟨(hY hz.1).1, hz.2⟩ hz'.2.2
    · exact disjoint_left.2 fun z hz hz' => (hY hz.2).2 hz'.1.1
  have hcomp : connectedComponentIn (C ∩ Y) '' (C ∩ Y) =
      {E ∈ connectedComponentIn C '' C | E ⊆ Y} :=
    image_connectedComponentIn_inter_component fun z _ w hw => by
      obtain ⟨hwD, hw0⟩ := connectedComponentIn_subset C z hw
      refine ⟨hwD, fun hwA => ?_⟩
      simp [Piece.cutHeight, Piece.cutGauge, show φ w = 1 from (hAZ hwA).2] at hw0
      linarith
  have hE : ∀ E ∈ {E ∈ connectedComponentIn C '' C | E ⊆ Y}, E ∩ S = E ∩ (Y ∩ S) := fun E hE => by
    rw [← inter_assoc, inter_eq_left.2 hE.2]
  have hsum := finsum_ncard_connectedComponentIn_inter (C := C ∩ Y) (hcomp ▸ hP)
    ((hS ▸ (hTfin.subset inter_subset_left).image σ : (Y ∩ S).Finite))
    (fun z hz => ⟨⟨(hY hz.1).1, hz.2.1.ge⟩, hz.1⟩)
  rw [hcomp, finsum_mem_eq_finite_toFinset_sum _ hP] at hsum
  refine (finsum_mem_eq_finite_toFinset_sum (fun E => ((E ∩ S).ncard : ℤ) - 2) hP).trans ?_
  rw [Finset.sum_congr rfl fun E hE' => by rw [hE E (hP.mem_toFinset.1 hE')],
    Finset.sum_sub_distrib, ← Nat.cast_sum, hsum, hScard, hrim, Finset.sum_const, nsmul_eq_mul,
    ← ncard_eq_toFinset_card _ hP, hPcard]
  push_cast
  ring

end Canon.Sutured.Frame

end
