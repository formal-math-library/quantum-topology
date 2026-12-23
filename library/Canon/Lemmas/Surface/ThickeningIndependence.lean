import Canon.Surface.TrainTrack.Thickening
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma

/-!
# The pieces of a thickening do not depend on it

Two thickenings of one train track have the same numbers of pieces with an even and with an odd
number of spikes.  Near the track two points lie in one piece of a thickening exactly when they lie
in one piece of any smaller neighbourhood: otherwise a function that counts how often a path enters
the component of one of the points from the track would be a map to the circle which is trivial on
the track but not on the thickening, although the thickening shrinks onto the track.

## Main results

* `Surface.TrainTrack.Thickening.numEven_eq`, `Surface.TrainTrack.Thickening.numOdd_eq`: the
  numbers of even and of odd pieces are the same for all thickenings.
-/

open Filter Set Topology TopologicalSpace
open scoped Manifold unitInterval

universe u

noncomputable section

namespace Surface.TrainTrack

section Space

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [LocallyConnectedSpace S]

/-- If a neighbourhood `U` of a compact set `τ` shrinks onto `τ`, then near `τ` the components of
`U` without `τ` are those of every smaller neighbourhood without `τ`. -/
theorem exists_nhds_component_subset {τ U N : Set S} (hτ : IsCompact τ) (hτU : τ ⊆ interior U)
    (H : C(I × U, U)) (h0 : ∀ u, H (0, u) = u) (h1 : ∀ u, (H (1, u) : S) ∈ τ)
    (h2 : ∀ (t : I) (u : U), (u : S) ∈ τ → H (t, u) = u) (hN : IsOpen N) (hτN : τ ⊆ N) :
    ∃ M, IsOpen M ∧ τ ⊆ M ∧ M ⊆ N ∧ ∀ y ∈ M \ τ, ∀ z ∈ M \ τ,
      z ∈ connectedComponentIn (U \ τ) y → z ∈ connectedComponentIn (N \ τ) y := by
  obtain ⟨L, hL, hτL, hLN⟩ := exists_compact_between hτ hN hτN
  obtain ⟨b, hb1, hb0, -⟩ := exists_continuous_one_zero_of_isCompact hL hN.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hLN)
  -- the points that stay near the track
  obtain ⟨V, W, hV, hW, hIV, hτW, hVW⟩ := generalized_tube_lemma (isCompact_univ (X := I))
    (show IsCompact ((↑) ⁻¹' τ : Set U) from by
      refine IsInducing.subtypeVal.isCompact_iff.2 ?_
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 (hτU.trans interior_subset)])
    (isOpen_interior.preimage (continuous_subtype_val.comp H.continuous) :
      IsOpen {p : I × U | (H p : S) ∈ interior L})
    (fun p hp => by
      show (H p : S) ∈ interior L
      rw [h2 p.1 p.2 hp.2]; exact hτL hp.2)
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hW
  refine ⟨O ∩ interior L ∩ interior U, (hO.inter isOpen_interior).inter isOpen_interior,
    fun x hx => ⟨⟨hτW (show (⟨x, interior_subset (hτU hx)⟩ : U) ∈ _ from hx), hτL hx⟩, hτU hx⟩,
    fun x hx => hLN (interior_subset hx.1.2), fun y hy z hz hyz => ?_⟩
  let A := connectedComponentIn (N \ τ) y
  have hA : A ⊆ N \ τ := connectedComponentIn_subset _ _
  have hNτ : IsOpen (N \ τ) := hN.sdiff hτ.isClosed
  let f : S → ℝ := A.indicator b
  -- the function that is one on the track's side of the component and dies out away from the track
  have hf : ∀ x ∉ τ, ContinuousAt f x := by
    intro x hx
    by_cases hxN : x ∈ N
    · by_cases hxA : x ∈ A
      · exact b.continuous.continuousAt.congr (by
          filter_upwards [hNτ.connectedComponentIn.mem_nhds hxA] with w hw
          exact (indicator_of_mem (s := A) hw b).symm)
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hNτ.connectedComponentIn.mem_nhds
          (mem_connectedComponentIn (show x ∈ N \ τ from ⟨hxN, hx⟩))] with w hw
        refine (indicator_of_notMem (s := A) (fun hwA => hxA ?_) b).symm
        show x ∈ connectedComponentIn (N \ τ) y
        rw [connectedComponentIn_eq hwA, ← connectedComponentIn_eq hw]
        exact mem_connectedComponentIn ⟨hxN, hx⟩
    · have hb : b x = 0 := hb0 hxN
      have h : f x = 0 := indicator_of_notMem (fun h => hxN (hA h).1) _
      rw [ContinuousAt, h]
      refine squeeze_zero_norm (a := fun w => ‖b w‖) (fun w => by
        by_cases h : w ∈ A <;> simp [f, h]) ?_
      simpa [hb] using (b.continuous.norm.tendsto x)
  have hfL : ∀ x ∈ L, ((f x : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    intro x hx
    by_cases hxA : x ∈ A
    · rw [show f x = 1 from (indicator_of_mem hxA _).trans (hb1 hx)]
      exact AddCircle.coe_period 1
    · rw [show f x = 0 from indicator_of_notMem hxA _]
      rfl
  let F : C(U, AddCircle (1 : ℝ)) := ⟨fun u => (f u : AddCircle (1 : ℝ)), by
    refine continuous_iff_continuousAt.2 fun u => ?_
    by_cases hu : (u : S) ∈ τ
    · refine (continuousAt_const (y := (0 : AddCircle (1 : ℝ)))).congr ?_
      filter_upwards [(isOpen_interior.preimage continuous_subtype_val).mem_nhds (hτL hu)] with w hw
      exact (hfL w (interior_subset hw)).symm
    · exact (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp
        ((hf u hu).comp continuous_subtype_val.continuousAt)⟩
  let K : C(I × U, AddCircle (1 : ℝ)) :=
    F.comp (H.comp ⟨fun p => (unitInterval.symm p.1, p.2), by fun_prop⟩)
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let G := cov.liftHomotopy K (ContinuousMap.const U 0) fun u => by
    show ((f (H (unitInterval.symm 0, u)) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [unitInterval.symm_zero]
    exact hfL _ (interior_subset (hτL (h1 u)))
  have hG : ∀ p, ((G p : ℝ) : AddCircle (1 : ℝ)) = K p := fun p =>
    congrFun (cov.liftHomotopy_lifts K _ _) p
  have hG0 : ∀ u, G (0, u) = 0 := cov.liftHomotopy_zero K _ _
  have hG1 : ∀ u : U, (u : S) ∈ O → G (1, u) = 0 := by
    intro u hu
    rw [← hG0 u]
    refine cov.const_of_comp (g := fun t => G (t, u)) (by fun_prop) (fun t t' => ?_) 1 0
    have key : ∀ t, K (t, u) = 0 := fun t =>
      hfL _ (interior_subset (hVW (show (unitInterval.symm t, u) ∈ V ×ˢ _ from
        ⟨hIV (mem_univ _), hu⟩)))
    rw [hG, hG, key, key]
  -- along the component the two functions differ by a constant
  let C := connectedComponentIn (U \ τ) y
  have hC : C ⊆ U \ τ := connectedComponentIn_subset _ _
  have hyC : y ∈ C := mem_connectedComponentIn ⟨interior_subset hy.1.2, hy.2⟩
  have hCc : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1
    isPreconnected_connectedComponentIn
  have hconst := cov.const_of_comp (g := fun c : C => G (1, ⟨c, (hC c.2).1⟩) - f c)
    (continuous_iff_continuousAt.2 fun c => ContinuousAt.sub (by fun_prop)
      ((hf c (hC c.2).2).comp continuous_subtype_val.continuousAt)) (fun c c' => by
      have key : ∀ c : C, ((G (1, ⟨c, (hC c.2).1⟩) - f c : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        intro c
        rw [AddCircle.coe_sub, hG, sub_eq_zero]
        show F (H (unitInterval.symm 1, _)) = _
        rw [unitInterval.symm_one, h0]
        rfl
      rw [key, key]) ⟨y, hyC⟩ ⟨z, hyz⟩
  have hfy : f y = 1 := (indicator_of_mem (s := A)
    (mem_connectedComponentIn ⟨hLN (interior_subset hy.1.1.2), hy.2⟩) b).trans
      (hb1 (interior_subset hy.1.1.2))
  have hyz' : f y = f z := by
    simpa [hG1 ⟨y, (hC hyC).1⟩ hy.1.1.1, hG1 ⟨z, (hC hyz).1⟩ hz.1.1.1] using hconst
  by_contra hzA
  rw [hfy, show f z = 0 from indicator_of_notMem hzA _] at hyz'
  exact one_ne_zero hyz'

end Space

namespace Thickening

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] {τ : TrainTrack S}
  (U V : τ.Thickening)

/-- The piece of a thickening that contains a point. -/
def piece (y : S) : Set S := connectedComponentIn (U.carrier \ τ.carrier) y

/-- Every piece of a thickening comes near the track. -/
theorem exists_mem_piece {M : Set S} (hM : IsOpen M) (hτM : τ.carrier ⊆ M) {C : Set S}
    (hC : C ∈ U.pieces) : ∃ y ∈ M \ τ.carrier, y ∈ U.carrier ∧ C = U.piece y := by
  obtain ⟨u, ⟨huU, huτ⟩, rfl⟩ := hC
  obtain ⟨H, h0, h1, -⟩ := U.exists_deformation
  let c : ℝ → S := fun t => H (projIcc 0 1 zero_le_one t, ⟨u, huU⟩)
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = u := by
    show (H (projIcc 0 1 zero_le_one 0, _) : S) = u
    rw [projIcc_left]; exact congrArg Subtype.val (h0 _)
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc.inter_right (τ.isGraph.1.preimage hc)).exists_isLeast
    ⟨1, ⟨zero_le_one, le_rfl⟩, by
      show (H (projIcc 0 1 zero_le_one 1, _) : S) ∈ τ.carrier
      rw [projIcc_right]; exact h1 _⟩
  have hpos : 0 < t₀ := lt_of_le_of_ne ht₀.1.1 fun h => huτ (by
    have := ht₀.2
    rwa [← h, mem_preimage, hc0] at this)
  obtain ⟨t, ⟨h0t, htt₀⟩, htM⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsLT hpos)
    (nhdsWithin_le_nhds ((hM.preimage hc).mem_nhds (hτM ht₀.2))))
  have hout : ∀ s ∈ Icc 0 t, c s ∉ τ.carrier := fun s hs h =>
    (hs.2.trans_lt htt₀).not_ge (hmin ⟨⟨hs.1, (hs.2.trans htt₀.le).trans ht₀.1.2⟩, h⟩)
  refine ⟨c t, ⟨htM, hout t ⟨h0t.le, le_rfl⟩⟩, (H _).2, connectedComponentIn_eq ?_⟩
  refine (isPreconnected_Icc.image c hc.continuousOn).subset_connectedComponentIn
    ⟨0, ⟨le_rfl, h0t.le⟩, hc0⟩ ?_ ⟨t, ⟨h0t.le, le_rfl⟩, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨(H _).2, hout s hs⟩

/-- Near the track the pieces of a thickening are those of any smaller neighbourhood. -/
theorem exists_nhds_component_eq {N : Set S} (hN : IsOpen N) (hτN : τ.carrier ⊆ N) :
    ∃ M, IsOpen M ∧ τ.carrier ⊆ M ∧ M ⊆ N ∧ ∀ y ∈ M \ τ.carrier, ∀ z ∈ M \ τ.carrier,
      U.piece y = U.piece z → z ∈ connectedComponentIn (N \ τ.carrier) y := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S
  have : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨H, h0, h1, h2⟩ := U.exists_deformation
  have hτ : IsCompact τ.carrier := U.isCompact_carrier.of_isClosed_subset τ.isGraph.1
    (U.carrier_subset_interior.trans interior_subset)
  obtain ⟨M, hM, hτM, hMN, h⟩ :=
    exists_nhds_component_subset hτ U.carrier_subset_interior H h0 h1 h2 hN hτN
  refine ⟨M ∩ interior U.carrier, hM.inter isOpen_interior,
    subset_inter hτM U.carrier_subset_interior, inter_subset_left.trans hMN,
    fun y hy z hz hyz => h y ⟨hy.1.1, hy.2⟩ z ⟨hz.1.1, hz.2⟩ ?_⟩
  show z ∈ U.piece y
  rw [hyz]
  exact mem_connectedComponentIn ⟨interior_subset hz.1.2, hz.2⟩

/-- Near the track two points lie in one piece of a thickening exactly when they lie in one piece
of any other thickening. -/
theorem exists_nhds_piece_eq_iff : ∃ M : Set S, IsOpen M ∧ τ.carrier ⊆ M ∧ M ⊆ U.carrier ∧
    M ⊆ V.carrier ∧ ∀ y ∈ M \ τ.carrier, ∀ z ∈ M \ τ.carrier,
      (U.piece y = U.piece z ↔ V.piece y = V.piece z) := by
  have hN : IsOpen (interior U.carrier ∩ interior V.carrier) :=
    isOpen_interior.inter isOpen_interior
  have hτN := subset_inter U.carrier_subset_interior V.carrier_subset_interior
  obtain ⟨M, hM, hτM, hMN, h⟩ := U.exists_nhds_component_eq hN hτN
  obtain ⟨M', hM', hτM', -, h'⟩ := V.exists_nhds_component_eq hN hτN
  refine ⟨M ∩ M', hM.inter hM', subset_inter hτM hτM',
    fun x hx => interior_subset (hMN hx.1).1, fun x hx => interior_subset (hMN hx.1).2,
    fun y hy z hz => ⟨fun hyz => connectedComponentIn_eq ?_, fun hyz => connectedComponentIn_eq ?_⟩⟩
  · exact connectedComponentIn_mono _ (sdiff_subset_sdiff_left (inter_subset_right.trans
      interior_subset)) (h y ⟨hy.1.1, hy.2⟩ z ⟨hz.1.1, hz.2⟩ hyz)
  · exact connectedComponentIn_mono _ (sdiff_subset_sdiff_left (inter_subset_left.trans
      interior_subset)) (h' y ⟨hy.1.2, hy.2⟩ z ⟨hz.1.2, hz.2⟩ hyz)

/-- Near the track two thickenings see the same spikes in their pieces. -/
theorem spikeCount_piece_eq {M : Set S} (hM : IsOpen M) (hτM : τ.carrier ⊆ M)
    (hMU : M ⊆ U.carrier) (hMV : M ⊆ V.carrier)
    (h : ∀ y ∈ M \ τ.carrier, ∀ z ∈ M \ τ.carrier,
      (U.piece y = U.piece z ↔ V.piece y = V.piece z)) {y : S} (hy : y ∈ M \ τ.carrier) :
    τ.spikeCount (U.piece y) = τ.spikeCount (V.piece y) := by
  have key : ∀ U V : τ.Thickening, M ⊆ V.carrier → (∀ y ∈ M \ τ.carrier, ∀ z ∈ M \ τ.carrier,
      U.piece y = U.piece z → V.piece y = V.piece z) → ∀ s : τ.Spike,
      (∃ W, s.1.2 W ⊆ U.piece y) → ∃ W, s.1.2 W ⊆ V.piece y := by
    rintro U V hMV h ⟨⟨x, g⟩, hx, hg, _⟩ ⟨W, hW⟩
    let N : OpenNhdsOf x := ⟨⟨W ∩ M, W.isOpen.inter hM⟩, W.mem, hτM hx⟩
    obtain ⟨z, ⟨hzN, hzτ⟩, hgz⟩ := hg.1 N
    have hzU : z ∈ U.piece y := hW (hg.2 (show N ≤ W from fun w hw => hw.1)
      (hgz ▸ mem_connectedComponentIn ⟨hzN, hzτ⟩))
    refine ⟨N, ?_⟩
    rw [h y hy z ⟨hzN.2, hzτ⟩ (connectedComponentIn_eq hzU)]
    exact hgz.subset.trans (connectedComponentIn_mono z fun w hw => ⟨hMV hw.1.2, hw.2⟩)
  rw [spikeCount, spikeCount]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun s =>
    ⟨key U V hMV (fun y hy z hz => (h y hy z hz).1) s,
      key V U hMU (fun y hy z hz => (h y hy z hz).2) s⟩)

/-- Two thickenings have the same number of pieces whose number of spikes has a given property. -/
theorem ncard_pieces_eq (P : ℕ → Prop) : {C ∈ U.pieces | P (τ.spikeCount C)}.ncard =
    {C ∈ V.pieces | P (τ.spikeCount C)}.ncard := by
  obtain ⟨M, hM, hτM, hMU, hMV, h⟩ := U.exists_nhds_piece_eq_iff V
  have hs := fun y => U.spikeCount_piece_eq V hM hτM hMU hMV h (y := y)
  choose f hf _ hfp using fun C => U.exists_mem_piece hM hτM (C := C)
  refine ncard_congr (fun C hC => V.piece (f C hC.1)) (fun C hC => ⟨?_, ?_⟩)
    (fun C D hC hD hCD => ?_) fun D hD => ?_
  · exact ⟨f C hC.1, ⟨hMV (hf C hC.1).1, (hf C hC.1).2⟩, rfl⟩
  · rw [← hs _ (hf C hC.1), ← hfp C hC.1]; exact hC.2
  · rw [hfp C hC.1, hfp D hD.1]
    exact (h _ (hf C hC.1) _ (hf D hD.1)).2 hCD
  · obtain ⟨y, hy, -, rfl⟩ := V.exists_mem_piece hM hτM hD.1
    have hyU : U.piece y ∈ U.pieces := ⟨y, ⟨hMU hy.1, hy.2⟩, rfl⟩
    refine ⟨U.piece y, ⟨hyU, by rw [hs y hy]; exact hD.2⟩, ?_⟩
    exact (h _ (hf _ hyU) _ hy).1 (hfp _ hyU).symm

/-- The number of pieces with an even number of spikes depends on the track alone. -/
theorem numEven_eq : U.numEven = V.numEven := U.ncard_pieces_eq V Even

/-- The number of pieces with an odd number of spikes depends on the track alone. -/
theorem numOdd_eq : U.numOdd = V.numOdd := U.ncard_pieces_eq V Odd

end Thickening

end Surface.TrainTrack
