import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.Demotion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.FreeDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ZeroDiscs

/-!
# Discs of index zero that cross a suture which is not filled

A disc of index zero with one crossing on a filled suture and one off them gives a cancellation,
which lowers the measure. A disc off the filled sutures is the sheet of a map that is minus one
about them, so its rim lies in bands about them as asked of a stage.

## Main results

* `Canon.Sutured.Piece.exists_filledBand_off`
* `Canon.Sutured.Frame.exists_cancellation_measureLT`
* `Canon.Sutured.Frame.exists_bandRim_discSheet`
* `Canon.Sutured.Frame.exists_flat_discSheets`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N}

/-- A closed set off the filled sutures has a neighbourhood off a band about them. -/
theorem Piece.exists_filledBand_off (P : Piece N) {K : Set N} (hK : IsClosed K)
    (hd : Disjoint K P.filled) :
    ∃ (δ : ℝ) (U : Set N), 0 < δ ∧ δ ≤ 1 ∧ IsOpen U ∧ K ⊆ U ∧
      Disjoint U (P.filledBand δ) ∧ ∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, y ∉ U := by
  classical
  obtain ⟨e, hes, he0⟩ := P.exists_band
  have := isCompact_iff_compactSpace.1 P.isCompact_sutures
  set A : Set (↥P.sutures × ↥(Icc (-1 : ℝ) 1)) :=
    {p | (e p : N) ∈ K ∧ (p.1 : N) ∈ P.filled}
  have hA : IsCompact A := ((hK.preimage (continuous_subtype_val.comp e.continuous)).inter
    (P.isClosed_filled.preimage (continuous_subtype_val.comp continuous_fst))).isCompact
  obtain ⟨δ, hδ, hδ1, hδA⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ p ∈ A, δ < |(p.2 : ℝ)| := by
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · exact ⟨1, one_pos, le_rfl, by simp [hAe]⟩
    obtain ⟨q, hq, hmin⟩ := hA.exists_isMinOn hAne
      (continuous_subtype_val.comp continuous_snd).abs.continuousOn
    have hq0 : (q.2 : ℝ) ≠ 0 := fun h0 => disjoint_left.1 hd hq.1 (by
      rw [show q = (q.1, ⟨0, by norm_num⟩) from Prod.ext rfl (Subtype.ext h0), he0]
      exact hq.2)
    refine ⟨|(q.2 : ℝ)| / 2, by positivity, ?_, fun p hp => ?_⟩
    · have := abs_le.2 ⟨q.2.2.1, q.2.2.2⟩
      linarith
    · have : |(q.2 : ℝ)| ≤ |(p.2 : ℝ)| := hmin hp
      have := abs_pos.2 hq0
      linarith
  set B : Set N := (fun p => (e p : N)) '' {p | (p.1 : N) ∈ P.filled ∧ |(p.2 : ℝ)| ≤ δ}
  have hBc : IsClosed B := by
    refine (IsCompact.image ?_ (continuous_subtype_val.comp e.continuous)).isClosed
    exact ((P.isClosed_filled.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd).abs continuous_const)).isCompact
  have hband : P.filledBand δ ⊆ B := by
    rintro y ⟨x, hxf, hy⟩
    set Z := {z ∈ P.edge | |P.sign z| ≤ δ}
    have hZ : ∀ z ∈ Z, z ∈ {z | P.height z = 0 ∧ |P.sign z| ≤ 1} := fun z hz =>
      ⟨hz.1, hz.2.trans hδ1⟩
    let π₁ : N → N := fun z => if hz : z ∈ {z | P.height z = 0 ∧ |P.sign z| ≤ 1} then
      ((e.symm ⟨z, hz⟩).1 : N) else z
    have hπ : ContinuousOn π₁ Z := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (continuous_fst.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun z : Z => hZ z z.2)))).congr fun z => ?_
      simp only [Set.domRestrict_apply, π₁, dif_pos (hZ z z.2)]
      rfl
    have hsub : connectedComponentIn Z x ⊆ Z := connectedComponentIn_subset _ _
    have himg : π₁ '' connectedComponentIn Z x ⊆ P.sutures := by
      rintro _ ⟨z, hz, rfl⟩
      simp only [π₁, dif_pos (hZ z (hsub hz))]
      exact (e.symm _).1.2
    have hxs := P.filled_subset hxf
    have hxZ : x ∈ Z := ⟨hxs.1, by rw [show P.sign x = 0 from hxs.2, abs_zero]; exact hδ.le⟩
    have hπx : π₁ x = x := by
      simp only [π₁, dif_pos (hZ x hxZ)]
      rw [show (⟨x, hZ x hxZ⟩ : ↥{z | P.height z = 0 ∧ |P.sign z| ≤ 1}) =
        e (⟨x, hxs⟩, ⟨0, by norm_num⟩) from Subtype.ext (he0 ⟨x, hxs⟩).symm, e.symm_apply_apply]
    have hyf : π₁ y ∈ P.filled := P.filled_components x hxf
      ((isPreconnected_connectedComponentIn.image _ (hπ.mono hsub)).subset_connectedComponentIn
        ⟨x, mem_connectedComponentIn hxZ, hπx⟩ himg (mem_image_of_mem _ hy))
    have hyZ := hZ y (hsub hy)
    refine ⟨e.symm ⟨y, hyZ⟩, ⟨?_, ?_⟩, by simp only [e.apply_symm_apply]⟩
    · simpa only [π₁, dif_pos hyZ] using hyf
    · rw [← hes, e.apply_symm_apply]
      exact (hsub hy).2
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨V, U₂, hV, hU₂, hfV, hKU₂, hVU⟩ := SeparatedNhds.of_isCompact_isClosed
    (P.isCompact_sutures.of_isClosed_subset P.isClosed_filled P.filled_subset) hK hd.symm
  refine ⟨δ, Bᶜ ∩ U₂, hδ, hδ1, hBc.isOpen_compl.inter hU₂, fun z hz => ⟨?_, hKU₂ hz⟩,
    disjoint_left.2 fun z hz hzb => hz.1 (hband hzb), fun x hx => ?_⟩
  · rintro ⟨p, ⟨hp, hpδ⟩, rfl⟩
    exact (hδA p ⟨hz, hp⟩).not_ge hpδ
  · filter_upwards [hV.mem_nhds (hfV hx)] with y hy hyU
    exact disjoint_left.1 hVU hy hyU.2

variable [SigmaCompactSpace N]

/-- A disc of index zero with one crossing on a filled suture and one off them gives a
cancellation, and the frame of it is lower. -/
theorem Frame.exists_cancellation_measureLT (F : Frame O P) {D : Set N}
    (hD : D ∈ F.freeDiscs \ F.posDiscs) {a b : N} (ha : a ∈ D ∩ P.filled)
    (hb : b ∈ (D ∩ P.sutures) \ P.filled) :
    ∃ P' : Piece N, IsCancellation P P' ∧
      ∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure := by
  classical
  obtain ⟨⟨hD, hfree⟩, hpos⟩ := hD
  have hge : 2 ≤ (D ∩ P.sutures).ncard := by
    obtain ⟨x, hx, rfl⟩ := hD
    exact F.two_le_crossings x hx fun i => disjoint_left.2 fun y hy h0 =>
      hfree ⟨mem_image_of_mem _ hx, i, y, hy, h0⟩
  have hle : (D ∩ P.sutures).ncard ≤ 2 := not_lt.1 fun h => hpos ⟨⟨hD, hfree⟩, h⟩
  have hne : a ≠ b := fun h => hb.2 (h ▸ ha.2)
  have hab : D ∩ P.sutures = {a, b} := (Set.eq_of_subset_of_ncard_le (s := {a, b})
    (t := D ∩ P.sutures)
    (Set.insert_subset ⟨ha.1, P.filled_subset ha.2⟩ (singleton_subset_iff.2 hb.1))
    (by rw [ncard_pair hne]; exact hle) (finite_of_ncard_ne_zero (by omega))).symm
  set C := connectedComponentIn P.sutures a
  have haC : a ∈ C := mem_connectedComponentIn (P.filled_subset ha.2)
  let P' : Piece N := { P with
    filled := P.filled \ C
    filled_subset := sdiff_subset.trans P.filled_subset
    filled_components := fun x hx y hy => ⟨P.filled_components x hx.1 hy, fun hyC => hx.2 (by
      rw [show C = connectedComponentIn P.sutures x from (connectedComponentIn_eq hyC).trans
        (connectedComponentIn_eq hy).symm]
      exact mem_connectedComponentIn (P.filled_subset hx.1))⟩ }
  have hdem : IsDemotion P P' :=
    ⟨rfl, rfl, sdiff_subset, fun h => (h ha.2).2 haC⟩
  have hfill : Disjoint D P'.filled := disjoint_left.2 fun y hy hyF => by
    rcases (hab ▸ (⟨hy, P.filled_subset hyF.1⟩ : y ∈ D ∩ P.sutures) : y ∈ ({a, b} : Set N))
      with rfl | rfl
    exacts [hyF.2 haC, hb.2 hyF.1]
  obtain ⟨φ, hφ, hsheet, -, hrim⟩ := F.exists_discSheet P' rfl rfl (F.subset_discSet hD)
    (F.isCompact_of_mem_discs hD) (F.isClosed_discSet_diff hD) (fun x hx i h => hfree ⟨hD, i, x,
      hx, h⟩) hfill
    isOpen_univ (subset_univ D)
  refine ⟨P', ⟨hdem, a, b, ?_, ⟨hb.1.2, hb.2⟩, φ, hφ, ?_, ?_⟩, hdem.exists_frame_measureLT F⟩
  · exact (sdiff_union_of_subset (P.filled_components a ha.2)).symm
  · rw [hsheet]
    obtain ⟨x, hx, rfl⟩ := hD
    exact F.isDisc x hx
  · rw [hrim, ← hab]
    exact Set.ext fun y => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩

/-- A disc that reaches no core and no filled suture is the sheet of a map that is minus one about
the filled sutures. Its rim is in bands about them, and its one rim circle is not parallel to
them as soon as it crosses a suture. -/
theorem Frame.exists_bandRim_discSheet (F : Frame O P) {D : Set N} (hD : D ∈ F.freeDiscs)
    (hfill : Disjoint D P.filled) :
    ∃ φ : N → ℂ, P.IsSheet φ ∧ P.sheet φ = D ∧ P.rim φ = D ∩ P.edge ∧
      (∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, φ y = -1) ∧ P.MeetsEdge φ ∧ P.HasBandRim φ := by
  obtain ⟨δ, U, hδ, hδ1, hU, hDU, hUb, hUf⟩ :=
    P.exists_filledBand_off (F.isCompact_of_mem_discs hD.1).isClosed hfill
  obtain ⟨φ, hφ, hsheet, hout, hrim⟩ := F.exists_discSheet P rfl rfl (F.subset_discSet hD.1)
    (F.isCompact_of_mem_discs hD.1) (F.isClosed_discSet_diff hD.1) (fun x hx i h =>
      hD.2 ⟨hD.1, i, x, hx, h⟩) hfill hU hDU
  obtain ⟨s, hs, hsD⟩ : ∃ s ∈ P.sutures, s ∈ D := by
    obtain ⟨x, hx, rfl⟩ := hD.1
    have h2 := F.two_le_crossings x hx fun i => disjoint_left.2 fun y hy h0 =>
      hD.2 ⟨mem_image_of_mem _ hx, i, y, hy, h0⟩
    obtain ⟨s, hs⟩ := nonempty_of_ncard_ne_zero (by omega : (connectedComponentIn
      (discSet P F.core F.disc) x ∩ P.sutures).ncard ≠ 0)
    exact ⟨s, hs.2, hs.1⟩
  refine ⟨φ, hφ, hsheet, hrim, fun x hx => (hUf x hx).mono fun y hy => hout y hy,
    fun x hx => ⟨s, ?_, hs.1⟩, δ, hδ, hδ1, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hsheet] at hx ⊢
    exact (F.isPreconnected_of_mem_discs hD.1).subset_connectedComponentIn hx subset_rfl hsD
  · refine ⟨fun _ => π, monotoneOn_const, continuousOn_const, ?_, ?_, fun y hy => ?_⟩
    iterate 2
      rw [Ne, Circle.ext_iff, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one]
      norm_num
    rw [hout y fun hyU => disjoint_left.1 hUb hyU ⟨x, hx, hy⟩, Circle.coe_exp,
      Complex.exp_pi_mul_I]
  · -- no circle of the rim is parallel to a filled suture: it crosses a suture
    obtain ⟨hxr, c, -, -, -, hc0, -, hcs⟩ := hx
    exfalso
    have hsr : s ∈ connectedComponentIn (P.rim φ) x := by
      rw [hrim] at hxr ⊢
      exact (F.isConnected_inter_edge hD).isPreconnected.subset_connectedComponentIn hxr subset_rfl
        ⟨hsD, hs.1⟩
    obtain ⟨⟨θ, t⟩, ⟨-, ht⟩, hst⟩ := hc0.symm ▸ hsr
    obtain rfl : t = 0 := ht
    exact hcs θ 0 ⟨le_rfl, zero_lt_one⟩ (by rw [hst]; exact hs.2)

/-- Sheets at all discs that reach no core: for the piece at those off its filled sutures, with
the rim in bands, for some piece of the same side at the others. -/
theorem Frame.exists_flat_discSheets (F : Frame O P) :
    ∃ ψ : Set N → N → ℂ, ∀ D ∈ F.freeDiscs, (∃ Q : Piece N, Q.height = P.height ∧
        Q.sign = P.sign ∧ Q.IsSheet (ψ D) ∧ Q.sheet (ψ D) = D) ∧
      (Disjoint D P.filled → P.IsSheet (ψ D) ∧ P.sheet (ψ D) = D ∧
        P.rim (ψ D) = D ∩ P.edge ∧ (∀ x ∈ P.filled, ∀ᶠ y in 𝓝 x, ψ D y = -1) ∧
        P.MeetsEdge (ψ D) ∧ P.HasBandRim (ψ D)) := by
  classical
  obtain ⟨ψ, hψ⟩ := F.exists_discSheets
  choose! χ hχ using fun D (hD : D ∈ F.freeDiscs ∧ Disjoint D P.filled) =>
    F.exists_bandRim_discSheet hD.1 hD.2
  refine ⟨fun D => if Disjoint D P.filled then χ D else ψ D, fun D hD => ?_⟩
  by_cases h : Disjoint D P.filled
  · simp only [if_pos h]
    exact ⟨⟨P, rfl, rfl, (hχ D ⟨hD, h⟩).1, (hχ D ⟨hD, h⟩).2.1⟩, fun _ => hχ D ⟨hD, h⟩⟩
  · simp only [if_neg h]
    exact ⟨hψ D hD, fun h' => absurd h' h⟩

end Canon.Sutured

end
