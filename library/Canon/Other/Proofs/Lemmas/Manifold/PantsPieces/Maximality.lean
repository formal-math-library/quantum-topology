import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.PointedModel
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Region
import Canon.Other.Proofs.TQFT.BHMV.ConformalBlocks

/-!
# What maximality says about a capped region

A curve in a region off a pants decomposition bounds a disc or an annulus with one of the curves.
So a connected part of the region off the curve which meets this disc or annulus has only one end,
and the capped region has no curve that does not separate: it is a plane off any of the centres.

## Main results

* `Canon.CappedRegion.exists_edge`: the disc or annulus of a curve in the region;
* `Canon.CappedRegion.exists_plane_of_separates`, `exists_plane`: the capped region without a centre
  is a plane.
-/

noncomputable section

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The band squeezed to heights less than `ε` is a band. -/
theorem IsAnnularBand.exists_thin {b : ℝ × ℝ → F} (hb : IsAnnularBand (𝓡 2) b) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ e : ℝ × ℝ → F, IsAnnularBand (𝓡 2) e ∧ (∀ t, e (t, 0) = b (t, 0)) ∧
      e '' (univ ×ˢ Ioi 0) ⊆ b '' (univ ×ˢ Ioo 0 ε) ∧
      e '' (univ ×ˢ Iio 0) ⊆ b '' (univ ×ˢ Ioo (-ε) 0) := by
  have hd : ∀ s, deriv (fun s => ε / 2 * Real.arctan s) s ≠ 0 := fun s => by
    rw [((Real.hasDerivAt_arctan s).const_mul (ε / 2)).deriv]
    positivity
  have hlt : ∀ s, |ε / 2 * Real.arctan s| < ε := fun s => by
    have h : |Real.arctan s| < 2 := abs_lt.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan s, Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two s, Real.pi_le_four]⟩
    rw [abs_mul, abs_of_pos (half_pos hε)]
    nlinarith
  refine ⟨fun q => b (q.1, ε / 2 * Real.arctan q.2),
    hb.comp_height (contDiff_const.mul Real.contDiff_arctan)
      (fun a c h => Real.arctan_injective (mul_left_cancel₀ (half_pos hε).ne' h)) hd,
    fun t => by simp, ?_, ?_⟩
  · rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨(t, ε / 2 * Real.arctan s),
      ⟨trivial, mul_pos (half_pos hε) (Real.arctan_pos.2 hs), (abs_lt.1 (hlt s)).2⟩, rfl⟩
  · rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    exact ⟨(t, ε / 2 * Real.arctan s), ⟨trivial, (abs_lt.1 (hlt s)).1,
      mul_neg_of_pos_of_neg (half_pos hε) (Real.arctan_lt_zero.2 hs)⟩, rfl⟩

/-- A set contains the end of a band: all points of small positive height. -/
def ContainsEnd (b : ℝ × ℝ → F) (S : Set F) : Prop :=
  ∃ ε > 0, b '' (univ ×ˢ Ioo 0 ε) ⊆ S

namespace CappedRegion

variable {P : SimpleDiagram (𝓡 2) F} {x : F}
  (C : CappedRegion P (connectedComponentIn P.supportᶜ x))

/-- The upper sides of the bands lie in the region. -/
theorem band_mem (k : Fin C.numEnds) {q : ℝ × ℝ} (hq : 0 < q.2) :
    C.band k q ∈ connectedComponentIn P.supportᶜ x := by
  refine C.image_toRegion.le ⟨C.chart k (turnPolar q), fun ⟨l, hl⟩ => ?_, ?_⟩
  swap
  · rw [C.toRegion_chart k _ fun h => by simpa [norm_turnPolar, hq.ne'] using congrArg norm h,
      (C.isAnnularBand_band k).bandPolar_turnPolar hq]
  rcases eq_or_ne l k with rfl | hlk
  · have := congrArg norm (C.injective_chart l hl)
    simp [norm_turnPolar] at this
    exact hq.ne' (abs_eq_zero.1 this.symm)
  · exact disjoint_left.1 (C.disjoint_chart hlk) ⟨0, hl⟩ (mem_range_self _)

variable [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- A curve in the region is part of the edge of an embedded disc or annulus which no connected
part of the region off the curve with two ends meets. -/
theorem exists_edge (hP : P.IsPantsDecomposition) (δ : SimpleClosedCurve (𝓡 2) F)
    (hδ : δ.range ⊆ connectedComponentIn P.supportᶜ x) :
    ∃ f U, IsEmbeddedDomain f U ∧ δ.range ⊆ f '' frontier U ∧
      f '' frontier U ⊆ δ.range ∪ P.support ∧
      ∀ S : Set F, IsPreconnected S → S ⊆ connectedComponentIn P.supportᶜ x \ δ.range →
        (S ∩ f '' U).Nonempty → ∀ k l, k ≠ l → ContainsEnd (C.band k) S →
          ¬ ContainsEnd (C.band l) S := by
  obtain ⟨-, hprim, hmax⟩ := hP
  have hδP : Disjoint δ.range P.support :=
    disjoint_left.2 fun y hy => connectedComponentIn_subset _ _ (hδ hy)
  -- the curves met by the closed disc or annulus
  obtain ⟨f, U, hf, hδU, hUδ, hinner⟩ : ∃ f U, IsEmbeddedDomain f U ∧ δ.range ⊆ f '' frontier U ∧
      f '' frontier U ⊆ δ.range ∪ P.support ∧ ∀ j j',
      (P.component j).range ⊆ f '' U ∪ f '' frontier U →
        (P.component j').range ⊆ f '' U ∪ f '' frontier U →
          j = j' ∧ (P.component j).range ⊆ f '' frontier U := by
    rcases hmax δ hδP with hd | ⟨i, ha⟩
    · obtain ⟨f, U, hf, he, hin⟩ := hd.exists_domain
      refine ⟨f, U, hf, he.ge, he.le.trans subset_union_left, fun j j' hj _ => ?_⟩
      refine absurd (hin _ fun y hy => (hj hy).resolve_right fun h => ?_) (P.not_boundsDisc j)
      exact disjoint_left.1 hδP (he ▸ h) (mem_iUnion.2 ⟨j, hy⟩)
    · obtain ⟨f, U, hf, he, hin⟩ := ha.exists_domain
      have key : ∀ j, (P.component j).range ⊆ f '' U ∪ f '' frontier U → j = i := fun j hj => by
        by_contra hij
        have hjU : (P.component j).range ⊆ f '' U := fun y hy =>
          (hj hy).resolve_right fun h => (he.le h).elim
            (fun h => disjoint_left.1 hδP h (mem_iUnion.2 ⟨j, hy⟩))
            (disjoint_left.1 (P.disjoint hij) hy)
        rcases hin _ hjU with h | h
        exacts [P.not_boundsDisc j h, hprim (Ne.symm hij) h]
      refine ⟨f, U, hf, subset_union_left.trans he.ge,
        he.le.trans (union_subset_union_right _ fun y hy => mem_iUnion.2 ⟨i, hy⟩),
        fun j j' hj hj' => ⟨(key j hj).trans (key j' hj').symm, ?_⟩⟩
      rw [key j hj]
      exact subset_union_right.trans he.ge
  refine ⟨f, U, hf, hδU, hUδ, fun S hS hSR hSU k l hkl hk hl => ?_⟩
  obtain ⟨y, hyS, hyU⟩ := hSU
  have hSsub : S ⊆ f '' U := by
    rw [hf.image_eq_connectedComponentIn hyU]
    refine hS.subset_connectedComponentIn hyS fun z hz hzU => ?_
    exact (hUδ hzU).elim (hSR hz).2 fun h => connectedComponentIn_subset _ _ (hSR hz).1 h
  -- the curve of an end in the part is in the closed disc or annulus
  have hcur : ∀ k, ContainsEnd (C.band k) S →
      (P.component (C.curve k)).range ⊆ f '' U ∪ f '' frontier U := fun k ⟨ε, hε, hk⟩ => by
    refine Subset.trans ?_ hf.closure_image
    refine ((C.isAnnularBand_band k).range_core_subset_closure (C.band_core k)
      (S := Ioo 0 ε) ?_).trans (closure_mono (hk.trans hSsub))
    rw [closure_Ioo hε.ne]
    exact ⟨le_rfl, hε.le⟩
  obtain ⟨hkl', hedge⟩ := hinner _ _ (hcur k hk) (hcur l hl)
  obtain ⟨ε, hε, hk⟩ := hk
  obtain ⟨ε', hε', hl⟩ := hl
  obtain ⟨e, he, he0, hep, hen⟩ :=
    (C.isAnnularBand_band k).exists_thin (lt_min hε hε')
  refine hf.not_both_sides he ?_ ⟨?_, ?_⟩
  · rw [← IsAnnularBand.range_core (γ := P.component (C.curve k))
      fun t => (he0 t).trans (C.band_core k t)]
    exact hedge
  · exact hep.trans ((image_mono (prod_mono_right (Ioo_subset_Ioo_right (min_le_left _ _)))).trans
      (hk.trans hSsub))
  · refine hen.trans (Subset.trans ?_ (hl.trans hSsub))
    rintro _ ⟨⟨t, s⟩, ⟨-, hs1, hs2⟩, rfl⟩
    refine ⟨(t, -s), ⟨trivial, neg_pos.2 hs2, ?_⟩, ?_⟩
    · linarith [min_le_right ε ε']
    · rw [C.band_neg k l hkl hkl', neg_neg]

omit [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve of the capped surface missing the centres is carried to a curve of the region. -/
theorem exists_image_curve (δ : SimpleClosedCurve (𝓡 2) C.surface.carrier)
    (hδ : Disjoint δ.range (Set.range fun k => C.chart k 0)) :
    ∃ δ' : SimpleClosedCurve (𝓡 2) F, δ'.range = C.toRegion '' δ.range := by
  exact δ.exists_range_eq_image
    (fun y hy => C.isLocalDiffeomorphAt_toRegion y fun k hk => disjoint_left.1 hδ hy ⟨k, hk.symm⟩)
    (C.injOn_toRegion.mono (disjoint_left.1 hδ))

include C in
/-- **Maximality.** Every curve in a region off a pants decomposition separates it. -/
theorem not_isPreconnected_diff (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F)
    (δ' : SimpleClosedCurve (𝓡 2) F) (hδR : δ'.range ⊆ connectedComponentIn P.supportᶜ x) :
    ¬ IsPreconnected (connectedComponentIn P.supportᶜ x \ δ'.range) := by
  intro hpre
  set R := connectedComponentIn P.supportᶜ x
  obtain ⟨f, U, hf, hδU, hUδ, -⟩ := C.exists_edge hP δ' hδR
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have hRo : IsOpen R := P.isCompact_support.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨e, he, hcore, heR⟩ := δ'.exists_band_subset o hRo hδR
  obtain ⟨z, hz, hz0⟩ := hδU ⟨0, rfl⟩
  have hzU : δ' 0 ∈ closure (f '' U) :=
    hz0 ▸ hf.subset_closure_image (mem_image_of_mem f (frontier_subset_closure hz))
  obtain ⟨y, hyR, hyU⟩ := mem_closure_iff.1 hzU _ hRo (hδR ⟨0, rfl⟩)
  have hyδ : y ∉ δ'.range := fun h => disjoint_left.1 hf.disjoint_edge hyU (hδU h)
  have hsub : R \ δ'.range ⊆ f '' U := by
    rw [hf.image_eq_connectedComponentIn hyU]
    refine hpre.subset_connectedComponentIn ⟨hyR, hyδ⟩ fun w hw hwU => ?_
    exact (hUδ hwU).elim hw.2 fun h => connectedComponentIn_subset _ _ hw.1 h
  have hside : ∀ S : Set ℝ, (0 : ℝ) ∉ S → e '' (univ ×ˢ S) ⊆ f '' U := fun S hS w hw =>
    hsub ⟨heR (image_subset_range _ _ hw), he.image_prod_subset_compl hcore hS hw⟩
  refine hf.not_both_sides he ?_
    ⟨hside _ (self_notMem_Ioi (a := (0 : ℝ))), hside _ (self_notMem_Iio (a := (0 : ℝ)))⟩
  rw [← IsAnnularBand.range_core hcore]
  exact hδU

omit [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The capped surface of a region which every curve in it separates has no curve that does not
separate, so without one of the centres it is a plane. -/
theorem exists_plane_of_separates (hsep : ∀ δ : SimpleClosedCurve (𝓡 2) F,
      δ.range ⊆ connectedComponentIn P.supportᶜ x →
        ¬ IsPreconnected (connectedComponentIn P.supportᶜ x \ δ.range))
    (k : Fin C.numEnds) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → C.surface.carrier,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ ∧ Injective φ ∧ Set.range φ = {C.chart k 0}ᶜ := by
  have := C.connectedSpace
  rcases exists_plane_or_nonseparating_curve C.surface (C.chart k 0) with
    ⟨φ, hi, hl, hr⟩ | ⟨δ, hqδ, hδc⟩
  · exact ⟨φ, hl, hi, hr⟩
  exfalso
  let R := connectedComponentIn P.supportᶜ x
  set Z : Set C.surface.carrier := Set.range fun l => C.chart l 0
  -- move the centres off the curve
  have hinf : (δ.rangeᶜ).Infinite := by
    have hU : C.chart k ⁻¹' δ.rangeᶜ ∈ 𝓝 0 :=
      (δ.isCompact_range.isClosed.isOpen_compl.preimage
        (C.isLocalDiffeomorph_chart k).contMDiff.continuous).mem_nhds hqδ
    exact (infinite_of_mem_nhds _ hU).image (C.injective_chart k).injOn |>.mono
      (image_preimage_subset _ _)
  have hcinj : Injective fun l => C.chart l 0 := fun l l' h => by_contra fun hne =>
    disjoint_left.1 (C.disjoint_chart hne) ⟨0, rfl⟩ ⟨0, h.symm⟩
  obtain ⟨g, hg, -, hgP⟩ := exists_diffeomorph_apply_eq C.surface.orientation
    (P := fun l => C.chart l 0) (Q := fun l : Fin C.numEnds => (hinf.natEmbedding _ l.val).val)
    hcinj fun l l' h => Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext h))
  obtain ⟨g', hg', hl', hr'⟩ := hg.exists_inverse
  obtain ⟨ψ, hψ⟩ := hg'.exists_diffeomorph
  obtain ⟨δ₁, hδ₁⟩ := δ.exists_range_eq_image (f := g')
    (fun y _ => by rw [← hψ]; exact ψ.isLocalDiffeomorph y) hg'.bijective.injective.injOn
  have hZ : Disjoint δ₁.range Z := by
    refine disjoint_left.2 ?_
    rw [hδ₁]
    rintro _ ⟨y, hy, rfl⟩ ⟨l, hl⟩
    refine (hinf.natEmbedding _ l.val).2 ?_
    rw [← hgP l, show C.chart l 0 = g' y from hl, hr']
    exact hy
  have hconn : IsPreconnected δ₁.rangeᶜ := by
    rw [hδ₁, ← image_compl_eq hg'.bijective]
    exact hδc.image _ hg'.contMDiff.continuous.continuousOn
  obtain ⟨δ', hδ'⟩ := C.exists_image_curve δ₁ hZ
  have hsubZ : δ₁.range ⊆ Zᶜ := disjoint_left.1 hZ
  have hδR : δ'.range ⊆ R := hδ' ▸ (image_mono hsubZ).trans C.image_toRegion.le
  have hRδ : R \ δ'.range = C.toRegion '' (δ₁.rangeᶜ \ Z) := by
    rw [show R = C.toRegion '' Zᶜ from C.image_toRegion.symm, hδ',
      ← C.injOn_toRegion.image_sdiff_subset hsubZ]
    exact congrArg _ (Set.ext fun w => and_comm)
  have hpre : IsPreconnected (R \ δ'.range) := by
    rw [hRδ]
    refine (isPreconnected_diff_finite (E := EuclideanSpace ℝ (Fin 2))
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast one_lt_two)
      δ₁.isCompact_range.isClosed.isOpen_compl hconn (finite_range _)).image _ fun w hw => ?_
    exact (C.isLocalDiffeomorphAt_toRegion w fun l hl => hw.2 ⟨l, hl.symm⟩).contMDiffAt
      |>.continuousAt.continuousWithinAt
  exact hsep δ' hδR hpre

/-- The capped surface of a region off a pants decomposition without one of the centres is a
plane. -/
theorem exists_plane (hP : P.IsPantsDecomposition) (o : ManifoldOrientation (𝓡 2) F)
    (k : Fin C.numEnds) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → C.surface.carrier,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ ∧ Injective φ ∧ Set.range φ = {C.chart k 0}ᶜ :=
  C.exists_plane_of_separates (C.not_isPreconnected_diff hP o) k

end CappedRegion

end Canon

end
