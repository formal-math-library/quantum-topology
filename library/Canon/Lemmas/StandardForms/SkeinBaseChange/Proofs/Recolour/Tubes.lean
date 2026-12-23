/-
Coherent loose data in a chart have systems of tubes after an isotopy.
-/
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Squeeze
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Standardise

/-!
# Systems of tubes exist

Coherent loose data are first made standard in boxes at their coupons. Then charts along the
ribbons, composed with a squeeze towards their axes, are the tubes.

## Main results

* `StandardForms.SkeinBaseChange.StandardBoxes.nonempty_tubeSystem`: standard coherent data have a
  system of tubes.
* `StandardForms.SkeinBaseChange.exists_tubeSystem`: coherent loose data in a chart are isotopic
  to data with a system of tubes.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open RibbonDiagramB
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Shape C} {N : Set (ℝ × ℝ × ℝ)}

namespace StandardBoxes

variable (B : StandardBoxes S N)

/-- The end of a ribbon is at the place of its leg in the list of the base. -/
theorem exists_get_eq (b : Fin S.graph.ribbons × Bool) {c : Fin S.graph.coupons} {top : Bool}
    (hc : (B.leg b).coupon = c) (ht : (B.leg b).top = top) :
    ∃ i : Fin (S.graph.legs c top).length, (S.graph.legs c top).get i = b := by
  subst hc ht
  exact ⟨(B.leg b).idx, B.legEnd_leg b⟩

/-- A ribbon at a height in a collared box lies in it. -/
theorem strand_mem_image_box {b : Fin S.graph.ribbons × Bool} {s d : ℝ}
    (hs : s ∈ uIcc (level b.2) (B.last b)) (h : B.height b s ∈ Icc (-d) (1 + d)) :
    S.strand b.1 s ∈ B.box (B.leg b).coupon '' collaredCube d :=
  ⟨B.legPoint b (B.height b s),
    ⟨⟨show (0 : ℝ) ≤ 1 / 2 by norm_num, show (1 / 2 : ℝ) ≤ 1 by norm_num⟩,
      Ioo_subset_Icc_self (standardLeg_mem _ _ (legColumn_mem _ _)), h⟩,
    (B.strand_eq b s hs).symm⟩

/-- What the tubes along the ribbons of standard data must avoid over the middle heights: the
collared boxes and the other ribbons. -/
def avoidedPoints (r : Fin S.graph.ribbons) : Set (ℝ × ℝ × ℝ) :=
  (⋃ c, B.box c '' collaredCube (1 / 64)) ∪ ⋃ r' : {r' // r' ≠ r}, S.strand r'.1 '' Icc 0 1

/-- The avoided points form a closed set. -/
theorem isClosed_avoidedPoints (hS : S.IsLoose) (r : Fin S.graph.ribbons) :
    IsClosed (B.avoidedPoints r) :=
  (isClosed_iUnion_of_finite fun c =>
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
      (B.isBoxes.contDiff c).continuous).isClosed).union
    (isClosed_iUnion_of_finite fun r' =>
      (isCompact_Icc.image (hS.strand_contDiff r'.1).continuous).isClosed)

/-- A chart along a ribbon on its axis, in the vertical direction. -/
theorem IsTubeCharts.fderiv_axis (hS : S.IsLoose) {e : Fin S.graph.ribbons → Bool}
    {σ : Fin S.graph.ribbons → ℝ → ℝ} {Φ : Fin S.graph.ribbons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {U : Set (ℝ × ℝ × ℝ)} (h : B.IsTubeCharts e σ Φ U) (r : Fin S.graph.ribbons) {z : ℝ}
    (hz : z ∈ Icc (-(1 / 64) : ℝ) (65 / 64)) :
    fderiv ℝ (Φ r) (0, 0, z) (0, 0, 1) = deriv (σ r) z • deriv (S.strand r) (σ r z) := by
  have h1 : HasDerivAt (fun x => Φ r (0, 0, x)) (fderiv ℝ (Φ r) (0, 0, z) (0, 0, 1)) z :=
    ((h.contDiff r).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z (0 : ℝ)).prodMk ((hasDerivAt_const z (0 : ℝ)).prodMk (hasDerivAt_id z)))
  have h2 := ((hS.strand_contDiff r).differentiable (by simp) _).hasDerivAt.scomp z
    ((h.core r).contDiff.differentiable (by simp) z).hasDerivAt
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (show -(1 / 32) < z by linarith [hz.1])
    (show z < 131 / 128 by linarith [hz.2])] with x hx using h.axis r x (Ioo_subset_Icc_self hx)

include B in
/-- **Standard coherent data have systems of tubes.** -/
theorem nonempty_tubeSystem (hS : S.IsLoose) (hN : IsOpen N) (hSN : shapePoints S ⊆ N)
    (hc : IsCoherent S) : Nonempty (TubeSystem S N) := by
  obtain ⟨e, σ, Φ, U, hT⟩ := B.exists_tubeCharts hS hN hSN hc
  obtain ⟨prof, hprof, hprof', hprofe, hprofr⟩ := exists_boundedProfile (m := (1 : ℝ)) (k := 0)
    (a := 1 / 4) (b := 3 / 4) (δ := 1 / 8) one_pos (by norm_num) (by norm_num)
  have hprofI : ∀ t, prof t ∈ Ioo (1 / 8 : ℝ) (7 / 8) := fun t =>
    ⟨by linarith [(hprofr t).1], by linarith [(hprofr t).2]⟩
  have hprofid : ∀ y ∈ Icc (1 / 4 : ℝ) (3 / 4), prof y = y := fun y hy => by
    rw [hprofe y hy]; ring
  -- where the tubes may lie over the middle heights
  set V : Set (ℝ × ℝ × ℝ) := U ∩ ⋂ r, Φ r ⁻¹' (B.avoidedPoints r)ᶜ with hV
  have hVo : IsOpen V := hT.isOpen.inter (isOpen_iInter_of_finite fun r =>
    (B.isClosed_avoidedPoints hS r).isOpen_compl.preimage (hT.contDiff r).continuous)
  have hV0 : (fun z => ((0 : ℝ), (0 : ℝ), z)) '' Icc (9 / 32) (23 / 32) ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hT.subset (.inr ⟨z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, rfl⟩),
      mem_iInter.2 fun r => ?_⟩
    show Φ r (0, 0, z) ∉ B.avoidedPoints r
    rw [hT.axis r z ⟨by linarith [hz.1], by linarith [hz.2]⟩]
    rintro (hbox | hother)
    · obtain ⟨c, p, hp, he⟩ := mem_iUnion.1 hbox
      have hp1 : p ∈ collaredCube 1 :=
        ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
      rcases (hT.core r).middle z hz c p hp1 he.symm with h | h
      · linarith [hp.2.2.2]
      · linarith [hp.2.2.1]
    · obtain ⟨⟨r', hr'⟩, s, hs, he⟩ := mem_iUnion.1 hother
      exact hr' (hS.strand_injective _ _ s hs _ (Ioo_subset_Icc_self ((hT.core r).mem z)) he).1
  obtain ⟨Q, hQ⟩ := exists_squeeze hT.isOpen hVo hT.subset hV0 inter_subset_left hprof hprof'
    hprofI (hprofid _ ⟨by norm_num, by norm_num⟩)
  set tube : Fin S.graph.ribbons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun r p => Φ r (Q p) with htube
  have hinj : ∀ r r' p p', tube r p = tube r' p' → r = r' ∧ p = p' := fun r r' p p' h => by
    obtain ⟨h1, h2⟩ := hT.injective r r' _ (hQ.mem p) _ (hQ.mem p') h
    exact ⟨h1, hQ.injective h2⟩
  have hdisj : ∀ A : Set (ℝ × ℝ × ℝ), Pairwise fun r r' => Disjoint (tube r '' A) (tube r' '' A) :=
    fun A r r' hne => disjoint_left.2 <| by
      rintro _ ⟨p, -, rfl⟩ ⟨p', -, h⟩
      exact hne (hinj r' r p' p h).1.symm
  have hsub1 : collaredCube (1 / 64) ⊆ collaredCube 1 := fun p hp =>
    ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  -- a tube near its two faces
  have hlane : ∀ r, ∀ p ∈ collaredCube (1 / 64),
      (p.2.2 ≤ 9 / 32 → tube r p = B.laneMap (r, e r) (Q p) ∧
        Q p ∈ laneDomain (B.leg (r, e r)).top) ∧
      (23 / 32 ≤ p.2.2 → tube r p = B.laneMap (r, !e r) (Q p) ∧
        Q p ∈ laneDomain (B.leg (r, !e r)).top) := fun r p hp => by
    obtain ⟨h1, h2, h3⟩ := hQ.thick p hp
    refine ⟨fun hz => ⟨hT.lower r _ (by rw [h3]; linarith), ?_⟩,
      fun hz => ⟨hT.upper r _ (by rw [h3]; linarith), ?_⟩⟩
    · rw [hT.top]
      exact (mem_laneDomain_of_mem_thick h1 h2).1
        ⟨by rw [h3]; linarith [hp.2.2.1], by rw [h3]; linarith⟩
    · rw [hT.bottom]
      exact (mem_laneDomain_of_mem_thick h1 h2).2
        ⟨by rw [h3]; linarith, by rw [h3]; linarith [hp.2.2.2]⟩
  -- the box at the coupon of a lane
  have hcoupon : ∀ b q c p', B.laneMap b q = B.box c p' → (B.leg b).coupon = c ∧
      laneHeight (B.leg b).top q.2.2 = p'.2.2 := fun b q c p' h => by
    have hbc : (B.leg b).coupon = c := by
      by_contra hne
      exact disjoint_left.1 (B.disjoint_range hne) (show B.laneMap b q ∈ _ from mem_range_self _)
        (by rw [h]; exact mem_range_self _)
    subst hbc
    exact ⟨rfl, congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (B.injective _ h)⟩
  have hmeet : ∀ r c, ∀ p ∈ collaredCube (1 / 64), ∀ p' ∈ collaredCube (1 / 64),
      tube r p = B.box c p' →
      (p.2.2 ≤ 17 / 64 ∧ (B.leg (r, e r)).coupon = c ∧ p'.2.2 = p.2.2 + 3 / 4) ∨
      (47 / 64 ≤ p.2.2 ∧ (B.leg (r, !e r)).coupon = c ∧ p'.2.2 = p.2.2 - 3 / 4) := by
    intro r c p hp p' hp' heq
    obtain ⟨-, -, h3⟩ := hQ.thick p hp
    rcases le_or_gt p.2.2 (9 / 32) with hz | hz
    · rw [((hlane r p hp).1 hz).1] at heq
      obtain ⟨hc', hh⟩ := hcoupon _ _ _ _ heq
      simp only [hT.top, laneHeight, outward, h3, if_true, one_mul] at hh
      exact .inl ⟨by linarith [hp'.2.2.2], hc', hh.symm⟩
    · rcases le_or_gt (23 / 32) p.2.2 with hz' | hz'
      · rw [((hlane r p hp).2 hz').1] at heq
        obtain ⟨hc', hh⟩ := hcoupon _ _ _ _ heq
        simp only [hT.bottom, laneHeight, outward, h3, Bool.false_eq_true, if_false] at hh
        exact .inr ⟨by linarith [hp'.2.2.1], hc', by linarith⟩
      · exact absurd (show tube r p ∈ B.avoidedPoints r from
          .inl (mem_iUnion.2 ⟨c, p', hp', heq.symm⟩))
          (mem_iInter.1 (hQ.middle p hp ⟨hz.le, hz'.le⟩).2 r)
  -- a ribbon in a tube runs along its axis
  have hpoint : ∀ r, ∀ p ∈ collaredCube (1 / 64), ∀ r', ∀ s ∈ Icc (0 : ℝ) 1,
      tube r p = S.strand r' s → r' = r ∧ p = (1 / 2, 1 / 2, p.2.2) ∧ s = σ r p.2.2 := by
    intro r p hp r' s hs heq
    obtain ⟨-, -, h3⟩ := hQ.thick p hp
    have haxis := (hQ.axis p.2.2 ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩).1
    have hp0 : (Q p).1 = 0 → (Q p).2.1 = 0 → p = (1 / 2, 1 / 2, p.2.2) := fun h1 h2 =>
      hQ.injective (by rw [haxis]; exact Prod.ext h1 (Prod.ext h2 h3))
    rcases le_or_gt p.2.2 (9 / 32) with hz | hz
    · obtain ⟨hl, hdom⟩ := (hlane r p hp).1 hz
      rw [hl] at heq
      obtain ⟨hr, h1, h2, hseg, hh⟩ := B.eq_of_laneMap_eq_strand hs hdom heq
      obtain ⟨hm, hσ⟩ := (hT.core r).lower p.2.2 ⟨by linarith [hp.2.2.1], by linarith⟩
      refine ⟨hr, hp0 h1 h2, (B.strictMonoOn_height (r, e r)).injOn hseg hm ?_⟩
      simp [hh, hσ, hT.top, laneHeight, outward, h3]
    · rcases le_or_gt (23 / 32) p.2.2 with hz' | hz'
      · obtain ⟨hl, hdom⟩ := (hlane r p hp).2 hz'
        rw [hl] at heq
        obtain ⟨hr, h1, h2, hseg, hh⟩ := B.eq_of_laneMap_eq_strand hs hdom heq
        obtain ⟨hm, hσ⟩ := (hT.core r).upper p.2.2 ⟨by linarith, by linarith [hp.2.2.2]⟩
        refine ⟨hr, hp0 h1 h2, (B.strictMonoOn_height (r, !e r)).injOn hseg hm ?_⟩
        simp [hh, hσ, hT.bottom, laneHeight, outward, h3, sub_eq_add_neg]
      · have hav : tube r p ∉ B.avoidedPoints r :=
          mem_iInter.1 (hQ.middle p hp ⟨hz.le, hz'.le⟩).2 r
        have hbox : ∀ b : Fin S.graph.ribbons × Bool, b.1 = r' →
            s ∈ uIcc (level b.2) (B.last b) →
            B.height b s ∈ Icc (-(1 / 64) : ℝ) (1 + 1 / 64) → False := fun b hb hsb hh => by
          refine hav (.inl (mem_iUnion.2 ⟨(B.leg b).coupon, ?_⟩))
          rw [heq, ← hb]
          exact B.strand_mem_image_box hsb hh
        obtain rfl : r' = r := by
          by_contra hne
          exact hav (.inr (mem_iUnion.2 ⟨⟨r', hne⟩, s, hs, heq.symm⟩))
        have hlo := B.height_mem (b := (r', e r')) (s := s)
        have hhi := B.height_mem (b := (r', !e r')) (s := s)
        simp only [hT.top, hT.bottom, legStart, outward, if_true, Bool.false_eq_true, if_false,
          one_mul, mem_Icc] at hlo hhi
        rcases (hT.core r').covered s hs with ⟨z, hzI, rfl⟩ | ⟨hsb, hh⟩ | ⟨hsb, hh⟩
        · rcases lt_or_ge z (-(1 / 64)) with h | h
          · obtain ⟨hm, hσ⟩ := (hT.core r').lower z ⟨hzI.1, by linarith⟩
            exact (hbox (r', e r') rfl hm
              ⟨by rw [hσ]; linarith [hzI.1], by rw [hσ]; linarith⟩).elim
          rcases lt_or_ge (65 / 64) z with h' | h'
          · obtain ⟨hm, hσ⟩ := (hT.core r').upper z ⟨by linarith, hzI.2⟩
            exact (hbox (r', !e r') rfl hm
              ⟨by rw [hσ]; linarith, by rw [hσ]; linarith [hzI.2]⟩).elim
          have hax : Φ r' (0, 0, z) = S.strand r' (σ r' z) :=
            hT.axis r' z ⟨by linarith, by linarith⟩
          obtain ⟨-, hQp⟩ := hT.injective r' r' _ (hQ.mem p) _
            (hT.subset (.inr ⟨z, ⟨h, h'⟩, rfl⟩)) (heq.trans hax.symm)
          obtain rfl : p.2.2 = z := by rw [← h3, hQp]
          exact ⟨rfl, hp0 (by rw [hQp]) (by rw [hQp]), rfl⟩
        · exact (hbox (r', e r') rfl hsb
            ⟨by linarith [(hlo hsb).1], by linarith⟩).elim
        · exact (hbox (r', !e r') rfl hsb
            ⟨by linarith, by linarith [(hhi hsb).1]⟩).elim
  refine ⟨{
    box := B.box
    tube := tube
    collar := 1 / 64
    prof := prof
    collar_pos := by norm_num
    collar_le := le_rfl
    prof_strictMono := strictMono_of_deriv_pos hprof'
    prof_contDiff := hprof
    prof_eq := hprofid
    prof_mem := fun y _ => ⟨by linarith [(hprofI y).1], by linarith [(hprofI y).2]⟩
    isBoxes_box := B.isBoxes
    isBoxes_tube :=
      { contDiff := fun r => (hT.contDiff r).comp hQ.contDiff
        det_pos := fun r p => by
          have h : fderiv ℝ (tube r) p = (fderiv ℝ (Φ r) (Q p)).comp (fderiv ℝ Q p) :=
            fderiv_comp p ((hT.contDiff r).differentiable (by simp) _)
              (hQ.contDiff.differentiable (by simp) _)
          rw [h]
          exact hQ.det_pos (hT.det_pos r _ (hQ.mem p)) p
        injOn := fun r p _ p' _ h => (hinj r r p p' h).2
        disjoint := fun r r' h => hdisj _ h }
    injOn_box := fun c => (B.injective c).injOn
    injOn_tube := fun r p _ p' _ h => (hinj r r p p' h).2
    disjoint_box := fun c c' h =>
      (B.disjoint_range h).mono (image_subset_range _ _) (image_subset_range _ _)
    disjoint_tube := hdisj _
    range_box := B.range_subset
    range_tube := fun r => by
      rintro _ ⟨p, rfl⟩
      exact hT.mapsTo r (hQ.mem p)
    plaque_eq := B.plaque_eq
    points_box := fun c => B.points_eq hS c (by norm_num)
    straight := ?straight
    lower := ?lower
    upper := ?upper
    meet := ?meet
    cover := ?cover }⟩
  case lower =>
    intro c i p hp hz
    have hℓ := B.leg_legEnd ⟨c, true, i⟩
    generalize hb : (S.graph.legs c true).get i = b
    change B.leg ((S.graph.legs c true).get i) = _ at hℓ
    rw [hb] at hℓ
    have hbe : b = (b.1, e b.1) := by
      refine Prod.ext rfl ((Bool.eq_or_eq_not b.2 (e b.1)).resolve_right fun h => ?_)
      have := hT.bottom b.1
      rw [← h, Prod.mk.eta, hℓ] at this
      simp at this
    show tube b.1 p = _
    rw [((hlane b.1 p hp).1 (by linarith)).1, ← hbe,
      hQ.ends p hp (.inl (by linarith)), B.laneMap_eq_stripMap, hℓ]
    simp [outward]
  case upper =>
    intro c i p hp hz
    have hℓ := B.leg_legEnd ⟨c, false, i⟩
    generalize hb : (S.graph.legs c false).get i = b
    change B.leg ((S.graph.legs c false).get i) = _ at hℓ
    rw [hb] at hℓ
    have hbe : b = (b.1, !e b.1) := by
      refine Prod.ext rfl ((Bool.eq_or_eq_not b.2 (e b.1)).resolve_left fun h => ?_)
      have := hT.top b.1
      rw [← h, Prod.mk.eta, hℓ] at this
      simp at this
    show tube b.1 p = _
    rw [((hlane b.1 p hp).2 (by linarith)).1, ← hbe,
      hQ.ends p hp (.inr (by linarith)), B.laneMap_eq_stripMap, hℓ]
    simp [outward]
  case meet =>
    intro r c p hp p' hp' heq
    rcases hmeet r c p hp p' hp' heq with ⟨hz, hc', -⟩ | ⟨hz, hc', -⟩
    · obtain ⟨i, hi⟩ := B.exists_get_eq (r, e r) hc' (hT.top r)
      exact .inl ⟨_, i, hi, by linarith⟩
    · obtain ⟨i, hi⟩ := B.exists_get_eq (r, !e r) hc' (hT.bottom r)
      exact .inr ⟨_, i, hi, by linarith⟩
  case cover =>
    rintro _ ⟨r, s, hs, a, -, β, -, k, rfl⟩
    have hIcc : ∀ b : Fin S.graph.ribbons × Bool, b.1 = r → s ∈ uIcc (level b.2) (B.last b) →
        B.height b s ∈ Icc (0 : ℝ) 1 → ∃ c, S.strand r s ∈ B.box c '' Icc 0 1 := by
      intro b hb hsb hh
      obtain ⟨q, hq, he⟩ := B.strand_mem_image_box hsb (d := 0) (by simpa using hh)
      refine ⟨_, q, mem_Icc_space_iff.2 ⟨hq.1, hq.2.1, ?_⟩, hb ▸ he⟩
      simpa using hq.2.2
    have hlo := B.height_mem (b := (r, e r)) (s := s)
    have hhi := B.height_mem (b := (r, !e r)) (s := s)
    simp only [hT.top, hT.bottom, legStart, outward, if_true, Bool.false_eq_true, if_false,
      one_mul, mem_Icc] at hlo hhi
    rcases (hT.core r).covered s hs with ⟨z, hz, rfl⟩ | ⟨hsb, hh⟩ | ⟨hsb, hh⟩
    · rcases lt_or_ge z 0 with h | h
      · obtain ⟨hm, hσ⟩ := (hT.core r).lower z ⟨hz.1, by linarith⟩
        exact .inl (hIcc (r, e r) rfl hm ⟨by rw [hσ]; linarith [hz.1], by rw [hσ]; linarith⟩)
      rcases lt_or_ge 1 z with h' | h'
      · obtain ⟨hm, hσ⟩ := (hT.core r).upper z ⟨by linarith, hz.2⟩
        exact .inl (hIcc (r, !e r) rfl hm ⟨by rw [hσ]; linarith, by rw [hσ]; linarith [hz.2]⟩)
      refine .inr ⟨r, (1 / 2, 1 / 2, z), mem_Icc_space_iff.2
        ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, h, h'⟩, ?_⟩
      show Φ r (Q (1 / 2, 1 / 2, z)) = _
      rw [(hQ.axis z ⟨by linarith, by linarith⟩).1, hT.axis r z ⟨by linarith, by linarith⟩]
    · exact .inl (hIcc (r, e r) rfl hsb ⟨by linarith [(hlo hsb).1], by linarith⟩)
    · exact .inl (hIcc (r, !e r) rfl hsb ⟨by linarith, by linarith [(hhi hsb).1]⟩)
  case straight =>
    intro r e' c hmem
    obtain ⟨i, hi⟩ := List.get_of_mem hmem
    have hℓ := B.leg_legEnd ⟨c, true, i⟩
    change B.leg ((S.graph.legs c true).get i) = _ at hℓ
    rw [hi] at hℓ
    obtain rfl : e' = e r := by
      refine (Bool.eq_or_eq_not e' (e r)).resolve_right fun h => ?_
      have := hT.bottom r
      rw [← h, hℓ] at this
      simp at this
    refine ⟨?_, ?_⟩
    · rintro _ ⟨c', rfl⟩ q ⟨p, hp, he⟩
      change tube r p = S.plaque c' q.1 at he
      rw [B.plaque_eq c' q.1 q.2] at he
      have hq := q.2.2
      rw [standardSquare_eq] at he
      rcases hmeet r c' p hp _ ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [q.2.1.1],
        by linarith [q.2.1.2]⟩, by linarith [hq.1], by linarith [hq.2]⟩ he with
        ⟨hz, -, hh⟩ | ⟨hz, -, hh⟩
      · simp only at hh
        linarith [hq.2, hp.2.2.1]
      · simp only at hh
        linarith [hq.1, hp.2.2.2]
    -- the derivatives of the tube on its axis
    have hder : ∀ t ∈ Icc (-(1 / 64) : ℝ) (65 / 64),
        tube r (1 / 2, 1 / 2, t) = S.strand r (σ r t) ∧
        fderiv ℝ (tube r) (1 / 2, 1 / 2, t) (0, 0, 1) =
          deriv (σ r) t • deriv (S.strand r) (σ r t) ∧
        ∃ l > (0 : ℝ), fderiv ℝ (tube r) (1 / 2, 1 / 2, t) (1, 0, 0) =
          l • S.framing r (σ r t) := by
      intro t ht
      obtain ⟨hQ0, hQz, l, hl, hQx⟩ := hQ.axis t ht
      have h : fderiv ℝ (tube r) (1 / 2, 1 / 2, t) =
          (fderiv ℝ (Φ r) (0, 0, t)).comp (fderiv ℝ Q (1 / 2, 1 / 2, t)) := by
        rw [← hQ0]
        exact fderiv_comp _ ((hT.contDiff r).differentiable (by simp) _)
          (hQ.contDiff.differentiable (by simp) _)
      have ht' : t ∈ Icc (-(1 / 32) : ℝ) (131 / 128) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨?_, ?_, l, hl, ?_⟩
      · show Φ r (Q _) = _
        rw [hQ0, hT.axis r t ht']
      · rw [h, ContinuousLinearMap.comp_apply, hQz, hT.fderiv_axis B hS r ht]
      · rw [h, ContinuousLinearMap.comp_apply, hQx,
          show ((l, 0, 0) : ℝ × ℝ × ℝ) = l • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp, map_smul,
          hT.fderiv_fst r t ht']
    have hdir : outward (S.graph.upward (r, e r) false) =
        outward (S.graph.dir r) * -outward (e r) := by
      have := outward_dir_mul S.graph (r, e r) true
      simp only [outward, if_true, mul_one, Bool.not_true] at this ⊢
      exact this.symm
    have hee : outward (e r) * outward (e r) = 1 := by cases e r <;> simp [outward]
    ext z
    constructor
    · rintro ⟨⟨r', s, hs, a, ha, β, hβ, k, rfl⟩, p, hp, hpz⟩
      obtain ⟨rfl, hpeq, rfl⟩ := hpoint r p hp r' s hs hpz
      set t := p.2.2 with ht
      have htI : t ∈ Icc (-(1 / 64) : ℝ) (65 / 64) :=
        ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
      obtain ⟨h0, hz, l, hl, hx⟩ := hder t htI
      have hm : 0 < -outward (e r') * deriv (σ r') t :=
        (hT.core r').deriv_pos t ⟨by linarith [htI.1], by linarith [htI.2]⟩
      have hm0 : deriv (σ r') t ≠ 0 := fun h => by rw [h, mul_zero] at hm; exact lt_irrefl _ hm
      refine ⟨((1 / 2, 1 / 2, t), (0, 0, a / (-outward (e r') * deriv (σ r') t) *
        outward (S.graph.upward (r', e r') false)), (β / l, 0, k / deriv (σ r') t),
        S.colouring.ribbon r'), ⟨⟨_, rfl, a / (-outward (e r') * deriv (σ r') t), div_pos ha hm,
          β / l, div_pos hβ hl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩, hpeq ▸ hp⟩, ?_⟩
      · rfl
      · simp
      · simp
      refine Prod.ext h0 (Prod.ext ?_ (Prod.ext ?_ rfl))
      · show fderiv ℝ (tube r') _ (0, 0, _) = _
        rw [show ((0, 0, a / (-outward (e r') * deriv (σ r') t) *
            outward (S.graph.upward (r', e r') false)) : ℝ × ℝ × ℝ) =
          (a / (-outward (e r') * deriv (σ r') t) *
            outward (S.graph.upward (r', e r') false)) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
          map_smul, hz, smul_smul, hdir]
        congr 1
        have hoe : outward (e r') ≠ 0 := fun h => by simp [h] at hee
        field_simp
      · show fderiv ℝ (tube r') _ (β / l, 0, k / deriv (σ r') t) = _
        rw [show ((β / l, 0, k / deriv (σ r') t) : ℝ × ℝ × ℝ) =
          (β / l) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (k / deriv (σ r') t) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
          map_add, map_smul, map_smul, hx, hz, smul_smul, smul_smul,
          div_mul_cancel₀ β hl.ne', div_mul_cancel₀ k hm0]
    · rintro ⟨⟨⟨p1, p2, t⟩, ⟨v1, v2, v3⟩, ⟨n1, n2, n3⟩, col⟩,
        ⟨⟨_, rfl, x, hx0, y, hy0, e1, e2, e3, e4, e5, e6, e7, e8⟩, hp⟩, rfl⟩
      simp only [legLetter, Bool.not_true, mul_one, mul_zero] at e1 e2 e3 e4 e5 e6 e7 e8 hp
      subst e1 e2 e3 e4 e5 e7 e8
      subst n1
      have htI : t ∈ Icc (-(1 / 64) : ℝ) (65 / 64) :=
        ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
      obtain ⟨h0, hz, l, hl, hx⟩ := hder t htI
      have hm : 0 < -outward (e r) * deriv (σ r) t :=
        (hT.core r).deriv_pos t ⟨by linarith [htI.1], by linarith [htI.2]⟩
      refine ⟨⟨r, σ r t, Ioo_subset_Icc_self ((hT.core r).mem t),
        x * (-outward (e r) * deriv (σ r) t), mul_pos hx0 hm, y * l, mul_pos hy0 hl,
        n3 * deriv (σ r) t, Prod.ext h0 (Prod.ext ?_ (Prod.ext ?_ rfl))⟩, _, hp, rfl⟩
      · show fderiv ℝ (tube r) _ (0, 0, _) = _
        rw [show ((0, 0, x * outward (S.graph.upward (r, e r) false)) : ℝ × ℝ × ℝ) =
          (x * outward (S.graph.upward (r, e r) false)) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
          map_smul, hz, smul_smul, hdir]
        congr 1
        ring
      · show fderiv ℝ (tube r) _ (y, 0, n3) = _
        rw [show ((y, 0, n3) : ℝ × ℝ × ℝ) = y • ((1 : ℝ), (0 : ℝ), (0 : ℝ))
          + n3 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
          map_add, map_smul, map_smul, hx, hz, smul_smul, smul_smul]

end StandardBoxes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {o : Manifold.Orientation I X} {psi : ℝ × ℝ × ℝ → X}

/-- **Systems of tubes exist.** Coherent loose data in a chart are isotopic to loose data in the
chart, with the same graph and colouring, that have a system of tubes. -/
theorem exists_tubeSystem (hpsi : IsSpaceChart o psi N) {S : Shape C} (hS : S.IsLoose)
    (hN : shapePoints S ⊆ N) (hc : IsCoherent S) :
    ∃ g nu kap,
      Shape.IsLoose (⟨S.graph, S.colouring, g, nu, kap⟩ : Shape C) ∧
      shapePoints (⟨S.graph, S.colouring, g, nu, kap⟩ : Shape C) ⊆ N ∧
      Nonempty (TubeSystem (⟨S.graph, S.colouring, g, nu, kap⟩ : Shape C) N) ∧
      ∀ T T' : InManifold C o, T.figure = Figure.image I psi (shapeFigure S) →
        T'.figure = Figure.image I psi
          (shapeFigure (⟨S.graph, S.colouring, g, nu, kap⟩ : Shape C)) →
        IsLooseIsotopic univ T T' := by
  obtain ⟨g, ν, hS', hN', ⟨B⟩, hiso⟩ := exists_standardised hpsi hS hN hc
  exact ⟨g, ν, S.plaque, hS', hN', B.nonempty_tubeSystem hS' hpsi.isOpen hN' hc, hiso⟩

end StandardForms.SkeinBaseChange

end
