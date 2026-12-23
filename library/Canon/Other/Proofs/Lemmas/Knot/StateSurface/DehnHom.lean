import Canon.Other.Proofs.Lemmas.Knot.StateSurface.FaceLabel
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.LabelHom

/-!
# Dehn labellings as homomorphisms of the fundamental group

The complement of a link in general position is covered by the points with no strand over them,
the points with no strand under them and, at each crossing, the points over a small square that
are between the two strands. Labels of the faces that obey Dehn's relation at every crossing give
a homomorphism of the fundamental group: a path that dives under the link from one face to
another is sent to the quotient of their labels, and a path that crosses under the upper strand
above the lower one to the quotient of the labels at the two sides.

## Main results

* `Canon.LinkDiagram.Visits.exists_dehnHom`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

namespace Link

variable (L : Link)

/-- The points of the complement with no strand under them. -/
def lowerRegion : Set ↥L.complement :=
  {q | ∀ i t, L.shadow i t = groundPoint q.1 → q.1 2 < L.curve i t 2}

/-- The points with no strand under them form an open set. -/
lemma isOpen_lowerRegion : IsOpen L.lowerRegion := by
  have hover : ∀ (q : EuclideanSpace ℝ (Fin 3)) i t, L.mirror.Overlies i t (zReflection q) ↔
      L.shadow i t = groundPoint q ∧ L.curve i t 2 ≤ q 2 := fun q i t => by
    simp [Overlies, mirror, shadow, groundPoint, zReflection]
  refine isOpen_iff_eventually.2 fun q hq => ?_
  have hz : Continuous zReflection := by
    obtain ⟨f, hf⟩ := zReflection_eq_linear
    exact hf ▸ f.continuous
  have h := L.mirror.eventually_overlies (q := zReflection q.1) (U := fun _ => ∅)
    (fun _ => isOpen_empty) (fun _ _ _ h => h) fun i t h => by
      obtain ⟨h1, h2⟩ := (hover q.1 i t).1 h
      exact absurd h2 (hq i t h1).not_ge
  filter_upwards [((hz.comp continuous_subtype_val).tendsto q).eventually h] with r hr i t h1
  exact lt_of_not_ge fun h2 => hr i t ((hover r.1 i t).2 ⟨h1, h2⟩)

/-- A point seen both from above and from below lies off the shadow. -/
lemma shadow_ne_of_mem_regions {q : ↥L.complement} (hu : q ∈ L.upperRegion)
    (hl : q ∈ L.lowerRegion) (i : Fin L.numComponents) (t : ℝ) :
    L.shadow i t ≠ groundPoint q.1 := fun h => hu i t ⟨h, (hl i t h).le⟩

end Link

namespace LinkDiagram.Visits

variable {D : LinkDiagram} {L : Link} (V : D.Visits L) {G : Type*}

/-- A chart of the plane at a crossing by the coordinates of the two strands, over which the
shadow runs in the two axes only. -/
structure CrossChart (c : Fin D.numCrossings) where
  /-- The chart, from coordinates to the plane. -/
  chart : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)
  coe_chart : ⇑chart = (V.crossFrame c).map
  center_mem : (V.time (c, true), V.time (c, false)) ∈ chart.source
  shadow_eq : ∀ x ∈ chart.source, ∀ j u, L.shadow j u = chart x →
    (x.2 = V.time (c, false) ∧ j = V.comp (c, true) ∧ ∃ k : ℤ, u = x.1 + k) ∨
      (x.1 = V.time (c, true) ∧ j = V.comp (c, false) ∧ ∃ k : ℤ, u = x.2 + k)

namespace CrossChart

variable {V} {c : Fin D.numCrossings} (K : V.CrossChart c)

/-- The coordinates of the point below a point of the complement. -/
def coord (q : ↥L.complement) : ℝ × ℝ := K.chart.symm (groundPoint q.1)

/-- The points over the chart that are strictly between the two strands. -/
def between : Set ↥L.complement :=
  {q | groundPoint q.1 ∈ K.chart.target ∧
    L.curve (V.comp (c, false)) (K.coord q).2 2 < q.1 2 ∧
    q.1 2 < L.curve (V.comp (c, true)) (K.coord q).1 2}

/-- The coordinates are continuous between the strands. -/
lemma continuousOn_coord :
    ContinuousOn K.coord {q : ↥L.complement | groundPoint q.1 ∈ K.chart.target} :=
  K.chart.continuousOn_symm.comp
    (continuous_groundPoint.comp continuous_subtype_val).continuousOn fun _ h => h

/-- The points between the strands form an open set. -/
lemma isOpen_between : IsOpen K.between := by
  refine isOpen_iff_eventually.2 fun q ⟨hq, h1, h2⟩ => ?_
  have ho : IsOpen {q : ↥L.complement | groundPoint q.1 ∈ K.chart.target} :=
    K.chart.open_target.preimage (continuous_groundPoint.comp continuous_subtype_val)
  have hc := K.continuousOn_coord.continuousAt (ho.mem_nhds hq)
  have hz : Continuous fun r : ↥L.complement => r.1 2 := by fun_prop
  have hh : ∀ j, Continuous fun a => L.curve j a 2 := fun j => by
    have := (L.smooth j).continuous
    fun_prop
  filter_upwards [ho.mem_nhds hq,
    ((hh _).continuousAt.comp (continuous_snd.continuousAt.comp hc)).eventually_lt
      hz.continuousAt h1,
    hz.continuousAt.eventually_lt
      ((hh _).continuousAt.comp (continuous_fst.continuousAt.comp hc)) h2] with r hr1 hr2 hr3
  exact ⟨hr1, hr2, hr3⟩

/-- Between the strands, the points seen from above are those off the first axis. -/
lemma mem_upperRegion_iff {q : ↥L.complement} (hq : q ∈ K.between) :
    q ∈ L.upperRegion ↔ (K.coord q).2 ≠ V.time (c, false) := by
  obtain ⟨hg, hlo, hhi⟩ := hq
  have hmem := K.chart.map_target hg
  have heq : K.chart (K.coord q) = groundPoint q.1 := K.chart.right_inv hg
  refine ⟨fun h h0 => h (V.comp (c, true)) (K.coord q).1 ⟨?_, hhi.le⟩, fun h i t ht => ?_⟩
  · rw [← heq, K.coe_chart, ← (Prod.ext rfl h0.symm :
      ((K.coord q).1, V.time (c, false)) = K.coord q)]
    exact ((V.crossFrame c).map_fst_axis _).symm
  · rcases K.shadow_eq _ hmem i t (ht.1.trans heq.symm) with h' | ⟨-, rfl, k, rfl⟩
    · exact h h'.1
    · refine absurd ht.2 (not_le.2 ?_)
      rw [L.curve_add_int]
      exact hlo

/-- Between the strands, the points seen from below are those off the second axis. -/
lemma mem_lowerRegion_iff {q : ↥L.complement} (hq : q ∈ K.between) :
    q ∈ L.lowerRegion ↔ (K.coord q).1 ≠ V.time (c, true) := by
  obtain ⟨hg, hlo, hhi⟩ := hq
  have hmem := K.chart.map_target hg
  have heq : K.chart (K.coord q) = groundPoint q.1 := K.chart.right_inv hg
  refine ⟨fun h h0 => lt_asymm hlo (h (V.comp (c, false)) (K.coord q).2 ?_), fun h i t ht => ?_⟩
  · rw [← heq, K.coe_chart, ← (Prod.ext h0.symm rfl :
      (V.time (c, true), (K.coord q).2) = K.coord q)]
    exact ((V.crossFrame c).map_snd_axis _).symm
  · rcases K.shadow_eq _ hmem i t (ht.trans heq.symm) with ⟨-, rfl, k, rfl⟩ | h'
    · rw [L.curve_add_int]
      exact hhi
    · exact absurd h'.1 h

/-- The label of a point between the strands: it depends on the side of the upper strand. -/
def bridgeLabel [Group G] (R : Fin D.numCrossings × Fin 4 → G) (q : ↥L.complement) : G :=
  if 0 < (K.coord q).2 - V.time (c, false) then R (c, 2) * (R (c, 1))⁻¹ else 1

end CrossChart

variable [Group G]

/-- Face labels that obey Dehn's relation at each crossing give a homomorphism of the fundamental
group with the given values on the loops that dive below the link and on those that pass between
the strands of a crossing. -/
theorem exists_dehnHom {R : Fin D.numCrossings × Fin 4 → G} {φ : ℝ × ℝ → G}
    (hφ : V.IsFaceLabel R φ)
    (hdehn : ∀ c, R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹)
    (K : ∀ c, V.CrossChart c)
    (hdisj : Pairwise (Function.onFun Disjoint fun c => (K c).chart.target))
    (hquart : ∀ c, ∀ x ∈ (K c).chart.source, x.1 ≠ V.time (c, true) → x.2 ≠ V.time (c, false) →
      φ ((K c).chart x) = R (c, quarterSlot
        (decide (0 < D.realSign c * (x.1 - V.time (c, true))))
        (decide (0 < x.2 - V.time (c, false)))))
    {x₀ : ↥L.complement} (hx₀ : x₀ ∈ L.upperRegion) :
    ∃ ψ : FundamentalGroup ↥L.complement x₀ →* G,
      (∀ a b γ, IsEdgeLoop L.upperRegion L.lowerRegion a b γ →
        ψ γ = φ (groundPoint b.1) * (φ (groundPoint a.1))⁻¹) ∧
      ∀ c a b γ, IsEdgeLoop L.upperRegion (K c).between a b γ →
        ψ γ = (K c).bridgeLabel R b * ((K c).bridgeLabel R a)⁻¹ := by
  have : LocallyPathConnectedSpace ↥L.complement :=
    L.isCompact_image.isClosed.isOpen_compl.locallyPathConnectedSpace
  let N : Option (Option (Fin D.numCrossings)) → Set ↥L.complement := fun k => match k with
    | none => L.upperRegion
    | some none => L.lowerRegion
    | some (some c) => (K c).between
  let f : Option (Option (Fin D.numCrossings)) → ↥L.complement → G := fun k => match k with
    | none => fun _ => 1
    | some none => fun r => φ (groundPoint r.1)
    | some (some c) => (K c).bridgeLabel R
  have hN : ∀ k, IsOpen (N k)
    | none => L.isOpen_upperRegion
    | some none => L.isOpen_lowerRegion
    | some (some c) => (K c).isOpen_between
  have hcov : ∀ q, ∃ k, q ∈ N k := by
    intro q
    by_cases hu : q ∈ L.upperRegion
    · exact ⟨none, hu⟩
    by_cases hl : q ∈ L.lowerRegion
    · exact ⟨some none, hl⟩
    simp only [Link.upperRegion, mem_ofPred_eq, not_forall, not_not] at hu
    simp only [Link.lowerRegion, mem_ofPred_eq, not_forall, not_lt] at hl
    obtain ⟨i, t, ht⟩ := hu
    obtain ⟨j, u, hu1, hu2⟩ := hl
    have hlt := ht.lt q.2
    obtain ⟨⟨c, b⟩, hb⟩ : (i, Int.fract t) ∈ range V.strand := by
      refine (V.mem_range _).2 ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩
      refine (L.isDoublePoint_iff_of_eq_add_int i (Int.fract t) ⌊t⌋).1 ?_
      rw [Int.fract_add_floor]
      refine L.isDoublePoint_of_eq (q := (j, u)) (hu1.trans ht.1.symm) ?_
      rintro ⟨rfl, k, hk⟩
      simp only at hk hlt
      rw [hk, L.curve_add_int] at hlt
      linarith
    obtain ⟨⟨d, b'⟩, hb'⟩ : (j, Int.fract u) ∈ range V.strand := by
      refine (V.mem_range _).2 ⟨⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_⟩
      refine (L.isDoublePoint_iff_of_eq_add_int j (Int.fract u) ⌊u⌋).1 ?_
      rw [Int.fract_add_floor]
      refine L.isDoublePoint_of_eq (q := (i, t)) (ht.1.trans hu1.symm) ?_
      rintro ⟨rfl, k, hk⟩
      rw [show t = u + ((-k : ℤ) : ℝ) by push_cast; linarith, L.curve_add_int] at hlt
      linarith
    obtain ⟨hbi, hbt⟩ := Prod.ext_iff.1 hb
    obtain ⟨hb'j, hb'u⟩ := Prod.ext_iff.1 hb'
    simp only at hbi hbt hb'j hb'u
    have hit : L.shadow i t = L.shadow (V.comp (c, b)) (V.time (c, b)) ∧
        L.curve i t 2 = L.curve (V.comp (c, b)) (V.time (c, b)) 2 := by
      simp only [comp, time, hbi, hbt]
      exact ⟨(congrArg _ (Int.fract_add_floor t).symm).trans (L.shadow_add_int i _ _), congrArg
        (fun v => v 2) ((congrArg _ (Int.fract_add_floor t).symm).trans (L.curve_add_int i _ _))⟩
    have hju : L.shadow j u = L.shadow (V.comp (d, b')) (V.time (d, b')) ∧
        L.curve j u 2 = L.curve (V.comp (d, b')) (V.time (d, b')) 2 := by
      simp only [comp, time, hb'j, hb'u]
      exact ⟨(congrArg _ (Int.fract_add_floor u).symm).trans (L.shadow_add_int j _ _), congrArg
        (fun v => v 2) ((congrArg _ (Int.fract_add_floor u).symm).trans (L.curve_add_int j _ _))⟩
    obtain rfl : c = d := V.fst_eq_of_shadow_eq (x := (c, b)) (y := (d, b'))
      (hit.1.symm.trans (ht.1.trans (hu1.symm.trans hju.1)))
    rw [hit.2] at hlt
    rw [hju.2] at hu2
    have hbb : b = true ∧ b' = false := by
      have := V.higher c
      cases b <;> cases b' <;> simp only [comp, time, reduceCtorEq, and_self, and_true,
        and_false] at * <;> linarith
    obtain ⟨rfl, rfl⟩ := hbb
    have hne := V.higher c
    have hu2' : L.curve (V.comp (c, false)) (V.time (c, false)) 2 < q.1 2 :=
      hu2.lt_of_ne fun he => q.2 (mem_iUnion.2 ⟨V.comp (c, false), V.time (c, false), by
        ext l; fin_cases l
        · exact congrArg Prod.fst (hju.1.symm.trans hu1)
        · exact congrArg Prod.snd (hju.1.symm.trans hu1)
        · exact he⟩)
    have hgc : groundPoint q.1 = (K c).chart (V.time (c, true), V.time (c, false)) := by
      rw [(K c).coe_chart, ← ht.1, hit.1]
      exact ((V.crossFrame c).map_fst_axis _).symm
    have hcoord : (K c).coord q = (V.time (c, true), V.time (c, false)) := by
      rw [CrossChart.coord, hgc, (K c).chart.left_inv (K c).center_mem]
    exact ⟨some (some c), hgc ▸ (K c).chart.map_source (K c).center_mem,
      by rw [hcoord]; exact hu2', by rw [hcoord]; exact hlt⟩
  have hgr : Continuous fun r : ↥L.complement => groundPoint r.1 :=
    continuous_groundPoint.comp continuous_subtype_val
  have hsign : ∀ (c : Fin D.numCrossings) (pr : ℝ × ℝ → ℝ) (a : ℝ) (p : ↥L.complement),
      Continuous pr → p ∈ (K c).between → pr ((K c).coord p) ≠ a →
      ∀ᶠ r in 𝓝 p, (0 < pr ((K c).coord r) - a ↔ 0 < pr ((K c).coord p) - a) := by
    intro c pr a p hpr hp h0
    have hc : ContinuousAt (fun r => pr ((K c).coord r) - a) p :=
      (hpr.continuousAt.comp ((K c).continuousOn_coord.continuousAt
        (((K c).chart.open_target.preimage hgr).mem_nhds hp.1))).sub continuousAt_const
    rcases lt_or_gt_of_ne (sub_ne_zero.2 h0) with h | h
    · filter_upwards [hc.eventually (eventually_lt_nhds h)] with r hr
      exact iff_of_false hr.not_gt h.not_gt
    · filter_upwards [hc.eventually (eventually_gt_nhds h)] with r hr
      exact iff_of_true hr h
  have hfree : ∀ k p, p ∈ N k → p ∈ L.upperRegion →
      ∀ᶠ r in 𝓝[L.upperRegion] p, f k r = f k p := by
    rintro (_ | _ | c) p hp hR
    · exact Eventually.of_forall fun r => rfl
    · exact nhdsWithin_le_nhds (hgr.continuousAt.eventually
        (hφ.eventually_eq _ fun i t => L.shadow_ne_of_mem_regions hR hp i t))
    · filter_upwards [nhdsWithin_le_nhds (hsign c Prod.snd _ p continuous_snd hp
        (((K c).mem_upperRegion_iff hp).1 hR))] with r hr
      simp only [f, CrossChart.bridgeLabel, hr]
  have hmixed : ∀ c, ∀ p ∈ L.lowerRegion ∩ (K c).between,
      ∃ g, ∀ᶠ r in 𝓝[L.upperRegion] p, (φ (groundPoint r.1))⁻¹ * (K c).bridgeLabel R r = g := by
    rintro c p ⟨hpl, hp⟩
    have h1 := ((K c).mem_lowerRegion_iff hp).1 hpl
    let u : Bool := decide (0 < D.realSign c * ((K c).coord p).1 - D.realSign c * V.time (c, true))
    refine ⟨(R (c, quarterSlot u false))⁻¹, ?_⟩
    have hcoord := (K c).isOpen_between.mem_nhds hp
    filter_upwards [nhdsWithin_le_nhds hcoord, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hsign c (fun x => D.realSign c * x.1)
        (D.realSign c * V.time (c, true)) p (by fun_prop) hp (by
          intro h
          refine h1 (mul_left_cancel₀ ?_ h)
          unfold realSign; split_ifs <;> norm_num)),
      nhdsWithin_le_nhds ((continuous_fst.continuousAt.comp ((K c).continuousOn_coord.continuousAt
        (((K c).chart.open_target.preimage hgr).mem_nhds hp.1))).eventually_ne h1),
      nhdsWithin_le_nhds (((hgr.continuousAt).eventually
        ((K c).chart.open_target.mem_nhds hp.1)))] with r hr hrR hu h1' hrt
    have h2 := ((K c).mem_upperRegion_iff hr).1 hrR
    have hq := hquart c _ ((K c).chart.map_target hrt) h1' h2
    rw [(K c).chart.right_inv hrt, show (K c).chart.symm (groundPoint r.1) = (K c).coord r from rfl]
      at hq
    rw [hq, CrossChart.bridgeLabel, mul_sub,
      show decide (0 < D.realSign c * ((K c).coord r).1 - D.realSign c * V.time (c, true)) = u from
        decide_eq_decide.2 hu]
    by_cases hb : 0 < ((K c).coord r).2 - V.time (c, false)
    · cases u
      · simp [quarterSlot, hb, hdehn c]
      · simp [quarterSlot, hb]
    · simp [hb]
  have hf : ∀ k l, ∀ p ∈ N k ∩ N l,
      ∃ g, ∀ᶠ r in 𝓝[L.upperRegion] p, (f k r)⁻¹ * f l r = g := by
    intro k l p hp
    by_cases hR : p ∈ L.upperRegion
    · refine ⟨(f k p)⁻¹ * f l p, ?_⟩
      filter_upwards [hfree k p hp.1 hR, hfree l p hp.2 hR] with r h1 h2
      rw [h1, h2]
    · rcases k with _ | _ | c <;> rcases l with _ | _ | d
      all_goals try exact absurd hp.1 hR
      all_goals try exact absurd hp.2 hR
      · exact ⟨1, Eventually.of_forall fun r => inv_mul_cancel _⟩
      · exact hmixed d p hp
      · obtain ⟨g, hg⟩ := hmixed c p ⟨hp.2, hp.1⟩
        refine ⟨g⁻¹, ?_⟩
        filter_upwards [hg] with r hr
        rw [← hr, mul_inv_rev, inv_inv]
      · by_cases hcd : c = d
        · subst hcd
          exact ⟨1, Eventually.of_forall fun r => inv_mul_cancel _⟩
        · exact absurd hp.2.1 (disjoint_left.1 (hdisj hcd) hp.1.1)
  obtain ⟨ψ, hψ⟩ := exists_hom_of_cut hN hcov L.isPathConnected_upperRegion L.dense_upperRegion
    none rfl f (fun _ => rfl) hf hx₀
  exact ⟨ψ, fun a b γ h => hψ (some none) a b γ h, fun c a b γ h => hψ (some (some c)) a b γ h⟩

end LinkDiagram.Visits

end Canon
