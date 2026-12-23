import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.StrandsOver
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop

/-!
# Meridians of the arcs of a diagram

The meridian of a strand at a parameter is the loop that comes down to the right of it, passes
below it at a height at which nothing else is above, and goes up on the left. It is the same for
all such heights and nearby parameters, so it is a function that is constant along arcs.

## Main results

* `Canon.Link.meridian_eq`: the loop of any box under the strand is the meridian.
* `Canon.LinkDiagram.Visits.isArcFunction_meridian`.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

namespace Link

variable {L : Link} {i : Fin L.numComponents} {x₀ : ↥L.complement}

namespace SimpleBox

variable (S : L.SimpleBox i)

/-- A loop that crosses a box below its strand from right to left. -/
def IsMeridianLoop (γ : FundamentalGroup ↥L.complement x₀) : Prop :=
  ∃ a b, S.side a < 0 ∧ 0 < S.side b ∧ IsEdgeLoop L.upperRegion S.carrier a b γ

lemma exists_isMeridianLoop (hx₀ : x₀ ∈ L.upperRegion) :
    ∃ γ : FundamentalGroup ↥L.complement x₀, S.IsMeridianLoop γ := by
  obtain ⟨p, hp, hs⟩ := S.exists_center
  obtain ⟨u, hu, h⟩ := S.exists_left_right hp hs (S.isOpen.mem_nhds hp)
  obtain ⟨ha, ⟨haS, -⟩, hsa⟩ := h (-u) (by simp [abs_of_pos hu]) (by linarith)
  obtain ⟨hb, ⟨hbS, -⟩, hsb⟩ := h u (by simp [abs_of_pos hu]) hu.ne'
  have hsa' : S.side ⟨_, ha⟩ < 0 := by nlinarith
  have hsb' : 0 < S.side ⟨_, hb⟩ := by nlinarith
  obtain ⟨γ, hγ⟩ := IsEdgeLoop.exists_of_simplyConnected L.isPathConnected_upperRegion
    S.isSimplyConnected.isPathConnected hx₀ ⟨haS, (S.mem_upperRegion_iff haS).2 hsa'.ne⟩
    ⟨hbS, (S.mem_upperRegion_iff hbS).2 hsb'.ne'⟩
  exact ⟨γ, _, _, hsa', hsb', hγ⟩

variable {S}

lemma IsMeridianLoop.unique {γ γ' : FundamentalGroup ↥L.complement x₀} (h : S.IsMeridianLoop γ)
    (h' : S.IsMeridianLoop γ') : γ = γ' := by
  obtain ⟨a, b, ha, hb, hγ⟩ := h
  obtain ⟨a', b', ha', hb', hγ'⟩ := h'
  have hR := L.isSimplyConnected_upperRegion
  have hx₀ : x₀ ∈ L.upperRegion :=
    let ⟨pa, _, _, hpa, _⟩ := hγ; hpa ⟨0, pa.source⟩
  obtain ⟨δ, hδ⟩ := IsEdgeLoop.exists_of_simplyConnected L.isPathConnected_upperRegion
    S.isSimplyConnected.isPathConnected hx₀ hγ'.left_mem hγ.left_mem
  obtain ⟨η, hη⟩ := IsEdgeLoop.exists_of_simplyConnected L.isPathConnected_upperRegion
    S.isSimplyConnected.isPathConnected hx₀ hγ.right_mem hγ'.right_mem
  have := ((hδ.mul hR hγ).mul hR hη).unique hR S.isSimplyConnected hγ'
  rw [hδ.eq_one hR S.isSimplyConnected (S.joinedIn hγ'.left_mem.1 hγ.left_mem.1 (by nlinarith)),
    hη.eq_one hR S.isSimplyConnected (S.joinedIn hγ.right_mem.1 hγ'.right_mem.1 (by nlinarith)),
    mul_one, one_mul] at this
  exact this

variable (S) (hx₀ : x₀ ∈ L.upperRegion)

/-- The class of the loops that cross a box from right to left. -/
def meridian : FundamentalGroup ↥L.complement x₀ := (S.exists_isMeridianLoop hx₀).choose

lemma isMeridianLoop_meridian : S.IsMeridianLoop (S.meridian hx₀) :=
  (S.exists_isMeridianLoop hx₀).choose_spec

/-- Boxes with a common point under the strand have the same meridian. -/
lemma meridian_congr (hL : L.IsGeneric) (S' : L.SimpleBox i) {p : ↥L.complement}
    (hp : p ∈ S.carrier) (hp' : p ∈ S'.carrier) (hs : S.side p = 0) :
    S.meridian hx₀ = S'.meridian hx₀ := by
  obtain ⟨C, hpC, hC, hCp, hCs⟩ := exists_simpleBox hL (S.onlyUnder hp hs)
    ((S.isOpen.inter S'.isOpen).mem_nhds ⟨hp, hp'⟩)
  obtain ⟨W, hWmem, hW⟩ := (eventually_nhdsWithin_iff.1
    ((C.eventually_mul_pos hL S hpC hp hCs).and
      (C.eventually_mul_pos hL S' hpC hp' hCs))).exists_mem
  obtain ⟨u, hu, h⟩ := C.exists_left_right hpC hCs hWmem
  obtain ⟨ha, ⟨haC, haW⟩, hsa⟩ := h (-u) (by simp [abs_of_pos hu]) (by linarith)
  obtain ⟨hb, ⟨hbC, hbW⟩, hsb⟩ := h u (by simp [abs_of_pos hu]) hu.ne'
  have hsa' : C.side ⟨_, ha⟩ < 0 := by nlinarith
  have hsb' : 0 < C.side ⟨_, hb⟩ := by nlinarith
  have haR := (C.mem_upperRegion_iff haC).2 hsa'.ne
  have hbR := (C.mem_upperRegion_iff hbC).2 hsb'.ne'
  obtain ⟨γ, hγ⟩ := IsEdgeLoop.exists_of_simplyConnected L.isPathConnected_upperRegion
    C.isSimplyConnected.isPathConnected hx₀ ⟨haC, haR⟩ ⟨hbC, hbR⟩
  obtain ⟨ea, ea'⟩ := hW _ haW haR
  obtain ⟨eb, eb'⟩ := hW _ hbW hbR
  have h1 : S.IsMeridianLoop γ :=
    ⟨_, _, by nlinarith, by nlinarith, hγ.mono (hC.trans inter_subset_left)⟩
  have h2 : S'.IsMeridianLoop γ :=
    ⟨_, _, by nlinarith, by nlinarith, hγ.mono (hC.trans inter_subset_right)⟩
  exact ((S.isMeridianLoop_meridian hx₀).unique h1).trans
    (h2.unique (S'.isMeridianLoop_meridian hx₀))

end SimpleBox

lemma onlyUnder_add_int_iff {t : ℝ} (k : ℤ) {q : EuclideanSpace ℝ (Fin 3)} :
    L.OnlyUnder i (t + k) q ↔ L.OnlyUnder i t q := by
  refine and_congr (L.overlies_add_int_iff i t k q) (forall_congr' fun j => forall_congr' fun u =>
    imp_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩)
  · rintro ⟨m, rfl⟩; exact ⟨k + m, by push_cast; ring⟩
  · rintro ⟨m, rfl⟩; exact ⟨m - k, by push_cast; ring⟩

/-- Among points below one point of the link the ones that only it lies over form an interval. -/
lemma OnlyUnder.lineMap {t : ℝ} {q q' : ↥L.complement} (h : L.OnlyUnder i t q.1)
    (h' : L.OnlyUnder i t q'.1) (τ : I) :
    AffineMap.lineMap q.1 q'.1 (τ : ℝ) ∈ L.complement ∧
      L.OnlyUnder i t (AffineMap.lineMap q.1 q'.1 (τ : ℝ)) := by
  set p := AffineMap.lineMap q.1 q'.1 (τ : ℝ)
  have hp : ∀ j, p j = (1 - (τ : ℝ)) * q.1 j + (τ : ℝ) * q'.1 j := fun j => by
    simp [p, AffineMap.lineMap_apply_module]
  have hpl : groundPoint p = L.shadow i t := by
    have e := Prod.ext_iff.1 h.1.1
    have e' := Prod.ext_iff.1 h'.1.1
    simp only [groundPoint] at e e'
    ext
    · show p 0 = _
      rw [hp, ← e.1, ← e'.1]; ring
    · show p 1 = _
      rw [hp, ← e.2, ← e'.2]; ring
  have hlt : p 2 < L.curve i t 2 := by
    have h1 := h.1.lt q.2
    have h2 := h'.1.lt q'.2
    rw [hp]
    rcases eq_or_lt_of_le τ.2.1 with h0 | h0
    · simp [← h0, h1]
    · nlinarith [mul_lt_mul_of_pos_left h2 h0, mul_le_mul_of_nonneg_left h1.le
        (sub_nonneg.2 τ.2.2)]
  -- whatever lies over it lies over the lower end of the segment
  have hdown : ∀ j u, L.Overlies j u p → j = i ∧ ∃ k : ℤ, u = t + k := fun j u hu => by
    rcases le_total (q.1 2) (q'.1 2) with hle | hle
    · refine h.2 j u ⟨hu.1.trans (hpl.trans h.1.1), le_trans ?_ hu.2⟩
      rw [hp]; nlinarith [τ.2.1]
    · refine h'.2 j u ⟨hu.1.trans (hpl.trans h'.1.1), le_trans ?_ hu.2⟩
      rw [hp]; nlinarith [τ.2.2]
  refine ⟨fun hmem => ?_, ⟨hpl.symm, hlt.le⟩, hdown⟩
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 hmem
  obtain ⟨rfl, k, rfl⟩ := hdown j u ⟨by rw [← L.groundPoint_curve, hu], by rw [hu]⟩
  rw [L.curve_add_int] at hu
  exact hlt.ne (by rw [← hu])

variable (L) (hx₀ : x₀ ∈ L.upperRegion)

open Classical in
/-- The meridian of component `i` at parameter `t`; trivial where nothing is below it alone. -/
def meridian (hL : L.IsGeneric) (i : Fin L.numComponents) (t : ℝ) :
    FundamentalGroup ↥L.complement x₀ :=
  if h : ∃ q : ↥L.complement, L.OnlyUnder i t q.1 then
    (exists_simpleBox hL h.choose_spec (O := univ) univ_mem).choose.meridian hx₀
  else 1

variable {L}

/-- The loop of any box under the strand is the meridian. -/
lemma meridian_eq (hL : L.IsGeneric) (S : L.SimpleBox i) {p : ↥L.complement}
    (hp : p ∈ S.carrier) (hs : S.side p = 0) :
    L.meridian hx₀ hL i (S.param p) = S.meridian hx₀ := by
  have hex : ∃ q : ↥L.complement, L.OnlyUnder i (S.param p) q.1 := ⟨p, S.onlyUnder hp hs⟩
  have hpath := fun τ => hex.choose_spec.lineMap (S.onlyUnder hp hs) τ
  let P : I → ↥L.complement := fun τ => ⟨_, (hpath τ).1⟩
  have hP : Continuous P :=
    (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  let T : ∀ τ, L.SimpleBox i := fun τ =>
    (exists_simpleBox hL (hpath τ).2 (q := P τ) (O := univ) univ_mem).choose
  have hT : ∀ τ, P τ ∈ (T τ).carrier ∧ (T τ).side (P τ) = 0 := fun τ =>
    ⟨(exists_simpleBox hL (hpath τ).2 (q := P τ) (O := univ) univ_mem).choose_spec.1,
      (exists_simpleBox hL (hpath τ).2 (q := P τ) (O := univ) univ_mem).choose_spec.2.2.2⟩
  have hloc : IsLocallyConstant fun τ => (T τ).meridian hx₀ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun τ => by
      filter_upwards [(hP.tendsto τ).eventually ((T τ).isOpen.mem_nhds (hT τ).1)] with σ' hσ'
      exact (T σ').meridian_congr hx₀ hL (T τ) (hT σ').1 hσ' (hT σ').2
  rw [meridian, dif_pos hex]
  set S₀ := (exists_simpleBox hL hex.choose_spec (O := univ) univ_mem).choose
  obtain ⟨h₀, -, -, h₀'⟩ :=
    (exists_simpleBox hL hex.choose_spec (O := univ) univ_mem).choose_spec
  have e0 : P 0 = hex.choose := Subtype.ext (by simp [P])
  have e1 : P 1 = p := Subtype.ext (by simp [P])
  calc S₀.meridian hx₀ = (T 0).meridian hx₀ :=
        S₀.meridian_congr hx₀ hL (T 0) h₀ (e0 ▸ (hT 0).1) h₀'
    _ = (T 1).meridian hx₀ := hloc.apply_eq_of_preconnectedSpace 0 1
    _ = S.meridian hx₀ := (T 1).meridian_congr hx₀ hL S (hT 1).1 (e1.symm ▸ hp) (hT 1).2

lemma meridian_eq' (hL : L.IsGeneric) (S : L.SimpleBox i) {p : ↥L.complement} {t : ℝ}
    (hp : p ∈ S.carrier) (ht : L.OnlyUnder i t p.1) :
    L.meridian hx₀ hL i t = S.meridian hx₀ := by
  obtain ⟨hs, -, k, hk⟩ := (S.overlies_iff p hp i t).1 ht.1
  obtain ⟨T, hT, -, hTp, hTs⟩ := exists_simpleBox hL ht (O := univ) univ_mem
  rw [← hTp, meridian_eq hx₀ hL T hT hTs, T.meridian_congr hx₀ hL S hT hp hTs]

end Link

namespace LinkDiagram.Visits

variable {D : LinkDiagram} {L : Link} (V : D.Visits L) {x₀ : ↥L.complement}
  (hx₀ : x₀ ∈ L.upperRegion)

/-- Below a point that is not a lower visit there are points that only it lies over. -/
lemma exists_onlyUnder {i : Fin L.numComponents} {t : ℝ} (h : ¬ V.IsUnder i t) :
    ∃ q : ↥L.complement, L.OnlyUnder i t q.1 := by
  by_cases hd : L.IsDoublePoint (i, t)
  · -- an upper visit: go half way down to the lower strand
    have hd' : L.IsDoublePoint (i, Int.fract t) := by
      rw [← L.isDoublePoint_iff_of_eq_add_int i _ ⌊t⌋, Int.fract_add_floor]; exact hd
    obtain ⟨⟨c, b⟩, hc⟩ := (V.mem_range (i, Int.fract t)).2
      ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hd'⟩
    have hi : V.comp (c, b) = i := congrArg Prod.fst hc
    have ht : V.time (c, b) + ⌊t⌋ = t := by
      rw [show V.time (c, b) = Int.fract t from congrArg Prod.snd hc, Int.fract_add_floor]
    cases b with
    | false => exact absurd ⟨c, ⌊t⌋, hi, ht.symm⟩ h
    | true =>
      set z := (L.curve (V.comp (c, false)) (V.time (c, false)) 2 + L.curve i t 2) / 2
      have hlow : L.curve (V.comp (c, false)) (V.time (c, false)) 2 < L.curve i t 2 := by
        have := V.higher c
        rwa [← ht, L.curve_add_int, ← hi]
      have hz : L.curve (V.comp (c, false)) (V.time (c, false)) 2 < z ∧ z < L.curve i t 2 := by
        constructor <;> simp only [z] <;> linarith
      set q := planeHeightHomeomorph (L.shadow i t, z)
      obtain ⟨hq1, hq2⟩ := groundPoint_planeHeightHomeomorph (L.shadow i t, z)
      have hb : ∀ j u, L.Overlies j u q → j = i ∧ ∃ k : ℤ, u = t + k := fun j u hu => by
        have hbelow : V.IsBelow c (planeHeightHomeomorph (L.shadow i t,
            L.curve (V.comp (c, false)) (V.time (c, false)) 2)) := by
          obtain ⟨e1, e2⟩ := groundPoint_planeHeightHomeomorph
            (L.shadow i t, L.curve (V.comp (c, false)) (V.time (c, false)) 2)
          refine ⟨?_, e2.le⟩
          rw [e1, ← ht, L.shadow_add_int, ← hi]
          exact (V.meets c).symm
        obtain ⟨b', k, rfl, rfl⟩ := IsBelow.exists_eq V hbelow (i := j) (t := u) ⟨by
          rw [(groundPoint_planeHeightHomeomorph _).1]; exact hu.1.trans hq1, by
          rw [(groundPoint_planeHeightHomeomorph _).2]
          exact hz.1.le.trans (hq2.symm.trans_le hu.2)⟩
        cases b' with
        | true => exact ⟨hi, k - ⌊t⌋, by push_cast; linarith⟩
        | false =>
          have := hu.2
          rw [hq2, L.curve_add_int] at this
          linarith [hz.1]
      have hover : L.Overlies i t q := ⟨hq1.symm, hq2.trans_le hz.2.le⟩
      refine ⟨⟨q, fun hmem => ?_⟩, hover, hb⟩
      obtain ⟨j, u, hu⟩ := mem_iUnion.1 hmem
      obtain ⟨rfl, k, rfl⟩ := hb j u ⟨by rw [← L.groundPoint_curve, hu], by rw [hu]⟩
      rw [L.curve_add_int] at hu
      exact hz.2.ne (by rw [hu]; exact hq2.symm)
  · -- no crossing: any lower height will do
    set q := planeHeightHomeomorph (L.shadow i t, L.curve i t 2 - 1)
    obtain ⟨hq1, hq2⟩ := groundPoint_planeHeightHomeomorph (L.shadow i t, L.curve i t 2 - 1)
    have hb : ∀ j u, L.Overlies j u q → j = i ∧ ∃ k : ℤ, u = t + k := fun j u hu => by
      by_contra hn
      refine hd ⟨(j, Int.fract u), ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_, ?_⟩
      · rintro ⟨rfl, k, hk⟩
        exact hn ⟨rfl, ⌊u⌋ - k, by push_cast; linarith [Int.fract_add_floor u]⟩
      · show L.shadow j (Int.fract u) = L.shadow i t
        rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int, hu.1]
        exact hq1
    refine ⟨⟨q, fun hmem => ?_⟩, ⟨hq1.symm, by rw [hq2]; linarith⟩, hb⟩
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hmem
    obtain ⟨rfl, k, rfl⟩ := hb j u ⟨by rw [← L.groundPoint_curve, hu], by rw [hu]⟩
    rw [L.curve_add_int] at hu
    have : L.curve j t 2 = L.curve j t 2 - 1 := by
      conv_lhs => rw [hu]
      exact hq2
    linarith

/-- Meridians are constant along arcs. -/
theorem isArcFunction_meridian : V.IsArcFunction (L.meridian hx₀ V.generic) where
  periodic i t := by
    classical
    by_cases h : ∃ q : ↥L.complement, L.OnlyUnder i t q.1
    · obtain ⟨S, hp, -⟩ := Link.exists_simpleBox V.generic h.choose_spec (O := univ) univ_mem
      rw [Link.meridian_eq' hx₀ V.generic S hp h.choose_spec,
        Link.meridian_eq' hx₀ V.generic S hp
          (by simpa using (Link.onlyUnder_add_int_iff 1).2 h.choose_spec)]
    · rw [Link.meridian, Link.meridian, dif_neg h, dif_neg]
      rintro ⟨q, hq⟩
      exact h ⟨q, (Link.onlyUnder_add_int_iff 1).1 (by simpa using hq)⟩
  eventually_eq i t ht := by
    obtain ⟨q, hq⟩ := V.exists_onlyUnder ht
    obtain ⟨S, hqS, -⟩ := Link.exists_simpleBox V.generic hq (O := univ) univ_mem
    obtain ⟨W, hW, hWS⟩ : ∃ W ∈ 𝓝 q.1, ∀ p, p ∈ W → ∃ h : p ∈ L.complement,
        (⟨p, h⟩ : ↥L.complement) ∈ S.carrier :=
      ⟨_, (L.isCompact_image.isClosed.isOpen_compl.isOpenMap_subtype_val _ S.isOpen).mem_nhds
        (mem_image_of_mem Subtype.val hqS), fun _ ⟨p, hp, e⟩ => e ▸ ⟨p.2, hp⟩⟩
    have hc : Continuous fun u => planeHeightHomeomorph (L.shadow i u, q.1 2) := by
      have := L.contDiff_shadow_infty i
      fun_prop
    have hval : planeHeightHomeomorph (L.shadow i t, q.1 2) = q.1 := by
      rw [hq.1.1]; exact planeHeightHomeomorph.apply_symm_apply q.1
    have hz : Continuous fun u => L.curve i u 2 := by
      have := (L.smooth i).continuous
      fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hval.symm ▸ hW),
      hz.continuousAt.eventually (eventually_gt_nhds (hq.1.lt q.2))] with u hu hu'
    obtain ⟨hX, hS⟩ := hWS _ hu
    obtain ⟨e1, e2⟩ := groundPoint_planeHeightHomeomorph (L.shadow i u, q.1 2)
    obtain ⟨hs, -, k, hk⟩ := (S.overlies_iff _ hS i u).1 ⟨e1.symm, e2.trans_le hu'.le⟩
    have honly : L.OnlyUnder i u (planeHeightHomeomorph (L.shadow i u, q.1 2)) := by
      have := (Link.onlyUnder_add_int_iff k).2 (S.onlyUnder hS hs)
      rwa [← hk] at this
    rw [Link.meridian_eq' hx₀ V.generic S hS honly, Link.meridian_eq' hx₀ V.generic S hqS hq]

end LinkDiagram.Visits

end Canon
