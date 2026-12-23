/-
The transverse Markov theorem for polygonal links: the class along a family.
-/
import Canon.Lemmas.PLMarkov.Transverse.Absorption
import Canon.Lemmas.PLMarkov.Transverse.ShortEdges
import Canon.Lemmas.PLMarkov.Transverse.SliverLift
import Canon.Lemmas.PLMarkov.Transverse.Uniqueness

/-!
# Events along a family of transverse links

Near a transverse link with short edges all links in general position with respect to the axis
have one class: a vertex is put in beside each edge in a plane through the axis, and the class
does not see it.

* `PolyLink.Beside`: the hypotheses on a vertex beside an edge.
* `PolyLink.Beside.tSameClass`: the new vertex keeps the class.
* `PolyLink.exists_class_near`: the class near a link with short edges.
* `PolyLink.tSameClass_of_contFamily`: **the class is constant along a family**.
-/

open Set Filter Topology Knot

noncomputable section

namespace PolyLink

variable {n : ℕ}

/-- The vertex `M` is suitably beside the edge `A V` of the link `Q`: on the counterclockwise side
at `A`, between the heights of the ends and in a free triangle, so that the links with a vertex
between `M` and an end put into the edge have short edges. -/
structure Beside (Q : PolyLink n) (i : Fin n) (A V : R3) (l : List R3) (M : R3) : Prop where
  /-- The link is embedded. -/
  embedded : Q.Embedded
  /-- The link is transverse. -/
  transverse : Q.Transverse
  /-- The link has short edges. -/
  shortEdges : Q.ShortEdges
  /-- `A V` is the edge. -/
  rot : (Q i).IsRotated (A :: V :: l)
  /-- The triangle is free. -/
  free : ∀ x ∈ triangle A V M, x ∈ Q.carrier → x ∈ segment ℝ A V
  /-- The part before `M` is transverse. -/
  left : 0 < contactIncrement A M
  /-- The increment to `M` is less than that along the edge. -/
  left_lt : contactIncrement A M < contactIncrement A V
  /-- The part after `M` is transverse. -/
  right : 0 < contactIncrement M V
  /-- `M` is above the start. -/
  above : A 2 < M 2
  /-- `M` is below the end. -/
  below : M 2 < V 2
  /-- The part before `M` runs counterclockwise. -/
  turn : 0 < cross2 A M
  /-- The part after `M` is not in a plane through the axis. -/
  turn_ne : cross2 M V ≠ 0
  /-- Vertices between `M` and `A` keep the edges short. -/
  short_left : ∀ r ∈ Icc (0 : ℝ) 1, A 2 < (AffineMap.lineMap M A r : R3) 2 →
    0 < cross2 A (AffineMap.lineMap M A r) →
      ShortEdges (Function.update Q i (A :: AffineMap.lineMap M A r :: V :: l))
  /-- Vertices between `M` and `V` keep the edges short. -/
  short_right : ∀ r ∈ Icc (0 : ℝ) 1, A 2 < (AffineMap.lineMap M V r : R3) 2 →
    0 < cross2 A (AffineMap.lineMap M V r) →
      ShortEdges (Function.update Q i (A :: AffineMap.lineMap M V r :: V :: l))
  /-- If both parts run counterclockwise, the edge passes near the axis. -/
  near_axis : 0 < cross2 M V →
    dist A (axisPt (A 2)) < dist A V ∧ dist V (axisPt (V 2)) < dist A V

section Beside

variable {Q : PolyLink n} {i : Fin n} {A V M : R3} {l : List R3}

/-- A point of the triangle with suitable increments and short edges gives an admissible link. -/
theorem Beside.admissible_insert (h : Beside Q i A V l M) (hg : Q.AxisGeneric) {C : R3}
    (hC : C ∈ triangle A V M) (h₀ : 0 < contactIncrement A C)
    (h₁ : contactIncrement A C < contactIncrement A V) (h₂ : 0 < contactIncrement C V)
    (hAC : cross2 A C ≠ 0) (hCV : cross2 C V ≠ 0)
    (hS : ShortEdges (Function.update Q i (A :: C :: V :: l))) :
    Admissible (Function.update Q i (A :: C :: V :: l)) := by
  have he := h.embedded.insert_of_increments h.rot h.free hC h₀ h₁
  have hT : Transverse (Function.update Q i (A :: C :: V :: l)) := fun e he' => by
    rcases (mem_edges_insert h.embedded h.rot C).1 he' with rfl | rfl | ⟨h', -⟩
    exacts [h₀, h₂, h.transverse e h']
  refine ⟨he, hT, fun e he' => ?_, hS.acyclic hT⟩
  rcases (mem_edges_insert h.embedded h.rot C).1 he' with rfl | rfl | ⟨h', -⟩
  exacts [hAC, hCV, hg e h']

/-- The link with the vertex beside the edge is admissible. -/
theorem Beside.admissible (h : Beside Q i A V l M) (hg : Q.AxisGeneric) :
    Admissible (Function.update Q i (A :: M :: V :: l)) := by
  have hS : ShortEdges (Function.update Q i (A :: M :: V :: l)) := by
    simpa using h.short_left 0 (left_mem_Icc.2 zero_le_one) (by simpa using h.above)
      (by simpa using h.turn)
  exact h.admissible_insert hg ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
    h.left h.left_lt h.right h.turn.ne' h.turn_ne hS

/-- The links with a vertex between `M` and `A` are admissible if the two parts of the edge run
alike. -/
theorem Beside.admissible_left (h : Beside Q i A V l M) (hg : Q.AxisGeneric)
    (hsame : 0 < cross2 M V * cross2 A V) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Admissible (Function.update Q i (A :: AffineMap.lineMap M A r :: V :: l)) := by
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.le⟩
  have hr1 : 0 < 1 - r := sub_pos.2 hr.2
  have hIA : contactIncrement A (AffineMap.lineMap M A r) = (1 - r) * contactIncrement A M := by
    rw [contactIncrement_lineMap, contactIncrement_self, mul_zero, add_zero]
  have hcA : cross2 A (AffineMap.lineMap M A r) = (1 - r) * cross2 A M := by
    rw [cross2_lineMap_snd, cross2_self, mul_zero, add_zero]
  refine h.admissible_insert hg ⟨r, 0, 1 - r, hr.1, le_rfl, hr1.le, by ring, ?_⟩ ?_ ?_ ?_ ?_ ?_
    (h.short_left r hr' ?_ ?_)
  · simp only [AffineMap.lineMap_apply_module]; module
  · rw [hIA]; exact mul_pos hr1 h.left
  · rw [hIA]; nlinarith [h.left_lt, h.left, hr.1]
  · rw [contactIncrement_lineMap_left]
    exact convex_pos h.right (h.left.trans h.left_lt) hr'
  · rw [hcA]; exact (mul_pos hr1 h.turn).ne'
  · rw [cross2_lineMap_fst]
    rcases lt_or_gt_of_ne h.turn_ne with hb | hb
    · have hc : cross2 A V < 0 := by nlinarith
      have := convex_pos (neg_pos.2 hb) (neg_pos.2 hc) hr'
      linarith
    · have hc : 0 < cross2 A V := by nlinarith
      exact (convex_pos hb hc hr').ne'
  · rw [lineMap_height]; nlinarith [h.above, hr.2]
  · rw [hcA]; exact mul_pos hr1 h.turn

/-- The links with a vertex between `M` and `V` are admissible if the edge runs
counterclockwise. -/
theorem Beside.admissible_right (h : Beside Q i A V l M) (hg : Q.AxisGeneric)
    (hc : 0 < cross2 A V) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Admissible (Function.update Q i (A :: AffineMap.lineMap M V r :: V :: l)) := by
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.le⟩
  have hr1 : 0 < 1 - r := sub_pos.2 hr.2
  refine h.admissible_insert hg ⟨0, r, 1 - r, le_rfl, hr.1, hr1.le, by ring, ?_⟩ ?_ ?_ ?_ ?_ ?_
    (h.short_right r hr' ?_ ?_)
  · simp only [AffineMap.lineMap_apply_module]; module
  · rw [contactIncrement_lineMap]; exact convex_pos h.left (h.left.trans h.left_lt) hr'
  · rw [contactIncrement_lineMap]; nlinarith [mul_pos hr1 (sub_pos.2 h.left_lt)]
  · rw [contactIncrement_lineMap_left, contactIncrement_self, mul_zero, add_zero]
    exact mul_pos hr1 h.right
  · rw [cross2_lineMap_snd]; exact (convex_pos h.turn hc hr').ne'
  · rw [cross2_lineMap_fst, cross2_self, mul_zero, add_zero]
    exact mul_ne_zero hr1.ne' h.turn_ne
  · rw [lineMap_height]; nlinarith [h.above, h.below, hr.1, hr.2]
  · rw [cross2_lineMap_snd]; exact convex_pos h.turn hc hr'

variable {E : PolyLink n → PolyLink n → Prop}

/-- The class is constant along a segment of admissible insertions. -/
theorem tSameClass_of_insertions (hE : TMarkovRel E) {X Y : R3} {u : ℝ} (hu : 0 ≤ u)
    (hadm : ∀ r ∈ Icc (0 : ℝ) u,
      Admissible (Function.update Q i (A :: AffineMap.lineMap X Y r :: V :: l))) :
    TSameClass E (Function.update Q i (A :: AffineMap.lineMap X Y u :: V :: l))
      (Function.update Q i (A :: X :: V :: l)) := by
  set F : ℝ → PolyLink n := fun r =>
    Function.update Q i (A :: AffineMap.lineMap X Y r :: V :: l) with hF
  have hFc : ContFamily F := (ContFamily.const Q).update i (ContList.cons continuous_const
    (ContList.cons AffineMap.lineMap_continuous (ContList.const (V :: l))))
  have h0 : F 0 = Function.update Q i (A :: X :: V :: l) := by simp [hF]
  rw [← h0]
  exact isPreconnected_Icc.induction₂ (fun a b => TSameClass E (F a) (F b))
    (fun a ha => ((hFc.eventually_tSameClass hE (hadm a ha)).mono fun b hb =>
      hb.2).filter_mono nhdsWithin_le_nhds)
    (fun a b c _ hb _ h₁ h₂ => TSameClass.trans hE (hadm b hb) h₁ h₂)
    (fun a b _ _ h => h.symm hE) (right_mem_Icc.2 hu) (left_mem_Icc.2 hu)

/-- **A vertex beside an edge keeps the class.** -/
theorem Beside.tSameClass (hE : TMarkovRel E) (h : Beside Q i A V l M) (hg : Q.AxisGeneric)
    (hclear : cross2 M V < 0 → Q.Clear V) :
    TSameClass E Q (Function.update Q i (A :: M :: V :: l)) := by
  have hQ : Q.Admissible :=
    ⟨h.embedded, h.transverse, hg, h.shortEdges.acyclic h.transverse⟩
  have hQ' := h.admissible hg
  rcases lt_or_gt_of_ne (hg _ (mem_edges_of_isRotated h.rot)) with hc | hc <;>
    rcases lt_or_gt_of_ne h.turn_ne with hb | hb
  rotate_left
  · -- one tooth
    obtain ⟨R, hR, -⟩ := exists_tResolves hQ' ∅ (by simp)
    refine TSameClass.of_tStep hE hQ ⟨i, A, V, l, [], M, h.rot, hc,
      ⟨⟨by simp, by simp, by simpa [sawTeeth] using ⟨h.turn, hb⟩,
        by simpa [sawTeeth] using h.free, by simp [sawTeeth]⟩,
        by simpa [sawTeeth] using ⟨h.left, h.right⟩⟩, ?_, by simp [sawInner]⟩ hR
    exact unshaded_of_dist_lt h.shortEdges h.transverse ⟨mem_edges_of_isRotated h.rot, hc⟩
      (h.near_axis hb).1 (h.near_axis hb).2
  · -- a sliver before the end
    have hu : IsRising V (V - M) := by
      have e : cross2 V (V - M) = cross2 M V := by
        simp only [cross2, PiLp.sub_apply]; ring
      refine ⟨e ▸ hb, ?_⟩
      have := h.right
      simp only [contactIncrement] at this
      rw [e, PiLp.sub_apply]
      linarith
    obtain ⟨δ, ⟨hadm, hsame⟩, hδ⟩ :=
      ((tSameClass_insert_before hE hQ h.rot hc (h.above.trans h.below) (hclear hb) hu).and
        (Ioo_mem_nhdsGT zero_lt_one)).exists
    have e : V - δ • (V - M) = AffineMap.lineMap M V (1 - δ) := by
      simp only [AffineMap.lineMap_apply_module]; module
    rw [e] at hsame hadm
    refine TSameClass.trans hE hadm hsame (tSameClass_of_insertions hE (by linarith [hδ.2]) ?_)
    exact fun r hr => h.admissible_right hg hc ⟨hr.1, by linarith [hr.2, hδ.1]⟩
  rotate_left
  all_goals
  · -- the short edge at the start
    have hsame' : 0 < cross2 M V * cross2 A V := by
      first | exact mul_pos hb hc | exact mul_pos_of_neg_of_neg hb hc
    have hw2 : 0 < (M - A) 2 := by
      rw [PiLp.sub_apply]; linarith [h.above]
    have hw : 0 < cross2 A (M - A) := by
      have e : cross2 A (M - A) = cross2 A M := by simp only [cross2, PiLp.sub_apply]; ring
      rw [e]; exact h.turn
    obtain ⟨δ, hsame, hδ⟩ := ((tSameClass_insertShort hE hQ h.rot hw2 hw).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
    have e : A + δ • (M - A) = AffineMap.lineMap M A (1 - δ) := by
      simp only [AffineMap.lineMap_apply_module]; module
    rw [e] at hsame
    have hadm : ∀ r ∈ Icc (0 : ℝ) (1 - δ),
        Admissible (Function.update Q i (A :: AffineMap.lineMap M A r :: V :: l)) :=
      fun r hr => h.admissible_left hg hsame' ⟨hr.1, by linarith [hr.2, hδ.1]⟩
    exact TSameClass.trans hE (hadm _ (right_mem_Icc.2 (by linarith [hδ.2]))) hsame
      (tSameClass_of_insertions hE (by linarith [hδ.2]) hadm)

end Beside

section Near

variable {X : Type} [TopologicalSpace X] {E : PolyLink n → PolyLink n → Prop}

/-- **A vertex beside a degenerate edge of a family.**  It makes one degenerate edge fewer, and
near the given member it keeps the class of the links in general position. -/
theorem exists_insertion (hE : TMarkovRel E) {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X}
    (hemb : (Q p₀).Embedded) (hT : (Q p₀).Transverse) (hS : (Q p₀).ShortEdges)
    (ho : (Q p₀).OffAxis) {i : Fin n} {A V : X → R3} {l : X → List R3} (hA : Continuous A)
    (hV : Continuous V) (hl : ContList l)
    (hrot : ∀ p, (Q p i).IsRotated (A p :: V p :: l p)) (hdeg : cross2 (A p₀) (V p₀) = 0) :
    ∃ M : R3, Embedded (Function.update (Q p₀) i (A p₀ :: M :: V p₀ :: l p₀)) ∧
      Transverse (Function.update (Q p₀) i (A p₀ :: M :: V p₀ :: l p₀)) ∧
      ShortEdges (Function.update (Q p₀) i (A p₀ :: M :: V p₀ :: l p₀)) ∧
      OffAxis (Function.update (Q p₀) i (A p₀ :: M :: V p₀ :: l p₀)) ∧
      (∀ e ∈ edges (Function.update (Q p₀) i (A p₀ :: M :: V p₀ :: l p₀)),
        cross2 e.1 e.2 = 0 → e ∈ (Q p₀).edges ∧ e ≠ (A p₀, V p₀)) ∧
      ∀ᶠ p in 𝓝 p₀, (Q p).AxisGeneric →
        Admissible (Function.update (Q p) i (A p :: M :: V p :: l p)) ∧
          TSameClass E (Q p) (Function.update (Q p) i (A p :: M :: V p :: l p)) := by
  -- the end of the edge may be displaced
  set Qe : X × R3 → PolyLink n := fun z =>
    Function.update (Q z.1) i (A z.1 :: (V z.1 + z.2) :: l z.1) with hQe
  set Ve : X × R3 → R3 := fun z => V z.1 + z.2 with hVe
  set Ae : X × R3 → R3 := fun z => A z.1 with hAe
  have hVec : Continuous Ve := (hV.comp continuous_fst).add continuous_snd
  have hAec : Continuous Ae := hA.comp continuous_fst
  have hle : ContList fun z : X × R3 => l z.1 := hl.comp continuous_fst
  have hQec : ContFamily Qe := (hQ.comp continuous_fst).update i
    (ContList.cons hAec (ContList.cons hVec hle))
  have hrote : ∀ z, (Qe z i).IsRotated (Ae z :: Ve z :: l z.1) := fun z => by
    simp only [hQe, Function.update_self]; exact List.IsRotated.refl _
  have hrot0 : ∀ p, Rot (Qe (p, 0)) (Q p) := fun p k => by
    by_cases hk : k = i
    · subst hk; simp only [hQe, Function.update_self, add_zero]; exact (hrot p).symm
    · simp only [hQe, Function.update_of_ne hk]; exact List.IsRotated.refl _
  have hembe : (Qe (p₀, 0)).Embedded := (hrot0 p₀).symm.embedded hemb
  have hTe : (Qe (p₀, 0)).Transverse := (hrot0 p₀).symm.transverse hT
  have hSe : (Qe (p₀, 0)).ShortEdges := by
    intro U hU W hW
    rw [(hrot0 p₀).edges_eq] at hU hW
    exact hS U hU W hW
  set N : R3 := AffineMap.lineMap (A p₀) (V p₀) (1 / 2 : ℝ) with hN
  have hAV : (A p₀, V p₀) ∈ (Q p₀).edges := mem_edges_of_isRotated (hrot p₀)
  have hI : 0 < contactIncrement (A p₀) (V p₀) := hT _ hAV
  have hup : A p₀ 2 < V p₀ 2 := height_lt_of_clockwise hI hdeg.le
  have hz : Continuous fun q : R3 => q 2 := PiLp.continuous_apply 2 _ 2
  -- the conditions that hold near the midpoint
  have hc1 : Continuous fun z : (X × R3) × R3 => Ae z.1 := hAec.comp continuous_fst
  have hc2 : Continuous fun z : (X × R3) × R3 => Ve z.1 := hVec.comp continuous_fst
  have hQz : ContFamily fun z : (X × R3) × R3 => Qe z.1 := hQec.comp continuous_fst
  have hlz : ContList fun z : (X × R3) × R3 => l z.1.1 :=
    hl.comp (continuous_fst.comp continuous_fst)
  have hfree : ∀ᶠ z in 𝓝 (((p₀, (0 : R3)), N) : (X × R3) × R3),
      ∀ x ∈ triangle (Ae z.1) (Ve z.1) z.2, x ∈ (Qe z.1).carrier →
        x ∈ segment ℝ (Ae z.1) (Ve z.1) :=
    eventually_free_beside hQz (p₀ := ((p₀, (0 : R3)), N)) hembe hc1 hc2 hlz continuous_snd
      (fun z => hrote z.1) (by simp [hN, hAe, hVe])
  have hnum : ∀ᶠ z in 𝓝 (((p₀, (0 : R3)), N) : (X × R3) × R3),
      0 < contactIncrement (Ae z.1) z.2 ∧
      contactIncrement (Ae z.1) z.2 < contactIncrement (Ae z.1) (Ve z.1) ∧
      0 < contactIncrement z.2 (Ve z.1) ∧ Ae z.1 2 < z.2 2 ∧ z.2 2 < Ve z.1 2 := by
    refine IsOpen.mem_nhds ((isOpen_lt continuous_const
      (continuous_contactIncrement hc1 continuous_snd)).inter
      ((isOpen_lt (continuous_contactIncrement hc1 continuous_snd)
        (continuous_contactIncrement hc1 hc2)).inter
      ((isOpen_lt continuous_const (continuous_contactIncrement continuous_snd hc2)).inter
      ((isOpen_lt (hz.comp hc1) (hz.comp continuous_snd)).inter
        (isOpen_lt (hz.comp continuous_snd) (hz.comp hc2)))))) ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [hN, hAe, hVe, add_zero, contactIncrement_lineMap,
      contactIncrement_lineMap_left, contactIncrement_self, lineMap_height]
    all_goals linarith
  have hshort : ∀ Y : X × R3 → R3, Continuous Y →
      Y (p₀, 0) ∈ segment ℝ (A p₀) (V p₀) →
      ∀ᶠ z in 𝓝 (((p₀, (0 : R3)), N) : (X × R3) × R3), ∀ r ∈ Icc (0 : ℝ) 1,
        Ae z.1 2 < (AffineMap.lineMap z.2 (Y z.1) r : R3) 2 →
        0 < cross2 (Ae z.1) (AffineMap.lineMap z.2 (Y z.1) r) →
          ShortEdges (Function.update (Qe z.1) i
            (Ae z.1 :: AffineMap.lineMap z.2 (Y z.1) r :: Ve z.1 :: l z.1.1)) := by
    intro Y hY hY0
    refine hQz.eventually_shortEdges_insert (p₀ := ((p₀, (0 : R3)), N)) hembe hSe hc1 hc2
      (fun z => hrote z.1) (by simp [hAe, hVe, hdeg])
      (F := fun zr : ((X × R3) × R3) × ℝ => AffineMap.lineMap zr.1.2 (Y zr.1.1) zr.2) ?_ ?_
    · simp only [AffineMap.lineMap_apply_module]; fun_prop
    · intro r hr
      have hN' : N ∈ segment ℝ (A p₀) (V p₀) :=
        openSegment_subset_segment ℝ _ _ (lineMap_half_mem_openSegment _ _)
      simp only [hAe, hVe, add_zero]
      exact (convex_segment (A p₀) (V p₀)).segment_subset hN' hY0
        (lineMap_mem_segment ℝ _ _ hr)
  have hgood := hfree.and (hnum.and ((hshort Ae hAec (left_mem_segment ℝ _ _)).and
    (hshort Ve hVec (by simpa [hVe] using right_mem_segment ℝ (A p₀) (V p₀)))))
  -- the vertex
  set J : R3 := !₂[-A p₀ 1, A p₀ 0, 0] with hJ
  have hMc : Continuous fun ε : ℝ => (((p₀, (0 : R3)), N + ε • J) : (X × R3) × R3) := by fun_prop
  have hevε := (hMc.tendsto' 0 (((p₀, (0 : R3)), N) : (X × R3) × R3) (by simp)).eventually
    (eventually_eventually_nhds.2 hgood)
  obtain ⟨ε, hev, hε⟩ := ((hevε.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists
  replace hε : (0 : ℝ) < ε := hε
  set M : R3 := N + ε • J with hM
  have hoffA := ho i (A p₀) ((hrot p₀).mem_iff.2 (by simp))
  have hoffV := ho i (V p₀) ((hrot p₀).mem_iff.2 (by simp))
  have hA2 : 0 < A p₀ 0 * A p₀ 0 + A p₀ 1 * A p₀ 1 := by
    rcases hoffA with h | h
    · linarith [mul_self_pos.2 h, mul_self_nonneg (A p₀ 1)]
    · linarith [mul_self_pos.2 h, mul_self_nonneg (A p₀ 0)]
  have hV2 : 0 < V p₀ 0 * V p₀ 0 + V p₀ 1 * V p₀ 1 := by
    rcases hoffV with h | h
    · linarith [mul_self_pos.2 h, mul_self_nonneg (V p₀ 1)]
    · linarith [mul_self_pos.2 h, mul_self_nonneg (V p₀ 0)]
  set d : ℝ := A p₀ 0 * V p₀ 0 + A p₀ 1 * V p₀ 1 with hd
  simp only [cross2] at hdeg
  have hd0 : d ≠ 0 := by
    intro h0
    have : (A p₀ 0 * A p₀ 0 + A p₀ 1 * A p₀ 1) * (V p₀ 0 * V p₀ 0 + V p₀ 1 * V p₀ 1) = 0 := by
      linear_combination d * h0 + (A p₀ 0 * V p₀ 1 - A p₀ 1 * V p₀ 0) * hdeg
    exact (mul_pos hA2 hV2).ne' this
  have hturn : cross2 (A p₀) M = ε * (A p₀ 0 * A p₀ 0 + A p₀ 1 * A p₀ 1) := by
    simp [cross2, hM, hN, hJ, AffineMap.lineMap_apply_module]
    linear_combination (1 / 2 : ℝ) * hdeg
  have hturn' : cross2 M (V p₀) = -(ε * d) := by
    simp [cross2, hM, hN, hJ, hd, AffineMap.lineMap_apply_module]
    linear_combination (1 / 2 : ℝ) * hdeg
  have hsigns : ∀ᶠ z in 𝓝 ((p₀, (0 : R3)) : X × R3), 0 < cross2 (Ae z) M ∧
      cross2 M (Ve z) ≠ 0 ∧ (0 < cross2 M (Ve z) →
        dist (Ae z) (axisPt (Ae z 2)) < dist (Ae z) (Ve z) ∧
          dist (Ve z) (axisPt (Ve z 2)) < dist (Ae z) (Ve z)) := by
    have hcc : Continuous fun z : X × R3 => cross2 M (Ve z) :=
      continuous_cross2 continuous_const hVec
    have h1 : ∀ᶠ z in 𝓝 ((p₀, (0 : R3)) : X × R3), 0 < cross2 (Ae z) M ∧
        cross2 M (Ve z) ≠ 0 := by
      refine IsOpen.mem_nhds ((isOpen_lt continuous_const
        (continuous_cross2 hAec continuous_const)).inter (isOpen_ne_fun hcc continuous_const))
        ⟨?_, ?_⟩
      · simpa [hAe, hturn] using mul_pos hε hA2
      · simpa [hVe, hturn'] using And.intro hε.ne' hd0
    rcases lt_or_gt_of_ne hd0 with hdn | hdp
    · have hax : Continuous fun q : R3 => dist q (axisPt (q 2)) := by
        have : Continuous fun q : R3 => axisPt (q 2) := by
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
          fin_cases k
          · exact continuous_const
          · exact continuous_const
          · exact hz
        exact continuous_id.dist this
      have h2 : ∀ᶠ z in 𝓝 ((p₀, (0 : R3)) : X × R3),
          dist (Ae z) (axisPt (Ae z 2)) < dist (Ae z) (Ve z) ∧
            dist (Ve z) (axisPt (Ve z 2)) < dist (Ae z) (Ve z) := by
        refine IsOpen.mem_nhds ((isOpen_lt (hax.comp hAec) (hAec.dist hVec)).inter
          (isOpen_lt (hax.comp hVec) (hAec.dist hVec))) ⟨?_, ?_⟩
        all_goals
          simp only [hAe, hVe, add_zero,
            EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs, axisPt_zero,
            axisPt_one, axisPt_two]
          apply Real.sqrt_lt_sqrt (by positivity)
          nlinarith [sq_nonneg (A p₀ 2 - V p₀ 2)]
      filter_upwards [h1, h2] with z hz1 hz2
      exact ⟨hz1.1, hz1.2, fun _ => hz2⟩
    · have h3 : ∀ᶠ z in 𝓝 ((p₀, (0 : R3)) : X × R3), cross2 M (Ve z) < 0 :=
        hcc.continuousAt (Iio_mem_nhds (by simp [hVe, hturn', mul_pos hε hdp]))
      filter_upwards [h1, h3] with z hz1 hz3
      exact ⟨hz1.1, hz1.2, fun hp => absurd hp hz3.le.not_gt⟩
  -- everything near the given member
  have hbes : ∀ᶠ z in 𝓝 ((p₀, (0 : R3)) : X × R3),
      Beside (Qe z) i (Ae z) (Ve z) (l z.1) M := by
    have hc : Continuous fun z : X × R3 => ((z, M) : (X × R3) × R3) := by fun_prop
    filter_upwards [(hc.tendsto _).eventually hev, hsigns, hQec.eventually_embedded hembe,
      hQec.eventually_transverse hTe, hQec.eventually_shortEdges hembe hSe]
      with z hz hs he ht hsh
    obtain ⟨hf, ⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := hz
    exact ⟨he, ht, hsh, hrote z, hf, h1, h2, h3, h4, h5, hs.1, hs.2.1, h6, h7, hs.2.2⟩
  have hb0 := hbes.self_of_nhds
  have hb : Beside (Q p₀) i (A p₀) (V p₀) (l p₀) M := by
    have hr := hrot0 p₀
    have hupd : ∀ L, Function.update (Qe (p₀, 0)) i L = Function.update (Q p₀) i L := fun L => by
      simp only [hQe, Function.update_idem]
    obtain ⟨-, -, -, -, f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hb0
    simp only [hAe, hVe, add_zero, hupd] at f h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨hemb, hT, hS, hrot p₀, fun x hx hxc => f x hx (hr.carrier_eq.symm ▸ hxc), h1, h2, h3,
      h4, h5, h6, h7, h8, h9, h10⟩
  have hS' : ShortEdges (Function.update (Q p₀) i (A p₀ :: M :: V p₀ :: l p₀)) := by
    simpa using hb.short_left 0 (left_mem_Icc.2 zero_le_one) (by simpa using hb.above)
      (by simpa using hb.turn)
  refine ⟨M, hemb.insert_of_increments (hrot p₀) hb.free
    ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩ hb.left hb.left_lt, ?_, hS', ?_,
    ?_, ?_⟩
  · intro e he
    rcases (mem_edges_insert hemb (hrot p₀) M).1 he with rfl | rfl | ⟨he', -⟩
    exacts [hb.left, hb.right, hT e he']
  · intro k v hv
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self] at hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hoffA
      rcases List.mem_cons.1 hv with rfl | hv
      · by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact hb.turn.ne' (by simp [cross2, hc.1, hc.2])
      · exact ho k v ((hrot p₀).mem_iff.2 (List.mem_cons_of_mem _ hv))
    · rw [Function.update_of_ne hk] at hv
      exact ho k v hv
  · intro e he h0
    rcases (mem_edges_insert hemb (hrot p₀) M).1 he with rfl | rfl | he'
    · exact absurd h0 hb.turn.ne'
    · exact absurd h0 hb.turn_ne
    · exact he'
  -- the class
  have hcur := Filter.Eventually.curry (by rw [← nhds_prod_eq]; exact hbes :
    ∀ᶠ z in 𝓝 p₀ ×ˢ 𝓝 (0 : R3), Beside (Qe z) i (Ae z) (Ve z) (l z.1) M)
  filter_upwards [hcur, hQ.eventually_embedded hemb, hQ.eventually_transverse hT,
    hQ.eventually_offAxis hemb ho] with p hp hpe hpT hpo hpg
  have hp0 := hp.self_of_nhds
  have hg0 : (Qe (p, 0)).AxisGeneric := (hrot0 p).symm.axisGeneric hpg
  have hadm0 : (Qe (p, 0)).Admissible :=
    ⟨hp0.embedded, hp0.transverse, hg0, hp0.shortEdges.acyclic hp0.transverse⟩
  have hupd : ∀ (w : R3) L, Function.update (Qe (p, w)) i L = Function.update (Q p) i L :=
    fun w L => by simp only [hQe, Function.update_idem]
  have hadm' := hp0.admissible hg0
  simp only [hupd, hAe, hVe, add_zero] at hadm'
  set F : R3 → PolyLink n := fun w => Qe (p, w) with hF
  set F' : R3 → PolyLink n :=
    fun w => Function.update (Q p) i (A p :: M :: (V p + w) :: l p) with hF'
  have hFc : ContFamily F := hQec.comp (by fun_prop)
  have hF'c : ContFamily F' := (ContFamily.const (Q p)).update i (ContList.cons continuous_const
    (ContList.cons continuous_const (ContList.cons (by fun_prop) (ContList.const _))))
  have hF'0 : F' 0 = Function.update (Q p) i (A p :: M :: V p :: l p) := by simp [hF']
  obtain ⟨w, hwc, hwb, ⟨hwA, hw⟩, hw'A, hw'⟩ :=
    ((frequently_clear hpe hpT hpo (hrot p)).and_eventually
      (hp.and ((hFc.eventually_tSameClass hE (p₀ := 0) hadm0).and
        (hF'c.eventually_tSameClass hE (p₀ := 0) (by rw [hF'0]; exact hadm'))))).exists
  have hsame := hwb.tSameClass hE hwA.axisGeneric fun _ => hwc
  simp only [hupd, hAe, hVe] at hsame
  refine ⟨hadm', ?_⟩
  refine TSameClass.trans hE hadm0 ((hrot0 p).symm.tSameClass hE ?_) ?_
  · exact (hrot0 p).admissible hadm0
  refine TSameClass.trans hE hwA hw ?_
  refine TSameClass.trans hE hw'A hsame ?_
  rw [hF'0] at hw'
  exact hw'.symm hE

/-- **The class near a link with short edges.** -/
theorem exists_class_near (hE : TMarkovRel E) {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X}
    (hemb : (Q p₀).Embedded) (hT : (Q p₀).Transverse) (hS : (Q p₀).ShortEdges)
    (ho : (Q p₀).OffAxis) :
    ∃ K : PolyLink n, K.Admissible ∧ ∀ᶠ p in 𝓝 p₀, (Q p).AxisGeneric →
      (Q p).Admissible ∧ TSameClass E K (Q p) := by
  induction hm : {e ∈ (Q p₀).edges | cross2 e.1 e.2 = 0}.ncard using Nat.strong_induction_on
    generalizing Q with
  | _ m ih =>
    by_cases hg : (Q p₀).AxisGeneric
    · have hadm : (Q p₀).Admissible := ⟨hemb, hT, hg, hS.acyclic hT⟩
      exact ⟨Q p₀, hadm, (hQ.eventually_tSameClass hE hadm).mono fun p hp _ => hp⟩
    obtain ⟨⟨A₀, V₀⟩, he, h0⟩ : ∃ e ∈ (Q p₀).edges, cross2 e.1 e.2 = 0 := by
      by_contra hc
      exact hg fun e he h => hc ⟨e, he, h⟩
    obtain ⟨i, l₀, hrot₀⟩ := hemb.exists_isRotated he
    obtain ⟨A, V, l, hA, hV, hl, rfl, rfl, -, hrot⟩ := (hQ i).exists_isRotated hrot₀
    obtain ⟨M, hemb', hT', hS', ho', hsub, hev⟩ :=
      exists_insertion hE hQ hemb hT hS ho hA hV hl hrot h0
    set Q' : X → PolyLink n := fun p => Function.update (Q p) i (A p :: M :: V p :: l p) with hQ'
    have hQ'c : ContFamily Q' := hQ.update i
      (ContList.cons hA (ContList.cons continuous_const (ContList.cons hV hl)))
    have hlt : {e ∈ (Q' p₀).edges | cross2 e.1 e.2 = 0}.ncard < m := by
      rw [← hm]
      refine Set.ncard_lt_ncard ⟨fun e h => ⟨(hsub e h.1 h.2).1, h.2⟩, fun h => ?_⟩
        ((Q p₀).finite_edges.subset fun e h => h.1)
      have hmem := h (a := (A p₀, V p₀)) ⟨he, h0⟩
      exact (hsub _ hmem.1 hmem.2).2 rfl
    obtain ⟨K, hKa, hK⟩ := ih _ hlt hQ'c hemb' hT' hS' ho' rfl
    refine ⟨K, hKa, ?_⟩
    filter_upwards [hK, hev, hQ.eventually_embedded hemb, hQ.eventually_transverse hT,
      hQ.eventually_shortEdges hemb hS] with p hp hp' hpe hpT hpS hpg
    obtain ⟨hadm', hsame⟩ := hp' hpg
    exact ⟨⟨hpe, hpT, hpg, hpS.acyclic hpT⟩,
      TSameClass.trans hE hadm' (hp hadm'.axisGeneric).2 (hsame.symm hE)⟩

end Near

/-- **The class is constant along a family.**  The ends of a family of embedded transverse links
with short edges and no vertex on the axis, both in general position with respect to the axis,
have the same class. -/
theorem tSameClass_of_contFamily {E : PolyLink n → PolyLink n → Prop} (hE : TMarkovRel E)
    {Q : ℝ → PolyLink n} (hQ : ContFamily Q)
    (h : ∀ u ∈ Icc (0 : ℝ) 1,
      (Q u).Embedded ∧ (Q u).Transverse ∧ (Q u).ShortEdges ∧ (Q u).OffAxis)
    (h₀ : (Q 0).AxisGeneric) (h₁ : (Q 1).AxisGeneric) : TSameClass E (Q 0) (Q 1) := by
  obtain ⟨v, hv, hQv⟩ := hQ.exists_ofVertices 0
  set k : Fin n → ℕ := fun i => (Q 0 i).length with hk
  have hk3 : ∀ i, 3 ≤ k i := (h 0 (left_mem_Icc.2 zero_le_one)).1.three_le
  have hnear : ∀ u : Icc (0 : ℝ) 1, ∃ K : PolyLink n, K.Admissible ∧ ∀ᶠ w in 𝓝 (v u.1),
      (ofVertices k w).AxisGeneric →
        (ofVertices k w).Admissible ∧ TSameClass E K (ofVertices k w) := fun u => by
    obtain ⟨he, hT, hS, ho⟩ := h u.1 u.2
    refine exists_class_near hE (contFamily_ofVertices k) (p₀ := v u.1) ?_ ?_ ?_ ?_ <;>
      rw [hQv] <;> assumption
  choose K hKa hK using hnear
  have hn1 : ∀ a, shapeNext k a ≠ a := by
    rintro ⟨i, a⟩ ha
    simp only [shapeNext, Sigma.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff] at ha
    have := hk3 i
    rcases lt_or_ge (a.val + 1) (k i) with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at ha; omega
    · rw [show a.val + 1 = k i by omega, Nat.mod_self] at ha; omega
  have hn2 : ∀ a, shapeNext k (shapeNext k a) ≠ a := by
    rintro ⟨i, a⟩ ha
    simp only [shapeNext, Sigma.mk.injEq, heq_eq_eq, true_and, Fin.ext_iff] at ha
    have := hk3 i
    rw [Nat.mod_add_mod] at ha
    rcases lt_or_ge (a.val + 1 + 1) (k i) with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at ha; omega
    · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at ha; omega
  -- nearby parameters have one class
  have hloc : ∀ a : Icc (0 : ℝ) 1, ∀ᶠ b in 𝓝 a,
      ∃ w, (ofVertices k w).Admissible ∧ TSameClass E (K a) (ofVertices k w) ∧
        TSameClass E (K b) (ofVertices k w) := fun a => by
    filter_upwards [((hv.comp continuous_subtype_val).tendsto a).eventually
      (eventually_eventually_nhds.2 (hK a))] with b hb
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hb.and (hK b))
    obtain ⟨w, hw, hwg⟩ := Config.exists_isGeneric_near hn1 hn2 (v b.1) hε
    obtain ⟨ha', hb'⟩ := hball (show dist w (v b.1) < ε from (dist_pi_lt_iff hε).2 hw)
    have hg : (ofVertices k w).AxisGeneric := fun e he => hwg.cross2_ne_zero he
    exact ⟨w, (ha' hg).1, (ha' hg).2, (hb' hg).2⟩
  set P : ℝ → ℝ → Prop := fun a b => ∀ (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1),
    ∀ w, (ofVertices k w).Admissible →
      (TSameClass E (K ⟨a, ha⟩) (ofVertices k w) ↔ TSameClass E (K ⟨b, hb⟩) (ofVertices k w))
    with hP
  have hall : P 0 1 := by
    refine isPreconnected_Icc.induction₂ P (fun a ha => ?_)
      (fun a b c _ hb _ h₁ h₂ ha hc w hw => (h₁ ha hb w hw).trans (h₂ hb hc w hw))
      (fun a b _ _ h hb ha w hw => (h ha hb w hw).symm) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
    rw [nhdsWithin_eq_map_subtype_coe ha, eventually_map]
    filter_upwards [hloc ⟨a, ha⟩] with b hb ha' hb' w hw
    obtain ⟨w₀, hw₀, e₁, e₂⟩ := hb
    constructor <;> intro e
    · exact TSameClass.trans hE hw₀ e₂ (TSameClass.trans hE (hKa _) (e₁.symm hE) e)
    · exact TSameClass.trans hE hw₀ e₁ (TSameClass.trans hE (hKa _) (e₂.symm hE) e)
  have e₀ := (hK ⟨0, left_mem_Icc.2 zero_le_one⟩).self_of_nhds (by rw [hQv]; exact h₀)
  have e₁ := (hK ⟨1, right_mem_Icc.2 zero_le_one⟩).self_of_nhds (by rw [hQv]; exact h₁)
  have e := (hall (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) (v 0) e₀.1).1 e₀.2
  rw [hQv] at e e₁
  exact TSameClass.trans hE (hKa _) (e.symm hE) e₁.2

end PolyLink
