/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.ImmersedMotion
import Canon.Lemmas.Tangle.MatchingDirections
import Canon.Lemmas.Tangle.MorseFamily
import Canon.Lemmas.Tangle.Ribbon.WordReverse
import Canon.Lemmas.Tangle.WidenBox

/-!
# Motions in a stack of tangles

A tangle that moves without a cusp may do so below, on top of, or beside another tangle.

## Main results

* `TangleB.MovesIn.isProduct_right`, `TangleB.MovesIn.isProduct_left`,
  `TangleB.MovesIn.isTensor_right`, `TangleB.MovesIn.isTensor_left`: the motions.
* `TangleB.MovesIn.exists_reverse`: some components may be reversed.
* `TangleB.exists_isProduct_reverse`: two tangles can be stacked when their numbers of ends fit.
-/

open Set Function Autonomous.WordCat

namespace TangleB

variable {a c m n a₁ c₁ a₂ c₂ : ℕ}

namespace MovesIn

variable {W : Set (ℝ × ℝ × ℝ)} {X Y Z : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}

/-- Outside the part of space in which they move, the points stay the same. -/
theorem mem_iff (h : MovesIn W X Y) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q.1 ∉ W) :
    q ∈ Y ↔ q ∈ X := by
  obtain ⟨K, H, hK, hKW, hH, hHK, rfl, -⟩ := h
  have hqK : q.1 ∉ K := fun h => hq (hKW h)
  constructor
  · rintro ⟨p, hp, rfl⟩
    have e : p.1 ∉ K := by
      have := hH.eq_self_of_apply_notMem hHK 1 hqK
      rwa [← this]
    rwa [pushPair_of_notMem hK.isClosed (hHK 1) e]
  · exact fun h => ⟨q, h, pushPair_of_notMem hK.isClosed (hHK 1) hqK⟩

/-- A tangle moves when a tangle that it contains moves. -/
theorem exists_moved {S S' : TangleB a c}
    (h : MovesIn (openBox S.width S.height) S.orientedCarrier S'.orientedCarrier)
    {T : TangleB m n} (hv : T.HasVerticalEnds) (v : ℝ × ℝ × ℝ)
    (hT : T.orientedCarrier = (fun q => (q.1 + v, q.2)) '' S.orientedCarrier ∪ Z)
    (hZ : ∀ q ∈ Z, q.1 - v ∉ openBox S.width S.height ∧ proj q.2 ≠ 0)
    (hbox : ∀ x ∈ openBox S.width S.height, x + v ∈ openBox T.width T.height) :
    ∃ T' : TangleB m n, T'.HasVerticalEnds ∧ T'.width = T.width ∧ T'.height = T.height ∧
      T'.orientedCarrier = (fun q => (q.1 + v, q.2)) '' S'.orientedCarrier ∪ Z ∧
      MovesIn (openBox T.width T.height) T.orientedCarrier T'.orientedCarrier := by
  have h' := ((h.add v).union hZ).mono (W' := openBox T.width T.height) fun x hx => by
    simpa using hbox _ hx
  rw [← hT] at h'
  obtain ⟨F, η, ζ, -, -, hcol, hF, -, h1⟩ := h'.exists_family hv le_rfl
  exact ⟨F 1, hcol.hasVerticalEnds 1, (hF 1).2.1, (hF 1).2.2, h1, h1 ▸ h'⟩

end MovesIn

/-- Two tangles with vertical ends whose end points match have a product. -/
theorem exists_isProduct_of_hasVerticalEnds {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    (hw : T₁.width = T₂.width) (h₁ : T₁.HasVerticalEnds) (h₂ : T₂.HasVerticalEnds)
    (h : ∀ (x : ℝ) (s : Bool), (∃ i, T₁.arc i (if s = false then 0 else 1) = (x, 0, 0)) ↔
      ∃ i, T₂.arc i (if s = true then 0 else 1) = (x, 0, T₂.height)) :
    ∃ (m n : ℕ) (T : TangleB m n), IsProduct T₁ T₂ T := by
  obtain ⟨S₁, r₁, s₁, v₁, e₁⟩ := h₁.exists_isReparam_hasStraightEnds
  obtain ⟨S₂, r₂, s₂, v₂, e₂⟩ := h₂.exists_isReparam_hasStraightEnds
  have hends := ends_iff_of_hasStraightEnds s₁ s₂ v₁.deriv_ends v₂.deriv_ends
    (fun x => by simpa [e₁, e₂, ← r₂.height_eq] using h x false)
    (fun x => by simpa [e₁, e₂, ← r₂.height_eq] using h x true)
  obtain ⟨m, n, T, -, hT⟩ := exists_isProduct_of_hasStraightEnds
    (r₁.width_eq.symm.trans (hw.trans r₂.width_eq)) hends s₁ s₂
  refine ⟨m, n, T, ?_⟩
  rw [IsProduct, r₁.width_eq, r₂.width_eq, r₁.height_eq, r₂.height_eq, ← r₁.orientedCarrier_eq,
    ← r₂.orientedCarrier_eq]
  exact hT

/-- Two tangles with vertical ends that meet the common face in the same points have a product after
some arcs have been reversed. -/
theorem exists_isProduct_reverse {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    (hw : T₁.width = T₂.width) (h₁ : T₁.HasVerticalEnds) (h₂ : T₂.HasVerticalEnds)
    (h : ∀ x, (x, 0, 0) ∈ T₁.carrier ↔ (x, 0, T₂.height) ∈ T₂.carrier) :
    ∃ (s₁ : Fin a₁ → Bool) (s₂ : Fin a₂ → Bool) (m n : ℕ) (T : TangleB m n),
      IsProduct (T₁.reverse s₁ fun _ => false) (T₂.reverse s₂ fun _ => false) T := by
  obtain ⟨s₂, s₁, hs⟩ := exists_reverse_match T₂ T₁ fun x => (h x).symm
  refine ⟨s₁, s₂, exists_isProduct_of_hasVerticalEnds hw (h₁.reverse _ _) (h₂.reverse _ _)
    fun x s => ?_⟩
  have := hs (fun _ => false) (fun _ => false) x
  cases s
  · exact this.1
  · exact this.2

/-- The list of the ends on a face has the positions of the points on it. -/
theorem mem_map_fst_iff {T : TangleB a c} {b : Bool} {L : List (ℝ × Bool)}
    (hL : ∀ x s, (x, s) ∈ L ↔
      ∃ i, T.arc i (if s = b then 0 else 1) = (x, 0, if b = true then T.height else 0)) (x : ℝ) :
    x ∈ L.map Prod.fst ↔ (x, 0, if b then T.height else 0) ∈ T.carrier := by
  constructor
  · intro hx
    obtain ⟨⟨x, s⟩, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi⟩ := (hL x s).1 hp
    rw [← hi]
    split_ifs
    · exact T.endPoint_mem_carrier (i, false)
    · exact T.endPoint_mem_carrier (i, true)
  · intro hx
    obtain ⟨⟨i, e⟩, he⟩ : (x, 0, if b then T.height else 0) ∈ range T.endPoint := by
      rw [range_endPoint]
      exact ⟨hx, by cases b <;> simp⟩
    refine List.mem_map.2 ⟨(x, if e then !b else b), (hL _ _).2 ⟨i, ?_⟩, rfl⟩
    cases e
    · simpa [endPoint_false] using he
    · cases b <;> simpa [endPoint_true] using he

/-- The faces of two tangles with as many ends match after a rescaling of the width of the first. -/
theorem exists_rescale_match (R : TangleB a₁ c₁) (S : TangleB a₂ c₂) (b b' : Bool)
    (h : (R.faceWord b).length = (S.faceWord b').length) :
    ∃ (f : ℝ → ℝ) (hf : IsIncrDiffeo f) (h0 : f 0 = 0), f R.width = S.width ∧
      ∀ x, (x, 0, if b then R.height else 0) ∈
        (R.rescale f (fun t => t) hf isIncrDiffeo_id h0 rfl).carrier ↔
          (x, 0, if b' then S.height else 0) ∈ S.carrier := by
  obtain ⟨L₁, hs₁, hm₁, hw₁⟩ := R.exists_list_faceWord_eq_map_snd b
  obtain ⟨L₂, hs₂, hm₂, hw₂⟩ := S.exists_list_faceWord_eq_map_snd b'
  have hlen : L₁.length = L₂.length := by simpa [hw₁, hw₂] using h
  have hpos₁ : ∀ p ∈ L₁, 0 < p.1 ∧ p.1 < R.width := by
    rintro ⟨x, s⟩ hp
    obtain ⟨i, hi⟩ := (hm₁ x s).1 hp
    exact R.fst_mem_Ioo_of_arc_eq hi
  have hpos₂ : ∀ p ∈ L₂, 0 < p.1 ∧ p.1 < S.width := by
    rintro ⟨x, s⟩ hp
    obtain ⟨i, hi⟩ := (hm₂ x s).1 hp
    exact S.fst_mem_Ioo_of_arc_eq hi
  obtain ⟨f, hf, hf0, hfm⟩ := exists_isIncrDiffeo_map_eq (L₁.map Prod.fst ++ [R.width])
    (L₂.map Prod.fst ++ [S.width]) 0 (by simp [hlen])
    (pairwise_cons_map_fst_append R.width_pos hs₁ hpos₁)
    (pairwise_cons_map_fst_append S.width_pos hs₂ hpos₂)
  rw [List.map_append] at hfm
  obtain ⟨e1, e2⟩ := List.append_inj hfm (by simp [hlen])
  refine ⟨f, hf, hf0 0 le_rfl, by simpa using e2, fun x => ?_⟩
  rw [← mem_map_fst_iff hm₂, ← e1, List.mem_map, image_carrier_rescale]
  constructor
  · rintro ⟨⟨y, y', z⟩, hp, he⟩
    obtain ⟨rfl, rfl, rfl⟩ : f y = x ∧ y' = 0 ∧ z = if b then R.height else 0 := by
      simpa using he
    exact ⟨y, (mem_map_fst_iff hm₁ y).2 hp, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (mem_map_fst_iff hm₁ y).1 hy, rfl⟩

namespace MovesIn

variable {S S' : TangleB a c} {R : TangleB a₁ c₁} {P : TangleB m n}

/-- A tangle may move below another one. -/
theorem isProduct_right
    (h : MovesIn (openBox S.width S.height) S.orientedCarrier S'.orientedCarrier)
    (hw : S'.width = S.width) (hh : S'.height = S.height) (hP : IsProduct R S P)
    (hv : P.HasVerticalEnds) (hR : R.IsProjImmersed) :
    ∃ P' : TangleB m n, IsProduct R S' P' ∧ P'.HasVerticalEnds ∧ P'.width = P.width ∧
      P'.height = P.height ∧
      MovesIn (openBox P.width P.height) P.orientedCarrier P'.orientedCarrier := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hP
  obtain ⟨P', hv', hw', hh', hoc, hm⟩ := h.exists_moved hv 0 (by simpa using e₅) (by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨fun hb => ?_, isProjImmersed_iff_forall_orientedCarrier.1 hR q hq⟩
    have h1 := (R.snd_snd_mem_Icc_of_mem_orientedCarrier hq).1
    have h2 := hb.2.2.2.2.2
    simp at h2
    linarith) fun x hx => by
      rw [add_zero, e₂, e₃]
      exact mem_openBox_add hx R.height_pos
  refine ⟨P', ⟨e₁.trans hw.symm, by rw [hw', e₂, hw], by rw [hh', e₃, hh], fun x v => ?_, ?_⟩, hv',
    hw', hh', hm⟩
  · rw [e₄, hh, h.mem_iff fun hb => hb.2.2.2.2.2.ne rfl]
  · simpa [hh] using hoc

/-- A tangle may move on top of another one. -/
theorem isProduct_left (h : MovesIn (openBox S.width S.height) S.orientedCarrier S'.orientedCarrier)
    (hw : S'.width = S.width) (hh : S'.height = S.height) (hP : IsProduct S R P)
    (hv : P.HasVerticalEnds) (hR : R.IsProjImmersed) :
    ∃ P' : TangleB m n, IsProduct S' R P' ∧ P'.HasVerticalEnds ∧ P'.width = P.width ∧
      P'.height = P.height ∧
      MovesIn (openBox P.width P.height) P.orientedCarrier P'.orientedCarrier := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hP
  obtain ⟨P', hv', hw', hh', hoc, hm⟩ := h.exists_moved hv (0, 0, R.height)
    (e₅.trans (union_comm _ _)) (fun q hq => by
      refine ⟨fun hb => ?_, isProjImmersed_iff_forall_orientedCarrier.1 hR q hq⟩
      have h1 := (R.snd_snd_mem_Icc_of_mem_orientedCarrier hq).2
      have h2 := hb.2.2.2.2.1
      simp at h2
      linarith) fun x hx => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hx
      have := R.height_pos
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  refine ⟨P', ⟨hw.trans e₁, by rw [hw', e₂], by rw [hh', e₃, hh], fun x v => ?_,
    hoc.trans (union_comm _ _)⟩, hv', hw', hh', hm⟩
  rw [← e₄, h.mem_iff fun hb => hb.2.2.2.2.1.ne rfl]

/-- A tangle may move on the right of another one. -/
theorem isTensor_right (h : MovesIn (openBox S.width S.height) S.orientedCarrier S'.orientedCarrier)
    (hw : S'.width = S.width) (hh : S'.height = S.height) (hP : IsTensor R S P)
    (hv : P.HasVerticalEnds) (hR : R.IsProjImmersed) :
    ∃ P' : TangleB m n, IsTensor R S' P' ∧ P'.HasVerticalEnds ∧ P'.width = P.width ∧
      P'.height = P.height ∧
      MovesIn (openBox P.width P.height) P.orientedCarrier P'.orientedCarrier := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hP
  obtain ⟨P', hv', hw', hh', hoc, hm⟩ := h.exists_moved hv (R.width, 0, 0)
    (e₄.trans (union_comm _ _)) (fun q hq => by
      refine ⟨fun hb => ?_, isProjImmersed_iff_forall_orientedCarrier.1 hR q hq⟩
      have h1 := (R.fst_mem_Ioo_of_mem_orientedCarrier hq).2
      have h2 := hb.1
      simp at h2
      linarith) fun x hx => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hx
      have := R.width_pos
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  exact ⟨P', ⟨e₁.trans hh.symm, by rw [hh', e₂], by rw [hw', e₃, hw],
    hoc.trans (union_comm _ _)⟩, hv', hw', hh', hm⟩

/-- A tangle may move on the left of another one. -/
theorem isTensor_left (h : MovesIn (openBox S.width S.height) S.orientedCarrier S'.orientedCarrier)
    (hw : S'.width = S.width) (hh : S'.height = S.height) (hP : IsTensor S R P)
    (hv : P.HasVerticalEnds) (hR : R.IsProjImmersed) :
    ∃ P' : TangleB m n, IsTensor S' R P' ∧ P'.HasVerticalEnds ∧ P'.width = P.width ∧
      P'.height = P.height ∧
      MovesIn (openBox P.width P.height) P.orientedCarrier P'.orientedCarrier := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hP
  obtain ⟨P', hv', hw', hh', hoc, hm⟩ := h.exists_moved hv 0 (by simpa using e₄) (by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨fun hb => ?_, isProjImmersed_iff_forall_orientedCarrier.1 hR q hq⟩
    have h1 := (R.fst_mem_Ioo_of_mem_orientedCarrier hq).1
    have h2 := hb.2.1
    simp at h2
    linarith) fun x hx => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hx
      have := R.width_pos
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  exact ⟨P', ⟨hh.trans e₁, by rw [hh', e₂, hh], by rw [hw', e₃, hw], by simpa [hw] using hoc⟩, hv',
    hw', hh', hm⟩

/-- Some components of a moving tangle may be reversed. -/
theorem exists_reverse {W : Set (ℝ × ℝ × ℝ)} {S S' : TangleB a c}
    (h : MovesIn W S.orientedCarrier S'.orientedCarrier) (hW : W ⊆ openBox S.width S.height)
    (hw : S'.width = S.width) (hh : S'.height = S.height) (s : Fin a → Bool) (r : Fin c → Bool) :
    ∃ (s' : Fin a → Bool) (r' : Fin c → Bool),
      MovesIn W (S.reverse s r).orientedCarrier (S'.reverse s' r').orientedCarrier := by
  obtain ⟨K, H, hK, hKW, hH, hHK, h1, hX⟩ := h
  have hB : IsotopyExtension.IsAmbientIsotopyRel (closedBox S.width S.height) H :=
    hH.of_fixed_off hHK (by rw [interior_closedBox]; exact hKW.trans hW)
  have hV : ((S.reverse s r).stageImage H hB 1).orientedCarrier =
      pushPair (H 1) '' (S.reverse s r).orientedCarrier := orientedCarrier_stageImage _ _ _ _
  obtain ⟨s', r', hr⟩ := exists_isReparam_reverse_of_carrier_eq (T := S')
    (T' := (S.reverse s r).stageImage H hB 1) hw hh (by
      have e (X : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
          Prod.fst '' (pushPair (H 1) '' X) = H 1 '' (Prod.fst '' X) := by
        rw [image_image, image_image]
        rfl
      rw [← image_fst_orientedCarrier, ← image_fst_orientedCarrier, hV, ← h1, e, e,
        image_fst_orientedCarrier, image_fst_orientedCarrier, carrier_reverse])
  refine ⟨s', r', K, H, hK, hKW, hH, hHK, hV.symm.trans hr.orientedCarrier_eq, fun u q hq => ?_⟩
  obtain h | h := mem_orientedCarrier_of_reverse hq
  · exact hX u q h
  · intro h0
    refine hX u _ h ?_
    have e : (pushPair (H u) (q.1, -q.2)).2 = -(pushPair (H u) q).2 := map_neg _ _
    rw [e, show proj (-(pushPair (H u) q).2) = -proj (pushPair (H u) q).2 from rfl, h0, neg_zero]

end MovesIn

end TangleB
