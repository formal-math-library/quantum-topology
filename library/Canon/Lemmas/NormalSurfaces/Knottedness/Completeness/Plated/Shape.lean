/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Cell

/-!
# Parts with the shape of plates refine their plates

When a part with the shape of a plate is a cap, its faces are discs and its lakes a sphere. Then the
paths and regions over its plate refine the boundary of the plate.

## Main results

* `PatternedComplex.CollapseSetting.exists_refinements`: the parts refine their plates.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv PlateData

/-- Subtypes of one property have as many classes. -/
theorem card_comap_congr {X : Type*} (s : Setoid X) {p q : X → Prop} (h : ∀ x, p x ↔ q x) :
    Nat.card (Quotient (s.comap (Subtype.val : {x // p x} → X))) =
      Nat.card (Quotient (s.comap (Subtype.val : {x // q x} → X))) := by
  obtain rfl : p = q := funext fun x => propext (h x)
  rfl

namespace CollapseSetting

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D) {k : Fin S.count}

/-- A mark on the chain is at an exit. -/
theorem isExit_of_mark_quad {x : Fin (S.part k).size}
    (hx : x ∈ (S.part k).quadDarts (S.out k)) (hm : (S.part k).mark x = true) :
    S.IsExit k ((S.part k).boundaryMate x) := by
  have h := S.shape k
  have hn := S.length_pos k
  obtain ⟨hhead, hlast⟩ := S.head_last k
  suffices (S.part k).boundaryMate x ∉ (S.part k).quadDarts (S.out k) from
    ⟨⟨h.kind_mate x (h.chain.kind_of_mem_quadDarts hx), this⟩,
      by rwa [boundaryMate_boundaryMate]⟩
  have he := h.chain.ends _ hhead _ hlast
  have hfollow : ∀ j (hj : j + 1 < (S.out k).length),
      (S.part k).mark ((S.part k).next (S.out k)[j + 1]) = false ∧
      (S.part k).boundaryMate ((S.part k).next ((S.part k).next
        ((S.part k).next ((S.out k)[j]'(by omega))))) = (S.part k).next (S.out k)[j + 1] :=
    fun j hj => h.chain.follows ((S.out k)[j]'(by omega), (S.out k)[j + 1])
      (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp [List.getElem_zip, List.getElem_tail]⟩)
  obtain ⟨m, hm', ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := S.quad_cases k hx
  · exact (h.face_ends _ (List.getElem_mem hm')).1.1.2
  · rcases Nat.eq_zero_or_pos m with rfl | hpos
    · by_cases hl : S.lakes k = 0
      · simp only [hl, decide_true, if_true] at he
        rw [he.1] at hm
        exact absurd hm (by decide)
      · exact (h.face_seams hl _ hhead _ hlast).1.1.2
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [(hfollow j hm').1] at hm
      exact absurd hm (by decide)
  · exact (h.face_ends _ (List.getElem_mem hm')).2.1.2
  · by_cases hlt : m + 1 < (S.out k).length
    · rw [← mark_boundaryMate, (hfollow m hlt).2, (hfollow m hlt).1] at hm
      exact absurd hm (by decide)
    · obtain rfl : m = (S.out k).length - 1 := by omega
      by_cases hl : S.lakes k = 0
      · simp only [hl, decide_true, if_true] at he
        rw [← mark_boundaryMate, he.2, he.1] at hm
        exact absurd hm (by decide)
      · exact (h.face_seams hl _ hhead _ hlast).2.1.2

/-- **A part with the shape of a plate has no loose mark.** -/
theorem hasClosedMarks_part : (S.part k).HasClosedMarks := by
  intro d hd
  have hpair : ∀ {u v}, (S.part k).Sector u v → (S.part k).kind u = .lake →
      (S.part k).kind v = .lake → u ≠ v →
      (∃ e, e ≠ u ∧ (S.part k).IsLineDart e ∧ (S.part k).turn.SameCycle u e) ∧
        ∃ e, e ≠ v ∧ (S.part k).IsLineDart e ∧ (S.part k).turn.SameCycle v e :=
    fun hs hu hv hne => ⟨⟨_, hne.symm, ⟨hs.2.1, hv⟩, hs.sameCycle⟩,
      ⟨_, hne, ⟨hs.1, hu⟩, hs.sameCycle.symm⟩⟩
  by_cases hq : d ∈ (S.part k).quadDarts (S.out k)
  · have hx := S.isExit_of_mark_quad hq hd.1
    have hst : S.IsStart k _ _ := .inr (.inl ⟨hx, rfl⟩)
    obtain ⟨l, z, hl, -, -, hz, hs, hne⟩ := S.exists_sector_next
      (S.plateCell_of_isStart k hst) (by rw [(S.exitImage_spec k hx).1]; decide)
    rw [hst.platePath_eq, S.lineFrom_singleton (.inr hx), List.getLast?_singleton] at hl
    obtain rfl := Option.some.inj hl
    rw [boundaryMate_boundaryMate] at hs hne
    exact (hpair hs hd.2 hz.1 hne).1
  obtain ⟨a, ha, hda⟩ := (S.isRim_plate_iff_mark ⟨hd.2, hq⟩).2 hd.1
  obtain ⟨y, hy⟩ := S.exists_isStart ha
  rcases exists_predecessor_or_head hda with ⟨x, hx⟩ | hhead
  · rcases hy with ⟨hyq, hya⟩ | ⟨hye, hya⟩ | ⟨A, B, hAB, rfl, hya⟩
    · rw [(show S.IsStart k a y from .inl ⟨hyq, hya⟩).platePath_eq,
        S.lineFrom_singleton (.inl hyq)] at hx
      simp at hx
    · rw [(show S.IsStart k a y from .inr (.inl ⟨hye, hya⟩)).platePath_eq,
        S.lineFrom_singleton (.inr hye)] at hx
      simp at hx
    · rw [(show S.IsStart k a _ from .inr (.inr ⟨A, B, hAB, rfl, hya⟩)).platePath_eq] at hx
      obtain ⟨u, hdu, -, hne, -, -, -, hu, -⟩ := rel_of_mem_zip_tail
        (lineFrom_spec ((S.shape k).not_lineStep_seg hAB)).2.2.1 _ hx
      exact (hpair hdu hd.2 hu.1 hne).1
  · rw [hy.head?, Option.mem_def] at hhead
    obtain rfl := Option.some.inj hhead
    have ha₀ : S.plateCell k ((C.plated D).next.symm a) :=
      (S.plateCell_next_iff k _).1 (by rwa [Equiv.apply_symm_apply])
    have hk₀ : (C.plated D).kind ((C.plated D).next.symm a) ≠ .glued := by
      rw [← (C.plated D).kind_next, ← next_apply, Equiv.apply_symm_apply]
      rcases hy with ⟨hyq, -⟩ | ⟨hye, rfl⟩ | ⟨A, B, hAB, -, rfl⟩
      exacts [absurd hyq hq, by rw [(S.exitImage_spec k hye).1]; decide,
        by rw [(S.lineDart_spec k hAB).1]; decide]
    obtain ⟨l, z, -, hz, hlo, hzo, hs, hne⟩ := S.exists_sector_next ha₀ hk₀
    rw [Equiv.apply_symm_apply] at hz
    obtain rfl := hz.right_unique hy
    exact (hpair hs ((S.shape k).kind_mate l hlo.1) hzo.1 hne).2

/-- A path lies in the region of its dart. -/
theorem sameRegion_plateFace {a : Fin (C.plated D).size} {e : Fin (S.part k).size}
    (he : e ∈ S.platePath k a) : (C.plated D).SameRegion a (S.plateFace k e) := by
  rcases S.mem_platePath_iff.1 he with ⟨hq, rfl⟩ | ⟨hx, rfl⟩ | ⟨hm, ho, ho', rfl⟩
  · rw [plateFace, if_pos hq]
    exact Perm.SameCycle.refl _ _
  · rw [plateFace, if_neg hx.1.2]
    have hst : S.IsStart k _ e := .inr (.inl ⟨hx, rfl⟩)
    obtain ⟨y, z, h⟩ := S.exists_isLiftAt k (S.plateCell_of_isStart k hst)
      (by rw [(S.exitImage_spec k hx).1]; decide)
    obtain rfl := h.isStart.right_unique hst
    exact h.2.2.2.1.symm
  · rw [plateFace, if_neg ho.2]
    exact (S.lineDart_cases k ((S.shape k).mark_line e ho ho' hm).1).2.symm

/-- The region of a chain dart holds the chain darts of its side. -/
theorem exists_sameCycle_of_sameRegion {x y : Fin (S.part k).size}
    (hx : x ∈ (S.part k).quadDarts (S.out k))
    (h : (C.plated D).SameRegion (S.plateFace k x) (S.plateFace k y))
    (hy : (S.part k).kind y = .lake) :
    y ∈ (S.part k).quadDarts (S.out k) ∧ (S.part k).next.SameCycle x y := by
  obtain ⟨m, hm, hc⟩ := S.quad_cases k hx
  have hm' : m < S.len k := lt_of_lt_of_le hm (Nat.le_add_right _ _)
  obtain ⟨j, hj⟩ : ∃ j, S.across (S.emb k x) = S.sideDart k m j := by
    rcases hc with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> exact ⟨_, e⟩
  rw [plateFace, if_pos hx, hj] at h
  obtain ⟨j', hj'⟩ := (S.exists_of_sameRegion k hm').2 _ h
  have hquad : y ∈ (S.part k).quadDarts (S.out k) := by
    by_contra hq
    rw [plateFace, if_neg hq] at hj'
    rcases S.faceDart_cases k ((S.shape k).face_lt y ⟨hy, hq⟩) with
      ⟨-, e⟩ | ⟨-, e⟩ | ⟨hA, hlt, e⟩ <;> rw [e] at hj'
    · exact S.sideDart_ne_coverDart hj'.symm
    · exact S.sideDart_ne_coverDart hj'.symm
    · have := (S.sideDart_inj hlt hm' hj').2.1
      omega
  refine ⟨hquad, ?_⟩
  rw [plateFace, if_pos hquad] at hj'
  have hcycle : ∀ {u i j}, u ∈ (S.part k).quadDarts (S.out k) →
      S.across (S.emb k u) = S.sideDart k i j → ∀ hi : i < (S.out k).length,
      (S.part k).next.SameCycle (S.out k)[i] u := by
    intro u i j hu e hi
    obtain ⟨m', hm'', hc⟩ := S.quad_cases k hu
    have hlt' : m' < S.len k := lt_of_lt_of_le hm'' (Nat.le_add_right _ _)
    have hi' : i < S.len k := lt_of_lt_of_le hi (Nat.le_add_right _ _)
    rcases hc with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ <;>
      obtain rfl := (S.sideDart_inj hlt' hi' (e'.symm.trans e)).2.1
    · exact Perm.SameCycle.refl _ _
    · exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
    · exact Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
    · exact Perm.sameCycle_apply_right.2
        (Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)))
  exact (hcycle hx hj hm).symm.trans (hcycle hquad hj' hm)

/-- Off the chain the regions of the plate are the faces. -/
theorem sameRegion_plateFace_iff (hcap : (S.part k).IsCap (S.out k) (S.lakes k))
    {x y : Fin (S.part k).size} (hx : (S.part k).IsOffChain (S.out k) x) :
    (S.part k).kind y = .lake ∧ (C.plated D).SameRegion (S.plateFace k x) (S.plateFace k y) ↔
      (S.part k).faceSetoid x y := by
  constructor
  · rintro ⟨hk, h⟩
    have hq : y ∉ (S.part k).quadDarts (S.out k) := fun hq =>
      hx.2 (S.exists_sameCycle_of_sameRegion hq h.symm hx.1).1
    rw [plateFace, if_neg hx.2, plateFace, if_neg hq] at h
    exact S.faceSetoid_part_of_face_eq hcap hx ⟨hk, hq⟩ (S.eq_of_sameRegion_faceDart k
      ((S.shape k).face_lt x hx) ((S.shape k).face_lt y ⟨hk, hq⟩) h)
  · intro h
    have hk := (kind_lake_iff_of_faceSetoid h).1 hx.1
    have hq : y ∉ (S.part k).quadDarts (S.out k) := fun hq =>
      hx.2 (((S.shape k).chain.mem_quadDarts_iff_of_faceSetoid h).2 hq)
    refine ⟨hk, ?_⟩
    rw [plateFace, if_neg hx.2, plateFace, if_neg hq, (S.faceSetoid_emb hcap h hx).2.1]
    exact Perm.SameCycle.refl _ _

/-- The region of a dart of a plate has a lake of the part in it. -/
theorem exists_lake_sameRegion {a : Fin (C.plated D).size} (ha : S.plateCell k a) :
    ∃ e, (S.part k).kind e = .lake ∧ (C.plated D).SameRegion a (S.plateFace k e) := by
  obtain ⟨y, hy⟩ := S.exists_isStart ha
  have hmem : y ∈ S.platePath k a := List.mem_of_mem_head? (hy.head?)
  exact ⟨y, (S.isRim_plate_iff.1 ⟨a, ha, hmem⟩).1, S.sameRegion_plateFace hmem⟩

/-- The counts in the region of a dart of a plate. -/
theorem euler_plate (hcap : (S.part k).IsCap (S.out k) (S.lakes k)) {a : Fin (C.plated D).size}
    (ha : S.plateCell k a) :
    2 * Nat.card (Quotient ((Perm.SameCycle.setoid (S.part k).next).comap (Subtype.val :
        {e // (S.part k).kind e = .lake ∧ (C.plated D).SameRegion a (S.plateFace k e)} →
          Fin (S.part k).size))) +
      2 * Nat.card (Quotient ((Perm.SameCycle.setoid (S.part k).turn).comap (Subtype.val :
        {e // (S.part k).kind e = .lake ∧ (C.plated D).SameRegion a (S.plateFace k e) ∧
          ∀ n, ¬ (S.part k).IsRim (S.plateCell k) (S.platePath k)
            ((⇑(S.part k).turn)^[n] e)} → Fin (S.part k).size))) =
      Nat.card {e // (S.part k).kind e = .lake ∧ (C.plated D).SameRegion a (S.plateFace k e) ∧
        ¬ (S.part k).IsRim (S.plateCell k) (S.platePath k) e} + 2 := by
  obtain ⟨e, hek, hae⟩ := S.exists_lake_sameRegion ha
  have hiff : ∀ x, (C.plated D).SameRegion a (S.plateFace k x) ↔
      (C.plated D).SameRegion (S.plateFace k e) (S.plateFace k x) :=
    fun x => ⟨hae.symm.trans, hae.trans⟩
  by_cases hq : e ∈ (S.part k).quadDarts (S.out k)
  · have hall : ∀ x, (S.part k).kind x = .lake → (C.plated D).SameRegion a (S.plateFace k x) →
        x ∈ (S.part k).quadDarts (S.out k) ∧ (S.part k).next.SameCycle e x :=
      fun x hk hx => S.exists_sameCycle_of_sameRegion hq ((hiff x).1 hx) hk
    have hrim : ∀ x, (S.part k).kind x = .lake → (C.plated D).SameRegion a (S.plateFace k x) →
        (S.part k).IsRim (S.plateCell k) (S.platePath k) x :=
      fun x hk hx => S.isRim_plate_iff.2 ⟨hk, .inl (hall x hk hx).1⟩
    have h₁ : IsEmpty {x // (S.part k).kind x = .lake ∧
        (C.plated D).SameRegion a (S.plateFace k x) ∧
          ¬ (S.part k).IsRim (S.plateCell k) (S.platePath k) x} :=
      ⟨fun x => x.2.2.2 (hrim x.1 x.2.1 x.2.2.1)⟩
    have h₂ : IsEmpty {x // (S.part k).kind x = .lake ∧
        (C.plated D).SameRegion a (S.plateFace k x) ∧
          ∀ n, ¬ (S.part k).IsRim (S.plateCell k) (S.platePath k)
            ((⇑(S.part k).turn)^[n] x)} :=
      ⟨fun x => x.2.2.2 0 (hrim x.1 x.2.1 x.2.2.1)⟩
    have hone : Nat.card (Quotient ((Perm.SameCycle.setoid (S.part k).next).comap (Subtype.val :
        {e // (S.part k).kind e = .lake ∧ (C.plated D).SameRegion a (S.plateFace k e)} →
          Fin (S.part k).size))) = 1 := by
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk _ ⟨e, hek, hae⟩⟩⟩
      induction p, q using Quotient.inductionOn₂ with
      | h x y =>
        exact Quotient.sound ((hall x.1 x.2.1 x.2.2).2.symm.trans (hall y.1 y.2.1 y.2.2).2)
    rw [hone, Nat.card_of_isEmpty, Nat.card_of_isEmpty]
  have he : (S.part k).IsOffChain (S.out k) e := ⟨hek, hq⟩
  have hface : ∀ x, (S.part k).kind x = .lake ∧ (C.plated D).SameRegion a (S.plateFace k x) ↔
      (S.part k).faceSetoid e x := fun x => by
    rw [hiff x]
    exact S.sameRegion_plateFace_iff hcap he
  have hoff : ∀ x, (S.part k).faceSetoid e x → (S.part k).IsOffChain (S.out k) x := fun x hx =>
    ⟨(kind_lake_iff_of_faceSetoid hx).1 hek,
      fun h => hq (((S.shape k).chain.mem_quadDarts_iff_of_faceSetoid hx).2 h)⟩
  have hin : ∀ x, (S.part k).faceSetoid e x → ∀ n,
      (∀ i < n, (S.part k).mark ((⇑(S.part k).turn)^[i] x) = false) →
      (S.part k).faceSetoid e ((⇑(S.part k).turn)^[n] x) := by
    intro x hx n hn
    induction n with
    | zero => exact hx
    | succ n ih =>
      have h := ih fun i hi => hn i (by omega)
      have hu := hn n (by omega)
      have hk := (hoff _ h).1
      rw [Function.iterate_succ_apply', turn_apply]
      exact Setoid.trans' _ (Setoid.trans' _ h
        (faceSetoid_boundaryMate hk ((S.shape k).kind_mate _ hk) hu))
        (faceSetoid_next ((S.shape k).kind_mate _ hk))
  have hfree : ∀ x, (S.part k).kind x = .lake ∧
      ((C.plated D).SameRegion a (S.plateFace k x) ∧
        ∀ n, ¬ (S.part k).IsRim (S.plateCell k) (S.platePath k) ((⇑(S.part k).turn)^[n] x)) ↔
      (S.part k).faceSetoid e x ∧ ∀ n, (S.part k).mark ((⇑(S.part k).turn)^[n] x) = false := by
    intro x
    rw [← and_assoc, hface]
    refine and_congr_right fun hx => ⟨fun h n => ?_, fun h n hr => ?_⟩
    · induction n using Nat.strong_induction_on with
      | _ n ih =>
        have := h n
        rw [S.isRim_plate_iff_mark (hoff _ (hin x hx n ih))] at this
        exact Bool.not_eq_true _ ▸ this
    · rw [S.isRim_plate_iff_mark (hoff _ (hin x hx n fun i _ => h i)), h n] at hr
      exact Bool.false_ne_true hr
  have hinner : ∀ x, (S.part k).kind x = .lake ∧ ((C.plated D).SameRegion a (S.plateFace k x) ∧
      ¬ (S.part k).IsRim (S.plateCell k) (S.platePath k) x) ↔
      (S.part k).faceSetoid e x ∧ (S.part k).mark x = false := by
    intro x
    rw [← and_assoc, hface]
    exact and_congr_right fun hx => by rw [S.isRim_plate_iff_mark (hoff x hx), Bool.not_eq_true]
  rw [card_comap_congr _ hface, card_comap_congr _ hfree,
    Nat.card_congr (Equiv.subtypeEquivRight hinner)]
  exact hcap.two_mul_faceCount hek hq

variable (k)

/-- **The path of an edge from the other end.** -/
theorem platePath_flip {a : Fin (C.plated D).size} (ha : S.plateCell k a) :
    S.platePath k ((C.plated D).flip a) =
      ((S.platePath k a).reverse).map (S.part k).boundaryMate := by
  obtain ⟨y, hy⟩ := S.exists_isStart ha
  rw [hy.platePath_eq]
  rcases hy with ⟨hq, rfl⟩ | ⟨hx, rfl⟩ | ⟨A, B, hAB, rfl, rfl⟩
  · rw [S.lineFrom_singleton (.inl hq)]
    by_cases hq' : (S.part k).boundaryMate y ∈ (S.part k).quadDarts (S.out k)
    · have hst : S.IsStart k ((C.plated D).flip (S.across (S.emb k y)))
          ((S.part k).boundaryMate y) := .inl ⟨hq', S.across_boundaryMate k hq hq'⟩
      rw [hst.platePath_eq, S.lineFrom_singleton (.inl hq')]
      rfl
    · have hx : S.IsExit k ((S.part k).boundaryMate y) :=
        ⟨⟨(S.shape k).kind_mate y ((S.shape k).chain.kind_of_mem_quadDarts hq), hq'⟩,
          by rwa [boundaryMate_boundaryMate]⟩
      have hst : S.IsStart k ((C.plated D).flip (S.across (S.emb k y)))
          ((S.part k).boundaryMate y) :=
        .inr (.inl ⟨hx, by rw [exitImage, boundaryMate_boundaryMate]⟩)
      rw [hst.platePath_eq, S.lineFrom_singleton (.inr hx)]
      rfl
  · have hst : S.IsStart k ((C.plated D).flip (S.exitImage k y))
        ((S.part k).boundaryMate y) :=
      .inl ⟨hx.2, by rw [exitImage, (C.plated D).flip_flip]⟩
    rw [hst.platePath_eq, S.lineFrom_singleton (.inl hx.2), S.lineFrom_singleton (.inr hx)]
    rfl
  · have hst : S.IsStart k ((C.plated D).flip (S.lineDart k A B)) (S.seg k B A) :=
      .inr (.inr ⟨B, A, HasPlateShape.isPlateLine_symm hAB, rfl,
        (S.lineDart_spec k hAB).2.2.symm⟩)
    rw [hst.platePath_eq, (S.shape k).lineFrom_seg_reverse hAB]

/-- **The paths follow one another as the edges do.** -/
theorem isRimStep_next {a : Fin (C.plated D).size} (ha : S.plateCell k a)
    {z b : Fin (S.part k).size} (hz : z ∈ (S.platePath k a).getLast?)
    (hb : b ∈ (S.platePath k ((C.plated D).next a)).head?) :
    (S.part k).IsRimStep ((S.part k).IsRim (S.plateCell k) (S.platePath k)) z b := by
  by_cases hk : (C.plated D).kind a = .glued
  · obtain ⟨y, hy⟩ := S.exists_isStart ha
    rcases hy with ⟨hq, rfl⟩ | ⟨hx, rfl⟩ | ⟨A, B, hAB, rfl, rfl⟩
    · have hst : S.IsStart k _ y := .inl ⟨hq, rfl⟩
      have hq' := (S.shape k).chain.next_mem_quadDarts_iff.2 hq
      have hst' : S.IsStart k ((C.plated D).next (S.across (S.emb k y)))
          ((S.part k).next y) := .inl ⟨hq', (S.next_across hq).symm⟩
      rw [hst.platePath_eq, S.lineFrom_singleton (.inl hq)] at hz
      rw [hst'.platePath_eq, S.lineFrom_singleton (.inl hq')] at hb
      simp only [List.getLast?_singleton, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hz hb
      subst hz hb
      exact ⟨0, rfl, ⟨_, S.plateCell_of_isStart k hst', S.mem_platePath_iff.2
        (.inl ⟨hq', (S.next_across hq).symm⟩)⟩, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    · exact absurd hk (by rw [(S.exitImage_spec k hx).1]; decide)
    · exact absurd hk (by rw [(S.lineDart_spec k hAB).1]; decide)
  · obtain ⟨l, w, hl, hw, hlo, -, hs, -⟩ := S.exists_sector_next ha hk
    rw [hl, Option.mem_def] at hz
    rw [hw.head?, Option.mem_def] at hb
    obtain rfl := Option.some.inj hz
    obtain rfl := Option.some.inj hb
    exact (S.shape k).isRimStep_of_sector (fun x hx => S.isRim_plate_iff_mark hx) hlo hs

/-- **The lakes of one region are joined off the rim.** -/
theorem eqvGen_of_sameRegion_plateFace (hcap : (S.part k).IsCap (S.out k) (S.lakes k))
    {e e' : Fin (S.part k).size} (he : (S.part k).kind e = .lake)
    (he' : (S.part k).kind e' = .lake)
    (h : (C.plated D).SameRegion (S.plateFace k e) (S.plateFace k e')) :
    Relation.EqvGen (fun x y => (S.part k).kind x = .lake ∧ (y = (S.part k).next x ∨
      (¬ (S.part k).IsRim (S.plateCell k) (S.platePath k) x ∧ y = (S.part k).boundaryMate x)))
      e e' := by
  set R := fun x y => (S.part k).kind x = .lake ∧ (y = (S.part k).next x ∨
    (¬ (S.part k).IsRim (S.plateCell k) (S.platePath k) x ∧ y = (S.part k).boundaryMate x))
  by_cases hq : e ∈ (S.part k).quadDarts (S.out k)
  · obtain ⟨-, hc⟩ := S.exists_sameCycle_of_sameRegion hq h he'
    obtain ⟨n, rfl⟩ := hc.exists_nat_pow_eq
    clear h hc he'
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      refine .trans _ _ _ ih (.rel _ _ ⟨?_, .inl (by rw [pow_succ', Perm.mul_apply])⟩)
      clear ih
      induction n with
      | zero => exact he
      | succ n ih => rwa [pow_succ', Perm.mul_apply, next_apply, (S.part k).kind_next]
  · have hf := (S.sameRegion_plateFace_iff hcap ⟨he, hq⟩).1 ⟨he', h⟩
    suffices ∀ u v, (S.part k).faceSetoid u v → u ∉ (S.part k).quadDarts (S.out k) →
        Relation.EqvGen R u v from this e e' hf hq
    intro u v huv
    induction huv with
    | rel u v huv =>
      intro hu
      obtain ⟨hk, -, rfl | ⟨hm, rfl⟩⟩ := huv
      · exact .rel _ _ ⟨hk, .inl rfl⟩
      · exact .rel _ _ ⟨hk, .inr ⟨fun hr => by
          rw [S.isRim_plate_iff_mark ⟨hk, hu⟩, hm] at hr
          exact Bool.false_ne_true hr, rfl⟩⟩
    | refl => exact fun _ => .refl _
    | symm u v huv ih =>
      exact fun hv => .symm _ _ (ih fun hu =>
        hv (((S.shape k).chain.mem_quadDarts_iff_of_faceSetoid huv).1 hu))
    | trans u v w huv _ ih ih' =>
      exact fun hu => .trans _ _ _ (ih hu) (ih' fun hv =>
        hu (((S.shape k).chain.mem_quadDarts_iff_of_faceSetoid huv).2 hv))


/-- **A part that is a cap refines its plate.** -/
theorem isRefinement_plate (hcap : (S.part k).IsCap (S.out k) (S.lakes k)) :
    IsRefinement (S.plateCell k) (S.platePath k) (S.plateFace k) where
  cell_flip := S.plateCell_flip_iff k
  cell_next := S.plateCell_next_iff k
  kind_mate := (S.shape k).kind_mate
  path_ne_nil a ha := by
    obtain ⟨y, hy⟩ := S.exists_isStart ha
    intro e
    simpa [e] using hy.head?
  kind_path a ha e he := (S.isRim_plate_iff.1 ⟨a, ha, he⟩).1
  eq_of_mem_path a b ha hb e h h' := by
    rcases S.mem_platePath_iff.1 h with ⟨hq, rfl⟩ | ⟨hx, rfl⟩ | ⟨-, ho, ho', rfl⟩ <;>
      rcases S.mem_platePath_iff.1 h' with ⟨hq', rfl⟩ | ⟨hx', rfl⟩ | ⟨-, hp, hp', rfl⟩
    exacts [rfl, absurd hq hx'.1.2, absurd hq hp.2, absurd hq' hx.1.2, rfl, absurd hx.2 hp'.2,
      absurd hq' ho.2, absurd hx'.2 ho'.2, rfl]
  nodup_path a ha := by
    obtain ⟨y, hy⟩ := S.exists_isStart ha
    rw [hy.platePath_eq]
    rcases hy with ⟨hq, -⟩ | ⟨hx, -⟩ | ⟨A, B, hAB, rfl, -⟩
    · rw [S.lineFrom_singleton (.inl hq)]; exact List.nodup_singleton _
    · rw [S.lineFrom_singleton (.inr hx)]; exact List.nodup_singleton _
    · exact (lineFrom_spec ((S.shape k).not_lineStep_seg hAB)).1
  path_flip _ ha := S.platePath_flip k ha
  step a ha p hp := by
    obtain ⟨y, hy⟩ := S.exists_isStart ha
    rw [hy.platePath_eq] at hp
    rcases hy with ⟨hq, -⟩ | ⟨hx, -⟩ | ⟨A, B, hAB, rfl, -⟩
    · simp [S.lineFrom_singleton (.inl hq)] at hp
    · simp [S.lineFrom_singleton (.inr hx)] at hp
    · obtain ⟨-, -, -, ho, -, -, -, -, hs⟩ := (S.shape k).lineStep_spec
        (rel_of_mem_zip_tail (lineFrom_spec ((S.shape k).not_lineStep_seg hAB)).2.2.1 p hp)
      exact (S.shape k).isRimStep_of_sector (fun x hx => S.isRim_plate_iff_mark hx) ho hs
  step_next _ ha _ hz _ hb := S.isRimStep_next k ha hz hb
  face_cell e he := by
    by_cases hq : e ∈ (S.part k).quadDarts (S.out k)
    · rw [plateFace, if_pos hq]
      exact S.plateCell_of_isStart k (.inl ⟨hq, rfl⟩)
    · rw [plateFace, if_neg hq]
      rcases S.faceDart_cases k ((S.shape k).face_lt e ⟨he, hq⟩) with
        ⟨-, e'⟩ | ⟨-, e'⟩ | ⟨-, hlt, e'⟩ <;> rw [e']
      · exact ⟨0, lt_of_lt_of_le (S.length_pos k) (Nat.le_add_right _ _), .inr ⟨_, rfl⟩⟩
      · exact ⟨0, lt_of_lt_of_le (S.length_pos k) (Nat.le_add_right _ _), .inr ⟨_, rfl⟩⟩
      · exact ⟨_, hlt, .inl ⟨_, rfl⟩⟩
  face_next e he := by
    by_cases hq : e ∈ (S.part k).quadDarts (S.out k)
    · rw [plateFace, if_pos hq, plateFace,
        if_pos ((S.shape k).chain.next_mem_quadDarts_iff.2 hq), ← S.next_across hq]
      exact ⟨1, by rw [zpow_one]⟩
    · rw [plateFace, if_neg hq, plateFace,
        if_neg (fun h => hq ((S.shape k).chain.next_mem_quadDarts_iff.1 h)),
        (S.shape k).face_next e ⟨he, hq⟩]
      exact Perm.SameCycle.refl _ _
  face_mate e he hr := by
    have hq : e ∉ (S.part k).quadDarts (S.out k) := fun hq =>
      hr (S.isRim_plate_iff.2 ⟨he, .inl hq⟩)
    obtain ⟨ho, hf⟩ := (S.shape k).face_mate e ⟨he, hq⟩
      (Bool.not_eq_true _ ▸ fun hm => hr (S.isRim_plate_iff.2 ⟨he, .inr hm⟩))
    rw [plateFace, if_neg hq, plateFace, if_neg ho.2, hf]
    exact Perm.SameCycle.refl _ _
  face_path a ha e he := S.sameRegion_plateFace he
  face_connected _ _ he he' h := S.eqvGen_of_sameRegion_plateFace k hcap he he' h
  euler _ ha := S.euler_plate hcap ha
  potential ω hω hsum := hcap.exists_lakePotential S.hasClosedMarks_part ω hω hsum

/-- **Parts that are caps refine their plates**, each plate a cell. -/
theorem exists_refinements (hcap : ∀ k, (S.part k).IsCap (S.out k) (S.lakes k)) :
    ∃ R : S.Refinements, ∀ k, R.cell k = S.plateCell k := by
  refine ⟨{ cell := S.plateCell
            path := S.platePath
            face := S.plateFace
            isRefinement := fun k => S.isRefinement_plate k (hcap k)
            not_cell_old := ?_
            exists_cell := ?_
            eq_of_cell := ?_
            path_across := ?_
            mark_path := ?_
            isRim_of_mark := ?_ }, fun k => rfl⟩
  · rintro k d hd ⟨m, -, ⟨j, e⟩ | ⟨b, e⟩⟩ <;>
      simp [S.old_of_mem hd, sideDart, coverDart] at e
  · intro a ha
    obtain ⟨v, rfl⟩ := D.dartNumber.surjective a
    rcases v with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, b⟩
    · exact absurd (S.old_of_mem hd) (ha d hd)
    · obtain ⟨k, m, hm, rfl⟩ := S.exists_index i
      exact ⟨k, m, hm, .inl ⟨j, rfl⟩⟩
    · obtain ⟨k, m, hm, rfl⟩ := S.exists_index i
      exact ⟨k, m, hm, .inr ⟨b, rfl⟩⟩
  · rintro k l a ⟨m, hm, ⟨j, rfl⟩ | ⟨b, rfl⟩⟩ ⟨m', hm', ⟨j', e⟩ | ⟨b', e⟩⟩
    · exact (S.sideDart_inj hm hm' e).1
    · exact absurd e S.sideDart_ne_coverDart
    · exact absurd e.symm S.sideDart_ne_coverDart
    · exact (S.coverDart_inj hm hm' e).1
  · intro k x hx
    have hst : S.IsStart k _ x := .inl ⟨hx, rfl⟩
    exact ⟨S.plateCell_of_isStart k hst,
      hst.platePath_eq.trans (S.lineFrom_singleton (.inl hx))⟩
  · intro k a _ e he ho ho'
    rcases S.mem_platePath_iff.1 he with ⟨hq, -⟩ | ⟨hx, -⟩ | ⟨hm, -, -, rfl⟩
    · exact absurd hq ho.2
    · exact absurd hx.2 ho'.2
    · rw [← S.mark_emb k e ho ho', hm,
        (S.lineDart_spec k ((S.shape k).mark_line e ho ho' hm).1).2.1]
  · intro k e he hm
    refine (S.isRim_plate_iff_mark he).2 ?_
    by_cases hq : (S.part k).boundaryMate e ∈ (S.part k).quadDarts (S.out k)
    · exact IsExit.mark_eq ⟨he, hq⟩
    · rw [S.mark_emb k e he ⟨(S.shape k).kind_mate e he.1, hq⟩, hm]

end CollapseSetting

end NormalSurfaces.Knottedness.PatternedComplex
