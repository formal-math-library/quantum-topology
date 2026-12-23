/-
The disc of a glued pattern.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.LakeData
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Components
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Crossings
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.GluedExact
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.CaseCrossing
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscExact

/-!
# The disc of a glued pattern

A step along the disc of the complex with plates is followed in the glued pattern by a walk in one
component: kept points by themselves, points of a plate by the points that stand for them. So all
points on kept darts and in lakes are in one component. As the glued pattern is exact, that
component is a disc with its points and arcs in the lakes and on kept darts.

## Main results

* `PatternedComplex.CollapseSetting.Refinements.IsLift.exists_disc`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

namespace Pattern

variable {C : PatternedComplex} {T : C.Pattern}

/-- A part with all points in the lakes is a copy in the lakes. -/
theorem isLakeCopy_part {keep : Point T.count → Prop} (h : T.IsPartition keep)
    (hall : ∀ p : Point T.count, C.kind p.1 = .lake → keep p) :
    (Pattern.part h).IsLakeCopy T := by
  have hval : ∀ q : Point (Pattern.part h).count, C.kind q.1 = .lake →
      (oldPoint keep q).2.1 = q.2.1 := fun q hq =>
    (partCount_and_val_oldPoint fun i => hall ⟨q.1, i⟩ hq).2 q.2
  refine ⟨fun d hd => (partCount_and_val_oldPoint fun i => hall ⟨d, i⟩ hd).1,
    fun q p hp h₁ h₂ => ?_⟩
  have hq : C.kind q.1 = .lake := h₁ ▸ hp
  have e : oldPoint keep q = p := Point.ext_val h₁ ((hval q hq).trans h₂)
  have e' := (oldPoint_partArc h q).trans (congrArg T.arc e)
  exact ⟨congrArg Sigma.fst e',
    (hval _ (((Pattern.part h).kind_arc q).trans hq)).symm.trans
      (congrArg (fun x : Point T.count => x.2.1) e')⟩

end Pattern

namespace CollapseSetting.Refinements.IsLift

variable {C : PatternedComplex} {D : C.PlateData} {S : C.CollapseSetting D} {R : S.Refinements}
  {P : (C.plated D).Pattern} {hP g : Place P.count → ℤ} {Q : ∀ k, (S.part k).Pattern}
  {H G : ∀ k, Place (Q k).count → ℤ} {T : C.Pattern}

/-- A kept point lies over itself, a point of a part over the points of the plate for which it
stands. -/
private def IsOver (R : S.Refinements) (hP : Place P.count → ℤ) (Q : ∀ k, (S.part k).Pattern)
    (t : Point T.count) (s : Point P.count) : Prop :=
  (t.1 ∈ D.kept ∧ IsPointOver S.old t s) ∨
    ∃ k, R.cell k s.1 ∧ ∃ p : Point (Q k).count, (S.part k).kind p.1 = .lake ∧
      IsRefinement.StandsFor (R.cell k) (R.path k) (R.face k) P hP p s ∧
        IsPointOver (S.emb k) p t

variable (hT : R.IsLift P hP g Q H G T)
include hT

/-- A point of a part has a point over it. -/
private theorem exists_pointOver (k : Fin S.count) (p : Point (Q k).count) :
    ∃ t : Point T.count, IsPointOver (S.emb k) p t :=
  (hT.glued.isCarrying S k).exists_point trivial

/-- Joined points of a part are joined. -/
private theorem joined_emb {k : Fin S.count} {p q : Point (Q k).count} {t u : Point T.count}
    (hpq : (Q k).joinedSetoid p q) (ht : IsPointOver (S.emb k) p t)
    (hu : IsPointOver (S.emb k) q u) : T.joinedSetoid t u := by
  induction hpq generalizing t u with
  | rel x y hxy =>
    rcases hxy with rfl | rfl | rfl
    · rw [hu.right_unique (hT.glued.arc_emb k x t ht)]
      exact T.joined_arc t
    · rw [hu.right_unique (ht.flipPoint (S.emb_flip k _).symm (hT.glued.count_emb k _))]
      exact T.joined_flipPoint t
    · by_cases hx : (S.part k).kind x.1 = .glued
      · have hq : x.1 ∉ (S.part k).quadDarts (S.out k) := fun hq => by
          rw [(S.chain_dart k hq).2.2.2] at hx
          cases hx
        rw [hu.right_unique (ht.gluePoint (S.emb_glue k _ hq).symm (S.kind_emb k _ hq).symm
          (hT.glued.count_emb k _))]
        exact T.joined_gluePoint t
      · rw [(Q k).gluePoint_eq_self hx] at hu
        rw [hu.right_unique ht]
  | refl x =>
    rw [hu.right_unique ht]
  | symm x y _ ih => exact Setoid.symm' _ (ih hu ht)
  | trans x y z _ _ ih ih' =>
    obtain ⟨v, hv⟩ := hT.exists_pointOver k y
    exact Setoid.trans' _ (ih ht hv) (ih' hv hu)

/-- The points over one point are in one component. -/
private theorem joined_of_isOver {t u : Point T.count} {s : Point P.count}
    (ht : IsOver R hP Q t s) (hu : IsOver R hP Q u s) : T.joinedSetoid t u := by
  rcases ht with ⟨hk, ht⟩ | ⟨k, hc, p, hp, hps, ht⟩ <;>
    rcases hu with ⟨hk', hu⟩ | ⟨l, hc', q, hq, hqs, hu⟩
  · rw [show t = u from Point.ext_val (S.old_inj hk hk' (ht.1.symm.trans hu.1))
      (ht.2.symm.trans hu.2)]
  · exact absurd (ht.1 ▸ hc') (R.not_cell_old l _ hk)
  · exact absurd (hu.1 ▸ hc) (R.not_cell_old k _ hk')
  · obtain rfl := R.eq_of_cell k l _ hc hc'
    exact hT.joined_emb
      ((hT.pushed k).joined_of_standsFor (R.isRefinement k) hT.depth hp hq hps hqs) ht hu

/-- Every point has a point over it. -/
private theorem exists_isOver (s : Point P.count) : ∃ t : Point T.count, IsOver R hP Q t s := by
  by_cases ho : ∃ d ∈ D.kept, S.old d = s.1
  · obtain ⟨d, hd, e⟩ := ho
    exact ⟨⟨d, ⟨s.2.1, by rw [← hT.glued.count_old d hd, e]; exact s.2.2⟩⟩,
      .inl ⟨hd, e.symm, rfl⟩⟩
  · obtain ⟨k, hc⟩ := R.exists_cell s.1 fun d hd e => ho ⟨d, hd, e⟩
    obtain ⟨p, hp, -, -, hs⟩ := (hT.pushed k).exists_rimPoint (R.isRefinement k) hc
    obtain ⟨t, ht⟩ := hT.exists_pointOver k p
    exact ⟨t, .inr ⟨k, hc, p, hp, hs, ht⟩⟩

/-- A point in a lake lies over a point. -/
private theorem exists_isOver_of_lake {t : Point T.count} (ht : C.kind t.1 = .lake) :
    ∃ s, IsOver R hP Q t s := by
  rcases lake_cases S ht with hk | ⟨k, x, hx, e⟩
  · exact ⟨⟨S.old t.1, ⟨t.2.1, by rw [hT.glued.count_old _ hk]; exact t.2.2⟩⟩,
      .inl ⟨hk, rfl, rfl⟩⟩
  have h := R.isRefinement k
  let p : Point (Q k).count := ⟨x, ⟨t.2.1, by rw [← hT.glued.count_emb, e]; exact t.2.2⟩⟩
  obtain ⟨s, hs⟩ := (hT.pushed k).exists_standsFor h hT.depth (p := p) hx.1
  refine ⟨s, .inr ⟨k, ?_, p, hx.1, hs, e.symm, rfl⟩⟩
  have hle : p.2.1 + 1 ≤ IsRefinement.refCount P hP (R.cell k) (R.path k) (R.face k) x := by
    rw [← (hT.pushed k).count_lake x hx.1]
    exact p.2.2
  have key : ∀ i, i ≤ IsRefinement.refCount P hP (R.cell k) (R.path k) (R.face k) x →
      ∀ z : Place P.count, P.faceSetoid (IsRefinement.refGap P hP (R.cell k) (R.path k) (R.face k)
        x i) z → R.cell k z.1 := fun i hi z hz =>
    h.cell_of_sameRegion (h.face_cell _ hx.1)
      ((h.sameRegion_refGap hT.depth hx.1 i hi).trans (IsHeight.sameRegion_of_faceSetoid hz))
  rcases hs with ⟨-, b⟩ | ⟨-, b⟩
  · exact key _ hle s.place b
  · exact key _ (Nat.le_of_succ_le hle) s.place b

/-- From a kept point to the side of a plate glued to it. -/
private theorem joined_gluePoint_of_isOver {t u : Point T.count} {s : Point P.count}
    (hk : t.1 ∈ D.kept) (ht : IsPointOver S.old t s)
    (hu : IsOver R hP Q u (P.gluePoint s)) : T.joinedSetoid t u := by
  have hgs : (C.plated D).kind s.1 = C.kind t.1 := by rw [ht.1, S.kind_old hk]
  by_cases hgl : C.kind t.1 = .glued
  swap
  · rw [P.gluePoint_eq_self (hgs.trans_ne hgl)] at hu
    exact hT.joined_of_isOver (.inl ⟨hk, ht⟩) hu
  refine Setoid.trans' _ (T.joined_gluePoint t) (hT.joined_of_isOver ?_ hu)
  by_cases hg : C.glue t.1 ∈ D.kept
  · exact .inl ⟨by rwa [T.fst_gluePoint], ht.gluePoint (S.glue_old hk hg) (S.kind_old hk)
      (hT.glued.count_old _ hk)⟩
  obtain ⟨k, p, hp, hpt, hps⟩ := hT.glued.exists_chain_point hk hg ht
  obtain ⟨hc, hpath⟩ := R.path_across k p.1 hp
  have hxk := (S.chain_dart k hp).2.2.2
  obtain ⟨i, hi, hs, -⟩ := (hT.pushed k).refGap_matePoint (R.isRefinement k) (p := p) hxk hc
    (by simp [hpath])
  refine .inr ⟨k, hps.1 ▸ hc, p, hxk, ?_, hpt⟩
  rwa [show P.gluePoint s = ⟨S.across (S.emb k p.1), i⟩ from
    Point.ext_val hps.1 (hps.2.trans hi.symm)]

/-- Along the disc of the complex with plates the points over stay in one component. -/
private theorem joined_of_eqvGen {s s' : Point P.count} (h : P.joinedSetoid s s')
    {t u : Point T.count} (ht : IsOver R hP Q t s) (hu : IsOver R hP Q u s') :
    T.joinedSetoid t u := by
  induction h generalizing t u with
  | refl s => exact hT.joined_of_isOver ht hu
  | symm s s' _ ih => exact Setoid.symm' _ (ih hu ht)
  | trans s s' s'' _ _ ih ih' =>
    obtain ⟨v, hv⟩ := hT.exists_isOver s'
    exact Setoid.trans' _ (ih ht hv) (ih' hv hu)
  | rel s s' hss =>
    rcases hss with rfl | rfl | rfl
    · rcases ht with ⟨hk, ht⟩ | ⟨k, hc, p, hp, hps, ht⟩
      · refine Setoid.trans' _ (T.joined_arc t) (hT.joined_of_isOver
          (.inl ⟨?_, hT.glued.arc_old t s hk ht⟩) hu)
        obtain ⟨n, hn⟩ := (T.sameRegion_arc t).exists_nat_pow_eq
        rw [← hn]
        clear hn
        induction n with
        | zero => exact hk
        | succ n ih => rw [pow_succ', Perm.mul_apply]; exact D.next_mem ih
      · exact hT.joined_of_isOver
          (.inr ⟨k, (R.isRefinement k).cell_of_sameRegion hc (P.sameRegion_arc s), p, hp, hps.arc,
            ht⟩) hu
    · rcases ht with ⟨hk, ht⟩ | ⟨k, hc, p, hp, hps, ht⟩
      · exact Setoid.trans' _ (T.joined_flipPoint t) (hT.joined_of_isOver
          (.inl ⟨by rw [T.fst_flipPoint]; exact D.flip_mem _ hk,
            by rw [P.fst_flipPoint, T.fst_flipPoint, ht.1, S.flip_old hk],
            by rw [P.val_flipPoint, T.val_flipPoint, ht.2, ht.1, hT.glued.count_old _ hk]⟩) hu)
      · have h := R.isRefinement k
        obtain ⟨q, hq, hmem, hval, hqs⟩ := (hT.pushed k).exists_rimPoint h hc
        obtain ⟨i, hi, -, hm⟩ := (hT.pushed k).refGap_matePoint h hq hc hmem
        rw [show (⟨s.1, i⟩ : Point P.count) = s from Point.ext_val rfl (hi.trans hval)] at hm
        have hne : (S.part k).kind q.1 ≠ .glued := by rw [hq]; exact nofun
        have hmk : (S.part k).kind ((Q k).matePoint q).1 = .lake := by
          rw [(Q k).fst_matePoint]
          exact h.kind_mate _ hq
        obtain ⟨v, hv⟩ := hT.exists_pointOver k ((Q k).matePoint q)
        refine Setoid.trans' _ ?_ (hT.joined_of_isOver
          (.inr ⟨k, by rw [P.fst_flipPoint]; exact (h.cell_flip _).2 hc, _, hmk, hm, hv⟩) hu)
        exact hT.joined_emb (Setoid.trans' _
          ((hT.pushed k).joined_of_standsFor h hT.depth hp hq hps hqs)
          ((Q k).joined_matePoint hne)) ht hv
    · rcases ht with ⟨hk, ht⟩ | ⟨k, hc, p, hp, hps, ht⟩
      · exact hT.joined_gluePoint_of_isOver hk ht hu
      by_cases hgl : (C.plated D).kind s.1 = .glued
      swap
      · rw [P.gluePoint_eq_self hgl] at hu
        exact hT.joined_of_isOver (.inr ⟨k, hc, p, hp, hps, ht⟩) hu
      obtain ⟨d, hd, e⟩ := exists_old_eq_glue S
        (fun d hd e => R.not_cell_old k d hd (e ▸ hc)) hgl
      let v : Point T.count := ⟨d, ⟨(P.gluePoint s).2.1, by
        rw [← hT.glued.count_old _ hd, e, ← P.fst_gluePoint]
        exact (P.gluePoint s).2.2⟩⟩
      have hv : IsPointOver S.old v (P.gluePoint s) := ⟨by rw [P.fst_gluePoint, e], rfl⟩
      exact Setoid.trans' _
        (Setoid.symm' _ (hT.joined_gluePoint_of_isOver (t := v) hd hv
          (by rw [P.gluePoint_gluePoint]; exact .inr ⟨k, hc, p, hp, hps, ht⟩)))
        (hT.joined_of_isOver (.inl ⟨hd, hv⟩) hu)

/-- **The glued pattern of a disc holds a disc with all its points and arcs in the lakes and all
its points on kept darts.** -/
theorem exists_disc (hex : ∀ k, (Q k).IsExact) (hdisc : P.IsDisc) :
    ∃ L : C.Pattern, L.IsDisc ∧ L.IsLakeCopy T ∧ L.crossings = P.crossings ∧
      ∀ d ∈ D.kept, L.count d = T.count d := by
  have hTex : T.IsExact :=
    hT.glued.isExact hT.pushed hT.depth hex hdisc.isExact
  obtain ⟨s₀, hs₀⟩ := hdisc.2.2
  obtain ⟨t₀, ht₀⟩ := hT.exists_isOver s₀
  have hlake : ∃ t : Point T.count, C.kind t.1 = .lake := by
    rcases ht₀ with ⟨hk, ht⟩ | ⟨k, hc, p, -, -, -⟩
    · exact ⟨t₀, by rw [← S.kind_old hk, ← ht.1, hs₀]⟩
    obtain ⟨q, hq, hmem, -, -⟩ := (hT.pushed k).exists_rimPoint (R.isRefinement k) hc
    have hoff : q.1 ∉ (S.part k).quadDarts (S.out k) := fun hx => by
      obtain ⟨hc', hp⟩ := R.path_across k _ hx
      rw [(R.isRefinement k).eq_of_mem_path _ _ hc hc' q.1 hmem (by simp [hp]),
        (R.face_quad hx).2.2] at hs₀
      cases hs₀
    obtain ⟨t, ht⟩ := hT.exists_pointOver k q
    exact ⟨t, by rw [ht.1, ← S.kind_emb k _ hoff, hq]⟩
  have hall : ∀ t : Point T.count, C.kind t.1 = .lake ∨ t.1 ∈ D.kept →
      T.joinedSetoid t₀ t := fun t ht => by
    have hs : ∃ s, IsOver R hP Q t s := by
      rcases ht with ht | hk
      · exact hT.exists_isOver_of_lake ht
      · exact ⟨⟨S.old t.1, ⟨t.2.1, by rw [hT.glued.count_old _ hk]; exact t.2.2⟩⟩,
          .inl ⟨hk, rfl, rfl⟩⟩
    obtain ⟨s, hs⟩ := hs
    exact hT.joined_of_eqvGen (hdisc.1 s₀ s) ht₀ hs
  have hpart : T.IsPartition (T.joinedSetoid t₀) := T.isPartition_component t₀
  obtain ⟨t, ht⟩ := hlake
  have hcopy := Pattern.isLakeCopy_part hpart fun p hp => hall p (.inl hp)
  have hb : ∃ q : Point (Pattern.part hpart).count, C.kind q.1 = .lake := by
    obtain ⟨q, hq⟩ := Pattern.exists_oldPoint (T.joinedSetoid t₀) (hall t (.inl ht))
    exact ⟨q, (congrArg (fun x : Point T.count => C.kind x.1) hq).trans ht⟩
  refine ⟨Pattern.part hpart,
    (hTex.part hpart).isDisc (T.isConnected_component t₀) hb, hcopy, ?_, fun d hd =>
      (Pattern.partCount_and_val_oldPoint fun i => hall ⟨d, i⟩ (.inr hd)).1⟩
  rw [← hT.crossings_eq]
  unfold Pattern.crossings
  exact congrArg (· / 2) (Finset.sum_congr rfl fun d hd =>
    hcopy.count d (Finset.mem_filter.1 hd).2.2)

end CollapseSetting.Refinements.IsLift

end NormalSurfaces.Knottedness.PatternedComplex
