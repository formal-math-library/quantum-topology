/-
The components of the parallelity bundle with their frontier unglued.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeafGroup
import Canon.Lemmas.NormalSurfaces.Knottedness.RestComponents

/-!
# Leaves of the parallelity bundle

With the frontier of the parallelity bundle unglued, the component of the base at a parallel gap is
the class of the gap, of the same Euler characteristic. A class over a disc with fewer than four
marked verticals that reaches the frontier is a leaf group. A class that is left by a purge has the
marks it has with just the frontier unglued, so it passes the test of the purge unless it is such a
leaf.

## Main results

* `Pattern.baseEuler_unglue_frontier`, `Pattern.baseComponent_unglue_frontier`: the class.
* `PlateData.mark_unglue_old`: the marks of cells left in the product part.
* `Pattern.exists_isLeafGroup_seg`, `Pattern.verticalMarks_restComponent`: leaves and the rest.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles Finset

variable {C : PatternedComplex}

/-- A relation that two pairs of involutions respect carries the classes of one pair into those of
the other, from either end. -/
theorem exists_rel_of_circleSetoid {α β : Type*} {f g : Perm α} {f' g' : Perm β}
    {R : α → β → Prop} (hf : ∀ a, f (f a) = a) (hg : ∀ a, g (g a) = a)
    (hRf : ∀ {a b}, R a b → R (f a) (f' b)) (hRg : ∀ {a b}, R a b → R (g a) (g' b)) {a a' : α}
    (h : circleSetoid f g a a') :
    (∀ b, R a b → ∃ b', R a' b' ∧ circleSetoid f' g' b b') ∧
      ∀ b', R a' b' → ∃ b, R a b ∧ circleSetoid f' g' b' b := by
  induction h with
  | rel a a' h =>
    rcases h with rfl | rfl
    · refine ⟨fun b hb => ⟨_, hRf hb, circleSetoid_left _ _ b⟩, fun b hb => ?_⟩
      have := hRf hb
      rw [hf] at this
      exact ⟨_, this, circleSetoid_left _ _ b⟩
    · refine ⟨fun b hb => ⟨_, hRg hb, circleSetoid_right _ _ b⟩, fun b hb => ?_⟩
      have := hRg hb
      rw [hg] at this
      exact ⟨_, this, circleSetoid_right _ _ b⟩
  | refl a => exact ⟨fun b hb => ⟨b, hb, Setoid.refl' _ b⟩, fun b hb => ⟨b, hb, Setoid.refl' _ b⟩⟩
  | symm a a' _ ih => exact ⟨ih.2, ih.1⟩
  | trans a a' a'' _ _ ih ih' =>
    refine ⟨fun b hb => ?_, fun b'' hb'' => ?_⟩
    · obtain ⟨b', hb', e⟩ := ih.1 b hb
      obtain ⟨b'', hb'', e'⟩ := ih'.1 b' hb'
      exact ⟨b'', hb'', Setoid.trans' _ e e'⟩
    · obtain ⟨b', hb', e⟩ := ih'.2 b'' hb''
      obtain ⟨b, hb, e'⟩ := ih.2 b' hb'
      exact ⟨b, hb, Setoid.trans' _ e e'⟩

namespace PlateData

variable {D : C.PlateData} {V : Finset (Fin C.size)} (hV : C.IsProductSet V)
  {W : Finset (Fin (C.plated D).size)} (hW : (C.plated D).IsUngluable W)
  (hWspec : ∀ d, d ∈ W ↔ (C.plated D).kind d = .glued ∧
    ¬ (d ∈ (C.plated D).productDarts
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) ↔
        (C.plated D).glue d ∈ (C.plated D).productDarts
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding)))
include hV hWspec

/-- **A cell left in the product part has the kinds and marks it has with just the frontier
unglued**, when it lies in cells without plates that are closed within the part. -/
theorem mark_unglue_old {S : Fin C.size → Prop} (hS : ∀ x, S x → x ∈ C.productDarts V)
    (hSflip : ∀ x, S x → S (C.flip x))
    (hSglue : ∀ x, S x → C.glue x ∈ C.productDarts V → S (C.glue x))
    (hno : ∀ x, S x → ¬ ∃ c, D.IsCorner c x) {d : Fin C.size} (hd : d ∈ D.kept) (hdS : S d) :
    ((C.plated D).unglue hW).kind (D.dartNumber (.old ⟨d, hd⟩)) =
        (C.unglue hV.isUngluable_frontier).kind d ∧
      ((C.plated D).unglue hW).mark (D.dartNumber (.old ⟨d, hd⟩)) =
        (C.unglue hV.isUngluable_frontier).mark d := by
  classical
  have hF := hV.isUngluable_frontier
  have hmemW : ∀ x (hx : x ∈ D.kept), S x →
      (D.dartNumber (.old ⟨x, hx⟩) ∈ W ↔ x ∈ C.frontier V) := fun x hx hxS => by
    have hxV := hS x hxS
    rw [mem_iff_of_mem_productDarts hV hWspec hx hxV, mem_frontier,
      and_iff_left (hno x hxS)]
    exact and_congr_right fun _ => ⟨fun h e => h (e.1 hxV), fun h e => h (iff_of_true hxV e)⟩
  have hkind : ∀ x (hx : x ∈ D.kept), S x →
      ((C.plated D).unglue hW).kind (D.dartNumber (.old ⟨x, hx⟩)) =
        (C.unglue hF).kind x ∧
      (C.plated D).kind (D.dartNumber (.old ⟨x, hx⟩)) = C.kind x := fun x hx hxV => by
    refine ⟨?_, PlateData.plated_kind_apply _⟩
    by_cases hxW : x ∈ C.frontier V
    · rw [kind_unglue_of_mem hW ((hmemW x hx hxV).2 hxW)]
      exact (kind_unglue_of_mem hF hxW).symm
    · rw [kind_unglue_of_not_mem hW (fun e => hxW ((hmemW x hx hxV).1 e)),
        PlateData.plated_kind_apply]
      exact (kind_unglue_of_not_mem hF hxW).symm
  refine ⟨(hkind d hd hdS).1, ?_⟩
  let Rel : Fin (C.plated D).size → Fin C.size → Prop := fun u x =>
    ∃ hx : x ∈ D.kept, u = D.dartNumber (.old ⟨x, hx⟩) ∧ S x
  have hflip : ∀ {u x}, Rel u x → Rel ((C.plated D).flip u) (C.flip x) := by
    rintro _ x ⟨hx, rfl, hxS⟩
    exact ⟨D.flip_mem _ hx, PlateData.plated_flip_apply _, hSflip x hxS⟩
  have hglue : ∀ {u x}, Rel u x → Rel (hW.keptGlue u) (hF.keptGlue x) := by
    rintro _ x ⟨hx, rfl, hxS⟩
    have hxV := hS x hxS
    obtain ⟨hin, hout⟩ := glue_unglue_of_mem hV hW hWspec hx hxV (hno x hxS)
    by_cases hg : C.glue x ∈ C.productDarts V
    · obtain ⟨hk, e⟩ := hin hg
      have e' : hF.keptGlue x = C.glue x := by
        rw [hF.keptGlue_apply, if_neg fun h => (mem_frontier.1 h).2 (iff_of_true hxV hg)]
      rw [e']
      exact ⟨hk, e, hSglue x hxS hg⟩
    · have e' : hF.keptGlue x = x := (hF.keptGlue_eq_self_iff x).2 <| by
        by_cases hk : C.kind x = .glued
        · exact .inl (mem_frontier.2 ⟨hk, fun e => hg (e.1 hxV)⟩)
        · exact .inr hk
      rw [e']
      exact ⟨hx, hout hg, hxS⟩
  -- the edges correspond
  have key₁ : ∀ a b, hF.splitEdgeSetoid a b →
      ∀ u, Rel u a → ∃ v, Rel v b ∧ hW.splitEdgeSetoid u v := fun a b hab =>
    (exists_rel_of_circleSetoid (R := fun x u => Rel u x) C.flip_flip hF.keptGlue_keptGlue
      (fun h => hflip h) (fun h => hglue h) hab).1
  have key₂ : ∀ u v, hW.splitEdgeSetoid u v →
      ∀ a, Rel u a → ∃ b, Rel v b ∧ hF.splitEdgeSetoid a b := fun u v huv =>
    (exists_rel_of_circleSetoid (R := Rel) (C.plated D).flip_flip hW.keptGlue_keptGlue
      (fun h => hflip h) (fun h => hglue h) huv).1
  have hmd : (C.plated D).mark (D.dartNumber (.old ⟨d, hd⟩)) = C.mark d :=
    PlateData.plated_mark_apply _
  have h₀ : Rel (D.dartNumber (.old ⟨d, hd⟩)) d := ⟨hd, rfl, hdS⟩
  rw [Bool.eq_iff_iff, mark_unglue, mark_unglue, IsUngluable.IsUnglueMarked,
    IsUngluable.IsUnglueMarked, hmd]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨u, v, hu, hv, huW, hvW, hk⟩
    obtain ⟨a, ⟨ha, rfl, haV⟩, hda⟩ := (key₂ _ _ hu) d h₀
    obtain ⟨b, ⟨hb, rfl, hbV⟩, hdb⟩ := (key₂ _ _ hv) d h₀
    exact ⟨a, b, hda, hdb, (hmemW a ha haV).1 huW, fun e => hvW ((hmemW b hb hbV).2 e),
      (hkind b hb hbV).2.symm.trans hk⟩
  · rintro ⟨a, b, ha, hb, haW, hbW, hk⟩
    obtain ⟨_, ⟨ha', rfl, haV⟩, hu⟩ := (key₁ _ _ ha) _ h₀
    obtain ⟨_, ⟨hb', rfl, hbV⟩, hv⟩ := (key₁ _ _ hb) _ h₀
    exact ⟨_, _, hu, hv, (hmemW a ha' haV).2 haW, fun e => hbW ((hmemW b hb' hbV).1 e),
      (hkind b hb' hbV).2.trans hk⟩

end PlateData

namespace Pattern

variable {P : C.Pattern}
  (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include hedge

/-- With the frontier unglued the gluing at a bundle vertical is the gluing within the bundle. -/
theorem glue_unglue_frontier_seg {y : Place P.count} (hy : P.IsParallelGap y) :
    ((C.cut P).unglue
      (isBundleClosed_parallelGaps.isProductSet hedge).isUngluable_frontier).glue
        (cutEquiv P (.seg y)) = cutEquiv P (.seg (P.glueIn y)) := by
  classical
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  have hyV : cutEquiv P (.seg y) ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) :=
    mem_productDarts_iff.2 (.inl (mem_bundleVerticals.2 ⟨y, mem_parallelGaps.2 hy, rfl⟩))
  rw [glue_unglue]
  by_cases hc : P.IsParallelGap y ∧ C.kind y.1 = .glued ∧ P.IsParallelGap (P.glueGap y)
  · have hg : (C.cut P).glue (cutEquiv P (.seg y)) = cutEquiv P (.seg (P.glueGap y)) := by
      rw [cut_glue, cutGlue, if_pos hc.2.1]
      rfl
    rw [if_neg, hg, glueIn, if_pos hc]
    refine fun h => (mem_frontier.1 h).2 (iff_of_true hyV ?_)
    rw [hg]
    exact mem_productDarts_iff.2
      (.inl (mem_bundleVerticals.2 ⟨_, mem_parallelGaps.2 hc.2.2, rfl⟩))
  · rw [glueIn, if_neg hc]
    split_ifs with h
    · rfl
    by_cases hk : C.kind y.1 = .glued
    · refine absurd ⟨hy, hk, ?_⟩ hc
      have hg : (C.cut P).glue (cutEquiv P (.seg y)) ∈
          (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
        by_contra hg
        exact h (mem_frontier.2 ⟨(cut_kind P _).trans hk, fun e => hg (e.1 hyV)⟩)
      have := isParallelGap_glue hV subset_rfl (d := cutEquiv P (.seg y)) (by simpa [dartGap]) hg
      rw [cut_glue, cutGlue, if_pos hk, Equiv.symm_apply_apply] at this
      exact this
    · rw [cut_glue, cutGlue, if_neg hk]

open scoped Classical in
/-- **With the frontier unglued the component at a parallel gap is its class.** -/
theorem baseComponent_unglue_frontier {x : Place P.count} (hx : P.IsParallelGap x) :
    baseComponent (C := (C.cut P).unglue
        (isBundleClosed_parallelGaps.isProductSet hedge).isUngluable_frontier)
      (P.bundleVerticals P.parallelGaps) (cutEquiv P (.seg x)) =
      P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y) := by
  classical
  let U := (C.cut P).unglue
    (isBundleClosed_parallelGaps.isProductSet hedge).isUngluable_frontier
  let g : Fin (C.cut P).size → Fin (C.cut P).size := fun a => U.glue a
  have hg : ∀ {y}, P.IsParallelGap y → g (cutEquiv P (.seg y)) = cutEquiv P (.seg (P.glueIn y)) :=
    fun hy => glue_unglue_frontier_seg hedge hy
  have hgg : ∀ a, g (g a) = a := fun a => U.glue_glue a
  set V := P.bundleVerticals P.parallelGaps
  set s := univ.filter fun y => P.bundleSetoid x y with hs
  have hclosed : P.IsBundleClosed s := isBundleClosed_of_mem_bundleClasses
    (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  let R : Fin (C.cut P).size → Fin (C.cut P).size → Prop := fun a b => a ∈ V ∧ b ∈ V ∧
    (b = (C.cut P).flip a ∨ b = (C.cut P).next ((C.cut P).next a) ∨ b = g a)
  have hvert : ∀ {y}, P.IsParallelGap y → cutEquiv P (.seg y) ∈ V := fun {y} hy =>
    mem_bundleVerticals.2 ⟨y, mem_parallelGaps.2 hy, rfl⟩
  have hreach : ∀ y z, P.bundleSetoid y z →
      Relation.EqvGen R (cutEquiv P (.seg y)) (cutEquiv P (.seg z)) := by
    intro y z h
    induction h with
    | rel y z h =>
      obtain ⟨hy, hz, h⟩ := h
      refine .rel _ _ ⟨hvert hy, hvert hz, ?_⟩
      obtain rfl | rfl | ⟨hk, rfl⟩ := h
      · exact .inl (cut_flip_seg y).symm
      · exact .inr (.inl
          ((isBundleClosed_parallelGaps (P := P)).next_next_seg (mem_parallelGaps.2 hy)).symm)
      · refine .inr (.inr ?_)
        rw [hg hy, glueIn, if_pos ⟨hy, hk, hz⟩]
    | refl y => exact .refl _
    | symm y z _ ih => exact .symm _ _ ih
    | trans y z w _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hstep : ∀ a b, R a b → (a ∈ P.bundleVerticals s ↔ b ∈ P.bundleVerticals s) := by
    have hin : ∀ a, a ∈ P.bundleVerticals s → (C.cut P).flip a ∈ P.bundleVerticals s ∧
        (C.cut P).next ((C.cut P).next a) ∈ P.bundleVerticals s ∧
        g a ∈ P.bundleVerticals s := by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := mem_bundleVerticals.1 ha
      refine ⟨?_, ?_, ?_⟩
      · rw [cut_flip_seg]
        exact mem_bundleVerticals.2 ⟨_, (hclosed.mem_flipGap_iff y).1 hy, rfl⟩
      · rw [hclosed.next_next_seg hy]
        refine mem_bundleVerticals.2 ⟨_, hclosed.step y hy _ ⟨hclosed.parallel y hy,
          (hclosed.parallel y hy).stripMate, .inr (.inl rfl)⟩, rfl⟩
      · rw [hg (hclosed.parallel y hy)]
        exact mem_bundleVerticals.2 ⟨_, (hclosed.mem_glueIn_iff y).1 hy, rfl⟩
    rintro a b ⟨ha, -, rfl | rfl | rfl⟩
    · exact ⟨fun h => (hin a h).1, fun h => (C.cut P).flip_flip a ▸ (hin _ h).1⟩
    · exact ⟨fun h => (hin a h).2.1, fun h => hV.rim a ha ▸ (hin _ h).2.1⟩
    · exact ⟨fun h => (hin a h).2.2, fun h => hgg a ▸ (hin _ h).2.2⟩
  refine Finset.ext fun (d : Fin (C.cut P).size) => ⟨fun h => ?_, fun hd => ?_⟩
  · have hd : Relation.EqvGen R (cutEquiv P (.seg x)) d := (IsProductSet.mem_baseComponent.1 h).2
    suffices key : ∀ a b, Relation.EqvGen R a b →
        (a ∈ P.bundleVerticals s ↔ b ∈ P.bundleVerticals s) from
      (key _ _ hd).1 (mem_bundleVerticals.2 ⟨x, by simp [hs], rfl⟩)
    intro a b h
    induction h with
    | rel a b h => exact hstep a b h
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · obtain ⟨y, hy, rfl⟩ := mem_bundleVerticals.1 hd
    refine IsProductSet.mem_baseComponent.2 ?_
    exact ⟨hvert (hclosed.parallel y hy), hreach x y (by simpa [hs] using hy)⟩

open scoped Classical in
/-- **With the frontier unglued the component has the Euler characteristic of its class.** -/
theorem baseEuler_unglue_frontier {x : Place P.count} (hx : P.IsParallelGap x) :
    PatternedComplex.baseEuler (IsProductSet.isProductSet_baseComponent
      (isBundleClosed_parallelGaps.isProductSet hedge).isProductSet_unglue
      (isBundleClosed_parallelGaps.isProductSet hedge).glue_unglue_mem (cutEquiv P (.seg x))) =
      P.baseEuler (univ.filter fun y => P.bundleSetoid x y) := by
  classical
  set s := univ.filter fun y => P.bundleSetoid x y with hs
  have hclosed : P.IsBundleClosed s := isBundleClosed_of_mem_bundleClasses
    (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)
  rw [← hclosed.baseEuler_eq (hclosed.isProductSet hedge)]
  suffices key : ∀ (K : Finset (Fin (C.cut P).size)), K = P.bundleVerticals s →
      ∀ h : ((C.cut P).unglue
        (isBundleClosed_parallelGaps.isProductSet hedge).isUngluable_frontier).IsProductSet K,
        PatternedComplex.baseEuler h = PatternedComplex.baseEuler (hclosed.isProductSet hedge) from
    key _ (baseComponent_unglue_frontier hedge hx) _
  rintro K rfl h
  have hgl : h.gluePerm = (hclosed.isProductSet hedge).gluePerm := by
    refine Equiv.ext fun u => Subtype.ext ?_
    obtain ⟨y, hy, hu⟩ := mem_bundleVerticals.1 u.2
    have hmem : cutEquiv P (.seg (P.glueIn y)) ∈ P.bundleVerticals s :=
      mem_bundleVerticals.2 ⟨_, (hclosed.mem_glueIn_iff y).1 hy, rfl⟩
    have hl : (h.gluePerm u).1 = cutEquiv P (.seg (P.glueIn y)) := by
      have hg := glue_unglue_frontier_seg hedge (hclosed.parallel y hy)
      rw [hu] at hg
      show (if hd : _ ∈ P.bundleVerticals s then (⟨_, hd⟩ : P.bundleVerticals s) else u).1 = _
      exact (congrArg Subtype.val (dif_pos (hg.symm ▸ hmem))).trans hg
    suffices key : ∀ w : {d : Fin (C.cut P).size // d ∈ P.bundleVerticals s},
        cutEquiv P (.seg y) = w.1 →
          ((hclosed.isProductSet hedge).gluePerm w).1 = cutEquiv P (.seg (P.glueIn y)) from
      hl.trans (key u hu).symm
    clear hl hu u
    intro u hu
    show (if hd : (C.cut P).glue u.1 ∈ P.bundleVerticals s then (⟨_, hd⟩ : P.bundleVerticals s)
      else u).1 = _
    have hcut : (C.cut P).glue u.1 = cutEquiv P (P.cutGlue (.seg y)) := by
      rw [← hu]
      exact cut_glue P _
    by_cases hd : (C.cut P).glue u.1 ∈ P.bundleVerticals s
    · rw [dif_pos hd]
      show (C.cut P).glue u.1 = _
      obtain ⟨z, hz, e⟩ := mem_bundleVerticals.1 hd
      rw [hcut] at e ⊢
      by_cases hk : C.kind y.1 = .glued
      · have hg : P.cutGlue (.seg y) = .seg (P.glueGap y) := by rw [cutGlue, if_pos hk]; rfl
        rw [hg] at e ⊢
        obtain rfl : z = P.glueGap y := by simpa using e
        rw [glueIn, if_pos ⟨hclosed.parallel _ hy, hk, hclosed.parallel _ hz⟩]
      · rw [cutGlue, if_neg hk, glueIn, if_neg fun hc => hk hc.2.1]
    · rw [dif_neg hd, ← hu, glueIn, if_neg]
      rintro ⟨-, hk, hp⟩
      refine hd (mem_bundleVerticals.2 ⟨P.glueGap y,
        hclosed.step y hy _ ⟨hclosed.parallel _ hy, hp, .inr (.inr ⟨hk, rfl⟩)⟩, ?_⟩)
      rw [hcut, cutGlue, if_pos hk]
      rfl
  unfold PatternedComplex.baseEuler
  rw [hgl]
  rfl

open scoped Classical in
/-- **A class that is left by a purge without plates glued into it has the marks of the component
with just the frontier unglued.** -/
theorem verticalMarks_restComponent {D : (C.cut P).PlateData} (hR : P.HasBundlePlates D)
    {W : Finset (Fin ((C.cut P).plated D).size)} (hW : ((C.cut P).plated D).IsUngluable W)
    (hWspec : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
      ¬ (d ∈ ((C.cut P).plated D).productDarts ((D.verticals (P.bundleVerticals P.parallelGaps)
            ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
              D.dartNumber.toEmbedding) ↔
          ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
            ((D.verticals (P.bundleVerticals P.parallelGaps)
              ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map
                D.dartNumber.toEmbedding)))
    {x : Place P.count} (hx : P.IsParallelGap x) (hxk : cutEquiv P (.seg x) ∈ D.kept)
    (hno : ∀ i, ¬ P.IsPlateInto D x i) :
    (((C.cut P).plated D).unglue hW).verticalMarks (baseComponent
        (C := ((C.cut P).plated D).unglue hW)
        ((D.verticals (P.bundleVerticals P.parallelGaps)
          ((C.cut P).productDarts (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
        (D.dartNumber (.old ⟨_, hxk⟩))) =
      ((C.cut P).unglue
        (isBundleClosed_parallelGaps.isProductSet hedge).isUngluable_frontier).verticalMarks
          (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y)) := by
  classical
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  obtain ⟨hkept, hmem⟩ := exists_restComponent hedge hR hW hWspec hx hxk
  simp only [plateSetoid_iff_of_not_isPlateInto hno] at hkept hmem
  have hprod : ∀ z, P.bundleSetoid x (dartGap ((cutEquiv P).symm z)) →
      z ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := fun z hz => by
    rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps]
    exact isParallelGap_of_bundleSetoid hx hz
  have hold : ∀ y (hy : P.bundleSetoid x y), _ ∧ _ := fun y hy =>
    PlateData.mark_unglue_old hV hW hWspec
      (S := fun z => P.bundleSetoid x (dartGap ((cutEquiv P).symm z))) hprod
      (fun z hz => P.bundleSetoid.trans' hz
        (bundleSetoid_dartGap_step hedge (isParallelGap_of_bundleSetoid hx hz)).2)
      (fun z hz hg => by
        have hs := isBundleClosed_of_mem_bundleClasses
          (mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩ :
            (univ.filter fun y => P.bundleSetoid x y) ∈ P.bundleClasses)
        exact (mem_filter.1 ((hs.mem_productDarts_iff _).1 (hs.glue_mem_productDarts hedge
          ((hs.mem_productDarts_iff z).2 (mem_filter.2 ⟨mem_univ _, hz⟩))
          (isParallelGap_glue hV subset_rfl (isParallelGap_of_bundleSetoid hx hz) hg)))).2)
      (fun z hz ⟨c, hc⟩ => hno c.1
        ((isPlateInto_of_isCorner hedge hc (isParallelGap_of_bundleSetoid hx hz)).mono
          (plateSetoid_of_bundleSetoid hz)))
      (hkept y hy) (by simpa [dartGap] using hy)
  symm
  refine Finset.card_bij (fun d hd => D.dartNumber (.old ⟨d, ?_⟩)) (fun d hd => ?_)
    (fun d _ e _ h => congrArg Subtype.val (PlateData.PlateDart.old.inj (D.dartNumber.injective h)))
    fun u hu => ?_
  · obtain ⟨y, hy, e⟩ := mem_bundleVerticals.1 (mem_filter.1 hd).1
    have := hkept y (mem_filter.1 hy).2
    exact e ▸ this
  · obtain ⟨hd, hk⟩ := mem_filter.1 hd
    obtain ⟨y, hy, rfl⟩ := mem_bundleVerticals.1 hd
    obtain ⟨h₁, h₂⟩ := hold y (mem_filter.1 hy).2
    exact mem_filter.2 ⟨(hmem _).2 (.inl ⟨y, (mem_filter.1 hy).2, _, rfl⟩),
      h₁.trans hk.1, h₂.trans hk.2⟩
  · obtain ⟨hu, hk⟩ := mem_filter.1 hu
    obtain ⟨y, hy, hyk, rfl⟩ | ⟨i, j, hi, -⟩ := (hmem u).1 hu
    swap
    · exact absurd hi (hno i)
    obtain ⟨h₁, h₂⟩ := hold y hy
    exact ⟨cutEquiv P (.seg y), mem_filter.2
      ⟨mem_bundleVerticals.2 ⟨y, mem_filter.2 ⟨mem_univ _, hy⟩, rfl⟩,
        h₁.symm.trans hk.1, h₂.symm.trans hk.2⟩, rfl⟩

open scoped Classical in
/-- **A class over a disc with few marks that reaches the frontier is a leaf group.** -/
theorem exists_isLeafGroup_seg
    (hcap : ∀ d ∈ P.bundleVerticals P.parallelGaps, (C.cut P).kind d ≠ .cap)
    (hseam : ∀ d, (C.cut P).mark d = true → (C.cut P).kind d = .lake)
    {x : Place P.count} (hx : P.IsParallelGap x)
    (hχ : P.baseEuler (univ.filter fun y => P.bundleSetoid x y) = 1)
    (hm : ((C.cut P).unglue
      (isBundleClosed_parallelGaps.isProductSet hedge).isUngluable_frontier).verticalMarks
        (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y)) < 8)
    (hreach : ∃ y, P.bundleSetoid x y ∧
      cutEquiv P (.seg y) ∈ (C.cut P).frontier (P.bundleVerticals P.parallelGaps)) :
    ∃ r : (C.cut P).CapRecord,
      r.IsLeafGroup (isBundleClosed_parallelGaps.isProductSet hedge) (cutEquiv P (.seg x)) ∧
      r.node = (C.cut P).productDarts
        (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y)) := by
  classical
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  have e := baseComponent_unglue_frontier hedge hx
  obtain ⟨r, hr⟩ := hV.exists_isLeafGroup isBundleClosed_parallelGaps.hasFullEnds hcap hseam
    (v := cutEquiv P (.seg x))
    ((baseEuler_unglue_frontier hedge hx).trans hχ) (e.symm ▸ hm) (by
      obtain ⟨y, hy, hyW⟩ := hreach
      exact ⟨cutEquiv P (.seg y),
        e.symm ▸ mem_bundleVerticals.2 ⟨y, mem_filter.2 ⟨mem_univ _, hy⟩, rfl⟩, hyW⟩)
  exact ⟨r, hr, hr.node.trans (congrArg (C.cut P).productDarts e)⟩

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
