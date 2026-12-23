/-
Components of the parallelity bundle as product parts of the cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleEuler
import Canon.Lemmas.NormalSurfaces.Knottedness.ProductSet

/-!
# The parallelity bundle as a product part

The segments at parallel gaps are the verticals of product cells of the complex cut along the
surface.  So a closed set of parallel gaps gives a product part of the cut whose base has the Euler
characteristic of the gaps and whose ends are marked exactly at lakes, and a component of the
bundle may be dropped as soon as its Euler characteristic and its marked verticals allow it.

## Main definitions

* `Pattern.IsBundleClosed`, `Pattern.bundleVerticals`: closed sets of parallel gaps and their
  verticals in the cut.

## Main results

* `IsBundleClosed.isProductSet`, `IsBundleClosed.baseEuler_eq`,
  `Pattern.verticalMarks_bundleVerticals`.
* `Pattern.isUsefulBase_bundleClass_iff`: which components of the bundle may be dropped.
-/

namespace NormalSurfaces.Knottedness

open Relation StateCircles Finset

/-- Classes of two maps on a closed set are those of the maps carried to a type in bijection with
it. -/
theorem card_quotient_comap_eq_numCircles {Φ Ψ : Type*} {a b : Φ → Φ} {a' b' : Ψ → Ψ}
    {s : Finset Φ} (ha : ∀ x, x ∈ s ↔ a x ∈ s) (hb : ∀ x, x ∈ s ↔ b x ∈ s)
    (e : {x // x ∈ s} ≃ Ψ) (hea : ∀ x, a' (e x) = e ⟨a x.1, (ha x.1).1 x.2⟩)
    (heb : ∀ x, b' (e x) = e ⟨b x.1, (hb x.1).1 x.2⟩) :
    Nat.card (Quotient ((circleSetoid a b).comap (Subtype.val : {x // x ∈ s} → Φ))) =
      numCircles a' b' := by
  have key : ∀ u v, circleSetoid a b u v → (u ∈ s ↔ v ∈ s) ∧
      ∀ hu hv, circleSetoid a' b' (e ⟨u, hu⟩) (e ⟨v, hv⟩) := by
    intro u v h
    induction h with
    | rel u v h =>
      rcases h with rfl | rfl
      · exact ⟨ha u, fun hu _ => hea ⟨u, hu⟩ ▸ circleSetoid_left a' b' _⟩
      · exact ⟨hb u, fun hu _ => heb ⟨u, hu⟩ ▸ circleSetoid_right a' b' _⟩
    | refl u => exact ⟨Iff.rfl, fun _ _ => Setoid.refl' _ _⟩
    | symm u v _ ih => exact ⟨ih.1.symm, fun hu hv => Setoid.symm' _ (ih.2 hv hu)⟩
    | trans u v w _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hu hw =>
        Setoid.trans' _ (ih.2 hu (ih.1.1 hu)) (ih'.2 (ih.1.1 hu) hw)⟩
  have back : ∀ u v, circleSetoid a' b' u v → circleSetoid a b (e.symm u).1 (e.symm v).1 := by
    intro u v h
    induction h with
    | rel u v h =>
      obtain ⟨x, rfl⟩ := e.surjective u
      rcases h with rfl | rfl
      · rw [hea, e.symm_apply_apply, e.symm_apply_apply]
        exact circleSetoid_left a b _
      · rw [heb, e.symm_apply_apply, e.symm_apply_apply]
        exact circleSetoid_right a b _
    | refl u => exact Setoid.refl' _ _
    | symm u v _ ih => exact Setoid.symm' _ ih
    | trans u v w _ _ ih ih' => exact Setoid.trans' _ ih ih'
  refine Nat.card_congr (Quotient.congr e fun x y => ⟨fun h => (key _ _ h).2 x.2 y.2, fun h => ?_⟩)
  have h' := back _ _ h
  rw [e.symm_apply_apply, e.symm_apply_apply] at h'
  exact h'

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} (P : C.Pattern)

/-- A set of parallel gaps closed under the steps of the bundle. -/
structure IsBundleClosed (s : Finset (Place P.count)) : Prop where
  /-- The gaps are parallel. -/
  parallel : ∀ x ∈ s, P.IsParallelGap x
  /-- A step from a gap of the set stays in it. -/
  step : ∀ x ∈ s, ∀ y, P.IsBundleStep x y → y ∈ s

/-- The segments at the gaps, as darts of the cut. -/
noncomputable def bundleVerticals (s : Finset (Place P.count)) : Finset (Fin (C.cut P).size) :=
  s.map ⟨fun x => cutEquiv P (.seg x), fun x y h => by simpa using h⟩

variable {P}

/-- The segments at a set of gaps, read back. -/
theorem mem_bundleVerticals {s : Finset (Place P.count)} {d : Fin (C.cut P).size} :
    d ∈ P.bundleVerticals s ↔ ∃ x ∈ s, cutEquiv P (.seg x) = d :=
  mem_map

/-- The gaps as verticals. -/
noncomputable def verticalEquiv (s : Finset (Place P.count)) :
    {x // x ∈ s} ≃ P.bundleVerticals s :=
  Equiv.ofBijective (fun x => ⟨cutEquiv P (.seg x.1), mem_bundleVerticals.2 ⟨x.1, x.2, rfl⟩⟩)
    ⟨fun x y e => Subtype.ext (by simpa using congrArg Subtype.val e), fun d => by
      obtain ⟨x, hx, e⟩ := mem_bundleVerticals.1 d.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩

/-- The flipped vertical. -/
theorem cut_flip_seg (x : Place P.count) :
    (C.cut P).flip (cutEquiv P (.seg x)) = cutEquiv P (.seg (P.flipGap x)) :=
  cut_flip P _

/-- The marked verticals of the part are the marked gaps of lakes. -/
theorem verticalMarks_bundleVerticals (s : Finset (Place P.count)) :
    (C.cut P).verticalMarks (P.bundleVerticals s) =
    {x ∈ s | C.kind x.1 = .lake ∧ C.mark x.1 = true}.card := by
  rw [verticalMarks, bundleVerticals, filter_map, card_map]
  congr 1
  refine filter_congr fun x _ => ?_
  show (C.cut P).kind (cutEquiv P (.seg x)) = .lake ∧
    (C.cut P).mark (cutEquiv P (.seg x)) = true ↔ _
  rw [cut_kind, cut_mark]
  rfl

/-- A component of the bundle is closed. -/
theorem isBundleClosed_of_mem_bundleClasses {c : Finset (Place P.count)}
    (hc : c ∈ P.bundleClasses) : P.IsBundleClosed c := by
  classical
  obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hc
  refine ⟨fun z hz => ?_, fun z hz w hw => mem_filter.2
    ⟨mem_univ _, P.bundleSetoid.trans' (mem_filter.1 hz).2 (EqvGen.rel _ _ hw)⟩⟩
  rcases bundleSetoid_eq_or (mem_filter.1 hz).2 with rfl | h
  exacts [(mem_filter.1 hx₀).2, h.2]

/-- A closed set of gaps is a union of classes of the bundle. -/
theorem IsBundleClosed.mem_iff_of_bundleSetoid {s : Finset (Place P.count)}
    (hs : P.IsBundleClosed s) {x y : Place P.count} (h : P.bundleSetoid x y) :
    x ∈ s ↔ y ∈ s := by
  induction h with
  | rel x y hxy =>
    refine ⟨fun hx => hs.step x hx y hxy, fun hy => hs.step y hy x ?_⟩
    obtain ⟨hpx, hpy, rfl | rfl | ⟨hk, rfl⟩⟩ := hxy
    · exact ⟨hpy, hpx, .inl (P.flipGap_flipGap x).symm⟩
    · exact ⟨hpy, hpx, .inr (.inl hpx.isStrip.stripMate.2.symm)⟩
    · exact ⟨hpy, hpx, .inr (.inr ⟨(C.kind_glue x.1).trans hk, (P.glueGap_glueGap x).symm⟩)⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- At a strip the next dart but one along the rim is the segment across. -/
theorem IsStrip.cutNext_cutNext {x : Place P.count} (h : P.IsStrip x) :
    ∃ q : Point P.count, P.gapBefore q = x ∧ P.cutNext (.seg x) = .along q ∧
      P.cutNext (.along q) = .seg (P.stripMate x) := by
  obtain ⟨p, q, -, hq, -, -⟩ := h
  obtain ⟨hq₁, hq₂⟩ := P.gapBefore_eq_iff.1 hq
  refine ⟨q, hq, P.cutNext_seg_eq_along hq₁ hq₂, ?_⟩
  rw [stripMate_eq hq]
  rfl

namespace IsBundleClosed

variable {s : Finset (Place P.count)} (h : P.IsBundleClosed s)
include h

/-- The flip keeps the set. -/
theorem mem_flipGap_iff (x : Place P.count) : x ∈ s ↔ P.flipGap x ∈ s := by
  have key : ∀ z ∈ s, P.flipGap z ∈ s := fun z hz =>
    h.step z hz _ ⟨h.parallel z hz, (h.parallel z hz).flipGap, .inl rfl⟩
  exact ⟨key x, fun hx => P.flipGap_flipGap x ▸ key _ hx⟩

/-- Crossing strips keeps the set. -/
theorem mem_mateIn_iff (x : Place P.count) : x ∈ s ↔ P.mateIn x ∈ s := by
  have key : ∀ z ∈ s, P.mateIn z ∈ s := fun z hz => by
    rw [mateIn, if_pos (h.parallel z hz)]
    exact h.step z hz _ ⟨h.parallel z hz, (h.parallel z hz).stripMate, .inr (.inl rfl)⟩
  exact ⟨key x, fun hx => P.mateIn_mateIn x ▸ key _ hx⟩

/-- Gluing within the bundle keeps the set. -/
theorem mem_glueIn_iff (x : Place P.count) : x ∈ s ↔ P.glueIn x ∈ s := by
  have key : ∀ z ∈ s, P.glueIn z ∈ s := fun z hz => by
    by_cases hc : P.IsParallelGap z ∧ C.kind z.1 = .glued ∧ P.IsParallelGap (P.glueGap z)
    · rw [glueIn, if_pos hc]
      exact h.step z hz _ ⟨hc.1, hc.2.2, .inr (.inr ⟨hc.2.1, rfl⟩)⟩
    · rwa [glueIn, if_neg hc]
  exact ⟨key x, fun hx => P.glueIn_glueIn x ▸ key _ hx⟩

/-- The vertical across a side. -/
theorem next_next_seg {x : Place P.count} (hx : x ∈ s) :
    (C.cut P).next ((C.cut P).next (cutEquiv P (.seg x))) =
      cutEquiv P (.seg (P.stripMate x)) := by
  obtain ⟨q, -, h₁, h₂⟩ := (h.parallel x hx).isStrip.cutNext_cutNext
  rw [cut_next, h₁, cut_next, h₂]

/-- A vertical glued to a dart of the part is glued to a vertical. -/
theorem glue_seg_mem {x : Place P.count}
    (hg : (C.cut P).glue (cutEquiv P (.seg x)) ∈ (C.cut P).productDarts (P.bundleVerticals s)) :
    (C.cut P).glue (cutEquiv P (.seg x)) ∈ P.bundleVerticals s := by
  rw [cut_glue] at hg ⊢
  obtain ⟨y, hy⟩ : ∃ y, P.cutGlue (.seg x) = .seg y := by
    rw [cutGlue]
    split_ifs
    exacts [⟨_, rfl⟩, ⟨x, rfl⟩]
  rw [hy] at hg ⊢
  simp only [productDarts, mem_union, mem_image, mem_bundleVerticals] at hg
  rcases hg with (hg | ⟨d, ⟨z, hz, rfl⟩, e⟩) | ⟨d, ⟨z, hz, rfl⟩, e⟩
  · exact mem_bundleVerticals.2 hg
  · obtain ⟨q, -, h₁, -⟩ := ((h.parallel z hz).flipGap).isStrip.cutNext_cutNext
    rw [cut_rot, show P.cutFlip (.seg z) = .seg (P.flipGap z) from rfl, h₁] at e
    simp at e
  · obtain ⟨q, -, h₁, -⟩ := ((h.parallel z hz).flipGap).isStrip.cutNext_cutNext
    rw [cut_rot, show P.cutFlip (.seg z) = .seg (P.flipGap z) from rfl, h₁, cut_rot,
      show P.cutFlip (.along q) = .beside q from rfl] at e
    simp [cutNext] at e

/-- **The verticals of a closed set of parallel gaps make a product part of the cut**, when no
curve crosses an edge twice. -/
theorem isProductSet (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j) :
    (C.cut P).IsProductSet (P.bundleVerticals s) := by
  have hmate : ∀ x ∈ s, P.stripMate x ∈ s := fun x hx =>
    h.step x hx _ ⟨h.parallel x hx, (h.parallel x hx).stripMate, .inr (.inl rfl)⟩
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_,
    fun d hd => ?_, fun d hd hg => ?_⟩ <;> obtain ⟨x, hx, rfl⟩ := mem_bundleVerticals.1 hd
  · rw [cut_flip_seg]
    exact mem_bundleVerticals.2 ⟨_, (h.mem_flipGap_iff x).1 hx, rfl⟩
  · rw [h.next_next_seg hx, h.next_next_seg (hmate x hx),
      (h.parallel x hx).isStrip.stripMate.2]
  · rw [h.next_next_seg hx]
    exact mem_bundleVerticals.2 ⟨_, hmate x hx, rfl⟩
  · rw [h.next_next_seg hx]
    intro e
    obtain ⟨p, q, -, hq, -, -⟩ := (h.parallel x hx).isStrip
    have e' : P.stripMate x = x := by simpa using e
    rw [stripMate_eq hq] at e'
    have hd : (P.arc q).1 = q.1 :=
      (congrArg Sigma.fst e').trans (P.gapBefore_eq_iff.1 hq).1.symm
    have hs := P.sameCurve_arc q
    generalize hr : P.arc q = r at hd hs
    obtain ⟨d, i⟩ := q
    obtain ⟨d', j⟩ := r
    dsimp only at hd
    subst hd
    exact P.arc_ne _ (hr.trans (congrArg (Sigma.mk _) (hedge _ i j hs).symm))
  · obtain ⟨q, -, h₁, -⟩ := (h.parallel x hx).isStrip.cutNext_cutNext
    rw [cut_next, h₁]
    intro hm
    obtain ⟨y, -, e⟩ := mem_bundleVerticals.1 hm
    simp at e
  · obtain ⟨q, -, h₁, -⟩ := (h.parallel x hx).isStrip.cutNext_cutNext
    rw [cut_next, h₁, cut_flip, cut_kind]
    rfl
  · exact h.glue_seg_mem hg

/-- **The base of the part has the Euler characteristic of the gaps.** -/
theorem baseEuler_eq (hV : (C.cut P).IsProductSet (P.bundleVerticals s)) :
    PatternedComplex.baseEuler hV = P.baseEuler s := by
  have hflip : ∀ x, hV.endPerm ((verticalEquiv s) x) =
      (verticalEquiv s) ⟨P.flipGap x.1, (h.mem_flipGap_iff x.1).1 x.2⟩ :=
    fun x => Subtype.ext (cut_flip_seg x.1)
  have hside : ∀ x, hV.sidePerm ((verticalEquiv s) x) =
      (verticalEquiv s) ⟨P.mateIn x.1, (h.mem_mateIn_iff x.1).1 x.2⟩ := fun x => Subtype.ext <| by
    show (C.cut P).next ((C.cut P).next (cutEquiv P (.seg x.1))) =
      cutEquiv P (.seg (P.mateIn x.1))
    rw [h.next_next_seg x.2, mateIn, if_pos (h.parallel x.1 x.2)]
  have hglue : ∀ x, hV.gluePerm ((verticalEquiv s) x) =
      (verticalEquiv s) ⟨P.glueIn x.1, (h.mem_glueIn_iff x.1).1 x.2⟩ := fun x => Subtype.ext <| by
    show (if hd : (C.cut P).glue (cutEquiv P (.seg x.1)) ∈ P.bundleVerticals s then
      (⟨_, hd⟩ : {d // d ∈ P.bundleVerticals s}) else
        ⟨cutEquiv P (.seg x.1), mem_bundleVerticals.2 ⟨x.1, x.2, rfl⟩⟩).1 =
      cutEquiv P (.seg (P.glueIn x.1))
    have hcut : (C.cut P).glue (cutEquiv P (.seg x.1)) = cutEquiv P (P.cutGlue (.seg x.1)) :=
      cut_glue P _
    split_ifs with hd
    · show (C.cut P).glue (cutEquiv P (.seg x.1)) = _
      rw [hcut]
      obtain ⟨y, hy, e⟩ := mem_bundleVerticals.1 hd
      rw [hcut] at e
      by_cases hk : C.kind x.1.1 = .glued
      · have hg : P.cutGlue (.seg x.1) = .seg (P.glueGap x.1) := by rw [cutGlue, if_pos hk]; rfl
        rw [hg] at e ⊢
        obtain rfl : y = P.glueGap x.1 := by simpa using e
        rw [glueIn, if_pos ⟨h.parallel _ x.2, hk, h.parallel _ hy⟩]
      · rw [cutGlue, if_neg hk, glueIn, if_neg fun hc => hk hc.2.1]
    · rw [glueIn, if_neg]
      rintro ⟨-, hk, hp⟩
      refine hd (mem_bundleVerticals.2 ⟨P.glueGap x.1,
        h.step x.1 x.2 _ ⟨h.parallel _ x.2, hp, .inr (.inr ⟨hk, rfl⟩)⟩, ?_⟩)
      rw [hcut, cutGlue, if_pos hk]
      rfl
  rw [PatternedComplex.baseEuler, Pattern.baseEuler,
    card_quotient_comap_eq_numCircles h.mem_flipGap_iff h.mem_glueIn_iff (verticalEquiv s) hflip
      hglue,
    card_quotient_comap_eq_numCircles h.mem_mateIn_iff h.mem_glueIn_iff (verticalEquiv s) hside
      hglue,
    card_quotient_comap_eq_numCircles h.mem_flipGap_iff h.mem_mateIn_iff (verticalEquiv s) hflip
      hside]

/-- The ends of the part are marked exactly at lakes. -/
theorem hasFullEnds : (C.cut P).HasFullEnds (P.bundleVerticals s) := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := mem_bundleVerticals.1 hd
  obtain ⟨q, hq, h₁, -⟩ := (h.parallel x hx).isStrip.cutNext_cutNext
  rw [cut_next, h₁, cut_mark, cut_kind, cutMark, (P.gapBefore_eq_iff.1 hq).1]
  rfl

end IsBundleClosed

/-- The base over one component of the bundle is connected. -/
theorem isBaseConnected_of_mem_bundleClasses {c : Finset (Place P.count)}
    (hc : c ∈ P.bundleClasses) : (C.cut P).IsBaseConnected (P.bundleVerticals c) := by
  classical
  have h := isBundleClosed_of_mem_bundleClasses hc
  obtain ⟨x₀, -, rfl⟩ := mem_image.1 hc
  set c := univ.filter fun y => P.bundleSetoid x₀ y with hcdef
  have key : ∀ z w, P.bundleSetoid z w → (z ∈ c ↔ w ∈ c) ∧
      (z ∈ c → EqvGen ((C.cut P).BaseStep (P.bundleVerticals c)) (cutEquiv P (.seg z))
        (cutEquiv P (.seg w))) := by
    intro z w hzw
    have hmem : ∀ {z w}, P.bundleSetoid z w → (z ∈ c ↔ w ∈ c) := fun {z w} hzw => by
      simp only [hcdef, mem_filter, mem_univ, true_and]
      exact ⟨fun hz => P.bundleSetoid.trans' hz hzw,
        fun hw => P.bundleSetoid.trans' hw (P.bundleSetoid.symm' hzw)⟩
    refine ⟨hmem hzw, ?_⟩
    induction hzw with
    | rel z w hzw =>
      intro hz
      refine .rel _ _ ⟨mem_bundleVerticals.2 ⟨z, hz, rfl⟩,
        mem_bundleVerticals.2 ⟨w, (hmem (.rel _ _ hzw)).1 hz, rfl⟩, ?_⟩
      obtain ⟨-, -, rfl | rfl | ⟨hk, rfl⟩⟩ := hzw
      · exact .inl (cut_flip_seg z).symm
      · exact .inr (.inl (h.next_next_seg hz).symm)
      · refine .inr (.inr ?_)
        rw [cut_glue, cutGlue, if_pos hk]
        rfl
    | refl z => exact fun _ => .refl _
    | symm z w hzw ih => exact fun hw => .symm _ _ (ih ((hmem hzw).2 hw))
    | trans z w v hzw _ ih ih' => exact fun hz => .trans _ _ _ (ih hz) (ih' ((hmem hzw).1 hz))
  intro d hd e he
  obtain ⟨x, hx, rfl⟩ := mem_bundleVerticals.1 hd
  obtain ⟨y, hy, rfl⟩ := mem_bundleVerticals.1 he
  exact (key x y (P.bundleSetoid.trans' (P.bundleSetoid.symm' (mem_filter.1 hx).2)
    (mem_filter.1 hy).2)).2 hx

/-- **A component of the bundle may be dropped** exactly when its base is no sphere and, as a
disc, has four marked verticals, each seen from two lakes. -/
theorem isUsefulBase_bundleClass_iff {c : Finset (Place P.count)} (hc : c ∈ P.bundleClasses)
    (hV : (C.cut P).IsProductSet (P.bundleVerticals c)) :
    (C.cut P).IsUsefulBase (P.bundleVerticals c) hV ↔
      P.baseEuler c ≤ 0 ∨ (P.baseEuler c = 1 ∧
        8 ≤ {x ∈ c | C.kind x.1 = .lake ∧ C.mark x.1 = true}.card) := by
  have h := isBundleClosed_of_mem_bundleClasses hc
  constructor
  · intro hu
    simpa only [h.baseEuler_eq hV, verticalMarks_bundleVerticals] using hu.disc
  · intro hd
    exact ⟨isBaseConnected_of_mem_bundleClasses hc, h.hasFullEnds,
      by simpa only [h.baseEuler_eq hV, verticalMarks_bundleVerticals] using hd⟩

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
