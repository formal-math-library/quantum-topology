/-
Glued regions meet each edge once through the steps.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Opened
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Plate
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.PlateFitting
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Restrict

/-!
# Regions that meet each edge once

In a stage the darts of one glued region lie on different edges of the complex. Cutting, plating,
ungluing and truncation keep this: a segment keeps the edge of its old dart, the two sides of an
arc go to two regions, and the sides of a plate take the edges of the chain that is glued to it.
So no collapsed group is closed up by a single region, and each plate has two sides at least.

## Main definitions

* `PatternedComplex.HasEmbeddedRegions`.

## Main results

* `PatternedComplex.HasEmbeddedRegions.cut`, `PatternedComplex.IsPurgedBy.hasEmbeddedRegions`.
* `PatternedComplex.IsCollapseList.two_le`: each plate has two sides at least.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

variable (C) in
/-- No glued region meets an edge of the complex twice. -/
def HasEmbeddedRegions : Prop :=
  ∀ d e, C.kind d = .glued → C.SameRegion d e → circleSetoid C.flip C.glue d e → d = e

/-- Across a gluing of four-sided regions the edges at a seam of a chain are those of the
regions glued to them. -/
theorem circleSetoid_next_glue {o o' : Fin C.size} (hk : C.kind (C.glue o) = .glued)
    (hrim : C.next (C.next (C.next (C.next (C.glue o')))) = C.glue o')
    (hk' : C.kind (C.glue o') = .glued)
    (h : circleSetoid C.flip C.glue (C.next.symm o) (C.next o')) :
    circleSetoid C.flip C.glue (C.next (C.glue o))
      (C.next (C.next (C.next (C.glue o')))) := by
  rw [C.kind_glue] at hk hk'
  have h₁ : C.next (C.glue o) = C.glue (C.next.symm o) := by
    have hp : C.kind (C.next.symm o) = .glued := by
      rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, hk]
    refine Eq.trans ?_ (C.next_glue_next _ hp)
    show _ = C.next (C.glue (C.next (C.next.symm o)))
    rw [Equiv.apply_symm_apply]
  have h₂ : C.next (C.next (C.next (C.glue o'))) = C.glue (C.next o') :=
    C.next.injective (hrim.trans (C.next_glue_next _ hk').symm)
  rw [h₁, h₂]
  exact Setoid.trans' _ (Setoid.symm' _ (circleSetoid_right _ _ _))
    (Setoid.trans' _ h (circleSetoid_right _ _ _))

/-- **Cutting keeps glued regions embedded.** -/
theorem HasEmbeddedRegions.cut (hC : C.HasEmbeddedRegions) (P : C.Pattern) :
    (C.cut P).HasEmbeddedRegions := by
  classical
  obtain ⟨ε, hεf, hεg⟩ := exists_alternating (a := C.flip) (b := C.glue) C.flip_flip C.flip_ne
    C.glue_glue
  let other : Point P.count → Point P.count := fun p =>
    if C.kind p.1 = .glued then P.gluePoint (P.arc p) else p
  let lab : P.CutDart → (Quotient (circleSetoid C.flip C.glue) × ℕ) ⊕ Finset (Point P.count) :=
    fun u => match u with
    | .seg x => .inl (⟦x.1⟧, if ε x.1 then P.count x.1 - x.2.1 else x.2.1)
    | .along p => .inr {p, other p}
    | .beside p => .inr {p, other p}
  have hseg : ∀ (x : Place P.count) (y : Place P.count), circleSetoid C.flip C.glue x.1 y.1 →
      ε y.1 = !ε x.1 → P.count y.1 = P.count x.1 → y.2.1 = P.count x.1 - x.2.1 →
      lab (.seg x) = lab (.seg y) := fun x y h hε hc hi => by
    simp only [lab, Quotient.sound h, hε, hc, hi]
    have := x.2.2
    cases ε x.1 <;> simp
    all_goals omega
  have hother : ∀ p : Point P.count, C.kind p.1 = .glued → other (other p) = p := fun p h => by
    have h' : C.kind (P.gluePoint (P.arc p)).1 = .glued := by
      rw [P.fst_gluePoint, C.kind_glue, P.kind_arc, h]
    simp only [other, if_pos h, if_pos h']
    rw [P.arc_gluePoint, P.arc_arc, P.gluePoint_gluePoint]
  have hkey : ∀ u v, circleSetoid (C.cut P).flip (C.cut P).glue (cutEquiv P u) (cutEquiv P v) →
      lab u = lab v := fun u v h => by
    have hle : circleSetoid (C.cut P).flip (C.cut P).glue ≤
        Setoid.ker fun z => lab ((cutEquiv P).symm z) := circleSetoid_le (fun z => by
      obtain ⟨w, rfl⟩ := (cutEquiv P).surjective z
      show lab _ = lab _
      rw [cut_flip, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases w with x | p | p
      · exact hseg x _ (circleSetoid_left _ _ _) (hεf _) (P.count_flip _) rfl
      · rfl
      · rfl) fun z => by
      obtain ⟨w, rfl⟩ := (cutEquiv P).surjective z
      show lab _ = lab _
      rw [cut_glue, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases w with x | p | p
      · by_cases h : C.kind x.1 = .glued
        · rw [Pattern.cutGlue, if_pos h]
          exact hseg x _ (circleSetoid_right _ _ _) (hεg _ ((C.glue_ne_iff _).2 h))
            (P.count_glue _) rfl
        · rw [Pattern.cutGlue, if_neg h]
      · by_cases h : C.kind p.1 = .glued
        · rw [Pattern.cutGlue, if_pos h]
          simp only [lab]
          have e : P.gluePoint (P.arc p) = other p := (if_pos h).symm
          rw [e, hother p h, Finset.pair_comm]
        · rw [Pattern.cutGlue, if_neg h]
      · rfl
    have := hle h
    simpa using (show lab ((cutEquiv P).symm _) = lab ((cutEquiv P).symm _) from this)
  intro d e hd hr hc
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  obtain ⟨n, hn⟩ := hr.exists_nat_pow_eq
  have hit : ∀ m, ((C.cut P).next ^ m) (cutEquiv P u) = cutEquiv P (P.cutNext^[m] u) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Perm.mul_apply, ih, cut_next, Function.iterate_succ_apply']
  rw [hit] at hn
  subst hn
  rw [cut_kind] at hd
  have hnb : ∀ p, u ≠ .beside p := fun p h => by
    subst h
    exact RegionKind.noConfusion (hd : RegionKind.lake = RegionKind.glued)
  obtain ⟨ho, hnb'⟩ := P.sameRegion_origin_iterate hnb n
  have hl := hkey _ _ hc
  refine congrArg (cutEquiv P) ?_
  generalize P.cutNext^[n] u = v at ho hnb' hl ⊢
  rcases u with x | p | p
  · rcases v with y | q | q <;> simp only [lab, reduceCtorEq] at hl
    obtain ⟨hq, hi⟩ := Prod.ext_iff.1 (Sum.inl.inj hl)
    have hxy : x.1 = y.1 := hC _ _ hd ho (Quotient.exact hq)
    refine congrArg Pattern.CutDart.seg (Place.ext_val hxy ?_)
    have := x.2.2
    have := y.2.2
    simp only [← hxy] at hi this
    split_ifs at hi <;> omega
  · rcases v with y | q | q <;> simp only [lab, reduceCtorEq] at hl
    · have hq : q ∈ ({p, other p} : Finset _) := by
        rw [Sum.inr.inj hl]
        exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 hq with rfl | hq
      · rfl
      · exfalso
        have hp : C.kind p.1 = .glued := hd
        rw [Finset.mem_singleton.1 hq] at ho
        refine C.glue_not_sameCycle (P.arc p).1 (by rw [P.kind_arc, hp]) ?_
        simp only [Pattern.origin, other, if_pos hp, P.fst_gluePoint] at ho
        exact (P.sameRegion_arc p).symm.trans ho
    · exact absurd rfl (hnb' q)
  · exact absurd rfl (hnb p)

/-- **Ungluing keeps glued regions embedded.** -/
theorem HasEmbeddedRegions.unglue (hC : C.HasEmbeddedRegions) {W : Finset (Fin C.size)}
    (hW : C.IsUngluable W) : (C.unglue hW).HasEmbeddedRegions := by
  intro (d : Fin C.size) (e : Fin C.size) hd hr hc
  have hdW : d ∉ W := fun h => by simp [kind_unglue_of_mem hW h] at hd
  rw [kind_unglue_of_not_mem hW hdW] at hd
  refine hC d e hd hr (circleSetoid_le (α := C.flip) (τ := hW.keptGlue)
    (r := circleSetoid C.flip C.glue) (circleSetoid_left _ _) (fun z => ?_) hc)
  rw [IsUngluable.keptGlue_apply]
  split_ifs
  · exact Setoid.refl' _ z
  · exact circleSetoid_right _ _ z

/-- **Restriction keeps glued regions embedded.** -/
theorem HasEmbeddedRegions.restrict (hC : C.HasEmbeddedRegions) {L : List (Fin C.size)}
    (hL : C.IsClosedList L) : (C.restrict L hL).HasEmbeddedRegions := by
  intro (d : Fin L.length) (e : Fin L.length) hd hr hc
  refine hL.get_injective (hC _ _ hd ?_ ?_)
  · exact (hL.sameRegion_iff d e).1 hr
  · exact circleSetoid_le (r := Setoid.comap L.get (circleSetoid C.flip C.glue))
      (fun z => by
        show circleSetoid C.flip C.glue (L.get z) (L.get ((C.restrict L hL).flip z))
        rw [get_restrict_flip]
        exact circleSetoid_left _ _ _)
      (fun z => by
        show circleSetoid C.flip C.glue (L.get z) (L.get ((C.restrict L hL).glue z))
        rw [get_restrict_glue]
        exact circleSetoid_right _ _ _) hc

/-- **Truncation keeps glued regions embedded.** -/
theorem HasEmbeddedRegions.truncateSeamed (hC : C.HasEmbeddedRegions) {E : Fin C.size → Bool}
    (hE : C.IsTruncatable E) : (C.truncateSeamed hE).HasEmbeddedRegions := by
  intro d e hd hr hc
  obtain ⟨u, rfl⟩ := (truncEquiv E).surjective d
  rw [truncateSeamed_kind] at hd
  rcases u with x | x | x | x
  · have hd : C.kind x = .glued := hd
    obtain ⟨n, hn⟩ := hr.exists_nat_pow_eq
    have hit : ∀ m, (C.truncateSeamed hE).next^[m] (truncEquiv E (.old x)) =
        truncEquiv E (.old (C.next^[m] x)) ∧ C.kind (C.next^[m] x) = .glued := fun m => by
      induction m with
      | zero => exact ⟨rfl, hd⟩
      | succ m ih =>
        refine ⟨(Function.iterate_succ_apply' _ m _).trans
          ((congrArg _ ih.1).trans ((truncateSeamed_next hE _).trans ?_)), ?_⟩
        · rw [Function.iterate_succ_apply', truncNext_old_of_glued hE ih.2]
        · rw [Function.iterate_succ_apply', next_apply, C.kind_next, ih.2]
    replace hn := hn.symm.trans ((congrFun (Perm.coe_pow _ n) _).trans (hit n).1)
    subst hn
    have hle : circleSetoid (C.truncateSeamed hE).flip (C.truncateSeamed hE).glue ≤
        Setoid.comap (fun z => truncOrigin ((truncEquiv E).symm z))
          (circleSetoid C.flip C.glue) := circleSetoid_le (fun z => by
      obtain ⟨w, rfl⟩ := (truncEquiv E).surjective z
      show circleSetoid C.flip C.glue (truncOrigin ((truncEquiv E).symm (truncEquiv E w)))
        (truncOrigin ((truncEquiv E).symm _))
      rw [truncateSeamed_flip, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases w with y | y | y | y
      · by_cases h : E y = true
        · simp only [truncFlip, dif_pos h, truncOrigin]
          exact Setoid.refl' _ y
        · simp only [truncFlip, dif_neg h, truncOrigin]
          exact circleSetoid_left _ _ _
      all_goals exact Setoid.refl' _ _) fun z => by
      obtain ⟨w, rfl⟩ := (truncEquiv E).surjective z
      show circleSetoid C.flip C.glue (truncOrigin ((truncEquiv E).symm (truncEquiv E w)))
        (truncOrigin ((truncEquiv E).symm _))
      rw [truncateSeamed_glue, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases w with y | y | y | y
      · exact circleSetoid_right _ _ _
      all_goals exact Setoid.refl' _ _
    refine congrArg (fun z => truncEquiv E (.old z))
      (hC x _ hd ⟨n, by rw [zpow_natCast, Perm.coe_pow]⟩ ?_)
    have : circleSetoid C.flip C.glue (truncOrigin ((truncEquiv E).symm _))
        (truncOrigin ((truncEquiv E).symm _)) := hle hc
    simpa [truncOrigin] using this
  · cases hd
  · cases hd
  · exact absurd hd (hE.third x.1 x.2)

namespace PlateData

variable {D : C.PlateData}

/-- Old darts on one edge of a plated complex are related as soon as the two edges at each seam
of a plate are, in any relation that flip and gluing respect. -/
theorem rel_of_circleSetoid_plated (r : Setoid (Fin C.size)) (hflip : ∀ x, r x (C.flip x))
    (hglue : ∀ x, r x (C.glue x))
    (hjoin : ∀ i d e, D.side i = some d → D.side (D.succ i) = some e →
      r (C.next d) (C.next (C.next (C.next e))))
    {x y : D.kept} (h : circleSetoid (C.plated D).flip (C.plated D).glue
      (D.dartNumber (.old x)) (D.dartNumber (.old y))) : r x.1 y.1 := by
  classical
  let at_ : Fin D.sides → Fin 4 → Option (Quotient r) := fun i j =>
    (D.side i).map fun d => ⟦C.next^[j] d⟧
  let lab₁ : Fin D.sides × Fin 4 → Option (Quotient r) := fun x =>
    if (D.side x.1).isSome then at_ x.1 x.2 else
      (![none, at_ (D.succ x.1) 3, none, at_ (D.succ.symm x.1) 1] :
        Fin 4 → Option (Quotient r)) x.2
  let lab : D.PlateDart → Option (Quotient r) := fun u => match u with
    | .old d => some ⟦d.1⟧
    | .side z => lab₁ z
    | .cover i b => lab₁ (i, if b then 2 else 0)
  have hsym : ∀ i, lab₁ (i, 1) = lab₁ (D.succ i, 3) := fun i => by
    simp only [lab₁]
    cases hi : D.side i <;> cases hs : D.side (D.succ i) <;> simp [at_, hi, hs]
    exact Quotient.sound (hjoin i _ _ hi hs)
  have hle : circleSetoid (C.plated D).flip (C.plated D).glue ≤
      Setoid.ker fun z => lab (D.dartNumber.symm z) := circleSetoid_le (fun z => by
    obtain ⟨w, rfl⟩ := D.dartNumber.surjective z
    show lab _ = lab _
    rw [plated_flip_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases w with d | ⟨i, j⟩ | ⟨i, _ | _⟩
    · exact congrArg some (Quotient.sound (hflip _))
    · fin_cases j
      · rfl
      · exact hsym i
      · rfl
      · show lab₁ (i, 3) = lab₁ (D.succ.symm i, 1)
        rw [hsym, D.succ.apply_symm_apply]
    · rfl
    · rfl) fun z => by
    obtain ⟨w, rfl⟩ := D.dartNumber.surjective z
    show lab _ = lab _
    rw [plated_glue_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases w with ⟨d, hd⟩ | z | ⟨i, b⟩
    · by_cases h : ∃ z, D.IsCorner z d
      · obtain ⟨z, hz⟩ := h
        rw [D.plateGlue_corner hz]
        obtain ⟨e, he, hze⟩ := hz
        simp [lab, lab₁, at_, he, hze]
      · rw [D.plateGlue_old hd h]
        exact congrArg some (Quotient.sound (hglue d))
    · rcases D.exists_isCorner_or_none z with ⟨c, hc⟩ | hn
      · rw [D.plateGlue_side hc]
        obtain ⟨e, he, hze⟩ := hc
        simp [lab, lab₁, at_, he, hze]
      · rw [D.plateGlue_side_none hn]
    · rfl
  have := hle h
  exact Quotient.exact (Option.some.inj (by simpa [Setoid.ker, Function.onFun, lab] using this))

end PlateData

/-- **Plates keep glued regions embedded** when the edges at each seam of a plate are one. -/
theorem HasEmbeddedRegions.plated (hC : C.HasEmbeddedRegions) {D : C.PlateData}
    (hjoin : ∀ i d e, D.side i = some d → D.side (D.succ i) = some e →
      circleSetoid C.flip C.glue (C.next d) (C.next (C.next (C.next e)))) :
    (C.plated D).HasEmbeddedRegions := by
  intro z w hz hr hc
  have key : ∀ a b : D.kept, circleSetoid (C.plated D).flip (C.plated D).glue
      (D.dartNumber (.old a)) (D.dartNumber (.old b)) → circleSetoid C.flip C.glue a.1 b.1 :=
    fun a b => PlateData.rel_of_circleSetoid_plated _ (circleSetoid_left _ _)
      (circleSetoid_right _ _) hjoin
  obtain ⟨u, rfl⟩ := D.dartNumber.surjective z
  obtain ⟨n, hn⟩ := hr.exists_nat_pow_eq
  have hit : ∀ m, ((C.plated D).next ^ m) (D.dartNumber u) =
      D.dartNumber (D.plateNext^[m] u) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, ih, PlateData.plated_next_apply, Function.iterate_succ_apply']
  rw [hit] at hn
  subst hn
  rw [PlateData.plated_kind_apply] at hz
  rcases u with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, b⟩
  · obtain ⟨hm, e⟩ := D.plateNext_iterate_old ⟨d, hd⟩ n
    rw [e] at hc ⊢
    have h := hC d _ hz ⟨n, by rw [zpow_natCast, Perm.coe_pow]⟩ (key _ _ hc)
    exact congrArg (fun a => D.dartNumber (.old a)) (Subtype.ext h)
  · obtain ⟨⟨i₁, j'⟩, e⟩ := D.plateNext_iterate_side (i, j) n
    obtain rfl : i = i₁ := by
      have hfst : ∀ m, ∃ k, D.plateNext^[m] (.side (i, j)) = .side (i, k) := fun m => by
        induction m with
        | zero => exact ⟨j, rfl⟩
        | succ m ih =>
          obtain ⟨k, hk⟩ := ih
          exact ⟨k - 1, by rw [Function.iterate_succ_apply', hk]; rfl⟩
      obtain ⟨k, hk⟩ := hfst n
      rw [e] at hk
      exact (congrArg Prod.fst (PlateData.PlateDart.side.inj hk)).symm
    rw [e] at hc ⊢
    obtain ⟨d, hd⟩ : ∃ d, D.side i = some d := by
      refine Option.isSome_iff_exists.1 ?_
      simp only [PlateData.plateKind] at hz
      split_ifs at hz with hs
      exact hs
    have hc₁ : D.IsCorner (i, j) (C.next^[j] d) := ⟨d, hd, rfl⟩
    have hc₂ : D.IsCorner (i, j') (C.next^[j'] d) := ⟨d, hd, rfl⟩
    have hg : ∀ {k : Fin 4} {c} (h : D.IsCorner (i, k) c),
        circleSetoid (C.plated D).flip (C.plated D).glue (D.dartNumber (.old ⟨c, h.mem⟩))
          (D.dartNumber (.side (i, k))) := fun {k c} h => by
      rw [← D.plateGlue_corner h, ← PlateData.plated_glue_apply]
      exact circleSetoid_right _ _ _
    have h := hC (C.next^[j] d) (C.next^[j'] d) hc₁.kind_eq
      ?_ (key ⟨_, hc₁.mem⟩ ⟨_, hc₂.mem⟩
        (Setoid.trans' _ (hg hc₁) (Setoid.trans' _ hc (Setoid.symm' _ (hg hc₂)))))
    · rw [show j = j' from congrArg Prod.snd (D.corner_injective (i, j) (i, j') d d hd hd h)]
    · have hs : ∀ k : ℕ, C.SameRegion d (C.next^[k] d) := fun k =>
        ⟨k, by rw [zpow_natCast, Perm.coe_pow]⟩
      exact (hs j).symm.trans (hs j')
  · cases hz

/-- Along an outer chain the far edge of a region and the near edge of the next are two darts
of one edge. -/
theorem IsOuterChain.circleSetoid_next {out : List (Fin C.size)} {closed : Bool}
    (h : C.IsOuterChain out closed) {k l : ℕ} (hk : k < out.length) (hl : l < out.length)
    (hkl : k + 1 = l ∨ closed = true ∧ k + 1 = out.length ∧ l = 0) :
    circleSetoid C.flip C.glue (C.next.symm out[k]) (C.next out[l]) ∧
      C.next.symm out[k] ≠ C.next out[l] := by
  have hfar : C.next (C.next (C.next out[k])) = C.next.symm out[k] :=
    (C.next.eq_symm_apply).2 (h.rim _ (List.getElem_mem _))
  have hmate : C.boundaryMate (C.next (C.next (C.next out[k]))) = C.next out[l] := by
    rcases hkl with rfl | ⟨rfl, hkz, rfl⟩
    · have hzip : (out[k], out[k + 1]) ∈ out.zip out.tail := by
        refine List.mem_iff_getElem.2 ⟨k, by simp; omega, ?_⟩
        simp [List.getElem_zip, List.getElem_tail]
      exact (h.follows _ hzip).2
    · have hhead : out.head? = some (out[0]'(by omega)) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
      have hlast : out.getLast? = some out[k] := by
        rw [List.getLast?_eq_getElem?]
        exact List.getElem?_eq_some_iff.2 ⟨by omega, getElem_congr_idx (by omega)⟩
      have hends := h.ends _ hhead _ hlast
      rw [if_pos rfl] at hends
      exact hends.2
  rw [← hfar, ← hmate]
  refine ⟨circleSetoid_boundaryMate _, (C.boundaryMate_ne ?_).symm⟩
  rw [next_apply, C.kind_next, next_apply, C.kind_next, next_apply, C.kind_next,
    h.kind _ (List.getElem_mem _)]
  exact nofun

/-- The edge at the far end of a region of the chain of a group that may be collapsed is the one
at the near end of the next. -/
theorem IsCollapsible.circleSetoid_chain {V : Finset (Fin C.size)}
    {r : C.CapRecord} (h : C.IsCollapsible V r)
    {k l : ℕ} (hk : k < r.out.length) (hl : l < r.out.length)
    (hkl : k + 1 = l ∨ r.lakes = 0 ∧ k + 1 = r.out.length ∧ l = 0) :
    circleSetoid C.flip C.glue (C.next.symm r.out[k]) (C.next r.out[l]) ∧
      C.next.symm r.out[k] ≠ C.next r.out[l] ∧ C.kind r.out[k] = .glued := by
  obtain ⟨hQ, D, out, hD, hout, htest⟩ := h
  obtain ⟨hlen₀, hget⟩ := List.forall₂_iff_get.1 hout
  have hlen : r.out.length = out.length := hlen₀
  have hchain : ((C.unglue hQ).plated D).IsOuterChain out (decide (r.lakes = 0)) := by
    rcases htest with h | ⟨-, -, h, -⟩
    exacts [h.chain, h]
  have hold : ∀ (j : ℕ) (hj : j < r.out.length),
      ∃ h : r.out[j] ∈ D.kept, out[j]'(hlen ▸ hj) = D.dartNumber (.old ⟨r.out[j], h⟩) := fun j hj =>
    hget j hj (hlen ▸ hj)
  obtain ⟨hok, ek⟩ := hold k hk
  obtain ⟨hol, el⟩ := hold l hl
  have hnext : ∀ (y : Fin C.size) (hy : y ∈ D.kept),
      ((C.unglue hQ).plated D).next (D.dartNumber (.old ⟨y, hy⟩)) =
        D.dartNumber (.old ⟨C.next y, D.next_mem hy⟩) :=
    fun y hy => PlateData.plated_next_apply _
  have hprev : C.next.symm r.out[k] = C.flip (C.rot (C.rot r.out[k])) :=
    C.next.symm_apply_eq.2 (next_flip_rot_rot _).symm
  have hpk : C.next.symm r.out[k] ∈ D.kept := hprev ▸ PlateData.flip_rot_rot_mem hok
  have hfar : ((C.unglue hQ).plated D).next.symm out[k] = D.dartNumber (.old ⟨_, hpk⟩) := by
    rw [Equiv.symm_apply_eq, hnext, ek]
    exact congrArg (fun a => D.dartNumber (.old a))
      (Subtype.ext (C.next.apply_symm_apply _).symm)
  have hnear : ((C.unglue hQ).plated D).next out[l] =
      D.dartNumber (.old ⟨C.next r.out[l], D.next_mem hol⟩) := by rw [el, hnext]
  obtain ⟨hcz, hne⟩ := hchain.circleSetoid_next (hlen ▸ hk) (hlen ▸ hl) (by simpa [hlen] using hkl)
  rw [hfar, hnear] at hcz hne
  refine ⟨?_, fun e => hne (congrArg (fun a => D.dartNumber (.old a)) (Subtype.ext e)),
    hQ.kind _ ?_⟩
  · refine PlateData.rel_of_circleSetoid_plated (C := C.unglue hQ) (circleSetoid C.flip C.glue)
      (circleSetoid_left _ _) (fun (x : Fin C.size) => ?_)
      (fun i (d e : Fin C.size) hd he => ?_) hcz
    · show circleSetoid C.flip C.glue x (hQ.keptGlue x)
      rw [IsUngluable.keptGlue_apply]
      split_ifs
      · exact Setoid.refl' _ _
      · exact circleSetoid_right _ _ _
    · obtain ⟨p, hp, -⟩ := hD.exists_block i
      simp at hp
  · simp only [chainDarts, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
    exact Or.inl ⟨_, List.getElem_mem hk, List.mem_cons_self⟩

/-- Along the chain of every group of a collapse list the far edge of a region is the near edge of
the next. -/
theorem IsCollapseList.circleSetoid_chain {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    (h : C.IsCollapseList V rs) {r : C.CapRecord} (hr : r ∈ rs) {k l : ℕ}
    (hk : k < r.out.length) (hl : l < r.out.length)
    (hkl : k + 1 = l ∨ r.lakes = 0 ∧ k + 1 = r.out.length ∧ l = 0) :
    circleSetoid C.flip C.glue (C.next.symm r.out[k]) (C.next r.out[l]) ∧
      C.next.symm r.out[k] ≠ C.next r.out[l] ∧ C.kind r.out[k] = .glued :=
  (h.collapsible r hr).circleSetoid_chain hk hl hkl

/-- **Each plate has two sides at least.** -/
theorem IsCollapseList.two_le {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    (h : C.IsCollapseList V rs) (hC : C.HasEmbeddedRegions) :
    ∀ r ∈ rs, 2 ≤ r.out.length + (r.lakes : ℕ) := by
  intro r hr
  have hne : r.out ≠ [] := by
    obtain ⟨hQ, D, out, -, hout, htest⟩ := h.collapsible r hr
    have hne : out ≠ [] := by
      rcases htest with h | ⟨-, -, h, -⟩
      exacts [h.chain.ne_nil, h.ne_nil]
    exact fun h0 => hne (List.length_eq_zero_iff.1
      (hout.length_eq.symm.trans (List.length_eq_zero_iff.2 h0)))
  have hpos := List.length_pos_of_ne_nil hne
  by_contra hlt
  have hone : r.out.length = 1 := by omega
  obtain ⟨hc, hne', hk⟩ := h.circleSetoid_chain hr (k := 0) (l := 0) hpos hpos
    (.inr ⟨Fin.ext (show (r.lakes : ℕ) = 0 by omega), hone.symm, rfl⟩)
  refine hne' (hC _ _ ?_ ?_ hc)
  · rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, hk]
  · exact ⟨2, by simp [zpow_ofNat, pow_two]⟩

/-- At each seam of the plates of a collapse list the two receiving regions meet in one edge. -/
theorem PlateData.IsPlateOf.circleSetoid_join {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    {D : C.PlateData} (hplates : D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs))
    (hrs : C.IsCollapseList V rs) {i : Fin D.sides} {d e : Fin C.size} (hd : D.side i = some d)
    (he : D.side (D.succ i) = some e) :
    circleSetoid C.flip C.glue (C.next d) (C.next (C.next (C.next e))) := by
  classical
  obtain ⟨p, hp, m, hmn, hi, hsucc, -, -⟩ := hplates.exists_block i
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
  simp only [List.length_map] at hmn hsucc
  rw [hd, List.getElem?_map] at hi
  rw [he, List.getElem?_map] at hsucc
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hi.symm
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hsucc.symm
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hm', rfl⟩ := List.getElem?_eq_some_iff.1 hb
  refine circleSetoid_next_glue (D.side_glued _ _ hd) (D.rim _ _ he) (D.side_glued _ _ he)
    (hrs.circleSetoid_chain hs hm hm' ?_).1
  by_cases hlt : m + 1 < s.out.length + (s.lakes : ℕ)
  · exact .inl (Nat.mod_eq_of_lt hlt).symm
  · have h0 : (s.lakes : ℕ) = 0 := by omega
    refine .inr ⟨Fin.ext h0, by omega, ?_⟩
    rw [show m + 1 = s.out.length + (s.lakes : ℕ) by omega, Nat.mod_self]

/-- **A purge keeps glued regions embedded.** -/
theorem IsPurgedBy.hasEmbeddedRegions {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    {C' : PatternedComplex} (h : C.IsPurgedBy V rs C') (hC : C.HasEmbeddedRegions) :
    C'.HasEmbeddedRegions := by
  classical
  obtain ⟨-, hrs, D, W, hW, L, hL, hE, hplates, -, -, -, htable⟩ := h
  obtain rfl := table_injective htable
  exact (((hC.plated fun _ _ _ => hplates.circleSetoid_join hrs).unglue hW).restrict
    hL).truncateSeamed hE

end NormalSurfaces.Knottedness.PatternedComplex
