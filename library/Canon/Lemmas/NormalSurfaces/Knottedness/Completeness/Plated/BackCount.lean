/-
A disc side of a lifted pattern comes down to a disc side.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.BackRegions

/-!
# Disc sides of lifted patterns

The vertices, segments and faces of a colour over those of the plated complex differ in two
places. On the paths each dart but the first brings one segment and half a vertex, and inside the
faces of a part the Euler number of a colour is that of the cell. So a disc side comes down to a
disc side.

## Main results

* `PatternedComplex.CollapseSetting.Refinements.IsLift.card_gaps_not_isHidden`: the gaps that are
  not hidden.
* `PatternedComplex.CollapseSetting.Refinements.IsLift.isDiscSide_downColour`: the disc side.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements

open Equiv Function PlateData

/-- Classes of some points by the fibres of a map that is constant on them. -/
theorem card_quotient_eq_sum {α ι : Type*} [Finite α] [Fintype ι] (r : Setoid α) {p : α → Prop}
    (f : α → ι) (hf : ∀ x y, p x → p y → r x y → f x = f y) :
    Nat.card (Quotient (r.comap (Subtype.val : {x // p x} → α))) =
      ∑ l, Nat.card (Quotient (r.comap (Subtype.val : {x // p x ∧ f x = l} → α))) := by
  let g : Quotient (r.comap (Subtype.val : {x // p x} → α)) → ι :=
    Quotient.lift (fun x => f x.1) fun x y h => hf _ _ x.2 y.2 h
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
  refine Finset.sum_congr rfl fun l _ => (Nat.card_eq_of_bijective (Quotient.lift
    (fun x : {x // p x ∧ f x = l} => (⟨⟦⟨x.1, x.2.1⟩⟧, x.2.2⟩ : {q // g q = l}))
    fun x y h => Subtype.ext (Quotient.sound h)) ⟨?_, ?_⟩).symm
  · rintro ⟨x⟩ ⟨y⟩ h
    have h' := Quotient.exact (congrArg Subtype.val h)
    exact Quotient.sound h'
  · rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨⟦⟨x.1, x.2, hq⟩⟧, rfl⟩

/-- Some points by the fibres of a map. -/
theorem card_subtype_eq_sum {α ι : Type*} [Finite α] [Fintype ι] {p : α → Prop} (f : α → ι) :
    Nat.card {x // p x} = ∑ l, Nat.card {x // p x ∧ f x = l} := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv fun x : {x // p x} => f x.1), Nat.card_sigma]
  exact Finset.sum_congr rfl fun l _ =>
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p fun x => f x = l)

variable {C : PatternedComplex} {D : C.PlateData} {S : C.CollapseSetting D} {R : S.Refinements}
  {P : (C.plated D).Pattern} {hP : Place P.count → ℤ}

/-- The plated complex has separate caps. -/
theorem hasSeparateCaps_plated (R : S.Refinements) (hsep : C.HasSeparateCaps) :
    (C.plated D).HasSeparateCaps := fun a ha => by
  obtain ⟨d, hd, rfl⟩ := R.exists_isHead ha
  obtain ⟨hh, hb⟩ := R.below_boundaryMate hd.1 (hd.not_isHidden R)
  rw [← hb]
  exact R.kind_below (hsep d hd.1) hh

namespace IsLift

variable {g : Place P.count → ℤ} {Q : ∀ k, (S.part k).Pattern}
  {H G : ∀ k, Place (Q k).count → ℤ} {T : C.Pattern} (hT : R.IsLift P hP g Q H G T)
  {col : Place T.count → Bool} (hsep : C.HasSeparateCaps) (hc : T.IsColouring col)
include hT hsep hc

omit hsep hc in
/-- Below a later gap that is not hidden lies one with its number, on the dart below, and only
one dart over that one has such gaps. -/
theorem later_gap_spec {x : Place T.count} (hx : C.kind x.1 = .lake) (hh : ¬ R.IsHidden x.1)
    (hi : x.2.1 ≠ 0) :
    (R.projGap P hP x.1 x.2.1).1 = R.below x.1 ∧ (R.projGap P hP x.1 x.2.1).2.1 = x.2.1 ∧
      ((x.1 ∈ D.kept ∧ R.below x.1 = S.old x.1) ∨
        ∃ k a, R.cell k a ∧ R.below x.1 = a ∧
          ∃ y, IsRefinement.segDart (R.path k) a = some y ∧ S.emb k y = x.1) := by
  refine ⟨hT.fst_projGap hx hh, ?_⟩
  rcases hT.gap_cases hx with hk | ⟨k, u, hu, hux⟩
  · exact ⟨(projGap_of_mem hT.glued.count_old hk).2, .inl ⟨hk, R.below_of_mem hk⟩⟩
  obtain ⟨a, ha, hua⟩ : (S.part k).IsRim (R.cell k) (R.path k) u.1 :=
    by_contra fun hr => hh ⟨k, _, hu, hr, hux.1.symm⟩
  have hc := (hT.pushed k).count_lake _ hu.1
  rw [(R.isRefinement k).refCount_rim ha hua] at hc
  have hlt : u.2.1 < (Q k).count u.1 + 1 := u.2.2
  have hxu := hux.2
  split at hc
  · next hseg =>
    refine ⟨?_, .inr ⟨k, a, ha, by rw [hux.1, R.below_emb ha hua], u.1, hseg, hux.1.symm⟩⟩
    rw [projGap_emb hux, (R.isRefinement k).refGap_rim ha hua, if_pos hseg]
    simp only
    omega
  · omega

omit hsep hc in
/-- The later gaps over one are one. -/
theorem later_gap_unique {x y : Place T.count} (hx : C.kind x.1 = .lake)
    (hy : C.kind y.1 = .lake) (hhx : ¬ R.IsHidden x.1) (hhy : ¬ R.IsHidden y.1)
    (hix : x.2.1 ≠ 0) (hiy : y.2.1 ≠ 0)
    (h : R.projGap P hP x.1 x.2.1 = R.projGap P hP y.1 y.2.1) : x = y := by
  obtain ⟨fx, ix, cx⟩ := hT.later_gap_spec hx hhx hix
  obtain ⟨fy, iy, cy⟩ := hT.later_gap_spec hy hhy hiy
  have hb : R.below x.1 = R.below y.1 := by rw [← fx, ← fy, h]
  refine Place.ext_val ?_ (by rw [← ix, ← iy, h])
  rcases cx with ⟨hkx, ex⟩ | ⟨k, a, ha, ex, u, hu, hux⟩ <;>
    rcases cy with ⟨hky, ey⟩ | ⟨l, b, hlb, ey, v, hv, hvy⟩
  · exact S.old_inj hkx hky (ex.symm.trans (hb.trans ey))
  · exact absurd (ex.symm.trans (hb.trans ey) ▸ hlb) (R.not_cell_old l _ hkx)
  · exact absurd (ey.symm.trans (hb.symm.trans ex) ▸ ha) (R.not_cell_old k _ hky)
  · obtain rfl := ex.symm.trans (hb.trans ey)
    obtain rfl := R.eq_of_cell k l a ha hlb
    obtain rfl := Option.some_inj.1 (hu.symm.trans hv)
    exact hux.symm.trans hvy

omit hsep hc in
/-- Over a later lake gap lies a later one that is not hidden. -/
theorem exists_later_gap {z : Place P.count} (hz : (C.plated D).kind z.1 = .lake)
    (hi : z.2.1 ≠ 0) : ∃ x : Place T.count, C.kind x.1 = .lake ∧ ¬ R.IsHidden x.1 ∧
      x.2.1 ≠ 0 ∧ R.projGap P hP x.1 x.2.1 = z := by
  by_cases ho : ∃ d ∈ D.kept, S.old d = z.1
  · obtain ⟨d, hd, e⟩ := ho
    have hlt : z.2.1 < T.count d + 1 := by
      rw [← hT.glued.count_old _ hd, e]
      exact z.2.2
    exact ⟨⟨d, ⟨z.2.1, hlt⟩⟩, by rw [← S.kind_old hd, e, hz], R.not_isHidden_of_mem hd, hi,
      (projGap_of_mem hT.glued.count_old hd).right_unique ⟨e.symm, rfl⟩⟩
  obtain ⟨k, hc⟩ := R.exists_cell z.1 fun d hd e => ho ⟨d, hd, e⟩
  obtain ⟨y, hseg, hmem⟩ := (R.isRefinement k).exists_segDart hc
  have hyk := (R.isRefinement k).kind_path _ hc y hmem
  have hy : y ∉ (S.part k).quadDarts (S.out k) := fun hq => by
    obtain ⟨hc', hp'⟩ := R.path_across k y hq
    rw [(R.isRefinement k).eq_of_mem_path _ _ hc hc' y hmem (by simp [hp']),
      (R.face_quad hq).2.2] at hz
    exact RegionKind.noConfusion hz
  have hcount : T.count (S.emb k y) = P.count z.1 := by
    rw [hT.glued.count_emb, (hT.pushed k).count_lake _ hyk,
      (R.isRefinement k).refCount_rim hc hmem, if_pos hseg]
  refine ⟨⟨S.emb k y, ⟨z.2.1, by rw [hcount]; exact z.2.2⟩⟩,
    S.kind_emb_of_isOffChain ⟨hyk, hy⟩, R.not_isHidden_emb ⟨_, hc, hmem⟩, hi, ?_⟩
  rw [projGap, S.byPart_emb, (R.isRefinement k).refGap_rim hc hmem, if_pos hseg]
  exact Place.ext_val rfl (min_eq_left (Nat.le_of_lt_succ z.2.2))

open Classical in
/-- **The gaps of a colour that are not hidden** are those below and one for each dart inside a
path. -/
theorem card_gaps_not_isHidden :
    Nat.card {x : Place T.count //
        (C.kind x.1 = .lake ∧ col x = true) ∧ ¬ R.IsHidden x.1} =
      Nat.card (P.sideGaps (R.downColour P hP col)) +
        Nat.card {e // C.kind e = .lake ∧ ¬ R.IsHidden e ∧ ¬ R.IsHead e ∧
          col ⟨e, 0⟩ = true} := by
  rw [card_subtype_split _ fun x : Place T.count => x.2.1 = 0, Pattern.sideGaps,
    card_subtype_split _ fun z : Place P.count => z.2.1 = 0]
  have hzero : Nat.card {x : Place T.count //
        ((C.kind x.1 = .lake ∧ col x = true) ∧ ¬ R.IsHidden x.1) ∧ x.2.1 = 0} =
      Nat.card {e // C.kind e = .lake ∧ ¬ R.IsHidden e ∧ col ⟨e, 0⟩ = true} := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2.1.1.1, x.2.1.2, ?_⟩
        invFun := fun e => ⟨⟨e.1, 0⟩, ⟨⟨e.2.1, e.2.2.2⟩, e.2.2.1⟩, rfl⟩
        left_inv := fun x => Subtype.ext (Place.ext_val rfl x.2.2.symm)
        right_inv := fun e => rfl }
    rw [show (⟨x.1.1, 0⟩ : Place T.count) = x.1 from Place.ext_val rfl x.2.2.symm]
    exact x.2.1.1.2
  have hhead : Nat.card {e // (C.kind e = .lake ∧ ¬ R.IsHidden e ∧ col ⟨e, 0⟩ = true) ∧
        R.IsHead e} =
      Nat.card {z : Place P.count //
        ((C.plated D).kind z.1 = .lake ∧ R.downColour P hP col z = true) ∧ z.2.1 = 0} := by
    refine Nat.card_eq_of_bijective (fun e => ⟨⟨R.below e.1, 0⟩,
      ⟨R.kind_below e.2.1.1 (e.2.2.not_isHidden R), ?_⟩, rfl⟩) ⟨?_, ?_⟩
    · rw [← hT.projGap_of_isHead e.2.2]
      exact (hT.downColour_projGap hsep hc (x := ⟨e.1, 0⟩) e.2.1.1).trans e.2.1.2.2
    · intro e e' h
      exact Subtype.ext (e.2.2.eq_of_below R e'.2.2
        (congrArg (fun z => (Subtype.val z).1) h))
    · rintro ⟨z, ⟨hz, hcz⟩, hi⟩
      obtain ⟨d, hd, e⟩ := R.exists_isHead hz
      have hzd : z = R.projGap P hP d 0 := by
        rw [hT.projGap_of_isHead hd]
        exact Place.ext_val e.symm hi
      refine ⟨⟨d, ⟨hd.1, hd.not_isHidden R, ?_⟩, hd⟩, Subtype.ext ?_⟩
      · rw [← hT.downColour_projGap hsep hc (x := ⟨d, 0⟩) hd.1]
        exact hzd ▸ hcz
      · exact Place.ext_val e hi.symm
  have hlater : Nat.card {x : Place T.count //
        ((C.kind x.1 = .lake ∧ col x = true) ∧ ¬ R.IsHidden x.1) ∧ ¬ x.2.1 = 0} =
      Nat.card {z : Place P.count //
        ((C.plated D).kind z.1 = .lake ∧ R.downColour P hP col z = true) ∧ ¬ z.2.1 = 0} := by
    refine Nat.card_eq_of_bijective (fun x => ⟨R.projGap P hP x.1.1 x.1.2.1,
      ⟨hT.kind_projGap x.2.1.1.1, (hT.downColour_projGap hsep hc x.2.1.1.1).trans x.2.1.1.2⟩,
      ?_⟩) ⟨?_, ?_⟩
    · rw [(hT.later_gap_spec x.2.1.1.1 x.2.1.2 x.2.2).2.1]
      exact x.2.2
    · intro x y h
      exact Subtype.ext (hT.later_gap_unique x.2.1.1.1 y.2.1.1.1 x.2.1.2 y.2.1.2 x.2.2 y.2.2
        (congrArg Subtype.val h))
    · rintro ⟨z, ⟨hz, hcz⟩, hi⟩
      obtain ⟨x, hx, hh, hix, rfl⟩ := hT.exists_later_gap hz hi
      exact ⟨⟨x, ⟨⟨hx, (hT.downColour_projGap hsep hc hx).symm.trans hcz⟩, hh⟩, hix⟩, rfl⟩
  rw [hzero, card_subtype_split _ R.IsHead, hhead, hlater]
  have hnon : Nat.card {e // (C.kind e = .lake ∧ ¬ R.IsHidden e ∧ col ⟨e, 0⟩ = true) ∧
        ¬ R.IsHead e} =
      Nat.card {e // C.kind e = .lake ∧ ¬ R.IsHidden e ∧ ¬ R.IsHead e ∧ col ⟨e, 0⟩ = true} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun e => by tauto)
  rw [hnon]
  ring

omit hT hc in
/-- Hidden darts round a vertex are over one face. -/
theorem eqvGen_turn {e : Fin C.size} (he : C.kind e = .lake)
    (hh : ∀ n, R.IsHidden ((⇑C.turn)^[n] e)) (n : ℕ) :
    C.kind ((⇑C.turn)^[n] e) = .lake ∧
      Relation.EqvGen R.IsLiftStep (⟨e, 0⟩ : Place T.count) ⟨(⇑C.turn)^[n] e, 0⟩ := by
  induction n with
  | zero => exact ⟨he, .refl _⟩
  | succ n ih =>
    obtain ⟨hk, hr⟩ := ih
    have hm : C.kind (C.boundaryMate ((⇑C.turn)^[n] e)) = .lake := hsep _ hk
    rw [iterate_succ_apply']
    refine ⟨by rw [turn_apply, next_apply, C.kind_next, hm], ?_⟩
    refine (hr.trans _ _ _ (.rel _ _ ⟨hk, .inr ⟨hh n, rfl⟩⟩)).trans _ _ _ (.rel _ _ ⟨hm, .inl ?_⟩)
    exact (Pattern.nextGap_mateGap_zero (P := T) _).symm

omit hT in
/-- A colour is constant round a vertex. -/
private theorem col_turn {d : Fin C.size} (hd' : C.kind d = .lake) :
    col ⟨C.turn d, 0⟩ = col ⟨d, 0⟩ := by
  rw [show (⟨C.turn d, 0⟩ : Place T.count) = T.nextGap (T.mateGap ⟨d, 0⟩) from
    (Pattern.nextGap_mateGap_zero (P := T) d).symm]
  have hm : C.kind (C.boundaryMate d) = .lake := hsep d hd'
  rw [hc.apply_nextGap (x := T.mateGap ⟨d, 0⟩) hm, hc.apply_mateGap (x := ⟨d, 0⟩) hd']

open Classical in
/-- **A disc side comes down to a disc side.** -/
theorem isDiscSide_downColour (hreg : C.HasRegularVertices)
    (hregP : (C.plated D).HasRegularVertices) (hd : T.IsDiscSide col) :
    P.IsDiscSide (R.downColour P hP col) := by
  refine ⟨fun z z' => ?_, ?_⟩
  · -- connected
    let below : T.sideGaps col → P.sideGaps (R.downColour P hP col) := fun x =>
      ⟨R.projGap P hP x.1.1 x.1.2.1, hT.kind_projGap x.2.1,
        (hT.downColour_projGap hsep hc x.2.1).trans x.2.2⟩
    let J := fun a b : P.sideGaps (R.downColour P hP col) =>
      P.gapSetoid a.1 b.1 ∨ P.faceSetoid a.1 b.1
    have hsurj : ∀ z, ∃ x, below x = z := fun z => by
      obtain ⟨x, hx, -, e⟩ := hT.exists_over z.2.1
      refine ⟨⟨x, hx, ?_⟩, Subtype.ext e⟩
      rw [← hT.downColour_projGap hsep hc hx, e]
      exact z.2.2
    obtain ⟨x, rfl⟩ := hsurj z
    obtain ⟨y, rfl⟩ := hsurj z'
    refine Setoid.eqvGen_le (s := (Relation.EqvGen.setoid J).comap below) (fun u v huv => ?_)
      (hd.1 x y)
    rcases huv with h | h
    · rcases (T.gapSetoid_iff_mateGap (by rw [u.2.1]; decide) (by rw [v.2.1]; decide)).1 h with
        e | e
      · exact (Subtype.ext e : v = u) ▸ Relation.EqvGen.refl _
      refine Relation.EqvGen.rel _ _ (Or.inl ?_)
      show P.gapSetoid (R.projGap P hP u.1.1 u.1.2.1) (R.projGap P hP v.1.1 v.1.2.1)
      rw [e]
      by_cases hh : R.IsHidden u.1.1
      · rw [hT.projGap_mateGap_of_isHidden hh]
      · rw [hT.projGap_mateGap hsep u.2.1 hh]
        refine (P.gapSetoid_iff_mateGap (by rw [hT.kind_projGap u.2.1]; decide) ?_).2 (.inr rfl)
        rw [← hT.projGap_mateGap hsep u.2.1 hh, ← e, hT.kind_projGap v.2.1]
        decide
    · exact Relation.EqvGen.rel _ _ (Or.inr (hT.faceSetoid_projGap u.2.1 h))
  have hturn := fun d => col_turn hsep hc (d := d)
  have eV : Nat.card (Quotient (C.vertexSetoid.comap (Subtype.val :
        {d // C.kind d = .lake ∧ col ⟨d, 0⟩ = true} → Fin C.size))) =
      Nat.card (Quotient ((Perm.SameCycle.setoid C.turn).comap (Subtype.val :
        {d // C.kind d = .lake ∧ col ⟨d, 0⟩ = true} → Fin C.size))) :=
    Nat.card_congr (Quotient.congr (Equiv.refl _) fun d e =>
      (sameCycle_turn_iff_vertexSetoid hreg (by rw [d.2.1]; decide)
        (by rw [e.2.1]; decide)).symm)
  have eVP : Nat.card (Quotient ((C.plated D).vertexSetoid.comap (Subtype.val :
        {a // (C.plated D).kind a = .lake ∧ R.downColour P hP col ⟨a, 0⟩ = true} →
          Fin (C.plated D).size))) =
      Nat.card (Quotient ((Perm.SameCycle.setoid (C.plated D).turn).comap (Subtype.val :
        {a // ∃ d, R.IsHead d ∧ R.below d = a ∧ col ⟨d, 0⟩ = true} →
          Fin (C.plated D).size))) := by
    have hiff : ∀ a, (∃ d, R.IsHead d ∧ R.below d = a ∧ col ⟨d, 0⟩ = true) ↔
        (C.plated D).kind a = .lake ∧ R.downColour P hP col ⟨a, 0⟩ = true := fun a => by
      constructor
      · rintro ⟨d, hd', rfl, hcd⟩
        refine ⟨R.kind_below hd'.1 (hd'.not_isHidden R), ?_⟩
        rw [← hT.projGap_of_isHead hd']
        exact (hT.downColour_projGap hsep hc (x := ⟨d, 0⟩) hd'.1).trans hcd
      · rintro ⟨ha, hca⟩
        obtain ⟨d, hd', rfl⟩ := R.exists_isHead ha
        refine ⟨d, hd', rfl, ?_⟩
        rw [← hT.downColour_projGap hsep hc (x := ⟨d, 0⟩) hd'.1]
        exact (hT.projGap_of_isHead hd').symm ▸ hca
    refine Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight fun a => (hiff a).symm)
      fun a b => ?_)
    exact (sameCycle_turn_iff_vertexSetoid hregP (by rw [a.2.1]; decide)
      (by rw [b.2.1]; decide)).symm
  let reg : Place T.count → Quotient (Perm.SameCycle.setoid (C.plated D).next) := fun x =>
    ⟦(R.projGap P hP x.1 x.2.1).1⟧
  let _ := Fintype.ofFinite (Quotient (Perm.SameCycle.setoid (C.plated D).next))
  have hF := card_quotient_eq_sum T.faceSetoid (p := fun x : Place T.count =>
      C.kind x.1 = .lake ∧ col x = true) reg fun x y hx _ h =>
    Quotient.sound (IsHeight.sameRegion_of_faceSetoid (hT.faceSetoid_projGap hx.1 h))
  have hFP := card_quotient_eq_sum P.faceSetoid (p := fun z : Place P.count =>
      (C.plated D).kind z.1 = .lake ∧ R.downColour P hP col z = true)
    (fun z => (⟦z.1⟧ : Quotient (Perm.SameCycle.setoid (C.plated D).next))) fun x y _ _ h =>
    Quotient.sound (IsHeight.sameRegion_of_faceSetoid h)
  have hG := card_subtype_eq_sum (p := fun x : Place T.count =>
      (C.kind x.1 = .lake ∧ col x = true) ∧ R.IsHidden x.1) reg
  have hH := card_quotient_eq_sum (Perm.SameCycle.setoid C.turn)
    (p := fun e => C.kind e = .lake ∧ col ⟨e, 0⟩ = true ∧ ∀ n, R.IsHidden ((⇑C.turn)^[n] e))
    (fun e => reg ⟨e, 0⟩) fun d e hd' _ h => by
      obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq h
      rw [Perm.coe_pow] at hn
      obtain ⟨-, hstep⟩ := eqvGen_turn (T := T) (R := R) hsep hd'.1 hd'.2.2 n
      rw [hn] at hstep
      exact Quotient.sound (IsHeight.sameRegion_of_faceSetoid (hT.faceSetoid_of_eqvGen hstep))
  have hreg' := Finset.sum_congr (rfl : (Finset.univ :
    Finset (Quotient (Perm.SameCycle.setoid (C.plated D).next))) = Finset.univ)
    fun l _ => hT.two_mul_card_region hsep hc l
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hreg'
  have hsplit := card_subtype_split (fun x : Place T.count => C.kind x.1 = .lake ∧ col x = true)
    fun x => R.IsHidden x.1
  have hgaps := hT.card_gaps_not_isHidden hsep hc
  have hS := Pattern.two_mul_card_segments hc hsep
  have hSP := Pattern.two_mul_card_segments (hT.isColouring_downColour hsep hc)
    (R.hasSeparateCaps_plated hsep)
  have hV := R.two_mul_card_vertices hsep (c := fun e => col ⟨e, 0⟩) hturn
  have hdisc := hd.2
  simp only [Pattern.sideGaps] at hdisc hS hSP hgaps ⊢
  simp only [reg, Fin.val_zero] at hF hG hH
  rw [eV] at hdisc
  rw [eVP]
  omega

end IsLift

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements
