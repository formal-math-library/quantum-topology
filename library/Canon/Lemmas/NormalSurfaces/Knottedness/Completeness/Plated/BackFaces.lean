/-
The lake gaps of a glued pattern over those of the pattern of the complex with plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.BackDarts
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.FaceCount
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Glued
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# The gaps of a glued pattern over those of the plated one

Each lake gap of a glued pattern lies over a lake gap of the pattern of the complex with plates.
Walking round faces and crossing at hidden darts keep the face below and join all gaps over one
face; at the other darts mates lie over mates. So a colouring comes down to the plated complex.

## Main definitions

* `PatternedComplex.CollapseSetting.Refinements.projGap`: the gap below.
* `PatternedComplex.CollapseSetting.Refinements.IsLift`: a glued pattern of pushed ones.
* `PatternedComplex.CollapseSetting.Refinements.downColour`: a colouring below.

## Main results

* `PatternedComplex.CollapseSetting.Refinements.IsLift.eqvGen_of_faceSetoid`,
  `PatternedComplex.CollapseSetting.Refinements.IsLift.exists_over`.
* `PatternedComplex.CollapseSetting.Refinements.IsLift.isColouring_downColour`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements

open Equiv Function PlateData

variable {C : PatternedComplex} {D : C.PlateData} {S : C.CollapseSetting D} (R : S.Refinements)
  (P : (C.plated D).Pattern) (hP : Place P.count → ℤ)

/-- The gap of the plated complex below a gap, by its dart and its number. -/
noncomputable def projGap : Fin C.size → ℕ → Place P.count :=
  S.byPart (fun d i => ⟨S.old d, ⟨min i (P.count (S.old d)), by omega⟩⟩)
    fun k x i => IsRefinement.refGap P hP (R.cell k) (R.path k) (R.face k) x i

/-- The patterns pushed into all parts and the pattern glued from them. -/
structure IsLift (g : Place P.count → ℤ) (Q : ∀ k, (S.part k).Pattern)
    (H G : ∀ k, Place (Q k).count → ℤ) (T : C.Pattern) : Prop where
  /-- The depth. -/
  depth : P.IsDepth hP
  /-- The patterns of the parts are pushed in. -/
  pushed : ∀ k, IsRefinement.IsPushed (R.cell k) (R.path k) (R.face k) P hP g (Q k) (H k) (G k)
  /-- The pattern is glued from them. -/
  glued : S.IsGlued P Q T

/-- A step over one face: along the rim of a face, or across an edge at a hidden dart. -/
def IsLiftStep {T : C.Pattern} (u v : Place T.count) : Prop :=
  C.kind u.1 = .lake ∧ (v = T.nextGap u ∨ (R.IsHidden u.1 ∧ v = T.mateGap u))

open Classical in
/-- The colouring below a colouring: a gap has the colour when a gap of that colour lies over
one of its segment. -/
noncomputable def downColour {T : C.Pattern} (col : Place T.count → Bool) (z : Place P.count) :
    Bool :=
  decide (∃ x : Place T.count,
    C.kind x.1 = .lake ∧ P.gapSetoid z (R.projGap P hP x.1 x.2.1) ∧ col x = true)

variable {R P hP}

/-- Below a kept gap lies itself. -/
theorem projGap_of_mem {T : C.Pattern} (hT : ∀ d ∈ D.kept, P.count (S.old d) = T.count d)
    {x : Place T.count} (hx : x.1 ∈ D.kept) :
    IsPlaceOver S.old x (R.projGap P hP x.1 x.2.1) := by
  rw [projGap, S.byPart_of_mem _ _ hx]
  refine ⟨rfl, min_eq_left ?_⟩
  rw [hT _ hx]
  exact Nat.le_of_lt_succ x.2.2

namespace IsLift

variable {g : Place P.count → ℤ} {Q : ∀ k, (S.part k).Pattern}
  {H G : ∀ k, Place (Q k).count → ℤ} {T : C.Pattern} (hT : R.IsLift P hP g Q H G T)
include hT

omit hT in
/-- Below a gap of a part lies the gap it stands for. -/
theorem projGap_emb {k : Fin S.count} {u : Place (Q k).count} {x : Place T.count}
    (hux : IsPlaceOver (S.emb k) u x) :
    R.projGap P hP x.1 x.2.1 =
      IsRefinement.refGap P hP (R.cell k) (R.path k) (R.face k) u.1 u.2.1 := by
  rw [projGap, hux.2, show S.byPart (fun d i => (⟨S.old d, ⟨min i (P.count (S.old d)), by omega⟩⟩ :
      Place P.count)) (fun k x i => IsRefinement.refGap P hP (R.cell k) (R.path k) (R.face k) x i)
      x.1 = _ from (congrArg _ hux.1).trans (S.byPart_emb _ _ k u.1)]

/-- A gap in a lake is kept or over one of a part, off its chain. -/
theorem gap_cases {x : Place T.count} (hx : C.kind x.1 = .lake) :
    x.1 ∈ D.kept ∨ ∃ k, ∃ u : Place (Q k).count,
      (S.part k).IsOffChain (S.out k) u.1 ∧ IsPlaceOver (S.emb k) u x := by
  rcases lake_cases S hx with h | ⟨k, y, hy, e⟩
  · exact .inl h
  · refine .inr ⟨k, ⟨y, ⟨x.2.1, ?_⟩⟩, hy, e.symm, rfl⟩
    rw [← hT.glued.count_emb k y, e]
    exact x.2.2

/-- The gap below a gap of a part is in the region of its lake. -/
theorem sameRegion_projGap {k : Fin S.count} {u : Place (Q k).count} {x : Place T.count}
    (hu : (S.part k).IsOffChain (S.out k) u.1) (hux : IsPlaceOver (S.emb k) u x) :
    R.cell k (R.projGap P hP x.1 x.2.1).1 ∧
      (C.plated D).SameRegion (R.face k u.1) (R.projGap P hP x.1 x.2.1).1 := by
  rw [projGap_emb hux]
  have h := (R.isRefinement k).sameRegion_refGap (P := P) hT.depth hu.1 u.2.1 (by
    rw [← (hT.pushed k).count_lake _ hu.1]
    exact Nat.le_of_lt_succ u.2.2)
  exact ⟨(R.isRefinement k).cell_of_sameRegion ((R.isRefinement k).face_cell _ hu.1) h, h⟩

/-- **Below lakes lie lakes.** -/
theorem kind_projGap {x : Place T.count} (hx : C.kind x.1 = .lake) :
    (C.plated D).kind (R.projGap P hP x.1 x.2.1).1 = .lake := by
  rcases hT.gap_cases hx with h | ⟨k, u, hu, hux⟩
  · rw [(projGap_of_mem hT.glued.count_old h).1, S.kind_old h, hx]
  · rw [(C.plated D).kind_eq_of_sameRegion (hT.sameRegion_projGap hu hux).2]
    exact R.kind_face hu

/-- On kept rims the walks below are the walks. -/
theorem nextGap_projGap {x : Place T.count} (hx : x.1 ∈ D.kept) :
    (T.nextGap x).1 ∈ D.kept ∧
      P.nextGap (R.projGap P hP x.1 x.2.1) =
        R.projGap P hP (T.nextGap x).1 (T.nextGap x).2.1 := by
  obtain ⟨h₁, h₂⟩ := projGap_of_mem (R := R) (hP := hP) hT.glued.count_old hx
  have hcount : P.count (R.projGap P hP x.1 x.2.1).1 = T.count x.1 := by
    rw [h₁, hT.glued.count_old _ hx]
  have hkept : (T.nextGap x).1 ∈ D.kept := by
    rw [Pattern.nextGap]
    split
    · next hlt =>
      obtain ⟨n, hn⟩ := (T.sameRegion_arc ⟨x.1, ⟨x.2.1, hlt⟩⟩).exists_nat_pow_eq
      rw [Point.place, ← hn]
      clear hn
      induction n with
      | zero => exact hx
      | succ n ih => rw [pow_succ', Perm.mul_apply]; exact D.next_mem ih
    · exact D.next_mem hx
  refine ⟨hkept, ?_⟩
  have hover := projGap_of_mem (R := R) (hP := hP) hT.glued.count_old hkept
  refine IsPlaceOver.right_unique ?_ hover
  unfold Pattern.nextGap
  by_cases hlt : x.2.1 < T.count x.1
  · rw [dif_pos hlt, dif_pos (show (R.projGap P hP x.1 x.2.1).2.1 < P.count _ by omega)]
    exact (hT.glued.arc_old ⟨x.1, ⟨x.2.1, hlt⟩⟩ _ hx ⟨h₁, h₂⟩).place_before.1
  · rw [dif_neg hlt, dif_neg (show ¬ (R.projGap P hP x.1 x.2.1).2.1 < P.count _ by omega)]
    exact ⟨(congrArg (C.plated D).next h₁).trans (S.next_old hx), rfl⟩

/-- In parts the walks are those of the parts. -/
theorem nextGap_emb {k : Fin S.count} {u : Place (Q k).count} {x : Place T.count}
    (hux : IsPlaceOver (S.emb k) u x) :
    IsPlaceOver (S.emb k) ((Q k).nextGap u) (T.nextGap x) := by
  have hcount : T.count x.1 = (Q k).count u.1 := by rw [hux.1, hT.glued.count_emb]
  unfold Pattern.nextGap
  by_cases hlt : u.2.1 < (Q k).count u.1
  · rw [dif_pos hlt, dif_pos (show x.2.1 < T.count x.1 by rw [hux.2]; omega)]
    exact (hT.glued.arc_emb k ⟨u.1, ⟨u.2.1, hlt⟩⟩ _ ⟨hux.1, hux.2⟩).place_before.1
  · rw [dif_neg hlt, dif_neg (show ¬ x.2.1 < T.count x.1 by rw [hux.2]; omega)]
    exact ⟨(congrArg C.next hux.1).trans (S.emb_next k u.1).symm, rfl⟩

/-- At a hidden dart the mates are those of its part. -/
theorem mateGap_emb {k : Fin S.count} {u : Place (Q k).count} {x : Place T.count}
    (hu : (S.part k).IsOffChain (S.out k) u.1) (hux : IsPlaceOver (S.emb k) u x)
    (hr : ¬ (S.part k).IsRim (R.cell k) (R.path k) u.1) :
    IsPlaceOver (S.emb k) ((Q k).mateGap u) (T.mateGap x) := by
  refine ⟨?_, ?_⟩
  · rw [Pattern.fst_mateGap, Pattern.fst_mateGap, hux.1]
    exact (R.boundaryMate_of_isHidden hu hr).2.1
  · have hc : T.count x.1 = (Q k).count u.1 :=
      (congrArg T.count hux.1).trans (hT.glued.count_emb k u.1)
    have := hux.2
    rw [Pattern.val_mateGap, Pattern.val_mateGap]
    omega

/-- **Crossing at a hidden dart keeps the gap below.** -/
theorem projGap_mateGap_of_isHidden {x : Place T.count} (hx : R.IsHidden x.1) :
    R.projGap P hP (T.mateGap x).1 (T.mateGap x).2.1 = R.projGap P hP x.1 x.2.1 := by
  obtain ⟨k, y, hy, hr, e⟩ := hx
  have hlt : x.2.1 < (Q k).count y + 1 := by
    rw [← hT.glued.count_emb k y, e]
    exact x.2.2
  have hux : IsPlaceOver (S.emb k) (⟨y, ⟨x.2.1, hlt⟩⟩ : Place (Q k).count) x := ⟨e.symm, rfl⟩
  rw [projGap_emb (hT.mateGap_emb hy hux hr), projGap_emb hux]
  exact (hT.pushed k).refGap_mateGap (R.isRefinement k) hT.depth hy.1 hr

/-- Below a gap that is not hidden lies one on the dart below. -/
theorem fst_projGap {x : Place T.count} (hx : C.kind x.1 = .lake) (hh : ¬ R.IsHidden x.1) :
    (R.projGap P hP x.1 x.2.1).1 = R.below x.1 := by
  rcases hT.gap_cases hx with h | ⟨k, u, hu, hux⟩
  · rw [(projGap_of_mem hT.glued.count_old h).1, R.below_of_mem h]
  obtain ⟨a, ha, hua⟩ : (S.part k).IsRim (R.cell k) (R.path k) u.1 :=
    by_contra fun hr => hh ⟨k, _, hu, hr, hux.1.symm⟩
  rw [projGap_emb hux, hux.1, R.below_emb ha hua, (R.isRefinement k).refGap_rim ha hua]
  split
  · rfl
  · rw [IsRefinement.fst_startGap, (R.isRefinement k).owner_eq ha hua]

/-- Below a visible gap lies one with its number and the points of its edge. -/
theorem val_projGap {x : Place T.count} (hv : S.IsVisible x.1) :
    (R.projGap P hP x.1 x.2.1).2.1 = x.2.1 ∧
      P.count (R.projGap P hP x.1 x.2.1).1 = T.count x.1 := by
  rcases hv.2 with h | ⟨k, y, hy, e⟩
  · obtain ⟨h₁, h₂⟩ := projGap_of_mem (R := R) (hP := hP) hT.glued.count_old h
    exact ⟨h₂, by rw [h₁, hT.glued.count_old _ h]⟩
  obtain ⟨hc, hp⟩ := R.path_exitImage hy
  have hseg : IsRefinement.segDart (R.path k) (S.exitImage k y) = some y := by
    simp [IsRefinement.segDart, hp]
  have hmem : y ∈ R.path k (S.exitImage k y) := by simp [hp]
  have hcount : T.count x.1 = P.count (S.exitImage k y) := by
    rw [← e, hT.glued.count_emb, (hT.pushed k).count_lake _ hy.1.1,
      (R.isRefinement k).refCount_rim hc hmem, if_pos hseg]
  have hle : x.2.1 ≤ P.count (S.exitImage k y) := by
    rw [← hcount]
    exact Nat.le_of_lt_succ x.2.2
  have hux : IsPlaceOver (S.emb k) (⟨y, ⟨x.2.1, by
      rw [← hT.glued.count_emb k y, e]; exact x.2.2⟩⟩ : Place (Q k).count) x := ⟨e.symm, rfl⟩
  rw [projGap_emb hux, (R.isRefinement k).refGap_rim hc hmem, if_pos hseg]
  exact ⟨min_eq_left hle, hcount.symm⟩

/-- **Elsewhere mates lie over mates.** -/
theorem projGap_mateGap (hsep : C.HasSeparateCaps) {x : Place T.count}
    (hx : C.kind x.1 = .lake) (hh : ¬ R.IsHidden x.1) :
    R.projGap P hP (T.mateGap x).1 (T.mateGap x).2.1 =
      P.mateGap (R.projGap P hP x.1 x.2.1) := by
  rcases R.not_isHidden_cases hx hh with ⟨hv, -⟩ | ⟨k, a, ha, y, hya, hy, hym, e⟩
  · have hv' : S.IsVisible (T.mateGap x).1 := (S.boundaryMate_outside hv).1
    obtain ⟨h₁, h₂⟩ := hT.val_projGap hv
    obtain ⟨h₁', -⟩ := hT.val_projGap hv'
    obtain ⟨hh', hbelow⟩ := R.below_boundaryMate hx hh
    have hkm : C.kind (T.mateGap x).1 = .lake := hsep _ hx
    refine Place.ext_val ?_ ?_
    · rw [hT.fst_projGap hkm hh', Pattern.fst_mateGap, Pattern.fst_mateGap, hbelow,
        hT.fst_projGap hx hh]
    · rw [h₁', Pattern.val_mateGap, Pattern.val_mateGap, h₁, h₂]
  · have hlt : x.2.1 < (Q k).count y + 1 := by
      rw [← hT.glued.count_emb k y, e]
      exact x.2.2
    have hux : IsPlaceOver (S.emb k) (⟨y, ⟨x.2.1, hlt⟩⟩ : Place (Q k).count) x := ⟨e.symm, rfl⟩
    have hmx : IsPlaceOver (S.emb k) ((Q k).mateGap ⟨y, ⟨x.2.1, hlt⟩⟩) (T.mateGap x) := by
      refine ⟨?_, ?_⟩
      · exact (congrArg C.boundaryMate e.symm).trans
          (S.boundaryMate_emb hy.2 (by rw [hy.1]; decide) hym.2)
      · have hc' : T.count x.1 = (Q k).count y :=
          (congrArg T.count e.symm).trans (hT.glued.count_emb k y)
        rw [Pattern.val_mateGap, Pattern.val_mateGap]
        show T.count x.1 - x.2.1 = (Q k).count y - x.2.1
        omega
    have hc := (hT.pushed k).count_lake _ hy.1
    have hrim : (S.part k).IsRim (R.cell k) (R.path k) y := ⟨a, ha, hya⟩
    have key := (R.isRefinement k).refGap_boundaryMate_of_isRim (P := P) (hP := hP) hrim
      (i := x.2.1) (by omega)
    rw [← hc] at key
    have hmate : (C.plated D).boundaryMate a = (C.plated D).flip a := by
      refine boundaryMate_eq_flip (by rw [R.kind_owner ha hy hya]; decide) ?_
      rw [R.kind_owner (((R.isRefinement k).cell_flip a).2 ha) hym (by
        rw [(R.isRefinement k).path_flip a ha, List.mem_map]
        exact ⟨y, List.mem_reverse.2 hya, rfl⟩)]
      decide
    rw [projGap_emb hmx, projGap_emb hux]
    show IsRefinement.refGap P hP (R.cell k) (R.path k) (R.face k) ((S.part k).boundaryMate y)
      ((Q k).count y - x.2.1) = P.mateGap (IsRefinement.refGap P hP (R.cell k) (R.path k)
        (R.face k) y x.2.1)
    rw [key]
    have hfst : (IsRefinement.refGap P hP (R.cell k) (R.path k) (R.face k) y x.2.1).1 = a := by
      have := hT.fst_projGap hx hh
      rw [projGap_emb hux, show R.below x.1 = a from
        (congrArg R.below e.symm).trans (R.below_emb ha hya)] at this
      exact this
    refine Place.ext_val ?_ ?_
    · show (C.plated D).flip _ = (C.plated D).boundaryMate _
      rw [hfst, hmate]
    · rw [Pattern.val_mateGap]
      rfl

/-- The gaps over one kept place are one. -/
theorem eq_of_projGap {x y : Place T.count} (hx : x.1 ∈ D.kept) (hy : y.1 ∈ D.kept)
    (h : R.projGap P hP x.1 x.2.1 = R.projGap P hP y.1 y.2.1) : x = y := by
  obtain ⟨h₁, h₂⟩ := projGap_of_mem (R := R) (hP := hP) hT.glued.count_old hx
  obtain ⟨h₁', h₂'⟩ := projGap_of_mem (R := R) (hP := hP) hT.glued.count_old hy
  rw [h] at h₁ h₂
  exact Place.ext_val (S.old_inj hx hy (h₁.symm.trans h₁')) (h₂.symm.trans h₂')

/-- Steps over one face keep it. -/
theorem faceSetoid_of_eqvGen {x y : Place T.count}
    (hxy : Relation.EqvGen R.IsLiftStep x y) :
    P.faceSetoid (R.projGap P hP x.1 x.2.1) (R.projGap P hP y.1 y.2.1) := by
  refine Setoid.eqvGen_le (s := P.faceSetoid.comap
    fun z : Place T.count => R.projGap P hP z.1 z.2.1) (fun u v huv => ?_) hxy
  obtain ⟨hu, rfl | ⟨hh, rfl⟩⟩ := huv
  · show P.faceSetoid (R.projGap P hP u.1 u.2.1) (R.projGap P hP (T.nextGap u).1 (T.nextGap u).2.1)
    rcases hT.gap_cases hu with h | ⟨k, w, hw, hwu⟩
    · rw [← (hT.nextGap_projGap h).2]
      exact Relation.EqvGen.rel _ _ rfl
    · rw [projGap_emb hwu, projGap_emb (hT.nextGap_emb hwu)]
      exact (hT.pushed k).faceSetoid_refGap_nextGap (R.isRefinement k) hT.depth hw.1
  · show P.faceSetoid (R.projGap P hP u.1 u.2.1) (R.projGap P hP (T.mateGap u).1 (T.mateGap u).2.1)
    rw [hT.projGap_mateGap_of_isHidden hh]

omit hT in
/-- An equivalence kept by going to the next gap of a face is kept on faces. -/
theorem iff_of_faceSetoid {A : Place P.count → Prop} {z z' : Place P.count}
    (hstep : ∀ w, P.faceSetoid z w → (A w ↔ A (P.nextGap w))) (h : P.faceSetoid z z') :
    A z ↔ A z' := by
  suffices ∀ u v, P.faceSetoid u v → P.faceSetoid z u → (A u ↔ A v) from
    this z z' h (P.faceSetoid.iseqv.refl z)
  intro u v huv
  induction huv with
  | rel a b hab => intro hz; rw [hab]; exact hstep a hz
  | refl => exact fun _ => Iff.rfl
  | symm a b hab ih =>
    intro hz
    exact (ih (P.faceSetoid.iseqv.trans hz (P.faceSetoid.iseqv.symm hab))).symm
  | trans a b c hab _ ih ih' =>
    intro hz
    exact (ih hz).trans (ih' (P.faceSetoid.iseqv.trans hz hab))

omit hT in
/-- The region of a kept dart has kept darts only. -/
private theorem exists_old_eq_pow_next {d : Fin C.size} (hd : d ∈ D.kept) (n : ℕ) :
    ∃ d' ∈ D.kept, S.old d' = ((C.plated D).next ^ n) (S.old d) := by
  induction n with
  | zero => exact ⟨d, hd, rfl⟩
  | succ n ih =>
    obtain ⟨d', hd', e'⟩ := ih
    exact ⟨C.next d', D.next_mem hd', by rw [pow_succ', Perm.mul_apply, ← e', S.next_old hd']⟩

/-- **The gaps over one face are joined.** -/
theorem eqvGen_of_faceSetoid {x y : Place T.count} (hx : C.kind x.1 = .lake)
    (hy : C.kind y.1 = .lake)
    (h : P.faceSetoid (R.projGap P hP x.1 x.2.1) (R.projGap P hP y.1 y.2.1)) :
    Relation.EqvGen R.IsLiftStep x y := by
  have hreg := IsHeight.sameRegion_of_faceSetoid h
  rcases hT.gap_cases hx with hkx | ⟨k, u, hu, hux⟩
  · rcases hT.gap_cases hy with hky | ⟨l, v, hv, hvy⟩
    swap
    · obtain ⟨hc, -⟩ := hT.sameRegion_projGap hv hvy
      refine absurd ((R.isRefinement l).cell_of_sameRegion hc hreg.symm) ?_
      rw [(projGap_of_mem hT.glued.count_old hkx).1]
      exact R.not_cell_old l _ hkx
    let A : Place P.count → Prop := fun z => ∃ w : Place T.count, w.1 ∈ D.kept ∧
      R.projGap P hP w.1 w.2.1 = z ∧ Relation.EqvGen R.IsLiftStep x w
    have hA : A (R.projGap P hP y.1 y.2.1) := by
      refine (iff_of_faceSetoid (A := A) (fun w hw => ⟨?_, ?_⟩) h).1
        ⟨x, hkx, rfl, .refl _⟩
      · rintro ⟨u, hu, rfl, hxu⟩
        obtain ⟨hu', e⟩ := hT.nextGap_projGap hu
        refine ⟨_, hu', e.symm, hxu.trans _ _ _ (.rel _ _ ⟨?_, .inl rfl⟩)⟩
        rw [← S.kind_old hu, ← (projGap_of_mem (R := R) (hP := hP) hT.glued.count_old hu).1,
          (C.plated D).kind_eq_of_sameRegion (IsHeight.sameRegion_of_faceSetoid hw)]
        exact hT.kind_projGap hx
      · rintro ⟨v, hv, e, hxv⟩
        -- the gap itself is over a kept one
        obtain ⟨n, hn⟩ := (IsHeight.sameRegion_of_faceSetoid hw).exists_nat_pow_eq
        obtain ⟨d', hd', e'⟩ := exists_old_eq_pow_next (S := S) hkx n
        rw [← (projGap_of_mem (R := R) (hP := hP) hT.glued.count_old hkx).1, hn] at e'
        have hlt : w.2.1 < T.count d' + 1 := by
          rw [← hT.glued.count_old _ hd', e']
          exact w.2.2
        let w₀ : Place T.count := ⟨d', ⟨w.2.1, hlt⟩⟩
        have hw₀ : R.projGap P hP w₀.1 w₀.2.1 = w :=
          (projGap_of_mem hT.glued.count_old hd').right_unique ⟨e'.symm, rfl⟩
        obtain ⟨hk₁, e₁⟩ := hT.nextGap_projGap (x := w₀) hd'
        rw [hw₀] at e₁
        have := hT.eq_of_projGap hk₁ hv (e₁.symm.trans e.symm)
        refine ⟨w₀, hd', hw₀, hxv.trans _ _ _ (.symm _ _ (.rel _ _ ⟨?_, .inl this.symm⟩))⟩
        rw [← S.kind_old hd', e',
          (C.plated D).kind_eq_of_sameRegion (IsHeight.sameRegion_of_faceSetoid hw)]
        exact hT.kind_projGap hx
    obtain ⟨w, hw, e, hxw⟩ := hA
    exact hT.eq_of_projGap hw hky e ▸ hxw
  · rcases hT.gap_cases hy with hky | ⟨l, v, hv, hvy⟩
    · obtain ⟨hc, -⟩ := hT.sameRegion_projGap hu hux
      refine absurd ((R.isRefinement k).cell_of_sameRegion hc hreg) ?_
      rw [(projGap_of_mem hT.glued.count_old hky).1]
      exact R.not_cell_old k _ hky
    obtain ⟨hcx, -⟩ := hT.sameRegion_projGap hu hux
    obtain ⟨hcy, -⟩ := hT.sameRegion_projGap hv hvy
    obtain rfl := R.eq_of_cell k l _ ((R.isRefinement k).cell_of_sameRegion hcx hreg) hcy
    rw [projGap_emb hux, projGap_emb hvy,
      (hT.pushed k).faceSetoid_refGap_iff (R.isRefinement k) hT.depth hu.1 hv.1] at h
    have key := Setoid.eqvGen_le (s := Setoid.ker fun w : Place (Q k).count =>
      (S.part k).IsOffChain (S.out k) w.1 ∧ ∀ z : Place T.count,
        IsPlaceOver (S.emb k) w z → Relation.EqvGen R.IsLiftStep x z) ?_ h
    · refine ((Iff.of_eq key).1 ⟨hu, fun z hz => ?_⟩).2 y hvy
      exact hux.right_unique hz ▸ .refl _
    intro a b hab
    obtain ⟨ha, hb⟩ := hab
    have hover : ∀ w : Place (Q k).count, ∃ z : Place T.count, IsPlaceOver (S.emb k) w z :=
      fun w => (hT.glued.isCarrying S k).exists_place trivial
    obtain ⟨za, hza⟩ := hover a
    refine propext ?_
    rcases hb with rfl | ⟨hr, rfl⟩
    · have hreg : (S.part k).SameRegion a.1 ((Q k).nextGap a).1 :=
        IsHeight.sameRegion_of_faceSetoid (Relation.EqvGen.rel _ _ rfl)
      have hoff : (S.part k).IsOffChain (S.out k) ((Q k).nextGap a).1 ↔
          (S.part k).IsOffChain (S.out k) a.1 := by
        obtain ⟨n, hn⟩ := hreg.exists_nat_pow_eq
        rw [← hn]
        clear hn
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply, ← ih]
          exact and_congr (by rw [next_apply, (S.part k).kind_next])
            (not_congr (S.shape k).chain.next_mem_quadDarts_iff)
      have hzb := hT.nextGap_emb hza
      refine ⟨fun ⟨hoa, hA⟩ => ⟨hoff.2 hoa, fun z hz => ?_⟩,
        fun ⟨hob, hB⟩ => ⟨hoff.1 hob, fun z hz => ?_⟩⟩
      · exact hzb.right_unique hz ▸ (hA za hza).trans _ _ _ (.rel _ _
          ⟨by rw [hza.1, S.kind_emb_of_isOffChain hoa], .inl rfl⟩)
      · exact hza.right_unique hz ▸ (hB _ hzb).trans _ _ _ (.symm _ _ (.rel _ _
          ⟨by rw [hza.1, S.kind_emb_of_isOffChain (hoff.1 hob)], .inl rfl⟩))
    · have hoa : (S.part k).IsOffChain (S.out k) a.1 :=
        ⟨ha, fun hq => hr (R.face_quad hq).1⟩
      have hob := (R.boundaryMate_of_isHidden hoa hr).1
      have hzb := hT.mateGap_emb hoa hza hr
      have hstep : R.IsLiftStep za (T.mateGap za) :=
        ⟨by rw [hza.1, S.kind_emb_of_isOffChain hoa], .inr ⟨⟨k, _, hoa, hr, hza.1.symm⟩, rfl⟩⟩
      refine ⟨fun ⟨_, hA⟩ => ⟨hob, fun z hz => ?_⟩, fun ⟨_, hB⟩ => ⟨hoa, fun z hz => ?_⟩⟩
      · exact hzb.right_unique hz ▸ (hA za hza).trans _ _ _ (.rel _ _ hstep)
      · exact hza.right_unique hz ▸ (hB _ hzb).trans _ _ _ (.symm _ _ (.rel _ _ hstep))

/-- **Over every lake gap lies one that is not hidden.** -/
theorem exists_over {z : Place P.count} (hz : (C.plated D).kind z.1 = .lake) :
    ∃ x : Place T.count, C.kind x.1 = .lake ∧ ¬ R.IsHidden x.1 ∧
      R.projGap P hP x.1 x.2.1 = z := by
  by_cases ho : ∃ d ∈ D.kept, S.old d = z.1
  · obtain ⟨d, hd, e⟩ := ho
    have hlt : z.2.1 < T.count d + 1 := by
      rw [← hT.glued.count_old _ hd, e]
      exact z.2.2
    refine ⟨⟨d, ⟨z.2.1, hlt⟩⟩, ?_, R.not_isHidden_of_mem hd, ?_⟩
    · rw [← S.kind_old hd, e, hz]
    · exact (projGap_of_mem hT.glued.count_old hd).right_unique ⟨e.symm, rfl⟩
  obtain ⟨k, hc⟩ := R.exists_cell z.1 fun d hd e => ho ⟨d, hd, e⟩
  obtain ⟨u, hr, e⟩ := (R.isRefinement k).exists_refGap_eq (hT.pushed k).count_lake hc
  have huk := (R.isRefinement k).kind_of_isRim hr
  have hu : u.1 ∉ (S.part k).quadDarts (S.out k) := fun hq => by
    have h₁ := (R.isRefinement k).sameRegion_refGap (P := P) hT.depth huk u.2.1 (by
      rw [← (hT.pushed k).count_lake _ huk]
      exact Nat.le_of_lt_succ u.2.2)
    obtain ⟨-, h₂, h₃⟩ := R.face_quad hq
    rw [e] at h₁
    rw [(C.plated D).kind_eq_of_sameRegion (h₂.trans h₁), h₃] at hz
    exact RegionKind.noConfusion hz
  obtain ⟨x, hx⟩ := (hT.glued.isCarrying S k).exists_place (x := u) trivial
  refine ⟨x, by rw [hx.1, S.kind_emb_of_isOffChain ⟨huk, hu⟩],
    hx.1 ▸ R.not_isHidden_emb hr, ?_⟩
  rw [projGap_emb hx, e]

/-- **Over every point of a lake lies a point**, the gaps on its sides over those on its sides. -/
theorem exists_over_point {p : Point P.count} (hp : (C.plated D).kind p.1 = .lake) :
    ∃ q : Point T.count, C.kind q.1 = .lake ∧
      R.projGap P hP q.before.1 q.before.2.1 = p.before ∧
      R.projGap P hP q.place.1 q.place.2.1 = p.place := by
  by_cases ho : ∃ d ∈ D.kept, S.old d = p.1
  · obtain ⟨d, hd, e⟩ := ho
    have hlt : p.2.1 < T.count d := by
      rw [← hT.glued.count_old _ hd, e]
      exact p.2.2
    refine ⟨⟨d, ⟨p.2.1, hlt⟩⟩, by rw [← S.kind_old hd, e, hp], ?_, ?_⟩ <;>
      refine (projGap_of_mem hT.glued.count_old hd).right_unique ⟨e.symm, ?_⟩ <;>
      simp [Point.before, Point.place]
  obtain ⟨k, hc⟩ := R.exists_cell p.1 fun d hd e => ho ⟨d, hd, e⟩
  obtain ⟨y, hseg, hmem⟩ := (R.isRefinement k).exists_segDart hc
  have hyk := (R.isRefinement k).kind_path _ hc y hmem
  have hy : y ∉ (S.part k).quadDarts (S.out k) := fun hq => by
    obtain ⟨hc', hp'⟩ := R.path_across k y hq
    rw [(R.isRefinement k).eq_of_mem_path _ _ hc hc' y hmem (by simp [hp']),
      (R.face_quad hq).2.2] at hp
    exact RegionKind.noConfusion hp
  have hcount : T.count (S.emb k y) = P.count p.1 := by
    rw [hT.glued.count_emb, (hT.pushed k).count_lake _ hyk,
      (R.isRefinement k).refCount_rim hc hmem, if_pos hseg]
  refine ⟨⟨S.emb k y, ⟨p.2.1, by rw [hcount]; exact p.2.2⟩⟩,
    S.kind_emb_of_isOffChain ⟨hyk, hy⟩, ?_, ?_⟩ <;>
    simp only [Point.before, Point.place, projGap, S.byPart_emb, Fin.val_castSucc, Fin.val_succ] <;>
    rw [(R.isRefinement k).refGap_rim hc hmem, if_pos hseg] <;>
    refine Place.ext_val rfl (min_eq_left ?_) <;> have := p.2.2 <;> omega

variable {col : Place T.count → Bool}

/-- A colouring is one on the gaps over a face. -/
theorem col_eq_of_faceSetoid (hc : T.IsColouring col) {x y : Place T.count}
    (hx : C.kind x.1 = .lake) (hy : C.kind y.1 = .lake)
    (h : P.faceSetoid (R.projGap P hP x.1 x.2.1) (R.projGap P hP y.1 y.2.1)) :
    col x = col y := by
  refine Setoid.eqvGen_le (s := Setoid.ker col) (fun u v huv => ?_)
    (hT.eqvGen_of_faceSetoid hx hy h)
  obtain ⟨hu, rfl | ⟨-, rfl⟩⟩ := huv
  · exact (hc.apply_nextGap hu).symm
  · exact (hc.apply_mateGap hu).symm

/-- **The colour below a lake gap is its colour.** -/
theorem downColour_projGap (hsep : C.HasSeparateCaps) (hc : T.IsColouring col) {x : Place T.count}
    (hx : C.kind x.1 = .lake) :
    R.downColour P hP col (R.projGap P hP x.1 x.2.1) = col x := by
  classical
  refine Bool.eq_iff_iff.2 ⟨fun h => ?_, fun h => decide_eq_true ⟨x, hx, Setoid.refl' _ _, h⟩⟩
  obtain ⟨y, hy, hxy, hcy⟩ := of_decide_eq_true h
  have hne : ∀ {z : Place T.count}, C.kind z.1 = .lake →
      (C.plated D).kind (R.projGap P hP z.1 z.2.1).1 ≠ .glued := fun hz => by
    rw [hT.kind_projGap hz]; decide
  rcases (P.gapSetoid_iff_mateGap (hne hx) (hne hy)).1 hxy with e | e
  · rwa [hT.col_eq_of_faceSetoid hc hx hy (e ▸ P.faceSetoid.iseqv.refl _)]
  · obtain ⟨x', hx', hh', e'⟩ := hT.exists_over (hT.kind_projGap hx)
    rw [hT.col_eq_of_faceSetoid hc hx hx' (e' ▸ P.faceSetoid.iseqv.refl _)]
    have e'' := hT.projGap_mateGap hsep hx' hh'
    rw [e', ← e] at e''
    have hkm : C.kind (T.mateGap x').1 = .lake := hsep _ hx'
    rw [← hc.apply_mateGap hx', hT.col_eq_of_faceSetoid hc hkm hy
      (e'' ▸ P.faceSetoid.iseqv.refl _)]
    exact hcy

/-- **A colouring comes down to the plated complex.** -/
theorem isColouring_downColour (hsep : C.HasSeparateCaps) (hc : T.IsColouring col) :
    P.IsColouring (R.downColour P hP col) := by
  have hup : ∀ {z}, (C.plated D).kind z.1 = .lake → ∃ x : Place T.count, C.kind x.1 = .lake ∧
      R.projGap P hP x.1 x.2.1 = z ∧ R.downColour P hP col z = col x := fun {z} hz => by
    obtain ⟨x, hx, -, rfl⟩ := hT.exists_over hz
    exact ⟨x, hx, rfl, hT.downColour_projGap hsep hc hx⟩
  have hface : ∀ {z z'}, (C.plated D).kind z.1 = .lake → P.faceSetoid z z' →
      R.downColour P hP col z = R.downColour P hP col z' := fun {z z'} hz hzz => by
    obtain ⟨x, hx, rfl, ex⟩ := hup hz
    obtain ⟨y, hy, rfl, ey⟩ := hup (z := z')
      (((C.plated D).kind_eq_of_sameRegion (IsHeight.sameRegion_of_faceSetoid hzz)).trans hz)
    rw [ex, ey, hT.col_eq_of_faceSetoid hc hx hy hzz]
  refine ⟨fun z z' hzz => ?_, fun d hd => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · refine Bool.eq_iff_iff.2 ?_
    simp only [downColour, decide_eq_true_iff]
    exact ⟨fun ⟨x, hx, h, e⟩ => ⟨x, hx, Setoid.trans' _ (Setoid.symm' _ hzz) h, e⟩,
      fun ⟨x, hx, h, e⟩ => ⟨x, hx, Setoid.trans' _ hzz h, e⟩⟩
  · exact (hface (z := ⟨d, Fin.last _⟩) hd (Relation.EqvGen.rel _ _ (by
      simp [Pattern.nextGap]))).symm
  · obtain ⟨q, hq, e₀, e₁⟩ := hT.exists_over_point hp
    show R.downColour P hP col p.place = !R.downColour P hP col p.before
    rw [← e₀, ← e₁, hT.downColour_projGap hsep hc (x := q.before) hq,
      hT.downColour_projGap hsep hc (x := q.place) hq]
    exact hc.point q hq
  · refine (hface (z := P.gapBefore p) hp (Relation.EqvGen.rel _ _ ?_)).symm
    refine Eq.symm ?_
    unfold Pattern.nextGap
    exact dif_pos p.2.2

end IsLift

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting.Refinements
