/-
The sheets of a resewn cut are a proper surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Pinch
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Resew

/-!
# Cutting keeps uselessness up to resewing

The discs of a two-sided surface are a proper surface in the complex subdivided by it: ungluing
them gives the cut back.  So when the cut is useful the subdivided complex is.

## Main definitions

* `PatternedComplex.Pattern.sheets`: the discs of the surface in the subdivided complex.

## Main results

* `PatternedComplex.isPiUseful_resew`: if the cut is useful, so is the subdivided complex.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- Two complexes on the same darts with the same rotation, flip, kinds, gluing and marks are
equal. -/
theorem eq_mk_of_same {C : PatternedComplex} {kind : Fin C.size → RegionKind}
    {glue : Perm (Fin C.size)} {mark : Fin C.size → Bool} (hk : kind = C.kind)
    (hg : glue = C.glue) (hm : mark = C.mark) {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ a₁₃} :
    (⟨C.size, C.rot, C.flip, kind, glue, mark, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁,
      a₁₂, a₁₃⟩ : PatternedComplex) = C := by
  subst hk hg hm
  rfl

namespace Pattern

variable (P : C.Pattern)

/-- Whether a dart of the cut is in a new lake. -/
def isSheet : P.CutDart → Bool
  | .beside _ => true
  | _ => false

/-- The side of a sheet at a dart. -/
def sheetSide (σ : Point P.count → Bool) : P.CutDart → Bool
  | .beside p => σ p
  | _ => false

/-- A dart of a new lake runs along an arc. -/
theorem exists_of_isSheet {u : P.CutDart} (h : P.isSheet u = true) : ∃ p, u = .beside p := by
  rcases u with x | p | p
  exacts [Bool.noConfusion h, Bool.noConfusion h, ⟨p, rfl⟩]

/-- Points avoid the caps. -/
theorem kind_point (q : Point P.count) : C.kind q.1 = .lake ∨ C.kind q.1 = .glued := by
  cases h : C.kind q.1
  · exact Or.inr rfl
  · exact Or.inl rfl
  · have := q.2.2
    have := P.count_eq_zero_of_cap q.1 h
    omega

/-- The discs of a two-sided surface in the subdivided complex. -/
noncomputable def sheets {σ : Point P.count → Bool} (hσ : P.IsCoorientation σ) :
    (C.resew P).Sheets where
  carrier := {d | P.isSheet ((resewEquiv P).symm d) = true}
  isUngluable := by
    refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_⟩ <;>
      obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hd <;>
      obtain ⟨p, rfl⟩ := P.exists_of_isSheet hd
    · exact resew_kind P _
    · rw [resew_next]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Equiv.symm_apply_apply]; rfl⟩
    · rw [resew_glue]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Equiv.symm_apply_apply]; rfl⟩
  side d := P.sheetSide σ ((resewEquiv P).symm d)
  side_next d hd := by
    obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hd
    obtain ⟨p, rfl⟩ := P.exists_of_isSheet hd
    simp [sheetSide, resew_next, cutNext, hσ.arc, hσ.flip, -next_apply]
  side_glue d hd := by
    obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hd
    obtain ⟨p, rfl⟩ := P.exists_of_isSheet hd
    simp [sheetSide, resewGlue, hσ.arc]

variable {P} {σ : Point P.count → Bool} (hσ : P.IsCoorientation σ)

/-- The surface consists of the darts of the new lakes. -/
theorem mem_sheets (u : P.CutDart) : (P.sheets hσ).mem (resewEquiv P u) = P.isSheet u := by
  rw [Sheets.mem, Bool.eq_iff_iff, decide_eq_true_eq]
  show _ ∈ ({d | P.isSheet ((resewEquiv P).symm d) = true} : Finset (Fin (C.resew P).size)) ↔ _
  simp

/-- A sheet has the side of its point. -/
theorem side_sheets (p : Point P.count) :
    (P.sheets hσ).side (resewEquiv P (.beside p)) = σ p := by
  simp [sheets, sheetSide]

/-- The kinds after ungluing the sheets are those of the cut. -/
theorem kind_unglue_sheets (u : P.CutDart) :
    (P.sheets hσ).unglue.kind (resewEquiv P u) = P.cutKind u := by
  by_cases h : P.isSheet u = true
  · obtain ⟨p, rfl⟩ := P.exists_of_isSheet h
    exact (P.sheets hσ).kind_of_mem_unglue ((mem_sheets hσ _).trans h)
  · rw [(P.sheets hσ).kind_of_not_mem ((mem_sheets hσ _).trans (Bool.eq_false_iff.2 h)),
      resew_kind]
    rcases u with x | p | p
    exacts [rfl, rfl, absurd rfl h]

/-- The gluing after ungluing the sheets is that of the cut. -/
theorem glue_unglue_sheets (u : P.CutDart) :
    (P.sheets hσ).unglue.glue (resewEquiv P u) = resewEquiv P (P.cutGlue u) := by
  by_cases h : P.isSheet u = true
  · obtain ⟨p, rfl⟩ := P.exists_of_isSheet h
    exact (glue_unglue (P.sheets hσ).isUngluable _).trans
      (if_pos (of_decide_eq_true ((mem_sheets hσ _).trans h)))
  · rw [(P.sheets hσ).glue_of_not_mem ((mem_sheets hσ _).trans (Bool.eq_false_iff.2 h)),
      resew_glue]
    rcases u with x | p | p
    exacts [rfl, rfl, absurd rfl h]

/-- The other dart at an edge is found at the other end of its chain. -/
theorem openMate_eq {u v : P.CutDart} (hu : P.cutKind u ≠ .glued) (hv : P.cutKind v ≠ .glued)
    (hne : v ≠ u) (h : circleSetoid (P.sheets hσ).unglue.flip (P.sheets hσ).unglue.glue
      (resewEquiv P u) (resewEquiv P v)) :
    (P.sheets hσ).openMate (resewEquiv P u) = resewEquiv P v := by
  rcases eq_or_eq_boundaryMate (C := (P.sheets hσ).unglue)
      (by rwa [kind_unglue_sheets]) (by rwa [kind_unglue_sheets])
      h with e | e
  · exact absurd ((resewEquiv P).injective e) hne
  · exact e.symm

/-- At a point of a lake the other dart at the rim of a sheet is the side in the lake. -/
theorem openMate_beside_lake {p : Point P.count} (hp : C.kind p.1 ≠ .glued) :
    (P.sheets hσ).openMate (resewEquiv P (.beside p)) = resewEquiv P (.along p) :=
  openMate_eq hσ (by simp [cutKind]) (by simp [cutKind, hp]) (by simp) (by
    rw [show CutDart.along p = P.cutFlip (.beside p) from rfl, ← resew_flip]
    exact circleSetoid_left _ _ _)

/-- At a glued arc the other dart is in the sheet beyond. -/
theorem openMate_beside_glued {p : Point P.count} (hp : C.kind p.1 = .glued) :
    (P.sheets hσ).openMate (resewEquiv P (.beside p)) =
      resewEquiv P (.beside (P.gluePoint (P.arc p))) := by
  refine openMate_eq hσ (by simp [cutKind]) (by simp [cutKind]) (fun e => ?_) ?_
  · have := congrArg σ (CutDart.beside.inj e)
    have hk : C.kind (P.arc p).1 = .glued := (P.kind_arc p).trans hp
    rw [hσ.glue _ hk, hσ.arc, Bool.not_not] at this
    have h' : (P.gluePoint (P.arc p)).1 = p.1 := congrArg Sigma.fst (CutDart.beside.inj e)
    rw [fst_gluePoint] at h'
    refine C.glue_not_sameCycle (P.arc p).1 hk ?_
    rw [h']
    exact (P.sameRegion_arc p).symm
  · have e : resewEquiv P (.beside (P.gluePoint (P.arc p))) =
        (P.sheets hσ).unglue.flip ((P.sheets hσ).unglue.glue
          ((P.sheets hσ).unglue.flip (resewEquiv P (.beside p)))) := by
      change _ = (C.resew P).flip
        ((P.sheets hσ).unglue.glue ((C.resew P).flip (resewEquiv P (.beside p))))
      rw [resew_flip, glue_unglue_sheets, resew_flip]
      simp [cutFlip, cutGlue, hp]
    rw [e]
    exact Setoid.trans' _ (circleSetoid_left _ _ _)
      (Setoid.trans' _ (circleSetoid_right _ _ _) (circleSetoid_left _ _ _))

/-- Turning within the rims of the sheets. -/
theorem openTurn_beside_glued {p : Point P.count} (hp : C.kind p.1 = .glued) :
    (P.sheets hσ).openTurn (resewEquiv P (.beside p)) =
      resewEquiv P (.beside (P.arc (P.flipPoint (P.gluePoint (P.arc p))))) := by
  rw [Sheets.openTurn_apply, openMate_beside_glued hσ hp, resew_next]
  rfl

/-- One step of a run of corners on the sheets. -/
abbrev RunStep (x y : Fin (C.resew P).size) : Prop :=
  (P.sheets hσ).mem x = true ∧ (P.sheets hσ).mem y = true ∧ y = (P.sheets hσ).openTurn x

/-- **Round a point of a lake**: after the crossing of the old edge and the rim of the other
sheet the turning comes back on the surface and runs to where it left. -/
theorem exists_other_end {q : Point P.count} (hq : C.kind q.1 ≠ .glued) :
    ∃ q' : Point P.count, C.kind q'.1 ≠ .glued ∧ C.mark q'.1 = C.mark q.1 ∧
      (P.sheets hσ).openTurn (resewEquiv P (.beside (P.arc q))) = resewEquiv P (.seg q.place) ∧
      (P.sheets hσ).openTurn (resewEquiv P (.seg q.place)) = resewEquiv P (.along q') ∧
      (P.sheets hσ).openTurn (resewEquiv P (.along q')) =
        resewEquiv P (.beside (P.arc (P.flipPoint q'))) ∧
      Relation.EqvGen (RunStep hσ) (resewEquiv P (.beside (P.arc (P.flipPoint q'))))
        (resewEquiv P (.beside (P.arc q))) ∧
      Relation.EqvGen (RunStep hσ) (resewEquiv P (.beside (P.arc (P.flipPoint q))))
        (resewEquiv P (.beside (P.arc q'))) := by
  have hka : C.kind (P.arc q).1 ≠ .glued := by rwa [P.kind_arc]
  have h₁ : (P.sheets hσ).openTurn (resewEquiv P (.beside (P.arc q))) =
      resewEquiv P (.seg q.place) := by
    rw [Sheets.openTurn_apply, openMate_beside_lake hσ hka, resew_next, cutNext, P.arc_arc]
  let P' : Fin (C.resew P).size → Prop := fun x => ∃ r : Point P.count,
    x = resewEquiv P (.seg r.place) ∧ C.mark r.1 = C.mark q.1 ∧
      Relation.EqvGen (RunStep hσ) (resewEquiv P (.beside (P.arc r)))
        (resewEquiv P (.beside (P.arc q))) ∧
      Relation.EqvGen (RunStep hσ) (resewEquiv P (.beside (P.arc (P.flipPoint q))))
        (resewEquiv P (.beside (P.arc (P.flipPoint r))))
  have hflip : ∀ r : Point P.count,
      P.cutFlip (.seg r.place) = .seg (P.gapBefore (P.flipPoint r)) := fun r =>
    congrArg CutDart.seg (Place.ext_val (P.fst_flipPoint r).symm (by
      have := r.2.2
      simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc, val_flipPoint]
      omega))
  obtain ⟨x, ⟨r, rfl, hrm, hrun, hrun'⟩, hx⟩ := exists_apply_eq_chainEnd
    (P.sheets hσ).unglue.flip_flip (P.sheets hσ).unglue.flip_ne (P.sheets hσ).unglue.glue_glue
    (d := resewEquiv P (.seg q.place))
    (glue_eq_self_iff.2 (by rw [kind_unglue_sheets]; exact hq))
    (P := P') ⟨q, rfl, rfl, .refl _, .refl _⟩ (by
      rintro x ⟨r, rfl, hrm, hrun, hrun'⟩ hne
      have hfl : (P.sheets hσ).unglue.flip (resewEquiv P (.seg r.place)) =
          resewEquiv P (P.cutFlip (.seg r.place)) := resew_flip P _
      rw [hfl, hflip, glue_unglue_sheets] at hne
      rw [hfl, hflip, glue_unglue_sheets]
      have hk : C.kind (P.flipPoint r).1 = .glued := by
        by_contra hk
        exact hne (by rw [cutGlue, if_neg (by exact hk)])
      have hkg : C.kind (P.gluePoint (P.flipPoint r)).1 = .glued := by
        rw [fst_gluePoint, C.kind_glue, hk]
      refine ⟨P.gluePoint (P.flipPoint r), ?_, ?_, .trans _ _ _ (.rel _ _ ?_) hrun,
        .trans _ _ _ hrun' (.rel _ _ ?_)⟩
      · rw [cutGlue, if_pos (show C.kind (P.gapBefore (P.flipPoint r)).1 = .glued from hk)]
        refine congrArg (fun x => resewEquiv P (.seg x))
          (Place.ext_val (P.fst_gluePoint _).symm ?_)
        have := (P.flipPoint r).2.2
        simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc, P.val_gluePoint hk]
        omega
      · rw [fst_gluePoint, C.mark_glue, fst_flipPoint, C.mark_flip, hrm]
      · refine ⟨mem_sheets hσ _, mem_sheets hσ _, ?_⟩
        rw [openTurn_beside_glued hσ (by rwa [P.kind_arc]), P.arc_arc, P.gluePoint_gluePoint,
          P.flipPoint_flipPoint]
      · refine ⟨mem_sheets hσ _, mem_sheets hσ _, ?_⟩
        rw [openTurn_beside_glued hσ (by rwa [P.kind_arc]), P.arc_arc])
  have hend : (P.sheets hσ).openMate (resewEquiv P (.seg q.place)) =
      resewEquiv P (.seg (P.gapBefore (P.flipPoint r))) := by
    rw [← hflip, ← resew_flip]
    exact hx.symm
  have hk' : C.kind (P.flipPoint r).1 ≠ .glued := by
    have := kind_boundaryMate_ne (C := (P.sheets hσ).unglue) (d := resewEquiv P (.seg q.place))
      (by rw [kind_unglue_sheets]; exact hq)
    change (P.sheets hσ).unglue.kind ((P.sheets hσ).openMate _) ≠ _ at this
    rw [hend, kind_unglue_sheets] at this
    exact this
  refine ⟨P.flipPoint r, hk', by rw [fst_flipPoint, C.mark_flip, hrm], h₁, ?_, ?_, ?_, hrun'⟩
  · rw [Sheets.openTurn_apply, hend, resew_next,
      P.cutNext_seg_eq_along (q := P.flipPoint r) rfl rfl]
  · have e := (P.sheets hσ).openMate_openMate (resewEquiv P (.beside (P.flipPoint r)))
    rw [openMate_beside_lake hσ hk'] at e
    rw [Sheets.openTurn_apply, e, resew_next]
    rfl
  · rw [P.flipPoint_flipPoint]
    exact hrun

/-- Two darts of a run at which it is left are one. -/
theorem eq_of_run_end {x y : Fin (C.resew P).size} (h : Relation.EqvGen (RunStep hσ) x y)
    (hx : (P.sheets hσ).mem x = true) (hx' : ¬ (P.sheets hσ).mem ((P.sheets hσ).openTurn x) = true)
    (hy' : ¬ (P.sheets hσ).mem ((P.sheets hσ).openTurn y) = true) : x = y := by
  refine eq_of_run (f := (P.sheets hσ).openTurn.symm) (P := fun z => (P.sheets hσ).mem z = true)
    ?_ hx (by simpa using hx') (by simpa using hy')
  clear hx hx' hy'
  induction h with
  | rel a b hab =>
    exact .symm _ _ (.rel _ _ ⟨hab.2.1, hab.1, by rw [hab.2.2, Equiv.symm_apply_apply]⟩)
  | refl a => exact .refl a
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The marks round a vertex of the rim: at most the one on the old edge. -/
theorem orbit_mark_iff {q : Point P.count} (hq : C.kind q.1 ≠ .glued) (z : Fin (C.resew P).size) :
    (P.sheets hσ).openTurn.SameCycle (resewEquiv P (.beside (P.arc q))) z ∧
        (C.resew P).mark z = true ↔
      z = resewEquiv P (.seg q.place) ∧ C.mark q.1 = true := by
  obtain ⟨q', -, -, h₁, h₂, h₃, hrun, -⟩ := exists_other_end hσ hq
  set S := P.sheets hσ with hS
  set x := resewEquiv P (CutDart.beside (P.arc q)) with hx
  constructor
  · rintro ⟨hz, hm⟩
    obtain ⟨n, rfl⟩ := hz.exists_nat_pow_eq
    have key : ∀ n : ℕ, ((S.mem ((S.openTurn ^ n) x) = true ∧
        Relation.EqvGen (RunStep hσ) ((S.openTurn ^ n) x) x) ∨
        (S.openTurn ^ n) x = resewEquiv P (.seg q.place) ∨
        (S.openTurn ^ n) x = resewEquiv P (.along q')) := fun n => by
      induction n with
      | zero => exact Or.inl ⟨mem_sheets hσ _, .refl _⟩
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with ⟨hmem, hr⟩ | e | e
        · by_cases hnext : S.mem (S.openTurn ((S.openTurn ^ n) x)) = true
          · exact Or.inl ⟨hnext,
              .trans _ _ _ (.symm _ _ (.rel _ _ ⟨hmem, hnext, rfl⟩)) hr⟩
          · refine Or.inr (Or.inl ?_)
            rw [eq_of_run_end hσ hr hmem hnext (by rw [h₁, mem_sheets]; exact Bool.false_ne_true),
              h₁]
        · exact Or.inr (Or.inr (by rw [e, h₂]))
        · exact Or.inl (by rw [e, h₃]; exact ⟨mem_sheets hσ _, hrun⟩)
    rcases key n with ⟨hmem, -⟩ | e | e
    · obtain ⟨u, hu⟩ := (resewEquiv P).surjective ((S.openTurn ^ n) x)
      rw [← hu] at hmem hm
      rw [mem_sheets] at hmem
      obtain ⟨p, rfl⟩ := P.exists_of_isSheet hmem
      rw [resew_mark] at hm
      exact Bool.noConfusion hm
    · rw [e, resew_mark] at hm
      exact ⟨e, hm⟩
    · rw [e, resew_mark] at hm
      exact Bool.noConfusion hm
  · rintro ⟨rfl, hm⟩
    exact ⟨⟨1, by rw [zpow_one]; exact h₁⟩, by rw [resew_mark]; exact hm⟩

/-- The points of the sheets where the surface is left are those of lakes. -/
theorem kind_of_exit {p : Point P.count}
    (he : (P.sheets hσ).mem ((P.sheets hσ).openMate (resewEquiv P (.beside p))) = false) :
    C.kind p.1 ≠ .glued := fun hk => by
  rw [openMate_beside_glued hσ hk, mem_sheets] at he
  exact Bool.noConfusion he

/-- At the inner edges of the surface the points are glued. -/
theorem kind_of_inner {p : Point P.count}
    (he : (P.sheets hσ).mem ((P.sheets hσ).openMate (resewEquiv P (.beside p))) = true) :
    C.kind p.1 = .glued := by
  by_contra hk
  rw [openMate_beside_lake hσ hk, mem_sheets] at he
  exact Bool.noConfusion he

/-- The corners on the surface at one vertex follow one another. -/
theorem sameRun_of_sameCycle {d e : Fin (C.resew P).size} (hd : (P.sheets hσ).mem d = true)
    (he : (P.sheets hσ).mem e = true) (h : (P.sheets hσ).openTurn.SameCycle d e) :
    Relation.EqvGen (RunStep hσ) d e := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  set S := P.sheets hσ with hS
  clear h
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    rcases n with _ | n
    · exact .refl _
    rw [pow_succ, Perm.mul_apply] at he ⊢
    by_cases hnext : S.mem (S.openTurn d) = true
    · exact .trans _ _ _ (.rel _ _ ⟨hd, hnext, rfl⟩) (ih n (by omega) hnext he)
    obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
    rw [mem_sheets] at hd
    obtain ⟨p, rfl⟩ := P.exists_of_isSheet hd
    have hk : C.kind p.1 ≠ .glued := by
      refine kind_of_exit hσ ?_
      rw [← S.mem_openTurn]
      exact Bool.eq_false_iff.2 hnext
    obtain ⟨q', -, -, h₁, h₂, h₃, hrun, -⟩ :=
      exists_other_end hσ (q := P.arc p) (by rwa [P.kind_arc])
    rw [P.arc_arc] at h₁ hrun
    rcases n with _ | n
    · rw [pow_zero, Perm.one_apply, h₁, mem_sheets] at he
      exact Bool.noConfusion he
    rw [pow_succ, Perm.mul_apply, h₁, h₂] at he ⊢
    rcases n with _ | n
    · rw [pow_zero, Perm.one_apply, mem_sheets] at he
      exact Bool.noConfusion he
    rw [pow_succ, Perm.mul_apply, h₃] at he ⊢
    exact .trans _ _ _ (.symm _ _ hrun) (ih n (by omega) (mem_sheets hσ _) he)

/-- **The discs of a two-sided surface form a proper surface.** -/
theorem isProper_sheets : (P.sheets hσ).IsProper where
  mate_glue d hd he := by
    obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
    rw [mem_sheets] at hd
    obtain ⟨p, rfl⟩ := P.exists_of_isSheet hd
    have hk := kind_of_inner hσ he
    rw [openMate_beside_glued hσ hk, resew_glue, resew_glue]
    simp only [resewGlue]
    rw [openMate_beside_glued hσ (by rwa [P.kind_arc]), P.arc_arc, P.arc_gluePoint, P.arc_arc]
  kind_mate d hd he := by
    obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
    rw [mem_sheets] at hd
    obtain ⟨p, rfl⟩ := P.exists_of_isSheet hd
    have hk := kind_of_exit hσ he
    rw [openMate_beside_lake hσ hk, resew_kind]
    exact (P.kind_point p).resolve_right hk
  side_mate d hd he := by
    obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
    rw [mem_sheets] at hd
    obtain ⟨p, rfl⟩ := P.exists_of_isSheet hd
    have hk := kind_of_inner hσ he
    rw [openMate_beside_glued hσ hk, side_sheets, side_sheets,
      hσ.glue _ ((P.kind_arc p).trans hk), hσ.arc, Bool.not_not]
  mark_inner d hd he := by
    obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
    rw [mem_sheets] at hd
    obtain ⟨p, rfl⟩ := P.exists_of_isSheet hd
    refine Bool.eq_false_iff.2 fun h => ?_
    rcases (mark_unglue _ _).1 h with h | ⟨x, y, -, hy, -, hyW, hky⟩
    · rw [resew_mark] at h
      exact Bool.noConfusion h
    · have hym : (P.sheets hσ).mem y = false := decide_eq_false hyW
      rcases eq_or_eq_boundaryMate (C := (P.sheets hσ).unglue)
          ((P.sheets hσ).kind_unglue_ne_glued ((mem_sheets hσ _).trans hd))
          (by rw [(P.sheets hσ).kind_of_not_mem hym, hky]; exact RegionKind.noConfusion) hy
        with e | e
      · rw [e, mem_sheets hσ (.beside p)] at hym
        exact Bool.noConfusion hym
      · rw [show y = (P.sheets hσ).openMate _ from e, he] at hym
        exact Bool.noConfusion hym
  mark_rim d hd _ := by
    obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
    rw [mem_sheets] at hd
    obtain ⟨p, rfl⟩ := P.exists_of_isSheet hd
    exact resew_mark P _
  one_run _ _ hd he h := sameRun_of_sameCycle hσ hd he h
  rim_mark d hd he := by
    obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
    rw [mem_sheets] at hd
    obtain ⟨p, rfl⟩ := P.exists_of_isSheet hd
    have hk := kind_of_exit hσ he
    set q := P.arc p with hq
    have hp : p = P.arc q := (P.arc_arc p).symm
    have hkq : C.kind q.1 ≠ .glued := by rwa [hq, P.kind_arc]
    obtain ⟨q', hkq', hm, -, -, -, -, hrun⟩ := exists_other_end hσ hkq
    have hmir : Sheets.mirrorDart (resewEquiv P (CutDart.beside p)) =
        resewEquiv P (.beside (P.arc (P.flipPoint q))) := by
      rw [Sheets.mirrorDart, resew_glue, resew_next, hq]
      rfl
    have hcyc : (P.sheets hσ).openTurn.SameCycle (resewEquiv P (.beside (P.arc (P.flipPoint q))))
        (resewEquiv P (.beside (P.arc q'))) := by
      have hrun' := hrun
      revert hrun'
      generalize resewEquiv P (CutDart.beside (P.arc (P.flipPoint q))) = a
      generalize resewEquiv P (CutDart.beside (P.arc q')) = b
      intro hab
      induction hab with
      | rel x y hxy =>
        rw [hxy.2.2]
        exact (Perm.SameCycle.refl _ x).apply_right
      | refl x => exact Perm.SameCycle.refl _ x
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    rw [hmir, hp]
    have key : ∀ (m : Bool) (u : Fin (C.resew P).size),
        {z | z = u ∧ m = true}.ncard = if m then 1 else 0 := fun m u => by cases m <;> simp
    rw [Set.ext fun z => orbit_mark_iff hσ hkq z,
      Set.ext fun z => show _ ↔ z = resewEquiv P (.seg q'.place) ∧ C.mark q'.1 = true from
        (and_congr_left' ⟨hcyc.symm.trans, hcyc.trans⟩).trans (orbit_mark_iff hσ hkq' z)]
    simp only [Set.ofPred_and] at key ⊢
    rw [key, key, hm]

/-- Ungluing the sheets gives the marks of the cut. -/
theorem mark_unglue_sheets (u : P.CutDart) :
    (P.sheets hσ).unglue.mark (resewEquiv P u) = P.cutMark u := by
  have hbeside : ∀ p : Point P.count,
      (P.sheets hσ).unglue.mark (resewEquiv P (.beside p)) = decide (C.kind p.1 = .lake) :=
    fun p => by
    rcases P.kind_point p with hk | hk
    · rw [(isProper_sheets hσ).mark_open (mem_sheets hσ _)
        (by rw [openMate_beside_lake hσ (by rw [hk]; exact RegionKind.noConfusion), mem_sheets]
            rfl), hk]
      rfl
    · rw [(isProper_sheets hσ).mark_inner _ (mem_sheets hσ _)
        (by rw [openMate_beside_glued hσ hk, mem_sheets]; rfl), hk]
      rfl
  rcases u with x | p | p
  · rw [Bool.eq_iff_iff]
    refine (mark_unglue _ _).trans ⟨?_, fun h => Or.inl (by rwa [resew_mark])⟩
    rintro (h | ⟨y, -, hy, -, hyW, -, -⟩)
    · rwa [resew_mark] at h
    · have hseg : ∀ a b : Fin (C.resew P).size,
          circleSetoid (P.sheets hσ).unglue.flip (P.sheets hσ).unglue.glue a b →
          ((∃ z, a = resewEquiv P (.seg z)) ↔ ∃ z, b = resewEquiv P (.seg z)) := fun a b h => by
        have hinv : ∀ f : Perm (Fin (C.resew P).size), (∀ d, f (f d) = d) →
            (∀ z, ∃ z', f (resewEquiv P (.seg z)) = resewEquiv P (.seg z')) →
            ∀ d, (∃ z, d = resewEquiv P (.seg z)) ↔ ∃ z, f d = resewEquiv P (.seg z) := by
          intro f hf hz d
          exact ⟨fun ⟨z, hd⟩ => hd ▸ hz z, fun ⟨z, hd⟩ => hf d ▸ hd.symm ▸ hz z⟩
        refine Iff.of_eq (circleSetoid_le (r := Setoid.ker fun d : Fin (C.resew P).size =>
          ∃ z, d = resewEquiv P (.seg z)) (fun d => propext (hinv _ (C.resew P).flip_flip
            (fun z => ?_) d)) (fun d => propext (hinv _ (P.sheets hσ).unglue.glue_glue
              (fun z => ?_) d)) h)
        · exact ⟨_, resew_flip P _⟩
        · rw [glue_unglue_sheets, cutGlue]
          split_ifs <;> exact ⟨_, rfl⟩
      obtain ⟨z, rfl⟩ := (hseg _ _ hy).1 ⟨x, rfl⟩
      have hz : (P.sheets hσ).mem (resewEquiv P (.seg z)) = true := decide_eq_true hyW
      rw [mem_sheets] at hz
      exact Bool.noConfusion hz
  · have := (P.sheets hσ).unglue.mark_flip (resewEquiv P (.along p))
    rw [show (P.sheets hσ).unglue.flip (resewEquiv P (.along p)) = resewEquiv P (.beside p) from
      resew_flip P _, hbeside] at this
    exact this.symm
  · exact hbeside p

/-- **Ungluing the sheets gives the cut back.** -/
theorem unglue_sheets : (P.sheets hσ).unglue = C.cut P := by
  refine eq_mk_of_same (C := C.cut P) (funext fun d => ?_) (Equiv.ext fun d => ?_)
    (funext fun d => ?_) <;> obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  · exact (kind_unglue_sheets hσ u).trans (cut_kind P u).symm
  · exact (glue_unglue_sheets hσ u).trans (cut_glue P u).symm
  · exact (mark_unglue_sheets hσ u).trans (cut_mark P u).symm

end Pattern

/-- Separate caps pass to the subdivided complex. -/
theorem HasSeparateCaps.resew (hC : C.HasSeparateCaps) (P : C.Pattern) :
    (C.resew P).HasSeparateCaps := by
  intro d hd
  obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
  rw [resew_kind] at hd
  have hd' : (C.resew P).kind (resewEquiv P u) ≠ .glued := by
    rw [resew_kind, hd]
    exact RegionKind.noConfusion
  rcases u with x | p | p
  · have horig : ∀ a b, circleSetoid (C.resew P).flip (C.resew P).glue a b →
        ((∃ z, a = resewEquiv P (.seg z) ∧ circleSetoid C.flip C.glue x.1 z.1) ↔
          ∃ z, b = resewEquiv P (.seg z) ∧ circleSetoid C.flip C.glue x.1 z.1) := fun a b h => by
      have hinv : ∀ f : Perm (Fin (C.resew P).size), (∀ d, f (f d) = d) →
          (∀ z, ∃ z', f (resewEquiv P (.seg z)) = resewEquiv P (.seg z') ∧
            circleSetoid C.flip C.glue z.1 z'.1) →
          ∀ d, (∃ z, d = resewEquiv P (.seg z) ∧ circleSetoid C.flip C.glue x.1 z.1) ↔
            ∃ z, f d = resewEquiv P (.seg z) ∧ circleSetoid C.flip C.glue x.1 z.1 := by
        intro f hf hz d
        constructor
        · rintro ⟨z, rfl, hz'⟩
          obtain ⟨z', h₁, h₂⟩ := hz z
          exact ⟨z', h₁, Setoid.trans' _ hz' h₂⟩
        · rintro ⟨z, hd, hz'⟩
          obtain ⟨z', h₁, h₂⟩ := hz z
          exact ⟨z', by rw [← hf d, hd, h₁], Setoid.trans' _ hz' h₂⟩
      refine Iff.of_eq (circleSetoid_le (r := Setoid.ker fun d : Fin (C.resew P).size =>
        ∃ z, d = resewEquiv P (.seg z) ∧ circleSetoid C.flip C.glue x.1 z.1)
        (fun d => propext (hinv _ (C.resew P).flip_flip (fun z => ?_) d))
        (fun d => propext (hinv _ (C.resew P).glue_glue (fun z => ?_) d)) h)
      · exact ⟨_, resew_flip P _, circleSetoid_left _ _ _⟩
      · rw [resew_glue]
        simp only [Pattern.resewGlue, Pattern.cutGlue]
        split_ifs
        · exact ⟨_, rfl, circleSetoid_right _ _ _⟩
        · exact ⟨_, rfl, Setoid.refl' _ _⟩
    obtain ⟨z, hz, hz'⟩ :=
      (horig _ _ (circleSetoid_boundaryMate (C := C.resew P) (resewEquiv P (.seg x)))).1
        ⟨x, rfl, Setoid.refl' _ _⟩
    have hkz := kind_boundaryMate_ne hd'
    rw [hz, resew_kind] at hkz ⊢
    have hkx : C.kind x.1 = .lake := hd
    rcases eq_or_eq_boundaryMate (C := C) (by rw [hkx]; exact RegionKind.noConfusion) hkz hz' with
      e | e
    · exact (congrArg C.kind e).trans hkx
    · exact (congrArg C.kind e).trans (hC _ hkx)
  · have hk : C.kind p.1 = .lake := hd
    have hka : C.kind (P.arc p).1 = .lake := (P.kind_arc p).trans hk
    rcases eq_or_eq_boundaryMate (C := C.resew P) hd' (e := resewEquiv P (.along (P.arc p)))
      (by rw [resew_kind]; simp [Pattern.resewKind, Pattern.cutKind, hka])
      (by
        have e : resewEquiv P (.along (P.arc p)) =
            (C.resew P).flip ((C.resew P).glue ((C.resew P).flip (resewEquiv P (.along p)))) := by
          simp [Pattern.cutFlip, Pattern.resewGlue]
        rw [e]
        exact Setoid.trans' _ (circleSetoid_left _ _ _)
          (Setoid.trans' _ (circleSetoid_right _ _ _) (circleSetoid_left _ _ _))) with e | e
    · exact absurd (Pattern.CutDart.along.inj ((resewEquiv P).injective e)) (P.arc_ne p)
    · rw [← e, resew_kind]
      exact hka
  · exact absurd (show RegionKind.glued = RegionKind.lake from hd) RegionKind.noConfusion

/-- **A useful cut makes the subdivided complex useful.** -/
theorem isPiUseful_resew {P : C.Pattern} {σ : Point P.count → Bool} (hσ : P.IsCoorientation σ)
    (hC : C.HasSeparateCaps) (h : (C.cut P).IsPiUseful) : (C.resew P).IsPiUseful :=
  (Pattern.isProper_sheets hσ).isPiUseful (hC.resew P) ((Pattern.unglue_sheets hσ).symm ▸ h)

end NormalSurfaces.Knottedness.PatternedComplex
