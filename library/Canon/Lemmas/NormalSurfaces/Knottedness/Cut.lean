/-
The complex cut along a surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Pattern

/-!
# Cutting a patterned complex along a pattern

The cells of the complex cut along a surface are the pieces into which the curves of the surface
divide the cells, with two new lakes for each disc of the surface. A dart of the cut complex is
either a segment of an old edge, named by the place before it, or runs along an arc on one of its
two sides: `along p` runs in the old region from the point `p` to the other end of its arc, and
`beside p` runs back in the new lake next to it. The arcs in old lakes become marked edges.

## Main definitions

* `PatternedComplex.Pattern.CutDart`: the darts of the cut complex.
* `PatternedComplex.cut`: the cut complex, with `PatternedComplex.cutEquiv` numbering its darts.
* `PatternedComplex.Pattern.origin`: the old dart in whose edge or region a new dart begins.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

/-- The dart of a point reversed along `f`. -/
theorem fst_reversePoint (f : Perm (Fin C.size)) (hf : ∀ d, f (f d) = d)
    {count : Fin C.size → ℕ} (hc : ∀ d, count (f d) = count d) (p : Point count) :
    (reversePoint f hf hc p).1 = f p.1 := by
  change (if f p.1 = p.1 then p else _).1 = f p.1
  split_ifs with h
  · exact h.symm
  · rfl

/-- The number of a point reversed along `f` on a dart that `f` moves. -/
theorem val_reversePoint {f : Perm (Fin C.size)} (hf : ∀ d, f (f d) = d)
    {count : Fin C.size → ℕ} (hc : ∀ d, count (f d) = count d) {p : Point count}
    (h : f p.1 ≠ p.1) : (reversePoint f hf hc p).2.1 = count p.1 - 1 - p.2.1 := by
  change (if f p.1 = p.1 then p else _).2.1 = _
  rw [if_neg h]

namespace Pattern

variable (P : C.Pattern)

/-- The flip of a point lies on the flipped dart. -/
@[simp]
theorem fst_flipPoint (p : Point P.count) : (P.flipPoint p).1 = C.flip p.1 :=
  fst_reversePoint _ _ _ p

/-- The number of a point seen from the other side of its edge. -/
theorem val_flipPoint (p : Point P.count) :
    (P.flipPoint p).2.1 = P.count p.1 - 1 - p.2.1 :=
  val_reversePoint _ _ (C.flip_ne _)

/-- Flipping a point twice gives it back. -/
@[simp]
theorem flipPoint_flipPoint (p : Point P.count) : P.flipPoint (P.flipPoint p) = p := by
  refine Point.ext_val (by simp [C.flip_flip]) ?_
  have := p.2.2
  have := P.val_flipPoint p
  have := P.val_flipPoint (P.flipPoint p)
  have : P.count (P.flipPoint p).1 = P.count p.1 := by rw [fst_flipPoint, P.count_flip]
  omega

/-- The glued point lies on the glued dart. -/
@[simp]
theorem fst_gluePoint (p : Point P.count) : (P.gluePoint p).1 = C.glue p.1 :=
  fst_reversePoint _ _ _ p

/-- The number of a point seen from the glued region. -/
theorem val_gluePoint {p : Point P.count} (h : C.kind p.1 = .glued) :
    (P.gluePoint p).2.1 = P.count p.1 - 1 - p.2.1 :=
  val_reversePoint _ _ ((C.glue_ne_iff _).2 h)

/-- An arc stays in regions of one kind. -/
theorem kind_arc (p : Point P.count) : C.kind (P.arc p).1 = C.kind p.1 :=
  C.kind_eq_of_sameRegion (P.sameRegion_arc p)

/-- Off the glued regions the gluing fixes the points. -/
theorem gluePoint_eq_self {p : Point P.count} (h : C.kind p.1 ≠ .glued) : P.gluePoint p = p := by
  change (if C.glue p.1 = p.1 then p else _) = p
  rw [if_pos (C.glue_eq_self h)]

/-- Gluing points twice does nothing. -/
theorem gluePoint_gluePoint (p : Point P.count) : P.gluePoint (P.gluePoint p) = p := by
  refine Point.ext_val (by simp [C.glue_glue]) ?_
  by_cases h : C.kind p.1 = .glued
  · have := p.2.2
    have := P.val_gluePoint h
    have := P.val_gluePoint (p := P.gluePoint p) (by rw [fst_gluePoint, C.kind_glue, h])
    have : P.count (P.gluePoint p).1 = P.count p.1 := by rw [fst_gluePoint, P.count_glue]
    omega
  · have e := P.gluePoint_eq_self h
    rw [e, e]

/-- The gap reversed along `f`, twice. -/
theorem reverseGap_reverseGap {f : Perm (Fin C.size)} (hf : ∀ d, f (f d) = d)
    (hc : ∀ d, P.count (f d) = P.count d) (x : Place P.count) :
    (⟨f (f x.1), ⟨P.count (f x.1) - (P.count x.1 - x.2.1), by rw [hc (f x.1)]; omega⟩⟩ :
      Place P.count) = x := by
  refine Place.ext_val (hf _) ?_
  have h := x.2.2
  simp only [hc]
  omega

/-- The darts of the complex cut along `P`: segments of old edges, and the two sides of arcs. -/
inductive CutDart
  /-- The segment of an edge after a place. -/
  | seg (x : Place P.count)
  /-- The side in the old region of the arc at a point, starting there. -/
  | along (p : Point P.count)
  /-- The side in the new lake of the arc at a point, ending there. -/
  | beside (p : Point P.count)
  deriving DecidableEq

/-- The darts of the cut complex as segments and two copies of the points. -/
def cutDartEquiv : P.CutDart ≃ Place P.count ⊕ (Point P.count ⊕ Point P.count) where
  toFun
    | .seg x => .inl x
    | .along p => .inr (.inl p)
    | .beside p => .inr (.inr p)
  invFun
    | .inl x => .seg x
    | .inr (.inl p) => .along p
    | .inr (.inr p) => .beside p
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

/-- The cut complex has finitely many darts. -/
instance instFintypeCutDart : Fintype P.CutDart :=
  Fintype.ofEquiv _ P.cutDartEquiv.symm

/-- The kinds in the cut complex: the new regions are lakes. -/
def cutKind : P.CutDart → RegionKind
  | .seg x => C.kind x.1
  | .along p => C.kind p.1
  | .beside _ => .lake

/-- The marks of the cut complex: the old ones and the arcs in lakes. -/
def cutMark : P.CutDart → Bool
  | .seg x => C.mark x.1
  | .along p => decide (C.kind p.1 = .lake)
  | .beside p => decide (C.kind p.1 = .lake)

/-- The next dart along the rim of a region of the cut complex. -/
def cutNext : P.CutDart → P.CutDart
  | .seg x => if h : x.2.1 < P.count x.1 then .along ⟨x.1, ⟨x.2.1, h⟩⟩ else .seg ⟨C.next x.1, 0⟩
  | .along p => .seg (P.arc p).place
  | .beside p => .beside (P.arc (P.flipPoint p))

/-- The same edge of a cell of the cut complex from the other end. -/
def cutFlip : P.CutDart → P.CutDart
  | .seg x => .seg ⟨C.flip x.1, ⟨P.count x.1 - x.2.1, by rw [P.count_flip]; omega⟩⟩
  | .along p => .beside p
  | .beside p => .along p

/-- The same edge of the cut complex in the glued region. -/
def cutGlue : P.CutDart → P.CutDart
  | .seg x =>
    if C.kind x.1 = .glued then
      .seg ⟨C.glue x.1, ⟨P.count x.1 - x.2.1, by rw [P.count_glue]; omega⟩⟩
    else .seg x
  | .along p => if C.kind p.1 = .glued then .along (P.gluePoint (P.arc p)) else .along p
  | .beside p => .beside p

/-- A segment that ends at a point is followed by the arc there. -/
theorem cutNext_seg_eq_along {x : Place P.count} {q : Point P.count} (h₁ : q.1 = x.1)
    (h₂ : q.2.1 = x.2.1) : P.cutNext (.seg x) = .along q := by
  have : P.count q.1 = P.count x.1 := by rw [h₁]
  rw [cutNext, dif_pos (by have := q.2.2; omega)]
  exact congrArg CutDart.along (Point.ext_val h₁.symm h₂.symm)

/-- A segment that ends at the end of its edge is followed by the next edge. -/
theorem cutNext_seg_eq_seg {x y : Place P.count} (h : x.2.1 = P.count x.1)
    (h₁ : y.1 = C.next x.1) (h₂ : y.2.1 = 0) : P.cutNext (.seg x) = .seg y := by
  rw [cutNext, dif_neg (by omega)]
  exact congrArg CutDart.seg (Place.ext_val h₁.symm h₂.symm)

/-- Flipping twice does nothing. -/
theorem cutFlip_cutFlip (u : P.CutDart) : P.cutFlip (P.cutFlip u) = u := by
  rcases u with x | p | p
  · exact congrArg CutDart.seg (P.reverseGap_reverseGap C.flip_flip P.count_flip x)
  · rfl
  · rfl

/-- Gluing twice does nothing. -/
theorem cutGlue_cutGlue (u : P.CutDart) : P.cutGlue (P.cutGlue u) = u := by
  rcases u with x | p | p
  · by_cases h : C.kind x.1 = .glued
    · rw [cutGlue, if_pos h, cutGlue, if_pos ((C.kind_glue _).trans h)]
      exact congrArg CutDart.seg (P.reverseGap_reverseGap C.glue_glue P.count_glue x)
    · rw [cutGlue, if_neg h, cutGlue, if_neg h]
  · by_cases h : C.kind p.1 = .glued
    · rw [cutGlue, if_pos h, cutGlue, if_pos (by rw [fst_gluePoint, C.kind_glue, P.kind_arc, h]),
        P.arc_gluePoint, P.arc_arc, gluePoint_gluePoint]
    · rw [cutGlue, if_neg h, cutGlue, if_neg h]
  · rfl

/-- A region of the cut complex has one kind. -/
theorem cutKind_cutNext (u : P.CutDart) : P.cutKind (P.cutNext u) = P.cutKind u := by
  rcases u with x | p | p
  · by_cases h : x.2.1 < P.count x.1
    · rw [cutNext, dif_pos h]; rfl
    · rw [cutNext, dif_neg h]
      exact C.kind_next x.1
  · exact P.kind_arc p
  · rfl

/-- A mark belongs to an edge. -/
theorem cutMark_cutFlip (u : P.CutDart) : P.cutMark (P.cutFlip u) = P.cutMark u := by
  rcases u with x | p | p
  · exact C.mark_flip x.1
  · rfl
  · rfl

/-- Round a tail of the cut complex there are three darts. -/
theorem cutNext_cutFlip_iterate (u : P.CutDart) :
    P.cutNext (P.cutFlip (P.cutNext (P.cutFlip (P.cutNext (P.cutFlip u))))) = u := by
  have hseg : ∀ p : Point P.count,
      P.cutNext (P.cutFlip (.seg p.place)) = .along (P.flipPoint p) := fun p => by
    refine P.cutNext_seg_eq_along (P.fst_flipPoint p) ?_
    have := p.2.2
    rw [val_flipPoint]
    simp only [Point.place, Fin.val_succ]
    omega
  have halong : ∀ p : Point P.count,
      P.cutNext (P.cutFlip (.along p)) = .beside (P.arc (P.flipPoint p)) := fun p => rfl
  have hbeside : ∀ p : Point P.count,
      P.cutNext (P.cutFlip (.beside p)) = .seg (P.arc p).place := fun p => rfl
  rcases u with x | p | p
  · by_cases h : x.2.1 = 0
    · have e : ∀ d, P.cutNext (P.cutFlip (.seg (⟨d, 0⟩ : Place P.count))) =
          .seg ⟨C.rot d, 0⟩ := fun d =>
        P.cutNext_seg_eq_seg (by simp [P.count_flip]) (C.next_flip d).symm rfl
      rw [show x = ⟨x.1, 0⟩ from Place.ext_val rfl h, e, e, e, C.rot_rot_rot]
    · obtain ⟨p, rfl⟩ : ∃ p : Point P.count, p.place = x := by
        refine ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩, Place.ext_val rfl ?_⟩
        simp only [Point.place, Fin.val_succ]
        omega
      rw [hseg, halong, flipPoint_flipPoint, hbeside, P.arc_arc]
  · rw [halong, hbeside, P.arc_arc, hseg, flipPoint_flipPoint]
  · rw [hbeside, hseg, halong, flipPoint_flipPoint, P.arc_arc]

/-- No dart of the cut complex is alone at its tail. -/
theorem cutNext_cutFlip_ne (u : P.CutDart) : P.cutNext (P.cutFlip u) ≠ u := by
  rcases u with x | p | p
  · simp only [cutFlip, cutNext, P.count_flip]
    split_ifs with h
    · simp
    · intro e
      injection e with e
      exact C.rot_ne x.1 (by simpa [C.next_flip] using congrArg Sigma.fst e)
  · simp [cutFlip, cutNext]
  · simp [cutFlip, cutNext]

/-- An edge of the cut complex has two ends. -/
theorem cutFlip_ne (u : P.CutDart) : P.cutFlip u ≠ u := by
  rcases u with x | p | p
  · intro e
    injection e with e
    exact C.flip_ne x.1 (congrArg Sigma.fst e)
  · simp [cutFlip]
  · simp [cutFlip]

/-- Exactly the darts of glued regions are moved by the gluing. -/
theorem cutGlue_ne_iff (u : P.CutDart) : P.cutGlue u ≠ u ↔ P.cutKind u = .glued := by
  rcases u with x | p | p
  · by_cases h : C.kind x.1 = .glued
    · simp only [cutGlue, cutKind, h, iff_true]
      intro e
      injection e with e
      exact (C.glue_ne_iff x.1).2 h (congrArg Sigma.fst e)
    · simp [cutGlue, cutKind, h]
  · by_cases h : C.kind p.1 = .glued
    · simp only [cutGlue, cutKind, h, iff_true]
      intro e
      injection e with e
      have e' := congrArg Sigma.fst e
      rw [fst_gluePoint] at e'
      refine C.glue_not_sameCycle (P.arc p).1 (by rw [P.kind_arc, h]) ?_
      rw [e']
      exact (P.sameRegion_arc p).symm
    · simp [cutGlue, cutKind, h]
  · simp [cutGlue, cutKind]

/-- The gluing keeps the kinds. -/
theorem cutKind_cutGlue (u : P.CutDart) : P.cutKind (P.cutGlue u) = P.cutKind u := by
  rcases u with x | p | p
  · simp only [cutGlue]
    split_ifs
    · exact C.kind_glue x.1
    · rfl
  · simp only [cutGlue]
    split_ifs
    · simp [cutKind, C.kind_glue, P.kind_arc]
    · rfl
  · rfl

/-- The gluing reverses the rims of the glued regions of the cut complex. -/
theorem cutNext_cutGlue_cutNext (u : P.CutDart) (h : P.cutKind u = .glued) :
    P.cutNext (P.cutGlue (P.cutNext u)) = P.cutGlue u := by
  rcases u with x | p | p
  · replace h : C.kind x.1 = .glued := h
    by_cases hi : x.2.1 < P.count x.1
    · rw [P.cutNext_seg_eq_along (q := ⟨x.1, ⟨x.2.1, hi⟩⟩) rfl rfl, cutGlue, if_pos h]
      simp only [cutNext, cutGlue, if_pos h, P.arc_gluePoint, P.arc_arc]
      refine congrArg CutDart.seg (Place.ext_val (P.fst_gluePoint _) ?_)
      simp only [Point.place, Fin.val_succ]
      rw [P.val_gluePoint (p := ⟨x.1, ⟨x.2.1, hi⟩⟩) h]
      dsimp only
      omega
    · have hk : C.kind (C.next x.1) = .glued := (C.kind_next x.1).trans h
      have := x.2.2
      rw [P.cutNext_seg_eq_seg (y := ⟨C.next x.1, 0⟩) (by omega) rfl rfl, cutGlue, if_pos hk,
        cutGlue, if_pos h]
      refine P.cutNext_seg_eq_seg (by simp [P.count_glue]) ?_ (by simp only; omega)
      exact (C.next_glue_next x.1 h).symm
  · replace h : C.kind p.1 = .glued := h
    have hk : C.kind (P.arc p).1 = .glued := (P.kind_arc p).trans h
    have := (P.arc p).2.2
    simp only [cutNext.eq_2, cutGlue, Point.place, hk, h, ↓reduceIte]
    refine P.cutNext_seg_eq_along (P.fst_gluePoint _) ?_
    rw [P.val_gluePoint hk]
    simp only [Fin.val_succ]
    omega
  · cases h

/-- Marks avoid the caps. -/
theorem cutKind_ne_cap_of_cutMark (u : P.CutDart) (h : P.cutMark u = true) :
    P.cutKind u ≠ .cap := by
  rcases u with x | p | p
  · exact C.kind_ne_cap_of_mark _ h
  · have hl : C.kind p.1 = .lake := of_decide_eq_true h
    simp [cutKind, hl]
  · simp [cutKind]

/-- The gluing keeps the marks. -/
theorem cutMark_cutGlue (u : P.CutDart) : P.cutMark (P.cutGlue u) = P.cutMark u := by
  rcases u with x | p | p
  · simp only [cutGlue]
    split_ifs
    · exact C.mark_glue x.1
    · rfl
  · simp only [cutGlue]
    split_ifs with h
    · simp [cutMark, C.kind_glue, P.kind_arc]
    · rfl
  · rfl

/-- The old dart in whose edge or region a dart of the cut complex begins. -/
def origin : P.CutDart → Fin C.size
  | .seg x => x.1
  | .along p => p.1
  | .beside p => p.1

/-- Off the new lakes the rims of the cut complex stay in the old regions. -/
theorem sameRegion_origin_cutNext {u : P.CutDart} (h : ∀ p, u ≠ .beside p) :
    C.SameRegion (P.origin u) (P.origin (P.cutNext u)) ∧ ∀ p, P.cutNext u ≠ .beside p := by
  rcases u with x | p | p
  · simp only [cutNext]
    split_ifs
    · exact ⟨Perm.SameCycle.refl _ _, fun _ => by simp⟩
    · exact ⟨(Perm.SameCycle.refl C.next x.1).apply_right, fun _ => by simp⟩
  · exact ⟨P.sameRegion_arc p, fun _ => by simp [cutNext]⟩
  · exact absurd rfl (h p)

/-- The old region is kept along a rim that does not lie in a new lake. -/
theorem sameRegion_origin_iterate {u : P.CutDart} (h : ∀ p, u ≠ .beside p) (n : ℕ) :
    C.SameRegion (P.origin u) (P.origin (P.cutNext^[n] u)) ∧
      ∀ p, P.cutNext^[n] u ≠ .beside p := by
  induction n with
  | zero => exact ⟨Perm.SameCycle.refl _ _, h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := P.sameRegion_origin_cutNext ih.2
    exact ⟨ih.1.trans this.1, this.2⟩

/-- A glued dart and its partner begin in regions that are glued. -/
theorem origin_cutGlue {u : P.CutDart} (h : P.cutKind u = .glued) :
    ∃ d, C.SameRegion (P.origin u) d ∧ P.origin (P.cutGlue u) = C.glue d := by
  rcases u with x | p | p
  · exact ⟨x.1, Perm.SameCycle.refl _ _, by simp [cutGlue, show C.kind x.1 = .glued from h, origin]⟩
  · exact ⟨(P.arc p).1, P.sameRegion_arc p,
      by simp [cutGlue, show C.kind p.1 = .glued from h, origin]⟩
  · cases h

/-- The rotation of the cut complex. -/
def cutRot : Perm P.CutDart where
  toFun u := P.cutNext (P.cutFlip u)
  invFun u := P.cutNext (P.cutFlip (P.cutNext (P.cutFlip u)))
  left_inv := P.cutNext_cutFlip_iterate
  right_inv := P.cutNext_cutFlip_iterate

/-- The flip of the cut complex. -/
def cutFlipPerm : Perm P.CutDart where
  toFun := P.cutFlip
  invFun := P.cutFlip
  left_inv := P.cutFlip_cutFlip
  right_inv := P.cutFlip_cutFlip

/-- The gluing of the cut complex. -/
def cutGluePerm : Perm P.CutDart where
  toFun := P.cutGlue
  invFun := P.cutGlue
  left_inv := P.cutGlue_cutGlue
  right_inv := P.cutGlue_cutGlue

end Pattern

/-- The complex cut along a pattern. -/
noncomputable def cut (C : PatternedComplex) (P : C.Pattern) : PatternedComplex where
  size := Fintype.card P.CutDart
  rot := (Fintype.equivFin P.CutDart).permCongr P.cutRot
  flip := (Fintype.equivFin P.CutDart).permCongr P.cutFlipPerm
  kind d := P.cutKind ((Fintype.equivFin P.CutDart).symm d)
  glue := (Fintype.equivFin P.CutDart).permCongr P.cutGluePerm
  mark d := P.cutMark ((Fintype.equivFin P.CutDart).symm d)
  rot_rot_rot d := by
    simp [Pattern.cutRot, P.cutNext_cutFlip_iterate]
  rot_ne d h := P.cutNext_cutFlip_ne ((Fintype.equivFin P.CutDart).symm d)
    (by simpa [Pattern.cutRot, Equiv.eq_symm_apply] using h)
  flip_flip d := by simp [Pattern.cutFlipPerm, P.cutFlip_cutFlip]
  flip_ne d h := P.cutFlip_ne ((Fintype.equivFin P.CutDart).symm d)
    (by simpa [Pattern.cutFlipPerm, Equiv.eq_symm_apply] using h)
  kind_next d := by
    simp [Pattern.cutRot, Pattern.cutFlipPerm, P.cutFlip_cutFlip, P.cutKind_cutNext]
  glue_glue d := by simp [Pattern.cutGluePerm, P.cutGlue_cutGlue]
  glue_ne_iff d := by
    rw [← P.cutGlue_ne_iff ((Fintype.equivFin P.CutDart).symm d)]
    simp [Pattern.cutGluePerm, Equiv.eq_symm_apply]
  kind_glue d := by simp [Pattern.cutGluePerm, P.cutKind_cutGlue]
  next_glue_next d h := by
    simp [Pattern.cutRot, Pattern.cutFlipPerm, Pattern.cutGluePerm, P.cutFlip_cutFlip,
      P.cutNext_cutGlue_cutNext _ h]
  glue_not_sameCycle d h hs := by
    obtain ⟨u, rfl⟩ := (Fintype.equivFin P.CutDart).surjective d
    replace h : P.cutKind u = .glued := by simpa using h
    obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
    have key : ∀ m, (((Fintype.equivFin P.CutDart).permCongr P.cutRot *
        (Fintype.equivFin P.CutDart).permCongr P.cutFlipPerm) ^ m) (Fintype.equivFin P.CutDart u) =
          Fintype.equivFin P.CutDart (P.cutNext^[m] u) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply']
        simp [Pattern.cutRot, Pattern.cutFlipPerm, P.cutFlip_cutFlip]
    have hb : ∀ p, u ≠ .beside p := fun p e => by simp [e, Pattern.cutKind] at h
    obtain ⟨e, he, hg⟩ := P.origin_cutGlue h
    have h₁ : P.cutNext^[n] u = P.cutGlue u := by
      simpa [Pattern.cutGluePerm] using (key n).symm.trans hn
    have h₂ := (P.sameRegion_origin_iterate hb n).1
    rw [h₁, hg] at h₂
    exact C.glue_not_sameCycle e
      ((C.kind_eq_of_sameRegion he).trans
        (by rcases u with x | p | p <;> first | exact h | simp at hb))
      (he.symm.trans h₂)
  mark_flip d := by simp [Pattern.cutFlipPerm, P.cutMark_cutFlip]
  mark_glue d := by simp [Pattern.cutGluePerm, P.cutMark_cutGlue]
  kind_ne_cap_of_mark d h := P.cutKind_ne_cap_of_cutMark _ h

variable (P : C.Pattern)

/-- A numbering of the darts of the complex cut along `P`. -/
noncomputable def cutEquiv : P.CutDart ≃ Fin (C.cut P).size :=
  Fintype.equivFin P.CutDart

/-- The rotation of the cut complex on the cut darts. -/
@[simp]
theorem cut_rot (u : P.CutDart) :
    (C.cut P).rot (cutEquiv P u) = cutEquiv P (P.cutNext (P.cutFlip u)) :=
  congrArg (fun w => Fintype.equivFin P.CutDart (P.cutRot w))
    ((Fintype.equivFin P.CutDart).symm_apply_apply u)

/-- The flip of the cut complex on the cut darts. -/
@[simp]
theorem cut_flip (u : P.CutDart) :
    (C.cut P).flip (cutEquiv P u) = cutEquiv P (P.cutFlip u) :=
  congrArg (fun w => Fintype.equivFin P.CutDart (P.cutFlipPerm w))
    ((Fintype.equivFin P.CutDart).symm_apply_apply u)

/-- The gluing of the cut complex on the cut darts. -/
@[simp]
theorem cut_glue (u : P.CutDart) :
    (C.cut P).glue (cutEquiv P u) = cutEquiv P (P.cutGlue u) :=
  congrArg (fun w => Fintype.equivFin P.CutDart (P.cutGluePerm w))
    ((Fintype.equivFin P.CutDart).symm_apply_apply u)

/-- The next dart of the cut complex along a rim. -/
theorem cut_next (u : P.CutDart) :
    (C.cut P).next (cutEquiv P u) = cutEquiv P (P.cutNext u) := by
  rw [next_apply, cut_flip, cut_rot, P.cutFlip_cutFlip]

/-- The kinds in the cut complex. -/
@[simp]
theorem cut_kind (u : P.CutDart) : (C.cut P).kind (cutEquiv P u) = P.cutKind u :=
  congrArg P.cutKind ((Fintype.equivFin P.CutDart).symm_apply_apply u)

/-- The marks in the cut complex. -/
@[simp]
theorem cut_mark (u : P.CutDart) : (C.cut P).mark (cutEquiv P u) = P.cutMark u :=
  congrArg P.cutMark ((Fintype.equivFin P.CutDart).symm_apply_apply u)

end NormalSurfaces.Knottedness.PatternedComplex
