/-
Truncating bridges of a patterned complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complex
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Truncating bridges

An edge between two glued regions of a cell is truncated by putting a four-sided lake in its
place.  The dart `e` of the edge stays with its region and gets a new other side, `side e`, in the
lake; at the tail of `e` a short edge cuts the corner, with the dart `across e` in the new lake
and `back e` in the third region at the corner.  A bridge whose class reaches the boundary is
truncated in this way, so that afterwards the gluing keeps the kinds across edges.

## Main definitions

* `PatternedComplex.IsTruncatable`: the sets of edges that may be truncated.
* `PatternedComplex.truncate`: the truncated complex, with `PatternedComplex.truncEquiv` numbering
  its darts.
* `PatternedComplex.truncateSeamed`: the same, with the new edges at the ends marked beside lakes,
  as they are when the truncated bridges come into the boundary by a cut.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex)

/-- The darts of a set of unmarked bridges closed under the flip, with no glued third region at
their tails. -/
structure IsTruncatable (E : Fin C.size → Bool) : Prop where
  /-- The set holds both sides of an edge. -/
  flip : ∀ d, E (C.flip d) = E d
  /-- The edges are unmarked. -/
  mark : ∀ d, E d = true → C.mark d = false
  /-- The edges lie between glued regions. -/
  kind : ∀ d, E d = true → C.kind d = .glued
  /-- The third region at a tail is not glued. -/
  third : ∀ d, E d = true → C.kind (C.rot (C.rot d)) ≠ .glued

/-- The darts after the edges in `E` are truncated. -/
inductive TruncDart (E : Fin C.size → Bool)
  /-- A dart of the old complex. -/
  | old (d : Fin C.size)
  /-- The other side, in the new lake, of a truncated dart. -/
  | side (e : {d // E d = true})
  /-- The short edge at the tail of a truncated dart, seen from the new lake. -/
  | across (e : {d // E d = true})
  /-- The short edge at the tail of a truncated dart, seen from the third region there. -/
  | back (e : {d // E d = true})
  deriving DecidableEq

variable {C} {E : Fin C.size → Bool}

/-- The truncated darts in their order. -/
abbrev truncList (E : Fin C.size → Bool) : List (Fin C.size) :=
  (List.finRange C.size).filter E

/-- The number of darts after truncation. -/
abbrev truncSize (E : Fin C.size → Bool) : ℕ :=
  C.size + (truncList E).length * 3

/-- The truncated darts are numbered by their places in the list. -/
def truncatedEquiv (E : Fin C.size → Bool) : Fin (truncList E).length ≃ {d // E d = true} :=
  (((List.nodup_finRange _).filter _).getEquiv _).trans
    (Equiv.subtypeEquivRight fun d => by simp [List.mem_filter])

/-- The darts after truncation as old darts and three for each truncated one. -/
def truncSumEquiv (E : Fin C.size → Bool) :
    C.TruncDart E ≃ Fin C.size ⊕ {d // E d = true} × Fin 3 where
  toFun
    | .old d => .inl d
    | .side e => .inr (e, 0)
    | .across e => .inr (e, 1)
    | .back e => .inr (e, 2)
  invFun
    | .inl d => .old d
    | .inr (e, ⟨0, _⟩) => .side e
    | .inr (e, ⟨1, _⟩) => .across e
    | .inr (e, ⟨2, _⟩) => .back e
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by
    rintro (d | ⟨e, j⟩)
    · rfl
    · fin_cases j <;> rfl

/-- The darts after truncation numbered: the old ones, then three for each truncated dart. -/
def truncEquiv (E : Fin C.size → Bool) : C.TruncDart E ≃ Fin (truncSize E) :=
  (truncSumEquiv E).trans ((sumCongr (Equiv.refl _)
    ((prodCongr (truncatedEquiv E).symm (Equiv.refl _)).trans finProdFinEquiv)).trans
      finSumFinEquiv)

/-- The next dart along the rim of a region after truncation. -/
def truncNext (hE : C.IsTruncatable E) : C.TruncDart E → C.TruncDart E
  | .old d => if h : E (C.rot (C.next d)) = true then .back ⟨_, h⟩ else .old (C.next d)
  | .side e => .across e
  | .across e => .side ⟨C.flip e.1, by rw [hE.flip, e.2]⟩
  | .back e => .old (C.rot (C.rot e.1))

/-- The same edge from the other end after truncation. -/
def truncFlip : C.TruncDart E → C.TruncDart E
  | .old d => if h : E d = true then .side ⟨d, h⟩ else .old (C.flip d)
  | .side e => .old e.1
  | .across e => .back e
  | .back e => .across e

/-- The gluing after truncation. -/
def truncGlue : C.TruncDart E → C.TruncDart E
  | .old d => .old (C.glue d)
  | u => u

/-- The kinds after truncation. -/
def truncKind : C.TruncDart E → RegionKind
  | .old d => C.kind d
  | .side _ => .lake
  | .across _ => .lake
  | .back e => C.kind (C.rot (C.rot e.1))

/-- The marks after truncation. -/
def truncMark : C.TruncDart E → Bool
  | .old d => C.mark d
  | _ => false

/-- The old dart at whose edge or tail a dart lies. -/
def truncOrigin : C.TruncDart E → Fin C.size
  | .old d => d
  | .side e => e.1
  | .across e => e.1
  | .back e => e.1

variable (hE : C.IsTruncatable E)
include hE

/-- The dart after a truncated one at its tail is not truncated. -/
theorem IsTruncatable.rot_false {d : Fin C.size} (h : E d = true) : E (C.rot d) ≠ true := by
  intro h'
  refine hE.third d h ?_
  have := hE.kind _ ((hE.flip (C.rot d)).trans h')
  rwa [← C.kind_next (C.flip (C.rot d)), C.flip_flip] at this

/-- The second dart after a truncated one at its tail is not truncated. -/
theorem IsTruncatable.rot_rot_false {d : Fin C.size} (h : E d = true) :
    E (C.rot (C.rot d)) ≠ true :=
  fun h' => hE.third d h (hE.kind _ h')

/-- Flipping twice does nothing. -/
theorem truncFlip_truncFlip (u : C.TruncDart E) : truncFlip (truncFlip u) = u := by
  rcases u with d | e | e | e
  · by_cases h : E d = true
    · simp [truncFlip, h]
    · simp [truncFlip, h, hE.flip, C.flip_flip]
  · simp [truncFlip, e.2]
  · rfl
  · rfl

omit hE in
/-- Gluing twice does nothing. -/
theorem truncGlue_truncGlue (u : C.TruncDart E) : truncGlue (truncGlue u) = u := by
  rcases u with d | e | e | e <;> simp [truncGlue, C.glue_glue]

/-- A region has one kind after truncation. -/
theorem truncKind_truncNext (u : C.TruncDart E) :
    truncKind (truncNext hE u) = truncKind u := by
  rcases u with d | e | e | e
  · by_cases h : E (C.rot (C.next d)) = true
    · simp only [truncNext, dif_pos h, truncKind, C.rot_rot_rot]
      exact C.kind_next d
    · simp only [truncNext, dif_neg h, truncKind]
      exact C.kind_next d
  · rfl
  · rfl
  · rfl

/-- The next dart along an old rim after a flip is the next dart at the tail. -/
theorem truncNext_truncFlip_old {d : Fin C.size} (h : E d ≠ true) :
    truncNext hE (truncFlip (.old d)) =
      if h' : E (C.rot (C.rot d)) = true then .back ⟨_, h'⟩ else .old (C.rot d) := by
  have e : C.next (C.flip d) = C.rot d := C.next_flip d
  simp only [truncFlip, dif_neg h, truncNext, e]

/-- Round a tail there are three darts. -/
theorem truncNext_truncFlip_iterate (u : C.TruncDart E) :
    truncNext hE (truncFlip (truncNext hE (truncFlip (truncNext hE (truncFlip u))))) = u := by
  have hold : ∀ e : {d // E d = true},
      truncNext hE (truncFlip (.old (C.rot (C.rot e.1)))) = .old e.1 := fun e => by
    rw [truncNext_truncFlip_old hE (hE.rot_rot_false e.2), C.rot_rot_rot,
      dif_neg (hE.rot_false e.2), C.rot_rot_rot]
  have hflip : ∀ e : {d // E d = true},
      truncNext hE (truncFlip (.side ⟨C.flip e.1, (hE.flip _).trans e.2⟩)) =
        .old (C.rot e.1) := fun e => by
    simp only [truncFlip, truncNext, C.next_flip]
    rw [dif_neg (hE.rot_rot_false e.2)]
  have hrot : ∀ e : {d // E d = true},
      truncNext hE (truncFlip (.old (C.rot e.1))) = .back e := fun e => by
    rw [truncNext_truncFlip_old hE (hE.rot_false e.2),
      dif_pos (show E (C.rot (C.rot (C.rot e.1))) = true by rw [C.rot_rot_rot]; exact e.2)]
    exact congrArg TruncDart.back (Subtype.ext (C.rot_rot_rot _))
  rcases u with d | e | e | e
  · by_cases h : E d = true
    · simp only [truncFlip, dif_pos h, truncNext]
      exact hold ⟨d, h⟩
    rw [truncNext_truncFlip_old hE h]
    by_cases h₂ : E (C.rot (C.rot d)) = true
    · rw [dif_pos h₂]
      exact (congrArg (fun u => truncNext hE (truncFlip u)) (show truncNext hE (truncFlip
        (.back ⟨_, h₂⟩)) = .side ⟨C.flip (C.rot (C.rot d)), (hE.flip _).trans h₂⟩ from rfl)).trans
          ((hflip ⟨_, h₂⟩).trans (by simp [C.rot_rot_rot]))
    rw [dif_neg h₂]
    by_cases h₁ : E (C.rot d) = true
    · simp only [truncFlip, dif_pos h₁, truncNext, C.rot_rot_rot]
    · rw [truncNext_truncFlip_old hE h₁, dif_neg (by rw [C.rot_rot_rot]; exact h),
        truncNext_truncFlip_old hE h₂, dif_neg (by rwa [C.rot_rot_rot]), C.rot_rot_rot]
  · obtain ⟨e', rfl⟩ : ∃ e' : {d // E d = true},
        ⟨C.flip e'.1, (hE.flip _).trans e'.2⟩ = e :=
      ⟨⟨C.flip e.1, (hE.flip _).trans e.2⟩, Subtype.ext (C.flip_flip _)⟩
    rw [hflip, hrot]
    rfl
  · exact (congrArg (truncNext hE) (congrArg truncFlip (hold e))).trans (by
      simp only [truncFlip, dif_pos e.2, truncNext])
  · simp only [truncFlip, truncNext]
    exact (congrArg (truncNext hE) (congrArg truncFlip (hflip e))).trans (hrot e)

/-- No dart is alone at its tail after truncation. -/
theorem truncNext_truncFlip_ne (u : C.TruncDart E) : truncNext hE (truncFlip u) ≠ u := by
  rcases u with d | e | e | e
  · by_cases h : E d = true
    · simp [truncFlip, h, truncNext]
    · rw [truncNext_truncFlip_old hE h]
      split_ifs
      · simp
      · simp [C.rot_ne]
  · simp only [truncFlip, truncNext]
    split_ifs <;> simp
  · simp [truncFlip, truncNext]
  · simp [truncFlip, truncNext]

omit hE in
/-- An edge has two ends after truncation. -/
theorem truncFlip_ne (u : C.TruncDart E) : truncFlip u ≠ u := by
  rcases u with d | e | e | e
  · by_cases h : E d = true
    · simp [truncFlip, h]
    · simp [truncFlip, h, C.flip_ne]
  all_goals simp [truncFlip]

/-- Exactly the darts of glued regions are moved by the gluing after truncation. -/
theorem truncGlue_ne_iff (u : C.TruncDart E) :
    truncGlue u ≠ u ↔ truncKind u = .glued := by
  rcases u with d | e | e | e
  · simpa [truncGlue, truncKind] using C.glue_ne_iff d
  · simp [truncGlue, truncKind]
  · simp [truncGlue, truncKind]
  · simpa [truncGlue, truncKind] using hE.third e.1 e.2

omit hE in
/-- The gluing keeps the kinds after truncation. -/
theorem truncKind_truncGlue (u : C.TruncDart E) : truncKind (truncGlue u) = truncKind u := by
  rcases u with d | e | e | e <;> simp [truncGlue, truncKind, C.kind_glue]

/-- Along a glued rim nothing changes. -/
theorem truncNext_old_of_glued {d : Fin C.size} (h : C.kind d = .glued) :
    truncNext hE (.old d) = .old (C.next d) := by
  refine dif_neg fun h' => hE.third _ h' ?_
  rw [C.rot_rot_rot]
  exact (C.kind_next d).trans h

/-- Iterating along a glued rim. -/
theorem truncNext_iterate_old_of_glued {d : Fin C.size} (h : C.kind d = .glued) (n : ℕ) :
    (truncNext hE)^[n] (.old d) = .old (C.next^[n] d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, truncNext_old_of_glued]
    rw [← h]
    exact C.kind_eq_of_sameRegion ⟨n, by rw [zpow_natCast, Perm.coe_pow]⟩

/-- The gluing reverses the glued rims after truncation. -/
theorem truncNext_truncGlue_truncNext (u : C.TruncDart E) (h : truncKind u = .glued) :
    truncNext hE (truncGlue (truncNext hE u)) = truncGlue u := by
  rcases u with d | e | e | e
  · simp only [truncKind] at h
    rw [truncNext_old_of_glued hE h]
    simp only [truncGlue]
    rw [truncNext_old_of_glued hE (by rw [C.kind_glue, next_apply, C.kind_next, h])]
    exact congrArg _ (by simpa using C.next_glue_next d h)
  · simp [truncKind] at h
  · simp [truncKind] at h
  · exact absurd h (hE.third e.1 e.2)

/-- A mark belongs to an edge after truncation. -/
theorem truncMark_truncFlip (u : C.TruncDart E) : truncMark (truncFlip u) = truncMark u := by
  rcases u with d | e | e | e
  · by_cases h : E d = true
    · simp [truncFlip, truncMark, h, hE.mark d h]
    · simp [truncFlip, truncMark, h, C.mark_flip]
  · simp [truncFlip, truncMark, hE.mark e.1 e.2]
  · rfl
  · rfl

/-- The turn at the tails after truncation. -/
def truncRot : Perm (C.TruncDart E) where
  toFun u := truncNext hE (truncFlip u)
  invFun u := truncNext hE (truncFlip (truncNext hE (truncFlip u)))
  left_inv := truncNext_truncFlip_iterate hE
  right_inv := truncNext_truncFlip_iterate hE

/-- The flip after truncation. -/
def truncFlipPerm : Perm (C.TruncDart E) :=
  ⟨truncFlip, truncFlip, truncFlip_truncFlip hE, truncFlip_truncFlip hE⟩

omit hE in
/-- The gluing after truncation as a permutation. -/
def truncGluePerm : Perm (C.TruncDart E) :=
  ⟨truncGlue, truncGlue, truncGlue_truncGlue, truncGlue_truncGlue⟩

/-- The complex with the edges in `E` truncated. -/
def truncate : PatternedComplex where
  size := truncSize E
  rot := (truncEquiv E).permCongr (truncRot hE)
  flip := (truncEquiv E).permCongr (truncFlipPerm hE)
  kind d := truncKind ((truncEquiv E).symm d)
  glue := (truncEquiv E).permCongr truncGluePerm
  mark d := truncMark ((truncEquiv E).symm d)
  rot_rot_rot d := by
    simp [Equiv.permCongr_apply, truncRot, truncNext_truncFlip_iterate hE]
  rot_ne d e := truncNext_truncFlip_ne hE ((truncEquiv E).symm d) <| by
    simpa [Equiv.permCongr_apply, truncRot] using congrArg (truncEquiv E).symm e
  flip_flip d := by
    simp [Equiv.permCongr_apply, truncFlipPerm, truncFlip_truncFlip hE]
  flip_ne d e := truncFlip_ne ((truncEquiv E).symm d) <| by
    simpa [Equiv.permCongr_apply, truncFlipPerm] using congrArg (truncEquiv E).symm e
  kind_next d := by
    simp [Equiv.permCongr_apply, truncRot, truncFlipPerm, truncFlip_truncFlip hE,
      truncKind_truncNext hE]
  glue_glue d := by
    simp [Equiv.permCongr_apply, truncGluePerm, truncGlue_truncGlue]
  glue_ne_iff d := by
    simp only [Equiv.permCongr_apply, truncGluePerm, Equiv.coe_fn_mk]
    rw [← truncGlue_ne_iff hE, ne_eq, ← Equiv.eq_symm_apply]
  kind_glue d := by
    simp [Equiv.permCongr_apply, truncGluePerm, truncKind_truncGlue]
  next_glue_next d h := by
    simp [Equiv.permCongr_apply, truncRot, truncFlipPerm, truncGluePerm, truncFlip_truncFlip hE,
      truncNext_truncGlue_truncNext hE _ h]
  glue_not_sameCycle d h hc := by
    obtain ⟨u, rfl⟩ := (truncEquiv E).surjective d
    simp only [symm_apply_apply] at h
    have step : ∀ n : ℕ, (⇑((truncEquiv E).permCongr (truncRot hE) *
        (truncEquiv E).permCongr (truncFlipPerm hE)))^[n] (truncEquiv E u) =
          truncEquiv E ((truncNext hE)^[n] u) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        simp [Equiv.permCongr_apply, truncRot, truncFlipPerm, truncFlip_truncFlip hE]
    obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
    rw [Perm.coe_pow, step] at hn
    simp only [Equiv.permCongr_apply, symm_apply_apply] at hn
    replace hn : (truncNext hE)^[n] u = truncGlue u := (truncEquiv E).injective hn
    rcases u with x | e | e | e
    · rw [truncNext_iterate_old_of_glued hE h] at hn
      refine C.glue_not_sameCycle x h ⟨n, ?_⟩
      rw [zpow_natCast, Perm.coe_pow]
      exact TruncDart.old.inj hn
    · simp [truncKind] at h
    · simp [truncKind] at h
    · exact absurd h (hE.third e.1 e.2)
  mark_flip d := by
    simp [Equiv.permCongr_apply, truncFlipPerm, truncMark_truncFlip hE]
  mark_glue d := by
    rcases h : (truncEquiv E).symm d with x | e | e | e <;>
      simp [Equiv.permCongr_apply, truncGluePerm, truncGlue, truncMark, h, C.mark_glue]
  kind_ne_cap_of_mark d hm := by
    rcases h : (truncEquiv E).symm d with x | e | e | e <;> simp [truncMark, h] at hm ⊢
    exact C.kind_ne_cap_of_mark _ hm

variable (u : C.TruncDart E)

/-- The next dart at a tail, in names. -/
theorem truncate_rot :
    (truncate hE).rot (truncEquiv E u) = truncEquiv E (truncNext hE (truncFlip u)) := by
  show truncEquiv E (truncNext hE (truncFlip ((truncEquiv E).symm (truncEquiv E u)))) = _
  rw [symm_apply_apply]

/-- The flip, in names. -/
theorem truncate_flip : (truncate hE).flip (truncEquiv E u) = truncEquiv E (truncFlip u) := by
  show truncEquiv E (truncFlip ((truncEquiv E).symm (truncEquiv E u))) = _
  rw [symm_apply_apply]

/-- The next dart along a rim, in names. -/
theorem truncate_next : (truncate hE).next (truncEquiv E u) = truncEquiv E (truncNext hE u) := by
  refine ((congrArg _ (truncate_flip hE u)).trans (truncate_rot hE _)).trans ?_
  rw [truncFlip_truncFlip hE]

/-- The gluing, in names. -/
theorem truncate_glue : (truncate hE).glue (truncEquiv E u) = truncEquiv E (truncGlue u) := by
  show truncEquiv E (truncGlue ((truncEquiv E).symm (truncEquiv E u))) = _
  rw [symm_apply_apply]

/-- The kinds, in names. -/
theorem truncate_kind : (truncate hE).kind (truncEquiv E u) = truncKind u :=
  congrArg truncKind ((truncEquiv E).symm_apply_apply u)

/-- The marks, in names. -/
theorem truncate_mark : (truncate hE).mark (truncEquiv E u) = truncMark u :=
  congrArg truncMark ((truncEquiv E).symm_apply_apply u)

/-- Truncation leaves every corner on a lake or a cap. -/
theorem IsVertexCapped.truncate (hC : C.IsVertexCapped) :
    (PatternedComplex.truncate hE).IsVertexCapped := by
  intro d
  obtain ⟨u, rfl⟩ := (truncEquiv E).surjective d
  simp only [truncate_rot, truncate_kind]
  rcases u with x | e | e | e
  · by_cases h : E x = true
    · exact Or.inr (Or.inl (by simp [truncFlip, h, truncNext, truncKind]))
    · rw [truncNext_truncFlip_old hE h]
      by_cases h₂ : E (C.rot (C.rot x)) = true
      · rw [dif_pos h₂]
        exact Or.inr (Or.inl (by simpa [truncKind] using hE.third _ h₂))
      rw [dif_neg h₂]
      by_cases h₁ : E (C.rot x) = true
      · exact Or.inr (Or.inr (by simp [truncFlip, h₁, truncNext, truncKind]))
      · rw [truncNext_truncFlip_old hE h₁,
          dif_neg (show ¬E (C.rot (C.rot (C.rot x))) = true by rwa [C.rot_rot_rot])]
        exact hC x
  · exact Or.inl (by simp [truncKind])
  · exact Or.inl (by simp [truncKind])
  · exact Or.inl (hE.third e.1 e.2)

/-- After truncation the gluing keeps the kinds across edges, when it keeps those that the edges
get by the truncation. -/
theorem truncate_kind_flip_glue
    (hC : ∀ d, C.kind d = .glued →
      (if E (C.glue d) = true then RegionKind.lake else C.kind (C.flip (C.glue d))) =
        if E d = true then RegionKind.lake else C.kind (C.flip d))
    {d : Fin (truncate hE).size} (h : (truncate hE).kind d = .glued) :
    (truncate hE).kind ((truncate hE).flip ((truncate hE).glue d)) =
      (truncate hE).kind ((truncate hE).flip d) := by
  obtain ⟨u, rfl⟩ := (truncEquiv E).surjective d
  rw [truncate_kind] at h
  simp only [truncate_glue, truncate_flip, truncate_kind]
  rcases u with x | e | e | e
  · have := hC x h
    simp only [truncGlue, truncFlip]
    split_ifs with h₁ h₂ h₂ <;> simp_all [truncKind]
  · simp [truncKind] at h
  · simp [truncKind] at h
  · exact absurd h (hE.third e.1 e.2)

/-- The marks after a truncation of bridges that a cut brought into the boundary: the new edges at
their ends part new lakes from old ones, so they are marked where the third region is a lake. -/
def truncSeamMark : C.TruncDart E → Bool
  | .old d => C.mark d
  | .side _ => false
  | .across e => decide (C.kind (C.rot (C.rot e.1)) = .lake)
  | .back e => decide (C.kind (C.rot (C.rot e.1)) = .lake)

/-- A seam belongs to an edge after truncation. -/
theorem truncSeamMark_truncFlip (u : C.TruncDart E) :
    truncSeamMark (truncFlip u) = truncSeamMark u := by
  rcases u with d | e | e | e
  · by_cases h : E d = true
    · simp [truncFlip, truncSeamMark, h, hE.mark d h]
    · simp [truncFlip, truncSeamMark, h, C.mark_flip]
  · simp [truncFlip, truncSeamMark, hE.mark e.1 e.2]
  · rfl
  · rfl

/-- The complex with the edges in `E` truncated and the new seams at their ends marked. -/
def truncateSeamed : PatternedComplex :=
  { truncate hE with
    mark := fun d => truncSeamMark ((truncEquiv E).symm d)
    mark_flip := fun d => by
      obtain ⟨v, rfl⟩ := (truncEquiv E).surjective d
      simp only [truncate_flip, symm_apply_apply, truncSeamMark_truncFlip hE]
    mark_glue := fun d => by
      obtain ⟨v, rfl⟩ := (truncEquiv E).surjective d
      simp only [truncate_glue, symm_apply_apply]
      rcases v with x | e | e | e <;> simp [truncGlue, truncSeamMark, C.mark_glue]
    kind_ne_cap_of_mark := fun d hm => by
      obtain ⟨v, rfl⟩ := (truncEquiv E).surjective d
      simp only [symm_apply_apply] at hm
      simp only [truncate_kind]
      rcases v with x | e | e | e <;> simp [truncKind, truncSeamMark] at hm ⊢
      · exact C.kind_ne_cap_of_mark _ hm
      · rw [hm]; exact RegionKind.noConfusion }

/-- The marks with seams, in names. -/
theorem truncateSeamed_mark :
    (truncateSeamed hE).mark (truncEquiv E u) = truncSeamMark u :=
  congrArg truncSeamMark ((truncEquiv E).symm_apply_apply u)

end NormalSurfaces.Knottedness.PatternedComplex
