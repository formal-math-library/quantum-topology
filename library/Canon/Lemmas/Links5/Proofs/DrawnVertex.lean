/-
The vertices of the boundary with a curve drawn on it.
-/
import Canon.Lemmas.Links5.Proofs.DrawnBoundary
import Canon.Lemmas.Links5.Proofs.FlagSphere

/-!
# The vertices of the boundary with a curve drawn on it

The vertices of the boundary of a complex with the arcs of a surface drawn on it are the vertices of
the complex and the points of the surface. A flag is at the vertex of the place where its side
begins, and places are at one vertex when they follow each other around it.

## Main definitions

* `Links5.vertexPlace`: the place at which the corner of a flag lies.

## Main results

* `Links5.sharesVertex_iff`: the flags at one vertex.
* `Links5.turnPlace_corner`, `Links5.turnPlace_point`: the places at one vertex.
-/

open Equiv StateCircles FlagSurface
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} {P : C.Pattern}

/-- A place is a corner or a point of the surface. -/
theorem corner_or_point (x : Place P.count) :
    (∃ d, x = ⟨d, 0⟩) ∨ ∃ p : Point P.count, x = p.place := by
  by_cases hx : x.2.1 = 0
  · exact .inl ⟨x.1, Place.ext_val rfl hx⟩
  · exact .inr ⟨⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩,
      Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hx).symm⟩

/-- A segment ends where the next place begins. -/
theorem tailPlace_cutNext_seg (x : Place P.count) :
    tailPlace (P.cutNext (.seg x)) = succPlace P.count x := by
  rw [cutNext, succPlace]
  split_ifs <;> rfl

/-- The place at which the corner of a flag lies. -/
def vertexPlace (φ : LakeSide P × Bool) : Place P.count :=
  tailPlace (if φ.2 then nextLake φ.1 else φ.1).1

variable (P) in
/-- The next place around a vertex. -/
noncomputable def turnPlace : Perm (Place P.count) := P.succPerm * P.mateGap

/-- Around a vertex of the complex the places follow as the darts do. -/
theorem turnPlace_corner (d : Fin C.size) : turnPlace P ⟨d, 0⟩ = ⟨C.turn d, 0⟩ := by
  show succPlace P.count (P.mateGap ⟨d, 0⟩) = _
  rw [succPlace, dif_neg (by simp [val_mateGap, P.count_boundaryMate])]
  rfl

/-- Around a point of the surface there are two places. -/
theorem turnPlace_point {p : Point P.count} (h : C.kind p.1 ≠ .glued) :
    turnPlace P p.place = (P.matePoint p).place := by
  show succPlace P.count (P.mateGap p.place) = _
  rw [P.mateGap_place h, succPlace, dif_pos (show (P.gapBefore (P.matePoint p)).2.1 <
    P.count (P.gapBefore (P.matePoint p)).1 from (P.matePoint p).2.2)]
  rfl

/-- The places at a vertex of the complex. -/
theorem sameCycle_turnPlace_corner {d : Fin C.size} {y : Place P.count} :
    (turnPlace P).SameCycle ⟨d, 0⟩ y ↔ ∃ e, C.turn.SameCycle d e ∧ y = ⟨e, 0⟩ := by
  have key : ∀ n : ℕ, (turnPlace P ^ n) ⟨d, 0⟩ = ⟨(C.turn ^ n) d, 0⟩ := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, ih, turnPlace_corner, pow_succ', Perm.mul_apply]
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨_, ⟨n, rfl⟩, key n⟩
  · rintro ⟨e, h, rfl⟩
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    exact ⟨n, key n⟩

/-- The places at a point of the surface. -/
theorem sameCycle_turnPlace_point {p : Point P.count} (h : C.kind p.1 ≠ .glued)
    {y : Place P.count} :
    (turnPlace P).SameCycle p.place y ↔ y = p.place ∨ y = (P.matePoint p).place := by
  have h' : C.kind (P.matePoint p).1 ≠ .glued := by
    rw [fst_matePoint]
    exact kind_boundaryMate_ne h
  constructor
  · intro h''
    obtain ⟨n, rfl⟩ := h''.exists_nat_pow_eq
    clear h''
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with e | e <;> rw [e]
      · exact .inr (turnPlace_point h)
      · exact .inl ((turnPlace_point h').trans (by rw [matePoint_matePoint]))
  · rintro (rfl | rfl)
    exacts [.refl _ _, ⟨1, turnPlace_point h⟩]

variable (hsep : C.HasSeparateCaps)

/-- The flags of a corner of a piece lie at one place. -/
theorem vertexPlace_cornerChange (φ : LakeSide P × Bool) :
    vertexPlace (cornerChange nextLake φ) = vertexPlace φ := by
  obtain ⟨u, _ | _⟩ := φ
  · exact congrArg (fun v : LakeSide P => tailPlace v.1) (nextLake.apply_symm_apply u)
  · rfl

/-- The flag across a side. -/
theorem mateChange_mateLake (φ : LakeSide P × Bool) :
    mateChange _ (mateLake_mateLake hsep) φ = (mateLake hsep φ.1, !φ.2) := by
  rw [mateChange_apply, if_neg (mateLake_ne hsep φ.1)]

/-- The flag across a side, as a change of the drawn surface. -/
theorem drawnChanges_two (φ : LakeSide P × Bool) :
    drawnChanges hsep 2 φ = (mateLake hsep φ.1, !φ.2) := mateChange_mateLake hsep φ

/-- The flag across a side is at the same place or at one beside it. -/
theorem vertexPlace_mateChange (u : LakeSide P) :
    vertexPlace (mateChange _ (mateLake_mateLake hsep) (u, false)) = vertexPlace (u, false) ∨
      vertexPlace (mateChange _ (mateLake_mateLake hsep) (u, false)) =
        turnPlace P (vertexPlace (u, false)) := by
  rw [mateChange_mateLake]
  show tailPlace (nextLake (mateLake hsep u)).1 = tailPlace u.1 ∨ _
  rw [val_nextLake, val_mateLake]
  obtain ⟨x | p | p, hu⟩ := u
  · right
    show tailPlace (nextLake (mateLake hsep _)).1 = _
    rw [val_nextLake, val_mateLake]
    exact tailPlace_cutNext_seg _
  · exact .inl (congrArg Point.place (P.arc_arc p))
  · exact hu.elim

/-- The flags at one vertex. -/
theorem sharesVertex_iff {φ ψ : LakeSide P × Bool} :
    SharesCells (drawnChanges hsep) (sidePoint 0 0).1 φ ψ ↔
      (turnPlace P).SameCycle (vertexPlace φ) (vertexPlace ψ) := by
  rw [drawnChanges, sharesCells_vertex_iff]
  show circleSetoid _ _ φ ψ ↔ _
  set r := circleSetoid (cornerChange nextLake) (mateChange _ (mateLake_mateLake (P := P) hsep))
  have hmate : ∀ u, (turnPlace P).SameCycle (vertexPlace (u, false))
      (vertexPlace (mateChange _ (mateLake_mateLake hsep) (u, false))) := fun u => by
    rcases vertexPlace_mateChange hsep u with e | e <;> rw [e]
    exact ⟨1, by simp⟩
  constructor
  · refine fun h => (circleSetoid_le (r := (Perm.SameCycle.setoid (turnPlace P)).comap vertexPlace)
      (fun φ => ?_) (fun φ => ?_)) h
    · rw [Setoid.comap_rel, vertexPlace_cornerChange]
    · obtain ⟨u, _ | _⟩ := φ
      · exact hmate u
      · have := (hmate (mateLake hsep u)).symm
        rw [mateChange_mateLake] at this
        rw [Setoid.comap_rel, mateChange_mateLake]
        show (turnPlace P).SameCycle _ _
        simpa only [mateLake_mateLake, Bool.not_false, Bool.not_true] using this
  · have hseg : ∀ φ : LakeSide P × Bool, ∃ h : InLake P (.seg (vertexPlace φ)),
        r φ (⟨.seg (vertexPlace φ), h⟩, false) := by
      suffices H : ∀ u : LakeSide P, ∃ h : InLake P (.seg (vertexPlace (u, false))),
          r (u, false) (⟨.seg (vertexPlace (u, false)), h⟩, false) by
        rintro ⟨u, _ | _⟩
        · exact H u
        · obtain ⟨h, h'⟩ := H (nextLake u)
          exact ⟨h, Setoid.trans' _ (circleSetoid_left _ _ _) h'⟩
      rintro ⟨x | p | p, hu⟩
      · exact ⟨hu, Setoid.refl' _ _⟩
      · refine ⟨hu, Setoid.trans' _ (circleSetoid_right _ _ _)
          (Setoid.trans' _ (circleSetoid_left _ _ _) ?_)⟩
        rw [mateChange_mateLake]
        have e : nextLake (mateLake hsep ⟨.along p, hu⟩) =
            ⟨.seg p.place, show InLake P (.seg p.place) from hu⟩ := Subtype.ext <| by
          rw [val_nextLake, val_mateLake]
          exact congrArg (fun q : Point P.count => CutDart.seg q.place) (P.arc_arc p)
        show r (nextLake (mateLake hsep ⟨.along p, hu⟩), false) _
        rw [e]
        exact Setoid.refl' _ _
      · exact hu.elim
    have hturn : ∀ (x : Place P.count) (hx : InLake P (.seg x)),
        ∃ h : InLake P (.seg (turnPlace P x)),
          r (⟨.seg x, hx⟩, false) (⟨.seg (turnPlace P x), h⟩, false) := fun x hx => by
      have e : vertexPlace (mateChange _ (mateLake_mateLake hsep) (⟨.seg x, hx⟩, false)) =
          turnPlace P x := by
        rw [mateChange_mateLake]
        show tailPlace (nextLake (mateLake hsep _)).1 = _
        rw [val_nextLake, val_mateLake]
        exact tailPlace_cutNext_seg _
      obtain ⟨h, h'⟩ := hseg (mateChange _ (mateLake_mateLake hsep) (⟨.seg x, hx⟩, false))
      simp only [e] at h h'
      exact ⟨h, Setoid.trans' _ (circleSetoid_right _ _ _) h'⟩
    intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    obtain ⟨h₁, h₂⟩ := hseg φ
    obtain ⟨h₃, h₄⟩ := hseg ψ
    refine Setoid.trans' _ h₂ (Setoid.trans' _ ?_ (Setoid.symm' _ h₄))
    clear h₂ h₄ h
    have key : ∀ n : ℕ, ∃ h : InLake P (.seg ((turnPlace P ^ n) (vertexPlace φ))),
        r (⟨_, h₁⟩, false) (⟨_, h⟩, false) := fun n => by
      induction n with
      | zero => exact ⟨h₁, Setoid.refl' _ _⟩
      | succ n ih =>
        obtain ⟨h, h'⟩ := ih
        rw [pow_succ']
        obtain ⟨k, k'⟩ := hturn _ h
        exact ⟨k, Setoid.trans' _ h' k'⟩
    obtain ⟨h, h'⟩ := key n
    simp only [hn] at h'
    exact h'

end Links5
