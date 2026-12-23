/-
Surfaces with boundary made of polygons, given by the sides of the polygons.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# Surfaces given by the sides of their polygons

Oriented polygons are given by their sides and by the next side of a side. The sides are glued in
pairs, with reversed direction; a side that is glued to none is in the boundary. The flags of the
surface are the ends of the sides.

## Main definitions

* `Links5.endChange`, `Links5.cornerChange`, `Links5.mateChange`: the changes of the end, the side
  and the polygon of a flag.

## Main results

* `Links5.isBorderedSurface_darts`: they give a surface with boundary.
* `Links5.numCircles_end_corner`, `Links5.numCircles_end_mate`: its polygons and edges.
-/

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

namespace Links5

variable {D : Type*} (next mate : Perm D)

/-- The change of the end of a side. -/
def endChange (D : Type*) : Perm (D × Bool) :=
  (Equiv.refl D).prodCongr (Bool.involutive_not.toPerm _)

/-- The change of the side at a corner of a polygon. -/
def cornerChange : Perm (D × Bool) :=
  Function.Involutive.toPerm
    (fun | (d, true) => (next d, false) | (d, false) => (next.symm d, true)) fun φ => by
      obtain ⟨d, _ | _⟩ := φ <;> simp

/-- The change of the polygon at a side, which keeps the flags of sides in the boundary. -/
def mateChange [DecidableEq D] (hm : ∀ d, mate (mate d) = d) : Perm (D × Bool) :=
  Function.Involutive.toPerm (fun φ => (mate φ.1, if mate φ.1 = φ.1 then φ.2 else !φ.2))
    fun φ => by
      by_cases h : mate φ.1 = φ.1
      · simp [h]
      · simp [hm, h, Ne.symm h]

/-- The other end of a side. -/
@[simp]
theorem endChange_apply (φ : D × Bool) : endChange D φ = (φ.1, !φ.2) := rfl

/-- The corner after a side. -/
@[simp]
theorem cornerChange_true (d : D) : cornerChange next (d, true) = (next d, false) := rfl

/-- The corner before a side. -/
@[simp]
theorem cornerChange_false (d : D) : cornerChange next (d, false) = (next.symm d, true) := rfl

variable {next mate} [DecidableEq D] (hm : ∀ d, mate (mate d) = d)

/-- The flag of the glued side. -/
theorem mateChange_apply (φ : D × Bool) :
    mateChange mate hm φ = (mate φ.1, if mate φ.1 = φ.1 then φ.2 else !φ.2) := rfl

/-- The flags kept by the change of the polygon are those of sides in the boundary. -/
theorem mateChange_eq_self_iff {φ : D × Bool} : mateChange mate hm φ = φ ↔ mate φ.1 = φ.1 := by
  rw [mateChange_apply]
  exact ⟨congrArg Prod.fst, fun h => Prod.ext h (if_pos h)⟩

/-- The changes of the flags make a surface with boundary. -/
theorem isBorderedSurface_darts :
    IsBorderedSurface (endChange D) (cornerChange next) (mateChange mate hm) where
  invol₀ φ := by simp
  invol₁ φ := by obtain ⟨d, _ | _⟩ := φ <;> simp
  invol₂ φ := (mateChange mate hm).symm_apply_apply φ
  ne₀ φ e := by simpa using congrArg Prod.snd e
  ne₁ φ e := by obtain ⟨d, _ | _⟩ := φ <;> exact Bool.noConfusion (congrArg Prod.snd e)
  comm φ := by
    simp only [mateChange_apply, endChange_apply]
    split_ifs <;> rfl
  ne₀₂ φ e := by
    rw [mateChange_apply, endChange_apply] at e
    have h := congrArg Prod.fst e
    have h' := congrArg Prod.snd e
    dsimp only at h h'
    rw [if_pos h.symm] at h'
    simp at h'

omit [DecidableEq D] in
/-- Flags joined by changing the end and by steps of the sides are joined when the sides are. -/
theorem numCircles_endChange [Finite D] {s : Perm (D × Bool)} {f : Perm D}
    (h : ∀ φ, f.SameCycle φ.1 (s φ).1) (h' : ∀ d, ∃ b, (s (d, b)).1 = f d) :
    numCircles (endChange D) s = Nat.card (Quotient (Perm.SameCycle.setoid f)) := by
  have hend : ∀ d b b', circleSetoid (endChange D) s (d, b) (d, b') := fun d b b' => by
    by_cases hb : b' = b
    · rw [hb]
    · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
      exact circleSetoid_left (endChange D) s (d, b)
  have hle : Perm.SameCycle.setoid f ≤
      (circleSetoid (endChange D) s).comap fun d => (d, false) := by
    refine Perm.sameCycle_setoid_le_of_step f _ fun d => ?_
    obtain ⟨b, hb⟩ := h' d
    have e := circleSetoid_right (endChange D) s (d, b)
    rw [← Prod.mk.eta (p := s (d, b)), hb] at e
    exact Setoid.trans' (circleSetoid (endChange D) s) (hend d false b)
      (Setoid.trans' _ e (hend _ _ _))
  refine Nat.card_congr
    { toFun := Quotient.map Prod.fst
        (circleSetoid_le (r := (Perm.SameCycle.setoid f).comap Prod.fst) (fun φ => .refl _ _) h)
      invFun := Quotient.map (fun d => (d, false)) hle
      left_inv := fun q => ?_
      right_inv := fun q => ?_ }
  · induction q using Quotient.inductionOn with | _ φ => exact Quotient.sound (hend φ.1 false φ.2)
  · induction q using Quotient.inductionOn with | _ d => rfl

omit [DecidableEq D] in
/-- The polygons are the cycles of the next side. -/
theorem numCircles_end_corner [Finite D] : numCircles (endChange D) (cornerChange next) =
    Nat.card (Quotient (Perm.SameCycle.setoid next)) := by
  refine numCircles_endChange (fun φ => ?_) fun d => ⟨true, rfl⟩
  obtain ⟨d, _ | _⟩ := φ
  · exact Perm.SameCycle.symm ⟨1, by simp⟩
  · exact ⟨1, by simp⟩

/-- The edges are the cycles of the glued side. -/
theorem numCircles_end_mate [Finite D] : numCircles (endChange D) (mateChange mate hm) =
    Nat.card (Quotient (Perm.SameCycle.setoid mate)) :=
  numCircles_endChange (fun φ => ⟨1, by simp [mateChange_apply]⟩) fun d => ⟨true, rfl⟩

end Links5
