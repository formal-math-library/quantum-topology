import Canon.Lemmas.Links3.Surface.FlagSurfacePart
import Canon.Published3.Surface.FlagSurfaceBoundary

/-!
# The boundary of a surface given by flags

* `Published3.FlagSurface.isConnected_iff`: connected surfaces.
* `Published3.FlagSurface.boundaryComponent_mk_eq_iff`: the flags of a boundary component.
* `Published3.FlagSurface.double_switch`: the switches of the double.
-/

namespace Published3.FlagSurface

open StateCircles NormalSurfaces.Knottedness

variable {Φ : Type*} {S : FlagSurface Φ}

/-- The flags of a component are those that the three involutions join. -/
theorem mem_component_iff_flagSetoid {x y : Φ} : y ∈ S.component x ↔
    _root_.FlagSurface.flagSetoid (S.switch 0) (S.switch 1) (S.switch 2) x y := by
  rw [mem_component_iff]
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨k, rfl⟩ := h
      fin_cases k
      exacts [_root_.FlagSurface.flagSetoid_apply₀ _ _ _ a,
        _root_.FlagSurface.flagSetoid_apply₁ _ _ _ a, _root_.FlagSurface.flagSetoid_apply₂ _ _ _ a]
    | refl a => exact Setoid.refl' _ a
    | symm a b _ ih => exact Setoid.symm' _ ih
    | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'
  · exact fun h => _root_.FlagSurface.flagSetoid_le
      (r := Relation.EqvGen.setoid fun a b => ∃ j, b = S.switch j a)
      (fun a => .rel _ _ ⟨0, rfl⟩) (fun a => .rel _ _ ⟨1, rfl⟩) (fun a => .rel _ _ ⟨2, rfl⟩) h

/-- A surface is connected when a component has all flags. -/
theorem isConnected_iff {x : Φ} : S.component x = Set.univ ↔
    _root_.FlagSurface.IsConnected (S.switch 0) (S.switch 1) (S.switch 2) := by
  constructor
  · intro h y z
    have := fun y => mem_component_iff_flagSetoid.1 (h.ge (Set.mem_univ y))
    exact Setoid.trans' _ (Setoid.symm' _ (this y)) (this z)
  · exact fun h => Set.eq_univ_of_forall fun y => mem_component_iff_flagSetoid.2 (h x y)

/-- The flags of a boundary component are the classes of `boundarySetoid`. -/
theorem boundaryComponent_mk_eq_iff {x y : S.boundary} :
    (Quot.mk _ x : S.BoundaryComponent) = Quot.mk _ y ↔
      boundarySetoid (S.switch 0) (S.switch 1) (S.switch 2) x y := by
  have h0 : ∀ a b, S.cellOf 0 a = S.cellOf 0 b ↔ circleSetoid (S.switch 1) (S.switch 2) a b :=
    fun a b => (S.cellEquiv (k := 0) (i := 1) (j := 2) (by decide) (by decide)
      (by decide)).apply_eq_iff_eq.symm.trans Quotient.eq
  refine Quot.eq.trans ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | rel a b h =>
      refine .rel _ _ ⟨a.2, b.2, ?_⟩
      rcases h with h | h
      · exact Or.inr ((h0 _ _).1 h)
      · rcases cellOf_one_eq_iff.1 h with h | h | h | h
        · exact Or.inr (h ▸ Setoid.refl' _ _)
        · exact Or.inl h
        · exact Or.inr (h ▸ circleSetoid_right _ _ _)
        · exact Or.inl (h.trans (congrArg _ a.2))
    | refl a => exact Setoid.refl' _ _
    | symm a b _ ih => exact Setoid.symm' _ ih
    | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'
  · have key : ∀ {a b : Φ}, boundarySetoid (S.switch 0) (S.switch 1) (S.switch 2) a b →
        a = b ∨ ∃ (ha : a ∈ S.boundary) (hb : b ∈ S.boundary),
          Relation.EqvGen (fun x y : S.boundary =>
            S.cellOf 0 x = S.cellOf 0 y ∨ S.cellOf 1 x = S.cellOf 1 y) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b h
      induction h with
      | rel a b h =>
        obtain ⟨ha, hb, rfl | h⟩ := h
        · exact Or.inr ⟨ha, hb, .rel _ _ (Or.inr (cellOf_switch (by decide) _).symm)⟩
        · exact Or.inr ⟨ha, hb, .rel _ _ (Or.inl ((h0 _ _).2 h))⟩
      | refl a => exact Or.inl rfl
      | symm a b _ ih =>
        rcases ih with rfl | ⟨ha, hb, h⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hb, ha, .symm _ _ h⟩
      | trans a b c _ _ ih ih' =>
        rcases ih with rfl | ⟨ha, hb, h⟩
        · exact ih'
        · rcases ih' with rfl | ⟨_, hc, h'⟩
          · exact Or.inr ⟨ha, hb, h⟩
          · exact Or.inr ⟨ha, hc, .trans _ _ _ h h'⟩
    rcases key h with h | ⟨_, _, h⟩
    · exact Subtype.ext h ▸ .refl _
    · exact h

/-- The switches of the double. -/
theorem double_switch [DecidableEq Φ] (S : FlagSurface Φ) :
    S.double.switch 0 = doublePerm (S.switch 0) ∧ S.double.switch 1 = doublePerm (S.switch 1) ∧
      S.double.switch 2 = doubleSwap (S.switch 2) (S.switch_switch 2) := by
  refine ⟨Equiv.ext fun x => ?_, Equiv.ext fun x => ?_, Equiv.ext fun x => ?_⟩
  · exact Prod.ext rfl (if_neg (S.switch_zero_ne x.1))
  · exact Prod.ext rfl (if_neg (S.switch_one_ne x.1))
  · rw [doubleSwap_apply]
    by_cases h : S.switch 2 x.1 = x.1
    · rw [if_pos h]
      exact Prod.ext h (if_pos h)
    · rw [if_neg h]
      exact Prod.ext rfl (if_neg h)

/-- The double has twice the Euler characteristic. -/
theorem eulerChar_double [Finite Φ] (S : FlagSurface Φ) : S.double.eulerChar = 2 * S.eulerChar := by
  classical
  obtain ⟨h0, h1, h2⟩ := S.double_switch
  rw [eulerChar_eq, eulerChar_eq, h0, h1, h2]
  exact S.isBorderedSurface.eulerChar_double

end Published3.FlagSurface
