/-
The spheres of the cells of a patterned complex as a surface given by flags.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complex
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent

/-!
# The spheres of the cells

A flag of the spheres of the cells is a dart with one of its ends.  The points are the corners of
the cells, the sides their edges and the polygons their regions, so `PatternedComplex.IsSpherical`
says that this surface consists of spheres, and an integral cochain summing to zero round every
region is the change of a function of the corners.

## Main definitions and results

* `PatternedComplex.cellEnd`, `PatternedComplex.cellCorner`, `PatternedComplex.cellMate`.
* `PatternedComplex.IsSpherical.exists_cornerPotential`: closed cochains are exact.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

/-- Maps in both directions that keep two equivalences and invert each other up to them match the
classes. -/
theorem card_quotient_eq_of_maps {X Y : Type*} {s : Setoid X} {t : Setoid Y} (f : X → Y)
    (g : Y → X) (hf : ∀ x y, s x y → t (f x) (f y)) (hg : ∀ x y, t x y → s (g x) (g y))
    (hfg : ∀ y, t (f (g y)) y) (hgf : ∀ x, s (g (f x)) x) :
    Nat.card (Quotient s) = Nat.card (Quotient t) :=
  Nat.card_congr
    { toFun := Quotient.map f hf
      invFun := Quotient.map g hg
      left_inv := fun q => Quotient.inductionOn q fun x => Quotient.sound (hgf x)
      right_inv := fun q => Quotient.inductionOn q fun y => Quotient.sound (hfg y) }

variable (C : PatternedComplex)

/-- The other end of a dart. -/
def cellEnd : Perm (Fin C.size × Bool) :=
  (Equiv.refl _).prodCongr (Bool.involutive_not.toPerm _)

/-- Turning at a corner within a region. -/
def cellCorner : Perm (Fin C.size × Bool) :=
  let g : Fin C.size × Bool → Fin C.size × Bool
    | (d, true) => (C.next d, false)
    | (d, false) => (C.next.symm d, true)
  have hg : Function.Involutive g := fun φ => by
    obtain ⟨d, _ | _⟩ := φ <;> simp [g, -next_apply]
  hg.toPerm g

/-- The flipped dart seen from the same end. -/
def cellMate : Perm (Fin C.size × Bool) :=
  C.flip.prodCongr (Bool.involutive_not.toPerm _)

/-- The corner of a flag, as a dart starting there. -/
def cellTail (φ : Fin C.size × Bool) : Fin C.size :=
  if φ.2 then C.next φ.1 else φ.1

variable {C}

/-- The other end of the same side. -/
@[simp]
theorem cellEnd_apply (φ : Fin C.size × Bool) : C.cellEnd φ = (φ.1, !φ.2) :=
  rfl

/-- The flipped dart, its ends exchanged. -/
@[simp]
theorem cellMate_apply (φ : Fin C.size × Bool) : C.cellMate φ = (C.flip φ.1, !φ.2) :=
  rfl

/-- The corner after the head of a dart. -/
@[simp]
theorem cellCorner_true (d : Fin C.size) : C.cellCorner (d, true) = (C.next d, false) :=
  rfl

/-- The corner before the tail of a dart. -/
@[simp]
theorem cellCorner_false (d : Fin C.size) : C.cellCorner (d, false) = (C.next.symm d, true) :=
  rfl

variable (C)

/-- The spheres of the cells are a closed surface. -/
theorem isFlagSurface_cell : IsFlagSurface C.cellEnd C.cellCorner C.cellMate where
  invol₀ φ := by simp
  invol₁ φ := by obtain ⟨d, _ | _⟩ := φ <;> simp [-next_apply]
  invol₂ φ := by simp [C.flip_flip]
  ne₀ φ e := absurd (congrArg Prod.snd e) (by simp)
  ne₁ φ e := by obtain ⟨d, _ | _⟩ := φ <;> exact Bool.noConfusion (congrArg Prod.snd e)
  ne₂ φ e := C.flip_ne _ (congrArg Prod.fst e)
  comm φ := by simp
  ne₀₂ φ e := C.flip_ne _ (congrArg Prod.fst e).symm

/-- The points are the corners. -/
theorem numCircles_corner : numCircles C.cellCorner C.cellMate =
    Nat.card (Quotient (Perm.SameCycle.setoid C.rot)) := by
  have hstep : ∀ φ, C.rot.SameCycle (C.cellTail φ) (C.cellTail (C.cellMate φ)) := fun φ => by
    obtain ⟨d, _ | _⟩ := φ <;> simp only [cellMate_apply, cellTail, next_apply]
    · exact ⟨1, by simp [C.flip_flip]⟩
    · exact ⟨-1, by simp⟩
  refine card_quotient_eq_of_maps C.cellTail (fun d => (d, false)) ?_ ?_
    (fun d => Setoid.refl' (Perm.SameCycle.setoid C.rot) d) ?_
  · intro φ ψ h
    refine circleSetoid_le (r := (Perm.SameCycle.setoid C.rot).comap C.cellTail) (fun φ => ?_)
      hstep h
    obtain ⟨d, _ | _⟩ := φ <;> simp [cellTail, Setoid.comap_rel, -next_apply]
  · intro x y h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    induction k with
    | zero => exact Setoid.refl' _ _
    | succ k ih =>
      refine Setoid.trans' _ (ih ⟨k, by simp⟩) ?_
      rw [pow_succ', Perm.mul_apply]
      generalize (C.rot ^ k) x = d
      refine Setoid.trans' (circleSetoid C.cellCorner C.cellMate)
        (circleSetoid_right _ _ (d, false)) ?_
      have : (C.rot d, false) = C.cellCorner (C.cellMate (d, false)) := by
        simp [C.flip_flip]
      rw [this]
      exact circleSetoid_left _ _ _
  · rintro ⟨d, _ | _⟩
    · exact Setoid.refl' _ _
    · exact Setoid.symm' (circleSetoid C.cellCorner C.cellMate)
        (circleSetoid_left C.cellCorner C.cellMate (d, true))

/-- The sides are the edges. -/
theorem numCircles_edge : numCircles C.cellEnd C.cellMate = numCircles C.flip C.flip := by
  refine card_quotient_eq_of_maps Prod.fst (fun d => (d, false)) ?_ ?_
    (fun d => Setoid.refl' (circleSetoid C.flip C.flip) d) ?_
  · intro φ ψ h
    refine circleSetoid_le (r := (circleSetoid C.flip C.flip).comap Prod.fst) (fun φ => ?_)
      (fun φ => ?_) h
    · exact Setoid.refl' (circleSetoid C.flip C.flip) φ.1
    · exact circleSetoid_left C.flip C.flip φ.1
  · intro x y h
    refine circleSetoid_le (r := (circleSetoid C.cellEnd C.cellMate).comap fun d => (d, false))
      (fun d => ?_) (fun d => ?_) h <;>
    · exact Setoid.trans' (circleSetoid C.cellEnd C.cellMate) (circleSetoid_left _ _ (d, false))
        (circleSetoid_right _ _ (d, true))
  · rintro ⟨d, _ | _⟩
    · exact Setoid.refl' _ _
    · exact circleSetoid_left C.cellEnd C.cellMate (d, false)

/-- The polygons are the regions. -/
theorem numCircles_region : numCircles C.cellEnd C.cellCorner =
    Nat.card (Quotient (Perm.SameCycle.setoid C.next)) := by
  refine card_quotient_eq_of_maps Prod.fst (fun d => (d, false)) ?_ ?_
    (fun d => Setoid.refl' (Perm.SameCycle.setoid C.next) d) ?_
  · intro φ ψ h
    refine circleSetoid_le (r := (Perm.SameCycle.setoid C.next).comap Prod.fst) (fun φ => ?_)
      (fun φ => ?_) h
    · exact Setoid.refl' (Perm.SameCycle.setoid C.next) φ.1
    obtain ⟨d, _ | _⟩ := φ
    · exact ⟨-1, by simp [-next_apply]⟩
    · exact ⟨1, by simp [-next_apply]⟩
  · intro x y h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    induction k with
    | zero => exact Setoid.refl' _ _
    | succ k ih =>
      refine Setoid.trans' _ (ih ⟨k, by simp⟩) ?_
      rw [pow_succ', Perm.mul_apply]
      generalize (C.next ^ k) x = d
      exact Setoid.trans' (circleSetoid C.cellEnd C.cellCorner)
        (circleSetoid_left _ _ (d, false)) (circleSetoid_right _ _ (d, true))
  · rintro ⟨d, _ | _⟩
    · exact Setoid.refl' _ _
    · exact circleSetoid_left C.cellEnd C.cellCorner (d, false)

/-- The components are the cells. -/
theorem card_flagSetoid_cell :
    Nat.card (Quotient (flagSetoid C.cellEnd C.cellCorner C.cellMate)) =
      numCircles C.rot C.flip := by
  set F := flagSetoid C.cellEnd C.cellCorner C.cellMate
  have hend : ∀ d, F (d, false) (d, true) := fun d => flagSetoid_apply₀ _ _ _ (d, false)
  have hflip : ∀ d, F (d, false) (C.flip d, false) := fun d =>
    Setoid.trans' F (hend d) (flagSetoid_apply₂ _ _ _ (d, true))
  refine card_quotient_eq_of_maps Prod.fst (fun d => (d, false)) ?_ ?_
    (fun d => Setoid.refl' (circleSetoid C.rot C.flip) d) ?_
  · refine fun φ ψ h => flagSetoid_le (r := (circleSetoid C.rot C.flip).comap Prod.fst)
      (fun φ => Setoid.refl' (circleSetoid C.rot C.flip) φ.1) (fun φ => ?_)
      (fun φ => circleSetoid_right C.rot C.flip φ.1) h
    obtain ⟨d, _ | _⟩ := φ <;> simp only [Setoid.comap_rel, cellCorner_true, cellCorner_false]
    · refine Setoid.symm' _ (Setoid.trans' _ (circleSetoid_right C.rot C.flip _) ?_)
      have h := circleSetoid_left C.rot C.flip (C.flip (C.next.symm d))
      rwa [← next_apply, apply_symm_apply] at h
    · exact Setoid.trans' _ (circleSetoid_right C.rot C.flip d)
        (circleSetoid_left C.rot C.flip (C.flip d))
  · intro x y h
    refine circleSetoid_le (r := F.comap fun d => (d, false)) (fun d => ?_) hflip h
    have h1 : F (C.flip d, true) (C.rot d, false) := by
      have := flagSetoid_apply₁ C.cellEnd C.cellCorner C.cellMate (C.flip d, true)
      simpa [C.flip_flip] using this
    exact Setoid.trans' F (hflip d) (Setoid.trans' F (hend _) h1)
  · rintro ⟨d, _ | _⟩
    · exact Setoid.refl' _ _
    · exact hend d

variable {C}

/-- Spherical cells make a spherical surface. -/
theorem IsSpherical.cellSurface (h : C.IsSpherical) :
    FlagMove.IsSpherical C.cellEnd C.cellCorner C.cellMate := by
  unfold IsSpherical at h
  simp only [FlagMove.IsSpherical, FlagMove.defect, card_flagSetoid_cell, eulerChar,
    numCircles_corner, numCircles_edge, numCircles_region]
  omega

/-- **A function of the corners with given changes.** Integral changes along the darts that are
opposite on flipped darts and sum to zero round every region are the changes of a function of the
corners. -/
theorem IsSpherical.exists_cornerPotential (h : C.IsSpherical) {w : Fin C.size → ℤ}
    (hflip : ∀ d, w (C.flip d) = -w d)
    (hrim : ∃ g : Fin C.size → ℤ, ∀ d, g (C.next d) = g d + w d) :
    ∃ f : Fin C.size → ℤ, (∀ d, f (C.rot d) = f d) ∧ ∀ d, f (C.next d) = f d + w d := by
  classical
  let c : Fin C.size × Bool → ℤ := fun φ => if φ.2 then -w φ.1 else w φ.1
  have hc : IsCochain C.cellEnd C.cellMate c :=
    ⟨fun φ => by obtain ⟨d, _ | _⟩ := φ <;> simp [c],
      fun φ => by obtain ⟨d, _ | _⟩ := φ <;> simp [c, hflip]⟩
  obtain ⟨g, hg⟩ := hrim
  have hcl : FlagSurface.IsClosed C.cellEnd C.cellCorner c := by
    refine isClosed_of_exists (P := fun φ => g (C.cellTail φ)) (fun φ => ?_) fun φ => ?_ <;>
      obtain ⟨d, _ | _⟩ := φ <;> simp [cellTail, c, hg, -next_apply]
  obtain ⟨P, hP₁, hP₂, hP₀⟩ :=
    h.cellSurface.exists_potential_int C.isFlagSurface_cell hc hcl
  refine ⟨fun d => P (d, false), fun d => ?_, fun d => ?_⟩
  · have h1 := hP₂ (d, false)
    have h2 := hP₁ (C.flip d, true)
    simp only [cellMate_apply, cellCorner_true, next_apply, C.flip_flip, Bool.not_false] at h1 h2
    exact h2.trans h1
  · have h1 := hP₀ (d, false)
    have h2 := hP₁ (d, true)
    simp only [cellEnd_apply, cellCorner_true, c, Bool.false_eq_true, if_false,
      Bool.not_false] at h1 h2
    show P (C.next d, false) = _
    rw [h2]
    linarith

end NormalSurfaces.Knottedness.PatternedComplex
