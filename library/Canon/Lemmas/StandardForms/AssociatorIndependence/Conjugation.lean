/-
The integrals of a tangle diagram for an associator and its twist are conjugate.
-/
import Canon.Lemmas.StandardForms.AssociatorIndependence.Stack
import Canon.Lemmas.StandardForms.AssociatorIndependence.Telescope

/-!
# Conjugation of the integral by the ends

Stacking at the top or at the bottom line is a factor at the first or at the last cut, and so
the telescope says that the integral for a twisted associator is conjugate to the integral.

* `StandardForms.AssociatorIndependence.Bundle.wordUnit`: the elements that conjugate.
* `StandardForms.AssociatorIndependence.TangleDiagram.integral_twisted`: the conjugation.
-/

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion
open Kontsevich

namespace StandardForms.AssociatorIndependence

variable {R : Type*} [CommRing R]

/-- The inverse of the product of a twist along the brackets of a word of signs, on the strands
of the word. -/
noncomputable def Bundle.wordUnit (P : Bundle R) (w : NonAssocWord Bool) :
    (CompletedChordAlgebra R (Fin (NonAssocWord.length w)))ˣ :=
  pullU R (fun q => some (Fin.cast (length_unsigned w).symm q)) (P.numbered (Level.unsigned w))⁻¹

/-- The element of the empty word is `1`. -/
theorem Bundle.wordUnit_one (P : Bundle R) : P.wordUnit 1 = 1 := by
  show pullU R _ (P.numbered 1)⁻¹ = 1
  rw [P.numbered_one, inv_one, map_one]

/-- The element of a word, moved to labels, is the inverse product of the labelled word. -/
theorem Bundle.pullU_wordUnit (P : Bundle R) {ι : Type*} [DecidableEq ι] [Fintype ι]
    (w : NonAssocWord Bool) (e : ℕ → ι) {ρ : ι → Option (Fin (NonAssocWord.length w))}
    (hρ : ∀ s (q : Fin (NonAssocWord.length w)), ρ s = some q ↔ e q = s) :
    pullU R ρ (P.wordUnit w) = (P.wordTree (wordLabel e (Level.unsigned w)))⁻¹ := by
  rw [Bundle.wordUnit, pullU_pullU_eq R _ _ (fun s => (ρ s).map (Fin.cast (length_unsigned w).symm))
      (fun s => by cases ρ s <;> rfl), map_inv,
    P.wordTree_move_strands _ e fun s q => ?_]
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact (hρ s q').1 hq'
  · exact fun h => ⟨Fin.cast (length_unsigned w) q, (hρ s _).2 h, rfl⟩

namespace TangleDiagram

variable {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)

/-- Stacking on the class of a series. -/
theorem stackAt_mk {m : ℕ} (q : Fin m → (Fin a ⊕ Fin c) × ℕ) (hq : ∀ p j, (q p).1 ≠ .inr j)
    (r : Fin m → Bool) (x : CompletedChordAlgebra R (Fin m))
    (z : CompletedChordAlgebra R (Fin a ⊕ Fin c)) :
    stackAt q hq r x (TangleSeries.mk z) =
      TangleSeries.mk (glue R (Sum.elim q fun l => (l, 1)) (Sum.elim r fun _ => false)
        (pull R Sum.getLeft? x * pull R Sum.getRight? z)) := rfl

/-- A piece at an end of the tangle is the first or the last of its line. -/
theorem endPiece_eq_iff {s s' : T.Strand} {b b' : Bool}
    (hs : if b then isEntering u T.slices s.1 = true else isLeaving u T.slices s.1 = true)
    (hs' : if b' then isEntering u T.slices s'.1 = true else isLeaving u T.slices s'.1 = true)
    (h : T.endPiece s b = T.endPiece s' b') : s = s' := by
  obtain ⟨hc, hb⟩ := Prod.mk.inj h
  obtain rfl : b = b' := by cases b <;> cases b' <;> simp at hb ⊢
  have hw := T.isReading_walk
  refine hw.piece_injective (Prod.ext hc ?_)
  cases b
  · exact le_antisymm (hw.piece_of_isLeaving hs' s hc) (hw.piece_of_isLeaving hs s' hc.symm)
  · rw [hw.piece_of_isEntering hs, hw.piece_of_isEntering hs']

/-- Stacking at the top line is an upper factor on the first cut. -/
theorem stackTop_glueClass {ρ : T.Strand → Option (Fin (NonAssocWord.length u))}
    (hρ : ∀ s p, ρ s = some p ↔ T.topPoint p = s)
    (x : CompletedChordAlgebra R (Fin (NonAssocWord.length u)))
    (X : CompletedChordAlgebra R T.Strand) :
    T.stackTop x (T.glueClass T.walk X) = T.glueClass T.walk (pull R ρ x * X) := by
  have hw := T.isReading_walk
  have hend : ∀ p, if (!isUpAt u T.slices (0, (p : Fin (NonAssocWord.length u)).val)) then
      isEntering u T.slices (T.topPoint p).1 = true
      else isLeaving u T.slices (T.topPoint p).1 = true := fun p => by
    cases h : isUpAt u T.slices (0, p) <;> simp [isEntering, isLeaving, topPoint, h]
  rw [stackTop, glueClass, LinearMap.comp_apply]
  refine (stackAt_mk _ _ _ _ _).trans ?_
  rw [LinearMap.comp_apply]
  refine congrArg TangleSeries.mk ?_
  refine glue_stack_top (r := T.turnAt) (e := T.topPoint) hw.piece_injective hρ ?_
    (fun _ => rfl) (fun _ => rfl)
    (fun p hp => ?_) (fun p hp => ?_) X x
  · rintro (p | l) (p' | l') h
    · have := T.endPiece_eq_iff (hend p) (hend p') h
      exact congrArg Sum.inl (Fin.ext (Prod.mk.inj (congrArg Subtype.val this)).2)
    · have := congrArg Prod.snd h
      simp only [Sum.elim_inl, Sum.elim_inr, endPiece] at this
      split_ifs at this
      omega
    · have := congrArg Prod.snd h
      simp only [Sum.elim_inl, Sum.elim_inr, endPiece] at this
      split_ifs at this
      omega
    · exact congrArg Sum.inr (congrArg Prod.fst h)
  · have hup : isUpAt u T.slices (0, p) = true := by simpa [turnAt, topPoint] using hp
    have := hend p
    rw [if_neg (by simp [hup])] at this
    exact ⟨fun s hs => hw.piece_of_isLeaving this s hs, by simp [endPiece, hup]⟩
  · have hup : isUpAt u T.slices (0, p) = false := by simpa [turnAt, topPoint] using hp
    have := hend p
    rw [if_pos (by simp [hup])] at this
    exact ⟨fun s _ => (hw.piece_of_isEntering this).trans_le (Nat.zero_le _),
      by simp [endPiece, hup]⟩

/-- Stacking at the bottom line is a lower factor on the last cut. -/
theorem stackBottom_glueClass {ρ : T.Strand → Option (Fin (NonAssocWord.length v))}
    (hρ : ∀ s p, ρ s = some p ↔ T.bottomPoint p = s)
    (x : CompletedChordAlgebra R (Fin (NonAssocWord.length v)))
    (X : CompletedChordAlgebra R T.Strand) :
    T.stackBottom x (T.glueClass T.walk X) = T.glueClass T.walk (X * pull R ρ x) := by
  have hw := T.isReading_walk
  have hend : ∀ p, if isUpAt u T.slices (T.slices.length, (p : Fin (NonAssocWord.length v)).val)
      then isEntering u T.slices (T.bottomPoint p).1 = true
      else isLeaving u T.slices (T.bottomPoint p).1 = true := fun p => by
    cases h : isUpAt u T.slices (T.slices.length, p) <;>
      simp [isEntering, isLeaving, bottomPoint, h]
  rw [stackBottom, glueClass, LinearMap.comp_apply]
  refine (stackAt_mk _ _ _ _ _).trans ?_
  rw [LinearMap.comp_apply]
  refine congrArg TangleSeries.mk ?_
  refine glue_stack_bottom (r := T.turnAt) (e := T.bottomPoint) hw.piece_injective hρ ?_
    (fun _ => rfl) (fun _ => rfl) (fun p hp => ?_) (fun p hp => ?_) X x
  · rintro (p | l) (p' | l') h
    · have := T.endPiece_eq_iff (hend p) (hend p') h
      exact congrArg Sum.inl (Fin.ext (Prod.mk.inj (congrArg Subtype.val this)).2)
    · have := congrArg Prod.snd h
      simp only [Sum.elim_inl, Sum.elim_inr, endPiece] at this
      split_ifs at this
      omega
    · have := congrArg Prod.snd h
      simp only [Sum.elim_inl, Sum.elim_inr, endPiece] at this
      split_ifs at this
      omega
    · exact congrArg Sum.inr (congrArg Prod.fst h)
  · have hup : isUpAt u T.slices (T.slices.length, p) = true := by
      simpa [turnAt, bottomPoint] using hp
    have := hend p
    rw [if_pos hup] at this
    exact ⟨fun s _ => (hw.piece_of_isEntering this).trans_le (Nat.zero_le _),
      by simp [endPiece, hup]⟩
  · have hup : isUpAt u T.slices (T.slices.length, p) = false := by
      simpa [turnAt, bottomPoint] using hp
    have := hend p
    rw [if_neg (by simp [hup])] at this
    exact ⟨fun s hs => hw.piece_of_isLeaving this s hs, by simp [endPiece, hup]⟩

variable [Algebra ℚ R]

/-- **Conjugation.**  The integral for the twisted associator is the integral with the elements
of the two outer words stacked at its ends, the lower one inverted. -/
theorem integral_twisted (P : Bundle R) (φ : (CompletedChordAlgebra R (Fin 3))ˣ)
    (hread : ∀ w, T.IsReading w → T.glueClass w =
      (T.glueClass T.walk : CompletedChordAlgebra R T.Strand →ₗ[R] TangleSeries R a c)) :
    T.integral (P.twisted φ).val =
      T.stackTop (P.wordUnit u).val (T.stackBottom (P.wordUnit v)⁻¹.val (T.integral φ.val)) := by
  have hint : ∀ Φ, T.integral (R := R) Φ =
      T.glueClass T.walk (List.ofFn (T.levelValue Φ)).prod := fun _ => rfl
  rcases isEmpty_or_nonempty T.Strand with he | ⟨⟨s₀⟩⟩
  · have hu : u.length = 0 := by_contra fun h => he.false (T.topPoint ⟨0, Nat.pos_of_ne_zero h⟩)
    have hv : v.length = 0 :=
      by_contra fun h => he.false (T.bottomPoint ⟨0, Nat.pos_of_ne_zero h⟩)
    have hn : T.slices.length = 0 := by_contra fun h => by
      let j : Fin T.slices.length := ⟨0, Nat.pos_of_ne_zero h⟩
      obtain ⟨h₁, h₂, -⟩ := T.level_dirs j
      have hpos : 0 < T.slices[j].shape.above.length ∨ 0 < T.slices[j].shape.below.length := by
        cases T.slices[j].shape with
        | @crossing pos t i hi =>
          exact Or.inl (by have := (Level.Shape.width_crossing pos t i hi).1; omega)
        | @cap t i hi => exact Or.inr (by have := (Level.Shape.width_cap t i hi).2; omega)
        | @cup t i hi => exact Or.inl (by have := (Level.Shape.width_cup t i hi).1; omega)
        | @move rev t i A B C hi =>
          exact Or.inl (by
            have := (Level.Shape.width_move rev t i A B C hi).1
            have := A.length_pos
            have := FreeMagma.length_pos t
            omega)
      rcases hpos with hp | hp
      · exact he.false ⟨((0 : ℕ), 0), T.mem_allPoints.2 ⟨Nat.zero_le _, h₁.symm ▸ hp⟩⟩
      · exact he.false ⟨((0 : ℕ) + 1, 0), T.mem_allPoints.2 ⟨j.2, h₂.symm ▸ hp⟩⟩
    obtain rfl := eq_one_of_length_eq_zero hu
    obtain rfl := eq_one_of_length_eq_zero hv
    rw [P.wordUnit_one, inv_one, Units.val_one, hint, hint,
      T.stackBottom_glueClass (ρ := fun _ => none) (fun s => isEmptyElim s),
      T.stackTop_glueClass (ρ := fun _ => none) (fun s => isEmptyElim s), map_one, one_mul,
      mul_one]
    congr 2
    exact List.ext_getElem (by simp) fun i hi _ => by simp [hn] at hi
  · have hj : (0 : ℕ) ≤ T.slices.length := Nat.zero_le _
    have hu : (T.cutWord 0).length = NonAssocWord.length u := length_unsigned u
    have hv : (T.cutWord T.slices.length).length = NonAssocWord.length v := by
      rw [T.cutWord_last, length_unsigned]
    have htop : ∀ q : Fin (NonAssocWord.length u), T.pointAt s₀ 0 q = T.topPoint q := fun q =>
      Subtype.ext (T.val_pointAt s₀ hj (hu.symm ▸ q.2))
    have hbot : ∀ q : Fin (NonAssocWord.length v),
        T.pointAt s₀ T.slices.length q = T.bottomPoint q := fun q =>
      Subtype.ext (T.val_pointAt s₀ le_rfl (hv.symm ▸ q.2))
    have hρu := back_eq_some_iff (n := NonAssocWord.length u) (hu ▸ T.injOn_pointAt s₀ hj)
    have hρv := back_eq_some_iff (n := NonAssocWord.length v) (hv ▸ T.injOn_pointAt s₀ le_rfl)
    have eu : pullU R (back (T.pointAt s₀ 0)) (P.wordUnit u) = (T.cutTree P s₀ 0)⁻¹ :=
      P.pullU_wordUnit u _ hρu
    have ev : pullU R (back (T.pointAt s₀ T.slices.length)) (P.wordUnit v)⁻¹ =
        T.cutTree P s₀ T.slices.length := by
      rw [map_inv, P.pullU_wordUnit v _ hρv, inv_inv, cutTree, T.cutWord_last]
    rw [hint, hint, T.stackBottom_glueClass (ρ := back (T.pointAt s₀ T.slices.length))
        (fun s q => by rw [← hbot]; exact hρv s q),
      T.stackTop_glueClass (ρ := back (T.pointAt s₀ 0))
        (fun s q => by rw [← htop]; exact hρu s q),
      ← val_pullU, ← val_pullU, eu, ev, ← mul_assoc]
    exact T.map_levels P hread φ s₀

end TangleDiagram

end StandardForms.AssociatorIndependence
