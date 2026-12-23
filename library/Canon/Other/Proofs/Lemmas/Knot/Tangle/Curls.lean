import Canon.Other.Proofs.Knot.Tangle.DiagramRibbon

/-!
# Curls on strands of sliced diagrams

A curl on the right of a strand is the twist of the strand or its inverse, so two opposite curls
cancel and a curl slides along its strand through crossings, minima and maxima.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe u v

namespace SlicedTangle

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The word of a curl on the right of a strand, the left strand on top at its crossing when `o`
holds. -/
abbrev curlWord (a : TangleEnd κ) (o : Bool) : List (Slice κ Coupon) :=
  [⟨[a], .cup a, []⟩, ⟨[], .crossing a a o, [a.flip]⟩, ⟨[a], .cap a, []⟩]

/-- A curl goes from a strand to the same strand. -/
theorem isPath_curlWord (a : TangleEnd κ) (o : Bool) :
    IsPath (Coupon := Coupon) [a] (curlWord a o) [a] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The twist of one strand is the positive curl. -/
theorem wordIsotopic_twistWord_singleton (a : TangleEnd κ) :
    WordIsotopic (Coupon := Coupon) [a] [a] (twistWord [a]) (curlWord a true) := by
  have h := (wordIsotopic_crossing_cap (Coupon := Coupon) a a true).symm.appendLeft
    (u := [a]) (v := [⟨[a], .cup a, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simpa [curlWord, twistWord, cupsWord, capsWord, braidWord, passRight, Slice.whisker] using h

open Generator in
/-- A strand looped round to the left is a curl. -/
theorem wordIsotopic_loop_curlWord (a : TangleEnd κ) (o : Bool) :
    WordIsotopic (Coupon := Coupon) [a] [a]
      [⟨[a], cup a.flip, []⟩, ⟨[], crossing a a.flip o, [a]⟩, ⟨[], cap a.flip, [a]⟩]
      (curlWord a !o) := by
  have h := (wordIsotopic_cup_crossing (Coupon := Coupon) a a.flip o).appendRight
    (u := [a]) (v := [⟨[], cap a.flip, [a]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have h' := WordIsotopic.of_move (s := [a]) (t := [a])
    (Or.inl (Move.curl (Coupon := Coupon) a !o))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [TangleEnd.flip_flip, List.cons_append, List.nil_append] at h h' ⊢
  exact h.trans h'.symm

namespace DiagramCategory

/-- A curl as a morphism of sliced diagrams. -/
def curlHom (a : TangleEnd κ) (o : Bool) : (⟨[a]⟩ : DiagramCategory κ Coupon) ⟶ ⟨[a]⟩ :=
  homMk ⟨curlWord a o, isPath_curlWord a o⟩

theorem twistHom_eq_curlHom (a : TangleEnd κ) :
    twistHom (Coupon := Coupon) ⟨[a]⟩ = curlHom a true :=
  homMk_eq_of_wordIsotopic (wordIsotopic_twistWord_singleton a)

theorem twistIso_inv_singleton (a : TangleEnd κ) :
    (twistIso (Coupon := Coupon) ⟨[a]⟩).inv = curlHom a false := by
  change drinfeldMorphism (⟨[a]⟩ : DiagramCategory κ Coupon) ≫ _ = _
  simp only [drinfeldMorphism, rightDual_eq, associator_inv_eq, rightUnitor_inv_eq,
    leftUnitor_hom_eq, eqToHom_eq_homMk, BraidedCategory.braiding, braiding,
    homMk_whiskerRight]
  refine Eq.trans ?_ (homMk_eq_of_wordIsotopic (X := ⟨[a]⟩) (Y := ⟨[a]⟩)
    (d := ⟨_, (wordIsotopic_loop_curlWord a true).isPath_left⟩)
    (wordIsotopic_loop_curlWord a true))
  exact homMk_eq_of_slices (by
    simp [SlicedTangle.copy, SlicedTangle.id, cupsWord, capsWord, braidWord, passRight,
      crossingDiagram, dualEnds, Slice.whisker, SlicedTangle.whiskerLeft, dualObj, rightDual_eq])

theorem curlHom_comp_curlHom (a : TangleEnd κ) : ∀ o : Bool,
    curlHom (Coupon := Coupon) a o ≫ curlHom a (!o) = 𝟙 _
  | true => by
    rw [← twistHom_eq_curlHom, Bool.not_true, ← twistIso_inv_singleton]
    exact (twistIso _).hom_inv_id
  | false => by
    rw [Bool.not_false, ← twistHom_eq_curlHom, ← twistIso_inv_singleton]
    exact (twistIso _).inv_hom_id

theorem rightAdjointMate_curlHom_true (a : TangleEnd κ) :
    (curlHom (Coupon := Coupon) a true)ᘁ = curlHom a.flip true := by
  rw [← twistHom_eq_curlHom, ← twistHom_rightDual_singleton]
  exact twistHom_eq_curlHom a.flip

/-- The mate of a curl is the curl of the turned strand. -/
theorem rightAdjointMate_curlHom (a : TangleEnd κ) (o : Bool) :
    (curlHom (Coupon := Coupon) a o)ᘁ = curlHom a.flip o := by
  cases o with
  | true => exact rightAdjointMate_curlHom_true a
  | false =>
    have h : curlHom (Coupon := Coupon) a.flip true ≫ (curlHom (Coupon := Coupon) a false)ᘁ =
        𝟙 _ := by
      rw [← rightAdjointMate_curlHom_true a]
      exact comp_rightAdjointMate.symm.trans
        ((congrArg (rightAdjointMate ·) (curlHom_comp_curlHom a false)).trans rightAdjointMate_id)
    refine ((Category.id_comp _).symm.trans (congrArg (· ≫ _)
      (curlHom_comp_curlHom a.flip false).symm)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.comp_id _))

end DiagramCategory

open DiagramCategory

/-- Two opposite curls cancel. -/
theorem wordIsotopic_curlWord_cancel (a : TangleEnd κ) (o : Bool) :
    WordIsotopic (Coupon := Coupon) [a] [a] (curlWord a o ++ curlWord a !o) [] :=
  ⟨_, _, Quotient.exact (curlHom_comp_curlHom a o)⟩

/-- A curl slides through a crossing on the strand from the lower left. -/
theorem wordIsotopic_curlWord_crossing_left (a b : TangleEnd κ) (o p : Bool) :
    WordIsotopic (Coupon := Coupon) [a, b] [b, a]
      ((curlWord a p).map (Slice.whisker · [] [b]) ++ [⟨[], .crossing a b o, []⟩])
      (⟨[], .crossing a b o, []⟩ :: (curlWord a p).map (Slice.whisker · [b] [])) := by
  simpa [braidWord, passRight, Slice.whisker] using
    wordIsotopic_braidWord_natural_left (Coupon := Coupon) o [b] (isPath_curlWord a p)

/-- A curl slides through a crossing on the strand from the lower right. -/
theorem wordIsotopic_curlWord_crossing_right (a b : TangleEnd κ) (o p : Bool) :
    WordIsotopic (Coupon := Coupon) [a, b] [b, a]
      ((curlWord b p).map (Slice.whisker · [a] []) ++ [⟨[], .crossing a b o, []⟩])
      (⟨[], .crossing a b o, []⟩ :: (curlWord b p).map (Slice.whisker · [] [a])) := by
  simpa [braidWord, passRight, Slice.whisker] using
    wordIsotopic_braidWord_natural_right (Coupon := Coupon) o [a] (isPath_curlWord b p)

/-- A curl slides round a minimum. -/
theorem wordIsotopic_cup_curlWord (a : TangleEnd κ) (p : Bool) :
    WordIsotopic (Coupon := Coupon) [] [a, a.flip]
      (⟨[], .cup a, []⟩ :: (curlWord a p).map (Slice.whisker · [] [a.flip]))
      (⟨[], .cup a, []⟩ :: (curlWord a.flip p).map (Slice.whisker · [a] [])) := by
  have h := coevaluation_comp_rightAdjointMate (curlHom (Coupon := Coupon) a p)
  rw [rightAdjointMate_curlHom] at h
  exact ⟨_, _, Quotient.exact h.symm⟩

/-- A curl slides round a maximum. -/
theorem wordIsotopic_curlWord_cap (a : TangleEnd κ) (p : Bool) :
    WordIsotopic (Coupon := Coupon) [a, a.flip] []
      ((curlWord a p).map (Slice.whisker · [] [a.flip]) ++ [⟨[], .cap a, []⟩])
      ((curlWord a.flip p).map (Slice.whisker · [a] []) ++ [⟨[], .cap a, []⟩]) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = TangleEnd.flip b := ⟨a.flip, (TangleEnd.flip_flip a).symm⟩
  have h := rightAdjointMate_comp_evaluation (curlHom (Coupon := Coupon) b p)
  rw [rightAdjointMate_curlHom] at h
  rw [TangleEnd.flip_flip]
  exact ⟨_, _, Quotient.exact h⟩

end SlicedTangle

end Canon
