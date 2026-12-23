import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.BraidRelation
import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Inverse
import Canon.Other.Proofs.Lemmas.LinkHomology.Rouquier.Commute
import Canon.Other.Proofs.LinkHomology.Soergel.Rouquier

/-!
# Rouquier complexes of words for one braid are homotopy equivalent

The two crossing functors at a position are mutually inverse permutations of the homotopy
equivalence classes of complexes, and these permutations satisfy Artin's relations, so they give
an action of the braid group on the classes.
-/

universe u

open CategoryTheory

noncomputable section

namespace Canon.Lemmas.LinkHomology

open Canon.LinkHomology Canon.LinkHomology.GradedBimodule

variable (k : Type u) [CommRing k] (n : ℕ)

/-- Homotopy equivalence of complexes of graded bimodules. -/
def homotopyEquivSetoid : Setoid (CochainComplex (GradedBimodule k n) ℤ) where
  r X Y := Nonempty (HomotopyEquiv X Y)
  iseqv :=
    { refl := fun X ↦ ⟨HomotopyEquiv.refl X⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e.trans e'⟩ }

variable {k n}

/-- The permutation of homotopy equivalence classes given by a crossing. -/
def crossingPerm (i : Fin (n - 1)) : Equiv.Perm (Quotient (homotopyEquivSetoid k n)) where
  toFun := Quotient.map (tensorPositiveCrossing i) fun _ _ ⟨e⟩ ↦ ⟨positiveCrossingEquiv i e⟩
  invFun := Quotient.map (tensorNegativeCrossing i) fun _ _ ⟨e⟩ ↦ ⟨negativeCrossingEquiv i e⟩
  left_inv := by
    rintro ⟨X⟩
    exact Quotient.sound ⟨negativePositiveEquiv i X⟩
  right_inv := by
    rintro ⟨X⟩
    exact Quotient.sound ⟨positiveNegativeEquiv i X⟩

variable (k n) in
/-- The action of the braid group on homotopy equivalence classes of complexes. -/
def braidAction : BraidGroup n →* Equiv.Perm (Quotient (homotopyEquivSetoid k n)) :=
  BraidGroup.lift crossingPerm
    (fun i j h ↦ Equiv.ext <| by
      rintro ⟨X⟩
      exact Quotient.sound ⟨commuteEquiv X (Or.inl h)⟩)
    (fun i j h ↦ Equiv.ext <| by
      rintro ⟨X⟩
      refine Quotient.sound ⟨braidRelationEquiv X ?_⟩
      ext
      simp [BraidGroup.left, BraidGroup.right, h])

theorem braidAction_ofWord (w : BraidWord n) :
    braidAction k n (BraidGroup.ofWord w)
        (Quotient.mk _ ((HomologicalComplex.single _ _ 0).obj (GradedBimodule.unit k n))) =
      Quotient.mk _ (rouquierComplex k w) := by
  induction w with
  | nil => rw [BraidGroup.ofWord_nil, map_one]; rfl
  | cons a w ih =>
    rw [BraidGroup.ofWord_cons, map_mul, Equiv.Perm.mul_apply, ih]
    obtain ⟨i, _ | _⟩ := a
    · rw [cond_false, map_inv, braidAction, BraidGroup.lift_σ]
      rfl
    · rw [cond_true, braidAction, BraidGroup.lift_σ]
      rfl

/-- Words for the same braid have homotopy equivalent Rouquier complexes. -/
theorem nonempty_homotopyEquiv_rouquierComplex {w w' : BraidWord n}
    (h : BraidGroup.ofWord w = BraidGroup.ofWord w') :
    Nonempty (HomotopyEquiv (rouquierComplex k w) (rouquierComplex k w')) := by
  refine Quotient.exact (s := homotopyEquivSetoid k n) ?_
  rw [← braidAction_ofWord, h, braidAction_ofWord]

end Canon.Lemmas.LinkHomology
