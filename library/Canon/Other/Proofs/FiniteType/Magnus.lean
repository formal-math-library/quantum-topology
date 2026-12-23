import Canon.Other.Proofs.FiniteType.DrinfeldKohno
import Canon.Other.Proofs.Lemmas.Braid.Artin.Combing
import Mathlib.Algebra.MonoidAlgebra.Module

/-!
# The Magnus expansion of free groups and of pure braids

A pure braid on `m + 1` strands is uniquely a product of a braid in which only the last strand
moves, an element of a free group, and a pure braid on the first `m` strands with a straight
strand added. Iterating gives the combing; expanding each free factor by Magnus and multiplying in
the same order gives the Magnus expansion of the pure braid group.
-/

namespace Canon

open BraidGroup
open SemidirectProduct (inl inr)

/-- The Magnus expansion of a free group in the units of the non-commutative power series: each
generator `x` goes to `1 + X`.

-/
noncomputable def freeMagnus (R : Type*) [CommRing R] (X : Type*) :
    FreeGroup X →* (FreeSeries R X)ˣ :=
  FreeGroup.lift fun i => (GradedCompletion.isUnit_of_component_zero_eq_one
    (x := 1 + FreeSeries.var i)
    (by simp [FreeSeries.var, GradedCompletion.component_one, GradedCompletion.component_of])).unit

/-- The action of pure braids on the first `n` strands on the loops of one more strand. -/
def pureLoopAction (n : ℕ) : pureBraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  loopAction.comp (pureBraidGroup n).subtype

/-- Combing one strand: the pure braids on `n + 1` strands are the semidirect product of the free
group on the loops of the last strand around the others by the pure braids on `n` strands. The
pair `(x, b)` goes to the braid `x * b`, where the generator `k` of the free group is the loop
`lastLoop n k` and `b` gets a straight last strand.


-/
def combingEquiv (n : ℕ) :
    SemidirectProduct (FreeGroup (Fin n)) (pureBraidGroup n) (pureLoopAction n) ≃*
      pureBraidGroup (n + 1) where
  toFun a := ⟨FreeGroup.lift (lastLoop n) a.left * inclusion n.le_succ a.right, by
    rw [pureBraidGroup, MonoidHom.mem_ker, _root_.map_mul, ← ofCombed_inl, toPerm_ofCombed_inl,
      one_mul]
    refine Equiv.ext fun j => Fin.lastCases ?_ (fun j => ?_) j
    · rw [toPerm_inclusion_last]; rfl
    · rw [toPerm_inclusion_castSucc, MonoidHom.mem_ker.mp a.right.2]; rfl⟩
  invFun g :=
    ⟨(coordinates n g).1.left, ⟨(coordinates n g).1.right, by
      obtain ⟨⟨x, b⟩, hh⟩ := exists_ofCombed_of_fixes_last n (g := (g : BraidGroup (n + 1)))
        (by rw [MonoidHom.mem_ker.mp g.2]; rfl)
      have hg := MonoidHom.mem_ker.mp g.2
      rw [← hh, ← SemidirectProduct.inl_left_mul_inr_right (⟨x, b⟩ : CombedBraid n),
        _root_.map_mul, _root_.map_mul, toPerm_ofCombed_inl, one_mul, ofCombed_inr] at hg
      rw [← hh, coordinates_ofCombed, pureBraidGroup, MonoidHom.mem_ker]
      refine Equiv.ext fun j => Fin.castSucc_injective n ?_
      rw [← toPerm_inclusion_castSucc, hg]
      rfl⟩⟩
  left_inv a := by
    have h := congrArg Prod.fst (coordinates_ofCombed n ⟨a.left, a.right⟩)
    exact SemidirectProduct.ext (congrArg SemidirectProduct.left h :)
      (Subtype.ext (congrArg SemidirectProduct.right h :))
  right_inv g := by
    obtain ⟨h, hh⟩ := exists_ofCombed_of_fixes_last n (g := (g : BraidGroup (n + 1)))
      (by rw [MonoidHom.mem_ker.mp g.2]; rfl)
    refine Subtype.ext ?_
    show ofCombed n ⟨(coordinates n g).1.left, (coordinates n g).1.right⟩ = g
    simp [← hh, coordinates_ofCombed]
  map_mul' a b := Subtype.ext <|
    (ofCombed n).map_mul ⟨a.left, a.right⟩ ⟨b.left, b.right⟩

/-- The map that reads the free variable `j` as the chord joining strand `j` to the last one. -/
noncomputable def lastStrandChords (R : Type*) [CommRing R] (n : ℕ) :
    FreeSeries R (Fin n) →ₐ[R] gradedCompletion (HorizontalChordAlgebra.degree R (n + 1)) :=
  FreeSeries.subst (fun j => HorizontalChordAlgebra.chordSeries j.castSucc (Fin.last n)) fun j => by
    simp [HorizontalChordAlgebra.chordSeries, GradedCompletion.component_of]

/-- The map that adds a bare last strand. -/
noncomputable def addStrand (R : Type*) [CommRing R] (n : ℕ) :
    gradedCompletion (HorizontalChordAlgebra.degree R n) →ₐ[R]
      gradedCompletion (HorizontalChordAlgebra.degree R (n + 1)) :=
  HorizontalChordAlgebra.strandMapSeries fun j => Fin.lastCases none some j

/-- The Magnus expansion of pure braids: for `β = x * b` combed along the last strand, the
Magnus expansion of `x`, read as chords to the last strand, times the expansion of `b` with a
bare strand added; it is `1` on no strands.


-/
noncomputable def magnus (R : Type*) [CommRing R] :
    ∀ m, pureBraidGroup m → gradedCompletion (HorizontalChordAlgebra.degree R m)
  | 0, _ => 1
  | n + 1, β =>
    lastStrandChords R n (freeMagnus R (Fin n) ((combingEquiv n).symm β).left) *
      addStrand R n (magnus R n ((combingEquiv n).symm β).right)

end Canon
