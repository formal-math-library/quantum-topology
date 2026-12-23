import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.StatementNotions.ModuliSpace.DualNumbers
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.DualNumber

/-!
# Subschemes of the spectrum of the dual numbers

The spectrum of the dual numbers has one point. Of its subschemes only the empty one and the whole
are open, so the closed point is not.

## Main definitions

* `StatementNotions.emptyInclusion X`: the empty subscheme of a scheme.

## Main results

* `StatementNotions.not_isOpenImmersion_pointToDualNumbers`: the closed point is not open.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace StatementNotions

variable {k : Type u} [Field k]

/-- The empty subscheme. -/
def emptyInclusion (X : Over (Spec (CommRingCat.of k))) :
    Over.mk (Scheme.emptyTo (Spec (CommRingCat.of k))) ⟶ X :=
  Over.homMk (Scheme.emptyTo X.left) (emptyIsInitial.hom_ext _ _)

instance (X : Over (Spec (CommRingCat.of k))) : IsOpenImmersion (emptyInclusion X).left :=
  inferInstanceAs (IsOpenImmersion (Scheme.emptyTo X.left))

instance (X : Over (Spec (CommRingCat.of k))) : Mono (emptyInclusion X) :=
  Over.mono_of_mono_left _

/-- The spectrum of the dual numbers has one point. -/
instance : Subsingleton (dualNumbers k).left := by
  have h (p : PrimeSpectrum (DualNumber k)) :
      p.asIdeal = Ideal.span {(DualNumber.eps : DualNumber k)} := by
    refine ((DualNumber.isMaximal_span_singleton_eps).eq_of_le p.isPrime.ne_top ?_).symm
    rw [Ideal.span_singleton_le_iff_mem]
    exact p.isPrime.mem_of_pow_mem 2 (by rw [pow_two, DualNumber.eps_mul_eps]; exact zero_mem _)
  exact ⟨fun p q => PrimeSpectrum.ext ((h p).trans (h q).symm)⟩

instance : Nonempty (dualNumbers k).left :=
  inferInstanceAs (Nonempty (Spec _))

/-- So its line bundles are trivial. -/
instance : Subsingleton (dualNumbers k).left.LineClass :=
  ⟨fun a b => a.eq_one_of_subsingleton.trans b.eq_one_of_subsingleton.symm⟩

variable (k)

/-- The closed point is a subscheme. -/
instance : Mono (pointToDualNumbers k) :=
  Over.mkIdTerminal.mono_from _

/-- The closed point is not open. -/
theorem not_isOpenImmersion_pointToDualNumbers :
    ¬ IsOpenImmersion (pointToDualNumbers k).left := fun h => by
  have h1 : IsIso ((Over.forget _).map (pointToDualNumbers k)) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top (pointToDualNumbers k).left
      (top_unique fun x _ => ⟨(default : Spec (CommRingCat.of k)), Subsingleton.elim _ _⟩)
  have h2 : IsIso (pointToDualNumbers k) := isIso_of_reflects_iso _ (Over.forget _)
  have h3 : dualNumbersToPoint k = inv (pointToDualNumbers k) := Over.mkIdTerminal.hom_ext _ _
  exact not_isIso_dualNumbersToPoint k (h3 ▸ inferInstance)

end StatementNotions

end
