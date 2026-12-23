import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Evaluation
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Extending the lattice of a root datum

A root datum on `X` gives one on `X × (I →₀ ℤ) × (I → ℤ)`: the root of `i` gets the basis vector
of `i` in the middle and the last summand adds freely to the values of the coroots. There the roots
are independent and every family of values of the coroots is attained. A representation for the
extended datum is one for the original, on the weights whose last component vanishes.

## Main definitions

* `Canon.GeneralizedRootDatum.extend`: the extended datum.

## Main statements

* `Canon.GeneralizedRootDatum.injective_extend_rootSum`: weights determine colours.
* `Canon.TwoKacMoody.Action.IsRepresentation.restrict`: representations restrict.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe u v w z

variable {I : Type u} {X : Type*} [AddCommGroup X] {Ca : GeneralizedCartanMatrix I}

namespace GeneralizedRootDatum

variable [Finite I] (R : GeneralizedRootDatum Ca X)

/-- The root datum on `X × (I →₀ ℤ) × (I → ℤ)` with independent roots whose coroots take all
values. -/
def extend : GeneralizedRootDatum Ca (X × (I →₀ ℤ) × (I → ℤ)) :=
  have := R.free
  have := R.finite
  { root := fun j => (R.root j, Finsupp.single j 1, 0)
    coroot := fun i => (R.coroot i).coprod
      ((LinearMap.proj i).comp (LinearMap.snd ℤ (I →₀ ℤ) (I → ℤ)))
    coroot_root := fun i j => by simp [R.coroot_root] }

lemma extend_root (j : I) : R.extend.root j = (R.root j, Finsupp.single j 1, 0) := rfl

lemma extend_coroot_apply (i : I) (x : X × (I →₀ ℤ) × (I → ℤ)) :
    R.extend.coroot i x = R.coroot i x.1 + x.2.2 i := rfl

lemma extend_signedRoot (s : SignedIndex I) :
    ∃ g, R.extend.signedRoot s = (R.signedRoot s, g, 0) := by
  cases s with
  | pos i => exact ⟨_, rfl⟩
  | neg i => exact ⟨_, Prod.ext rfl (Prod.ext rfl neg_zero)⟩

/-- In the extended datum a weight and its shift by a sum of roots determine the colours of the
sum. -/
lemma injective_extend_rootSum [Fintype I] (lam : X × (I →₀ ℤ) × (I → ℤ)) :
    Function.Injective fun μ : I →₀ ℕ => lam + ∑ j, (μ j : ℤ) • R.extend.root j := by
  classical
  intro μ μ' h
  ext l
  have h' := congrArg (fun x : X × (I →₀ ℤ) × (I → ℤ) => x.2.1 l) h
  simpa [extend_root, Prod.snd_sum, Prod.fst_sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
    using h'

end GeneralizedRootDatum

namespace TwoKacMoody.Action

variable [Finite I] {k : Type z} [CommRing k] {C : Type v} [Category.{w} C] [Preadditive C]
  [Linear k C] {A : Action k C I} {R : GeneralizedRootDatum Ca X}
  {Q : I → I → MvPolynomial (Fin 2) k} {HasWeight : C → X × (I →₀ ℤ) × (I → ℤ) → Prop}

/-- A representation for the extended datum is one for the original datum, an object having the
weights `x` of its extended weights `(x, g, 0)`. -/
theorem IsRepresentation.restrict (hA : A.IsRepresentation R.extend Q HasWeight) :
    A.IsRepresentation R Q fun M x => ∃ g, HasWeight M (x, g, 0) where
  map_weight s M x := by
    rintro ⟨g, h⟩
    obtain ⟨g', hs⟩ := R.extend_signedRoot s
    refine ⟨g + g', ?_⟩
    simpa [hs] using hA.map_weight s h
  zigzag_pos i _ _ h := h.elim fun _ h => hA.zigzag_pos i h
  zigzag_neg i _ _ h := h.elim fun _ h => hA.zigzag_neg i h
  nilHecke_left i _ _ h := h.elim fun _ h => hA.nilHecke_left i h
  nilHecke_right i _ _ h := h.elim fun _ h => hA.nilHecke_right i h
  dotSlide_left i j hij _ _ h := h.elim fun _ h => hA.dotSlide_left i j hij h
  dotSlide_right i j hij _ _ h := h.elim fun _ h => hA.dotSlide_right i j hij h
  cross_square i j _ _ h := h.elim fun _ h => hA.cross_square i j h
  braid i j l hl _ _ h := h.elim fun _ h => hA.braid i j l hl h
  braid_difference i j hij _ _ h := h.elim fun _ h => hA.braid_difference i j hij h
  isIso_sigma i j hij _ _ h := h.elim fun _ h => hA.isIso_sigma i j hij h
  exists_inverse i _ _ h := h.elim fun _ h => by
    simpa [R.extend_coroot_apply] using hA.exists_inverse i h

end TwoKacMoody.Action

end Canon

end
