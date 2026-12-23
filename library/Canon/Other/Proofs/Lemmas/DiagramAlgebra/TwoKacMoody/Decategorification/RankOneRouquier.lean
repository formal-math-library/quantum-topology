import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.ToRouquier
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Scaling
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.GeneratorMapK0
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.Powers
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.RankOne

/-!
# Straightening in Rouquier's graded 2-Kac–Moody algebra of `sl₂`

For cyclic parameters Brundan's map takes Rouquier's graded algebra to the categorified quantum
group and is undone by the map the other way, so it is injective on classes. Over a principal
ideal domain it therefore takes divided powers to divided powers, since both give the quantum
factorial times the power, and the straightening rule holds for Rouquier's divided powers.

## Main definitions

* `Canon.TwoKacMoody.fromRouquier`: the map to the categorified quantum group.

## Main statements

* `Canon.TwoKacMoody.k0Map_fromRouquier_injective`
* `Canon.TwoKacMoody.mul_of_dividedPower_pos_neg_eq_sum`: the straightening rule.
-/

noncomputable section

open CategoryTheory

namespace Canon

namespace TwoKacMoody

open TwoPresentation
open CategorifiedQuantumGroup (unitBubbles)

section General

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} (R : RootDatum D X) (P : KLRParameters D k) [P.IsCyclic]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- With unit bubbles rescaling changes nothing. -/
lemma rescale_unitBubbles (lam : X) :
    CategorifiedQuantumGroup.rescale (unitBubbles R P) lam = AlgHom.id k _ := by
  refine MonoidAlgebra.algHom_ext' (FreeMonoid.hom_eq fun s => ?_) (by ext)
  show CategorifiedQuantumGroup.rescale (unitBubbles R P) lam
      ((CategorifiedQuantumGroup.quiver R).slice k s.left s.gen s.right) =
    (CategorifiedQuantumGroup.quiver R).slice k s.left s.gen s.right
  rw [CategorifiedQuantumGroup.rescale_slice]
  rcases s.gen with t | ⟨i, j⟩ | ⟨i, j⟩ | t | t <;> (try cases t) <;>
    simp [CategorifiedQuantumGroup.rescaleFactor, unitBubbles]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The relations of the cyclic presentation with unit bubbles are relations of the categorified
quantum group. -/
lemma relations_unitBubbles_le {lam : X} {x y : SignedSequence I}
    {e : (CategorifiedQuantumGroup.quiver R).DiagramAlgebra k}
    (he : e ∈ (CategorifiedQuantumGroup.cyclicPresentation (unitBubbles R P)).relations lam x y) :
    e ∈ (CategorifiedQuantumGroup.presentation R P).relations lam x y := by
  simpa [rescale_unitBubbles] using CategorifiedQuantumGroup.rescale_relations _ he

/-- Brundan's map from Rouquier's graded algebra to the categorified quantum group. -/
def fromRouquier :
    GeneratorMap (gradedTwoKacMoody R P) (CategorifiedQuantumGroup.presentation R P) where
  pathWeight_eq := (Brundan.toCyclic (unitBubbles R P)).pathWeight_eq
  map := (Brundan.toCyclic (unitBubbles R P)).map
  map_mem := (Brundan.toCyclic (unitBubbles R P)).map_mem

/-- Brundan's map respects the relations. -/
theorem respects_fromRouquier : (fromRouquier R P).Respects := fun x s t r hr =>
  relations_unitBubbles_le R P (Brundan.respects_toCyclic (unitBubbles R P) x s t r hr)

/-- Brundan's map is injective on classes of 1-arrows. -/
theorem k0Map_fromRouquier_injective (lam mu : X) :
    Function.Injective (GeneratorMap.k0Map (respects_fromRouquier R P) lam mu) :=
  GeneratorMap.k0Map_injective (respects_fromRouquier R P)
    (CategorifiedQuantumGroup.respects_toRouquier R P) fun x g =>
      Brundan.congr_fromCyclic_cyclicImage (Brundan.respects_fromCyclic (unitBubbles R P)) x g

end General

section RankOne

open CategorifiedQuantumGroup (eq_zero_of_smul_eq_zero_sl2 of_divEF_eq_sum)

variable {k : Type*} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k]
  {P : KLRParameters (CartanDatum.typeA 1) k} [P.IsCyclic] {n m : ℤ}

/-- Brundan's map takes the classes of the divided powers to those of the divided powers. -/
lemma k0Map_fromRouquier_dividedPower (s : SignedIndex (Fin 1)) (a : ℕ) {lam mu : ℤ}
    (h : lam + sl2RootDatum.seqWeight (List.replicate a s) = mu) :
    GeneratorMap.k0Map (respects_fromRouquier sl2RootDatum P) lam mu
        (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P s a h)) =
      K0.of (CategorifiedQuantumGroup.dividedPower sl2RootDatum P s a h) := by
  refine sub_eq_zero.1 (eq_zero_of_smul_eq_zero_sl2
    (c := qFactorial (KLR.qUnit ((CartanDatum.typeA 1).d s.index)) a) (fun h0 => ?_) ?_)
  · have := congrArg integralLaurentHom h0
    rw [KLR.integralLaurentHom_qFactorial, map_zero] at this
    exact NegativeHalf.qFactorial_qVar_pow_ne_zero _ _ this
  · rw [smul_sub, ← GeneratorMap.k0Map_smul,
      ← ofPath_replicate_gradedTwoKacMoody sl2RootDatum P s a h,
      ← CategorifiedQuantumGroup.ofPath_replicate sl2RootDatum P s a h, GeneratorMap.k0Map_ofPath,
      sub_self]

/-- In Rouquier's graded algebra of `sl₂` over a principal ideal domain `E^(a) F^(b)` straightens
as in the quantum group. -/
theorem mul_of_dividedPower_pos_neg_eq_sum (a b : ℕ) (h : n + 2 * a - 2 * b = m) :
    K0.mul (gradedTwoKacMoody sl2RootDatum P) n (n - 2 * b) m
        (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P (.pos 0) a (by simp; omega)))
        (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P (.neg 0) b (by simp; omega))) =
      ∑ t : Fin (min a b + 1), sl2RootDatum.straighteningCoeff n 0 0 a b t •
        K0.mul (gradedTwoKacMoody sl2RootDatum P) n (n + 2 * (a - t : ℕ)) m
          (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P (.neg 0) (b - t)
            (by have := t.2; simp; omega)))
          (K0.of (gradedTwoKacMoodyDividedPower sl2RootDatum P (.pos 0) (a - t)
            (by simp; omega))) := by
  refine k0Map_fromRouquier_injective sl2RootDatum P n m ?_
  rw [map_sum, GeneratorMap.k0Map_mul, k0Map_fromRouquier_dividedPower,
    k0Map_fromRouquier_dividedPower, K0.mul_of_of]
  refine (of_divEF_eq_sum a b h).trans (Finset.sum_congr rfl fun t _ => ?_)
  refine Eq.trans ?_ (GeneratorMap.k0Map_smul _ _ _).symm
  rw [GeneratorMap.k0Map_mul, k0Map_fromRouquier_dividedPower, k0Map_fromRouquier_dividedPower,
    K0.mul_of_of]
  rfl

end RankOne

end TwoKacMoody

end Canon

end
