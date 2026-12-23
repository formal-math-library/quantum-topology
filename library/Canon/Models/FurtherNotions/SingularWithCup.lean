/-
Singular cohomology with its cup products is an ordinary theory with cup products.
-/
import Canon.AlgebraicTopology.CharacteristicClass.Euler
import Canon.Models.CircleCohomology
import Canon.Models.CupNonzero
import Canon.Models.SingularCupComm
import Canon.Models.WeakEquivalence.Main

/-!
# Singular cohomology with its cup products

For a commutative ring `R` the singular cohomology of pairs with coefficients in `R`, with the
product of an absolute class and a relative class induced by the product of cochains

`(φ ⌣ ψ)(σ) = φ(front face of σ) · ψ(back face of σ)`,

is a theory in the sense of `OrdinaryCohomologyWithCup`.

## Main results

* `SingularCup.relCupZ_δ`: the connecting homomorphisms are linear over the cohomology of the space,
  up to the sign of the degree.
* `SingularCup.exists_δ_mulZ`: the same for the products of absolute classes.
* `SingularCup.ordinaryWithCup R`: the theory.
* `SingularCup.ordinaryWithCup_relCup`: its product is the product of cochains.
* `SingularCup.exists_ordinaryWithCup_relCup_ne_zero`: on the cylinder over the circle, relative to
  its ends, a product of two classes of degree one does not vanish.
-/

namespace SingularCup

universe u

open CategoryTheory Opposite TopPair

/-- The connecting homomorphism `δ` of a pair `(X, Y)` is linear over the classes of the space, up
to the sign of their degree: `x ⌣ δ y = (-1)ᵏ δ (x|Y ⌣ y)` for a class `x` of `X` of degree `k`. -/
theorem relCupZ_δ (R : Type u) [CommRing R] (P : TopPair.{u}) {k n m : ℤ} (h : k + n = m)
    (h' : k + (n + 1) = m + 1)
    (x : (incl.op ⋙ SingularCohomology.cohomology R (ModuleCat.of R R) k).obj (op P.fst))
    (y : (incl.op ⋙ SingularCohomology.cohomology R (ModuleCat.of R R) n).obj (op P.snd)) :
    relCupZ R P h' x (((SingularCohomology.δ R (ModuleCat.of R R) n).app (op P)).hom y) =
      (k.negOnePow : ℤ) • ((SingularCohomology.δ R (ModuleCat.of R R) m).app (op P)).hom
        (mulZ R P.snd h
          (((incl.op ⋙ SingularCohomology.cohomology R (ModuleCat.of R R) k).map P.map.op).hom x)
          y) := by
  rw [δ_mulZ R P h h' x y, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    Int.negOnePow_even _ ⟨k, rfl⟩, Units.val_one, one_smul]

/-- Compatibility of the connecting homomorphisms with the products of absolute classes,
`δ(x · i*(y)) = δ(x) · y`: if the class `z` of a pair `Q` is pulled back to `δ(x)`, its product with `y`
is the class `w`. -/
theorem exists_δ_mulZ (R : Type u) [CommRing R] {P Q : TopPair.{u}} (f : P ⟶ Q) {n m k : ℤ}
    (h : n + m = k) (h' : n + 1 + m = k + 1)
    (x : (incl.op ⋙ SingularCohomology.cohomology R (ModuleCat.of R R) n).obj (op P.snd))
    (y : (incl.op ⋙ SingularCohomology.cohomology R (ModuleCat.of R R) m).obj (op Q.fst))
    (z : (SingularCohomology.cohomology R (ModuleCat.of R R) (n + 1)).obj (op Q))
    (hz : ((SingularCohomology.cohomology R (ModuleCat.of R R) (n + 1)).map f.op).hom z =
      ((SingularCohomology.δ R (ModuleCat.of R R) n).app (op P)).hom x) :
    ∃ w : (SingularCohomology.cohomology R (ModuleCat.of R R) (k + 1)).obj (op Q),
      ((SingularCohomology.cohomology R (ModuleCat.of R R) (k + 1)).map f.op).hom w =
        ((SingularCohomology.δ R (ModuleCat.of R R) k).app (op P)).hom
          (mulZ R P.snd h x (((incl.op ⋙ SingularCohomology.cohomology R (ModuleCat.of R R) m).map
            (P.map ≫ Hom.fst f).op).hom y)) ∧
      ((SingularCohomology.cohomology R (ModuleCat.of R R) (k + 1)).map (j Q).op).hom w =
        mulZ R Q.fst h' (((SingularCohomology.cohomology R (ModuleCat.of R R) (n + 1)).map
          (j Q).op).hom z) y := by
  have hk : m + n = k := (add_comm m n).trans h
  have hk' : m + (n + 1) = k + 1 := (add_comm m (n + 1)).trans h'
  have hs : (((n + 1) * m).negOnePow : ℤ) * m.negOnePow = (n * m).negOnePow := by
    rw [← Units.val_mul, ← Int.negOnePow_add, show (n + 1) * m + m = n * m + (m + m) by ring,
      Int.negOnePow_add, Int.negOnePow_even _ ⟨m, rfl⟩, mul_one]
  refine ⟨(((n + 1) * m).negOnePow : ℤ) • relCupZ R Q hk' y z, ?_, ?_⟩
  · rw [map_zsmul, map_relCupZ R P Q f hk' y z, hz, relCupZ_δ R P hk hk', smul_smul, hs,
      mulZ_comm R P.snd h hk, op_comp, Functor.map_comp]
    exact (map_zsmul ((SingularCohomology.δ R (ModuleCat.of R R) k).app (op P)).hom _ _).symm
  · rw [map_zsmul, relCupZ_restrict, mulZ_comm R Q.fst h' hk']

/-- Singular cohomology with coefficients in a commutative ring `R`, with the products of absolute
classes and relative classes that the product of singular cochains induces. -/
noncomputable def ordinaryWithCup (R : Type u) [CommRing R] : OrdinaryCohomologyWithCup.{u} R where
  A := SingularCohomology.cohomology R (ModuleCat.of R R)
  δ := SingularCohomology.δ R (ModuleCat.of R R)
  homotopy n _ _ _ _ h := SingularCohomology.homotopy R (ModuleCat.of R R) n h
  exact_left := SingularCohomology.exact_left R (ModuleCat.of R R)
  exact_mid := SingularCohomology.exact_mid R (ModuleCat.of R R)
  exact_right := SingularCohomology.exact_right R (ModuleCat.of R R)
  weakEquiv n _ _ f hf := SingularCohomology.weakEquiv R (ModuleCat.of R R) n f hf
  excision n X Y U h := SingularCohomology.excision R (ModuleCat.of R R) n X Y U h
  additive n _ X := SingularCohomology.additive X R (ModuleCat.of R R) n
  coeffEquiv := SingularCohomology.coeffEquiv R (ModuleCat.of R R)
  subsingleton_coeff := SingularCohomology.subsingleton_coeff R (ModuleCat.of R R)
  mul X _ _ _ h := mulZ R X h
  one := oneZ R
  one_mul X _ h x := one_relCupZ R (incl.obj X) h x
  mul_one X _ h x := mulZ_one R X h x
  mul_assoc X _ _ _ _ _ _ h₁ h₂ h₃ h₄ x y z := relCupZ_assoc R (incl.obj X) h₁ h₂ h₃ h₄ x y z
  mul_comm X _ _ _ h h' x y := mulZ_comm R X h h' x y
  map_mul f _ _ _ h x y := map_relCupZ R _ _ (incl.map f) h x y
  map_one f := map_oneZ R f
  δ_mul f _ _ _ h h' x y z := exists_δ_mulZ R f h h' x y z
  relCup P _ _ _ h := relCupZ R P h
  map_relCup f _ _ _ h x y := map_relCupZ R _ _ f h x y
  one_relCup P _ h y := one_relCupZ R P h y
  mul_relCup P _ _ _ _ _ _ h₁ h₂ h₃ h₄ x y z := relCupZ_assoc R P h₁ h₂ h₃ h₄ x y z
  relCup_restrict P _ _ _ h x y := relCupZ_restrict R P h x y
  relCup_δ P _ _ _ h h' x y := relCupZ_δ R P h h' x y

/-- On the classes of cocycles the product of the theory is the class of the product of cochains:
the value on a simplex is the product of the values on its front face and on its back face. -/
theorem ordinaryWithCup_relCup (R : Type u) [CommRing R] (P : TopPair.{u}) (p q : ℕ)
    (h : Int.ofNat p + Int.ofNat q = Int.ofNat (p + q))
    (x : (incl.op ⋙ (ordinaryWithCup R).A (Int.ofNat p)).obj (op P.fst))
    (y : ((ordinaryWithCup R).A (Int.ofNat q)).obj (op P)) :
    pairEquiv R P (p + q) ((ordinaryWithCup R).relCup P h x y) =
      cupRel R P.fst (absSet P.fst) (Set.range P.map) p q (absEquiv R P.fst p x)
        (pairEquiv R P q y) :=
  pairEquiv_relCupZ R P p q h x y

/-- A value: on the cylinder `S¹ × [0, 1]` relative to its two ends some product of an absolute
class of degree one and a relative class of degree one is not zero. -/
theorem exists_ordinaryWithCup_relCup_ne_zero (R : Type) [CommRing R] [Nontrivial R] :
    ∃ (x : (incl.op ⋙ (ordinaryWithCup R).A 1).obj (op (TopCat.of (Circle × unitInterval))))
      (y : ((ordinaryWithCup R).A (0 + 1)).obj (op (CupNonzero.P (TopCat.of Circle)))),
      (ordinaryWithCup R).relCup (CupNonzero.P (TopCat.of Circle)) rfl x y ≠ 0 := by
  obtain ⟨x, hx⟩ := CircleCohomology.exists_ne_zero R
  obtain ⟨a, ha⟩ := CupNonzero.relCupZ_ne_zero (TopCat.of Circle) x hx
  exact ⟨_, _, ha⟩

end SingularCup
