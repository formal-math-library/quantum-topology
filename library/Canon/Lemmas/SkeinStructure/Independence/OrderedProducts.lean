/-
Independence of the ordered products of the elements P_x of the skein algebra of the torus.
-/
import Canon.Lemmas.SkeinStructure.Independence.Monomials
import Canon.Lemmas.SkeinStructure.Independence.Skein
import Mathlib.Data.Prod.Lex

/-!
# Ordered products of a family with brackets

Acting on the skein of the solid torus, a family with the bracket of the torus whose member at
`(1, 0)` is `P_(1,0)` and whose member at `(0, 1)` has the images of the Schur functions as
eigenvectors, with eigenvalues affine in the sum of the powers of the contents, satisfies the
hypotheses of `SkeinStructure.IsFockAction`: its ordered products are linearly independent.

## Main results

* `SkeinStructure.isFockAction_boundaryAction`: the action is a Fock representation.
* `SkeinStructure.linearIndependent_orderedProducts`: the ordered products are independent.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.FramedAnnulus SymmetricFunction

variable {K : Type*} [Field K] {v s q : Kˣ}

/-- A family with brackets, whose members at `(1, 0)` and `(0, 1)` act on the images of the Schur
functions under an injective homomorphism as the longitude and with eigenvalues affine in the sum
of the powers of the contents, acts on the skein of the solid torus as a Fock representation. -/
theorem isFockAction_boundaryAction (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) {W : ℤ × ℤ → TorusAlgebra v s}
    (hW : ∀ x y, W x * W y - W y * W x =
      EllipticHall.qDiff s (EllipticHall.det x y) • W (x + y))
    (h10 : W (1, 0) = TorusAlgebra.decorate _ _ _ 1 (powerSum v s 1))
    {ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s} (hι : Function.Injective ι)
    (hcore : ι (complete K 1) = closure _ _ _ (n := 1) []) {α β : K} (hβ : β ≠ 0)
    (h01 : ∀ μ : YoungDiagram, boundaryAction v s (W (0, 1)) (ι (schur K μ)) =
      (α + β * ∑ a ∈ μ.cells, ((q ^ ((a.2 : ℤ) - a.1) : Kˣ) : K)) • ι (schur K μ)) :
    IsFockAction s q (fun x => boundaryAction v s (W x)) (fun μ => ι (schur K μ)) α β :=
  { s_order := hs
    q_order := hq
    coeff_ne_zero := hβ
    bracket := bracket_boundaryAction hW
    independent := linearIndependent_comp_schur hι
    apply_longitude := fun μ => by
      simp only [h10]
      exact boundaryAction_longitude_schur v s ι hcore μ
    apply_meridian := h01 }

/-- A family with brackets has independent ordered products when its members at `(1, 0)` and
`(0, 1)` act on the images of the Schur functions under an injective homomorphism as the longitude
and with eigenvalues affine in the sum of the powers of the contents. -/
theorem linearIndependent_orderedProducts [CharZero K] (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    (hq : ∀ n : ℤ, n ≠ 0 → q ^ n ≠ 1) {W : ℤ × ℤ → TorusAlgebra v s}
    (hW : ∀ x y, W x * W y - W y * W x =
      EllipticHall.qDiff s (EllipticHall.det x y) • W (x + y))
    (h10 : W (1, 0) = TorusAlgebra.decorate _ _ _ 1 (powerSum v s 1))
    {ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s} (hι : Function.Injective ι)
    (hcore : ι (complete K 1) = closure _ _ _ (n := 1) []) {α β : K} (hβ : β ≠ 0)
    (h01 : ∀ μ : YoungDiagram, boundaryAction v s (W (0, 1)) (ι (schur K μ)) =
      (α + β * ∑ a ∈ μ.cells, ((q ^ ((a.2 : ℤ) - a.1) : Kˣ) : K)) • ι (schur K μ))
    (r : ℤ × ℤ → ℤ × ℤ → Prop) [Std.Antisymm r] :
    LinearIndependent K fun l : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} =>
      (l.1.map W).prod := by
  exact linearIndependent_prod_of_boundaryAction
    (ι := {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l}) (l := Subtype.val)
    ((isFockAction_boundaryAction hs hq hW h10 hι hcore hβ h01).linearIndependent_sorted r)

end SkeinStructure
