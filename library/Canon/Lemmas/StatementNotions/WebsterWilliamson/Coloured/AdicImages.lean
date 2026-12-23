import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.CoordinateImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightedCohomology

/-!
# Direct images in the `ℓ`-adic cohomology of webs

The products with Thom classes are direct images for the common zeros of coordinates. So they give
direct images for the pivots of webs. They commute with the Frobenius automorphism.

## Main definitions

* `WebsterWilliamson.QuotientStack.ChernClasses.coordinateImage`: the direct images for the common
  zeros of coordinates.

## Main results

* `WebsterWilliamson.QuotientStack.ChernClasses.gysinSum_frobenius`: the Frobenius automorphism.
-/

universe w

open CategoryTheory Abelian MvPolynomial StatementNotions.EtaleCohomology
open scoped DirectSum

noncomputable section

namespace WebsterWilliamson.QuotientStack.ChernClasses

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {b : ℤ} {ε : ℕ}

theorem mulPiece_mul {S : QuotientStack k} (χ χ' : Character S) (n : ℕ) (x : Piece F ℓ S b ε n) :
    c.mulPiece (χ * χ') n x = c.mulPiece χ n x + c.mulPiece χ' n x := by
  have hn : 2 * n + ε + 2 = 2 * (n + 1) + ε := by ring
  exact (congrArg (Ext.comp x · hn) (c.chern_mul χ χ' _)).trans (Ext.comp_add ..)

theorem mulSum_mul {S : QuotientStack k} (χ χ' : Character S) :
    c.mulSum (b := b) (ε := ε) (χ * χ') = c.mulSum χ + c.mulSum χ' := by
  refine DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun x ↦ ?_
  change c.mulSum (χ * χ') (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) n x) =
    c.mulSum χ (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) n x) +
      c.mulSum χ' (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b ε) n x)
  rw [mulSum_lof, mulSum_lof, mulSum_lof, ← map_add, mulPiece_mul]

theorem mulSum_div {S : QuotientStack k} (χ χ' : Character S) :
    c.mulSum (b := b) (ε := ε) (χ / χ') = c.mulSum χ - c.mulSum χ' :=
  (AddMonoidHom.mk' (fun χ : Additive (Character S) ↦ c.mulSum χ.toMul) fun χ χ' ↦
    c.mulSum_mul χ.toMul χ'.toMul).map_sub (.ofMul χ) (.ofMul χ')

variable (b) in
/-- Direct images for the common zeros of coordinates. -/
def coordinateImage (hε : ε ≤ 1) : (c.flagTheory b hε).CoordinateImage where
  push D := c.gysinSum D b ε
  pull_push D D' _ hφ _ hθ hc _ hβ hw hD y := c.pullSum_gysinSum D D' hφ hθ hc hβ hw hD y
  push_mul D ψ y := c.gysinSum_mulSum D ψ y
  push_pull D z :=
    c.gysinSum_pullSum D ((c.flagTheory b hε).eval (D.inflate ∘ D.weight)).toMonoidHom
      (fun i ↦ (c.flagTheory b hε).eval_X _ i) z
  mul_div := c.mulSum_div

theorem gysinPiece_frobeniusPiece {S : QuotientStack k} {U : OpenPart S} {m : ℕ}
    (D : U.Coordinates m) {n p : ℕ} (h : n + m = p) (y : Piece F ℓ (Weil.openSubstack U) b ε n) :
    c.gysinPiece D b ε h (frobeniusPiece y) = frobeniusPiece (c.gysinPiece D b ε h y) := by
  have h₁ : 2 * n + ε + 2 * m = 2 * p + ε := by rw [← h]; ring
  have key := supportImage_comp D.containsZeros (e := regularIso F U.isSmooth_inclusion ℓ)
    (τ := c.zerosClass D (b := b + n) (b' := b + p) (by rw [← h]; push_cast; ring)) (h := h₁)
      (regularIso F U.isSmooth_inclusion ℓ) (zero_add _) h₁ (zero_add _)
        (Ext.mk₀ (regularEnd F ℓ S)) y
  refine .trans (congrArg (c.gysinPiece D b ε h) (congrArg (Ext.comp · y (zero_add _)) ?_)) key
  exact (extMap_mk₀ ℤ_[ℓ] _ rfl).symm

/-- Direct images commute with the Frobenius automorphism. -/
theorem gysinSum_frobenius {S : QuotientStack k} {U : OpenPart S} {m : ℕ} (D : U.Coordinates m)
    (y : ⨁ n, Piece F ℓ (Weil.openSubstack U) b ε n) :
    c.gysinSum D b ε (DirectSum.lmap (fun _ ↦ frobeniusPiece) y) =
      DirectSum.lmap (fun _ ↦ frobeniusPiece) (c.gysinSum D b ε y) := by
  refine LinearMap.congr_fun (f := c.gysinSum D b ε ∘ₗ DirectSum.lmap fun _ ↦ frobeniusPiece)
    (g := (DirectSum.lmap fun _ ↦ frobeniusPiece) ∘ₗ c.gysinSum D b ε)
      (DirectSum.linearMap_ext _ fun n ↦ LinearMap.ext fun y ↦ ?_) y
  refine (congrArg (c.gysinSum D b ε) (DirectSum.lmap_lof _ n y)).trans (.trans ?_
    (congrArg (DirectSum.lmap _) (c.gysinSum_lof D b ε rfl y)).symm)
  rw [c.gysinSum_lof D b ε rfl, DirectSum.lmap_lof, gysinPiece_frobeniusPiece]

end WebsterWilliamson.QuotientStack.ChernClasses
