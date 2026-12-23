import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Projective
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.HomFinite

/-!
# The Euler form of tensor product algebras

Over a field the graded dimensions of the maps between projective modules of `T^lam` give a form
on `K₀(T^lam)` with values in Laurent polynomials.

## Main definitions

* `Canon.TensorProductAlgebra.eulerForm P lam`: the Euler form on `K₀(T^lam)`.
-/

noncomputable section

namespace Canon.TensorProductAlgebra

universe u v

open CategoryTheory

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) {ν : I →₀ ℕ}

/-- The graded dimension `∑ q ^ d dim Hom(X{d}, Y)` of the maps from `X` to `Y`, where a map of
degree `d` is a map of degree zero from the shift `X{d}` of `X` up by `d`. -/
def homDimension (X Y : GradedProjective (degreePiece P lam ν)) : LaurentPolynomial ℤ :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset (finite_finrank_hom_ne_zero P lam X Y).toFinset
    (fun d => (Module.finrank k ((GradedProjective.shift d).obj X ⟶ Y) : ℤ))
    fun _ hd => (Set.Finite.mem_toFinset _).2 (Nat.cast_ne_zero.1 hd)

lemma coeff_homDimension (X Y : GradedProjective (degreePiece P lam ν)) (d : ℤ) :
    (homDimension P lam X Y).coeff d =
      (GradedProjective.homRank (degreePiece_bddBelow P lam) X Y).coeff d :=
  rfl

lemma homDimension_congr {X X' Y Y' : GradedProjective (degreePiece P lam ν)} (e : X ≅ X')
    (e' : Y ≅ Y') : homDimension P lam X Y = homDimension P lam X' Y' :=
  LaurentPolynomial.ext fun d => by
    rw [coeff_homDimension, coeff_homDimension,
      GradedProjective.homRank_congr (degreePiece_bddBelow P lam) e e']

lemma homDimension_bicone_left {X X' : GradedProjective (degreePiece P lam ν)}
    (b : Limits.BinaryBicone X X') (hb : b.IsBilimit) (Y : GradedProjective (degreePiece P lam ν)) :
    homDimension P lam b.pt Y = homDimension P lam X Y + homDimension P lam X' Y :=
  LaurentPolynomial.ext fun d => by
    rw [coeff_homDimension, GradedProjective.homRank_bicone_left (degreePiece_fg P lam)
      (degreePiece_bddBelow P lam) b hb Y]
    rfl

lemma homDimension_bicone_right (X : GradedProjective (degreePiece P lam ν))
    {Y Y' : GradedProjective (degreePiece P lam ν)} (b : Limits.BinaryBicone Y Y')
    (hb : b.IsBilimit) :
    homDimension P lam X b.pt = homDimension P lam X Y + homDimension P lam X Y' :=
  LaurentPolynomial.ext fun d => by
    rw [coeff_homDimension, GradedProjective.homRank_bicone_right (degreePiece_fg P lam)
      (degreePiece_bddBelow P lam) X b hb]
    rfl

/-- The graded dimension of maps as a biadditive map on the Grothendieck group of one colour
content. -/
def homDimensionHom : GradedProjective.K0 (degreePiece P lam ν) →+
    GradedProjective.K0 (degreePiece P lam ν) →+ LaurentPolynomial ℤ :=
  SplitK0.lift
    (fun X => SplitK0.lift (fun Y => homDimension P lam X Y)
      (fun _ _ e => homDimension_congr P lam (Iso.refl X) e)
      (fun _ _ b hb => homDimension_bicone_right P lam X b hb))
    (fun _ _ e => SplitK0.hom_ext fun Y => (SplitK0.lift_of _ _ _ Y).trans <|
      (homDimension_congr P lam e (Iso.refl Y)).trans (SplitK0.lift_of _ _ _ Y).symm)
    (fun _ _ b hb => SplitK0.hom_ext fun Y => (SplitK0.lift_of _ _ _ Y).trans <|
      (homDimension_bicone_left P lam b hb Y).trans <|
        (congrArg₂ (· + ·) (SplitK0.lift_of _ _ _ Y).symm (SplitK0.lift_of _ _ _ Y).symm).trans
          rfl)

open scoped Classical in
/-- The Euler form `([X], [Y]) ↦ dim_q Hom(X, Y) = ∑ q ^ d dim Hom_d(X, Y)` on `K₀(T^lam)`,
biadditive, with modules of different colour contents orthogonal.



-/
def eulerForm : K0 P lam →+ K0 P lam →+ LaurentPolynomial ℤ :=
  DirectSum.toAddMonoid fun ν =>
    ((DFinsupp.evalAddMonoidHom ν :
        K0 P lam →+ GradedProjective.K0 (degreePiece P lam ν)).compHom').comp
      (homDimensionHom P lam)

end Canon.TensorProductAlgebra

end
