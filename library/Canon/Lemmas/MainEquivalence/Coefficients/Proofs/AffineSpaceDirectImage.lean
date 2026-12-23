import Canon.Lemmas.MainEquivalence.Coefficients.PolynomialTower
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.LineDirectImage
import Canon.Lemmas.MainEquivalence.Coefficients.RelativeDeRham

/-!
# Direct images along affine spaces

Let `B` be the ring of polynomials in `n` variables over a smooth algebra `S` over a field of
characteristic zero. The direct image of a complex of modules over the operators of `B` is the
Koszul complex of the derivatives along the variables; the operators of `S` act on coefficients.

## Main results

* `DerivedGeometry.IsMonomialBasis.nonempty_directImage_iso_koszul`: the direct image.
-/

universe u

noncomputable section

open CategoryTheory Limits
open SatakeTheory.CoarseFunctor.Joint

namespace DerivedGeometry.IsMonomialBasis

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S]

/-- **The direct image along an affine space** is the Koszul complex of the derivatives along the
variables. -/
theorem nonempty_directImage_iso_koszul (n : ℕ) {B : Type u} [CommRing B] [Algebra k B]
    [Algebra S B] [IsScalarTower k S B] {b : Module.Basis (Fin n →₀ ℕ) S B} (hb : IsMonomialBasis b)
    {D : Fin n → Derivation S B B} (hD : ∀ i j, D i (b (.single j 1)) = if i = j then 1 else 0)
    {f : S →ₐ[k] B} (hf : ∀ s, algebraMap S B s = f s) :
    Nonempty (DerivedCategory.Q ⋙ directImage f ⋙ shiftFunctor _ (n : ℤ) ≅
      hb.deRham k hD ⋙ DerivedCategory.Q) := by
  induction n generalizing B with
  | zero =>
    have : Module.Free S B := .of_basis b
    obtain ⟨i⟩ := nonempty_directImage_iso_restrictAlong hf hb.operatorMap_smul_transferUnit
      hb.bijective_smul_transferUnit
    exact ⟨Functor.isoWhiskerLeft DerivedCategory.Q (Functor.isoWhiskerLeft (directImage f)
      (shiftFunctorZero _ ℤ) ≪≫ i) ≪≫ (hb.restrictOperators k).mapDerivedCategoryFactors⟩
  | succ n ih =>
    let A := MvPolynomial (Fin n) S
    let : Algebra A B := (otherVariables b).toRingHom.toAlgebra
    have hA (p : A) : algebraMap A B p = otherVariables b p := rfl
    have hS (s : S) : algebraMap A B (algebraMap S A s) = algebraMap S B s :=
      (otherVariables b).commutes s
    have : IsScalarTower S A B := .of_algebraMap_eq fun s => (hS s).symm
    have : IsScalarTower k A B := .of_algebraMap_eq fun c => by
      rw [IsScalarTower.algebraMap_apply k S A, hS, ← IsScalarTower.algebraMap_apply]
    have : Algebra.Smooth S A := (isMonomialBasis_mvPolynomial (Fin n) S).smooth
    have : Algebra.Smooth k A := .comp k S A
    have : Algebra.Smooth S B := hb.smooth
    have : Algebra.Smooth k B := .comp k S B
    obtain ⟨b₀, hb₀, h₀⟩ := hb.exists_basis_nat hA
    obtain ⟨D₀, hD₀⟩ := exists_derivation_eq (D := D 0) hA fun j => by
      rw [hD, if_neg j.succ_ne_zero.symm]
    have hD₁ : D₀ (b₀ 1) = 1 := by rw [hD₀, h₀, hD, if_pos rfl]
    let g : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
    let f' : S →ₐ[k] A := IsScalarTower.toAlgHom k S A
    obtain rfl : f = g.comp f' := AlgHom.ext fun s => (hf s).symm.trans (hS s).symm
    obtain ⟨i₁⟩ := hb₀.nonempty_directImage_shift_iso hD₁ (f := g) fun _ => rfl
    have hX (i j : Fin n) : MvPolynomial.pderiv i (MvPolynomial.basisMonomials (Fin n) S
        (.single j 1)) = if i = j then 1 else 0 :=
      (MvPolynomial.pderiv_X i j).trans (by simp [Pi.single_apply, eq_comm])
    obtain ⟨i₂⟩ := ih (isMonomialBasis_mvPolynomial (Fin n) S) hX (f := f') fun _ => rfl
    obtain ⟨i₃⟩ : Nonempty (DerivedCategory.coneComplexes (hb₀.derivativeMap k hD₁) ⋙
        (isMonomialBasis_mvPolynomial (Fin n) S).deRham k hX ≅ hb.deRham k hD) :=
      hb.nonempty_cone_comp_deRham_iso hD hA hb₀ h₀ hD₀ hD₁ hX
    have hn : (1 : ℤ) + n = (n + 1 : ℕ) := by push_cast; ring
    let e : directImage (g.comp f') ⋙ shiftFunctor _ ((n + 1 : ℕ) : ℤ) ≅
        (directImage g ⋙ shiftFunctor _ (1 : ℤ)) ⋙ directImage f' ⋙ shiftFunctor _ (n : ℤ) :=
      Functor.isoWhiskerRight (directImageComp f' g) _ ≪≫
        Functor.isoWhiskerLeft (directImage g ⋙ directImage f') (shiftFunctorAdd' _ _ _ _ hn) ≪≫
        Functor.isoWhiskerLeft (directImage g) (Functor.isoWhiskerRight
          ((directImage f').commShiftIso (1 : ℤ)).symm (shiftFunctor _ (n : ℤ)))
    exact ⟨Functor.isoWhiskerLeft DerivedCategory.Q (e ≪≫ Functor.isoWhiskerRight i₁ _) ≪≫
      Functor.isoWhiskerRight (DerivedCategory.coneDerivedFactors (hb₀.derivativeMap k hD₁))
        (directImage f' ⋙ shiftFunctor _ (n : ℤ)) ≪≫
      Functor.isoWhiskerLeft (DerivedCategory.coneComplexes (hb₀.derivativeMap k hD₁)) i₂ ≪≫
      Functor.isoWhiskerRight i₃ DerivedCategory.Q⟩

end DerivedGeometry.IsMonomialBasis

end
