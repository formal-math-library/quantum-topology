import Canon.Lemmas.MainEquivalence.Coefficients.PolynomialTower
import Canon.Lemmas.MainEquivalence.Coefficients.ScalarKoszul

/-!
# De Rham complexes along affine spaces

Let `B` be a ring of polynomials in `n` variables over `S`. The derivatives along the variables act
on complexes of modules over the operators of `B`, and their Koszul complex is the de Rham complex
along the affine space, with the top forms in degree zero. The operators of `S` act on it.

## Main definitions

* `DerivedGeometry.IsMonomialBasis.deRham`: the de Rham complex.
-/

universe u

noncomputable section

open CategoryTheory
open SatakeTheory.CoarseFunctor.Spencer (relativeOperator)

namespace DerivedGeometry.IsMonomialBasis

variable {k S B : Type u} [CommRing k] [CommRing S] [CommRing B] [Algebra k S] [Algebra k B]
  [Algebra S B] [IsScalarTower k S B] {n : ℕ} {b : Module.Basis (Fin n →₀ ℕ) S B}
  (hb : IsMonomialBasis b) {D : Fin n → Derivation S B B}
  (hD : ∀ i j, D i (b (.single j 1)) = if i = j then 1 else 0)

variable (k) in
/-- **The de Rham complex along an affine space**, with the top forms in degree zero. -/
def deRham : CochainComplex (ModuleCat.{u} (differentialOperators k B)) ℤ ⥤
    CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ :=
  scalarKoszul (hb.operatorMap k).toRingHom (fun i => relativeOperator k S B (D i))
    (fun i P => hb.operatorMap_commute_derivative hD i P) fun i j => hb.derivative_commute hD i j

section Tower

variable {k S B : Type u} [Field k] [CommRing S] [CommRing B] [Algebra k S] [Algebra k B]
  [Algebra S B] [IsScalarTower k S B] {n : ℕ} {b : Module.Basis (Fin (n + 1) →₀ ℕ) S B}
  (hb : IsMonomialBasis b) {D : Fin (n + 1) → Derivation S B B}
  (hD : ∀ i j, D i (b (.single j 1)) = if i = j then 1 else 0)
  [Algebra (MvPolynomial (Fin n) S) B] [IsScalarTower k (MvPolynomial (Fin n) S) B]
  (hA : ∀ p : MvPolynomial (Fin n) S, algebraMap _ B p = otherVariables b p)
  {b₀ : Module.Basis ℕ (MvPolynomial (Fin n) S) B} (hb₀ : IsMonomialBasis b₀)
  (h₀ : ∀ i, b₀ i = b (.single 0 i)) {D₀ : Derivation (MvPolynomial (Fin n) S) B B}
  (hD₀ : ∀ x, D₀ x = D 0 x) (hD₁ : D₀ (b₀ 1) = 1)
  (hX : ∀ i j : Fin n, MvPolynomial.pderiv i (MvPolynomial.basisMonomials (Fin n) S
    (.single j 1)) = if i = j then 1 else 0)

include hA h₀ hD₀ in
/-- The de Rham complex along the first variable, then along the others. -/
theorem nonempty_cone_comp_deRham_iso :
    Nonempty (DerivedCategory.coneComplexes (hb₀.derivativeMap k hD₁) ⋙
      (isMonomialBasis_mvPolynomial (Fin n) S).deRham k hX ≅ hb.deRham k hD) := by
  have h₁ : (hb.operatorMap k).toRingHom = (hb₀.operatorMap k).toRingHom.comp
      ((isMonomialBasis_mvPolynomial (Fin n) S).operatorMap k).toRingHom :=
    RingHom.ext fun P => (hb.operatorMap_operatorMap hA hb₀ h₀ P).symm
  have h₂ : relativeOperator k (MvPolynomial (Fin n) S) B D₀ = relativeOperator k S B (D 0) :=
    Subtype.ext (LinearMap.ext hD₀)
  have h₃ (i : Fin n) : (hb₀.operatorMap k).toRingHom
      (relativeOperator k S (MvPolynomial (Fin n) S) (MvPolynomial.pderiv i)) =
        relativeOperator k S B (D i.succ) :=
    operatorMap_pderiv hA hb₀ h₀ hD i
  exact nonempty_coneCompScalarKoszulIso h₁ _ _ _ _ _ h₂ h₃

end Tower

end DerivedGeometry.IsMonomialBasis

end
