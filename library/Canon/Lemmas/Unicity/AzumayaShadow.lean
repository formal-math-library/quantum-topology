/-
The unicity theorem for affine almost Azumaya algebras in terms of classical shadows.
-/
import Canon.Lemmas.Unicity.AlmostAzumaya
import Canon.Lemmas.MatrixRep.ClassicalShadow

/-!
# Affine almost Azumaya algebras: unicity in terms of classical shadows

For an affine almost Azumaya algebra `A` over an algebraically closed field, this file puts
`Unicity.unicity_of_isAffineAlmostAzumaya` in the form of Korinman's statement of the unicity
theorem for representations: the centre is a domain, the PI-degree is positive and its square
is the rank of `A` over the centre, the classical shadow map is onto the maximal spectrum of the
centre, no irreducible representation has dimension more than the PI-degree, and over a dense
open set the classical shadow determines the representation, which has dimension the PI-degree,
and modules with a central character there are semisimple.

## Main results

* `Unicity.rankOverCenter_eq_piDegree_sq`: the centre is a domain, the PI-degree is positive,
  and the rank over the centre is the square of the PI-degree.
* `Unicity.classicalShadow_unicity`: the unicity theorem in terms of classical shadows.
-/

namespace Unicity

universe u v w

/-- **PI-degree and rank of an affine almost Azumaya algebra.**  For an affine almost Azumaya
algebra over an algebraically closed field the centre is a domain, the PI-degree is positive,
and the rank of the algebra over its centre is the square of the PI-degree. -/
theorem rankOverCenter_eq_piDegree_sq (k : Type u) (A : Type v) [Field k] [IsAlgClosed k]
    [Ring A] [Algebra k A] (hA : IsAffineAlmostAzumaya k A) :
    IsDomain (Subalgebra.center k A) ∧ 0 < Ring.piDegreeB A ∧
      Ring.rankOverCenterB A = ((Ring.piDegreeB A ^ 2 : ℕ) : Cardinal) := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := hA
  obtain ⟨N, c, hNpos, -, hrank, -⟩ := exists_irrep_unicity.{u, v, 0} k A hp
  have hD : Ring.piDegreeB A = N := piDegree_eq_of_rankOverCenter_eq hrank
  rw [hD]
  exact ⟨center_isDomain_of_prime hp, hNpos, hrank⟩

/-- **Unicity for affine almost Azumaya algebras, in terms of classical shadows.**  Let `A` be an
affine almost Azumaya algebra over an algebraically closed field `k`, with centre `Z`.  The
classical shadow map, from the classes of irreducible representations of `A` to the maximal
spectrum of `Z`, is onto; no irreducible representation has dimension more than the PI-degree of
`A`; and there is a dense open set `U` of maximal ideals of `Z` such that two classes with the
same classical shadow in `U` are equal and have dimension the PI-degree, and such that every
module on which `Z` acts through a character whose kernel is a point of `U` is semisimple. -/
theorem classicalShadow_unicity (k : Type u) (A : Type v) [Field k] [IsAlgClosed k]
    [Ring A] [Algebra k A] (hA : IsAffineAlmostAzumaya k A) :
    Function.Surjective (MatrixRep.Irrep.classicalShadow (k := k) (R := A)) ∧
      (∀ x : MatrixRep.Irrep k A, x.dim ≤ Ring.piDegreeB A) ∧
      ∃ U : Set (MaximalSpectrum (Subalgebra.center k A)), IsOpen U ∧ Dense U ∧
        (∀ x₁ x₂ : MatrixRep.Irrep k A, x₁.classicalShadow = x₂.classicalShadow →
          x₁.classicalShadow ∈ U → x₁ = x₂ ∧ x₁.dim = Ring.piDegreeB A) ∧
        ∀ (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
          (τ : Subalgebra.center k A →ₐ[k] k),
          (∀ (z : Subalgebra.center k A) (m : M), (z : A) • m = τ z • m) →
          (∃ y ∈ U, y.asIdeal = RingHom.ker (τ : Subalgebra.center k A →+* k)) →
          IsSemisimpleModule A M := by
  obtain ⟨hsurj, hle, U, hUo, hUd, huniq, hss⟩ := unicity_of_isAffineAlmostAzumaya.{u, v, w} k A hA
  refine ⟨fun m => ?_, hle, U, hUo, hUd, fun x₁ x₂ h12 h1 => ?_, fun M _ _ _ _ τ hchar hτ => ?_⟩
  · obtain ⟨x, hx⟩ := hsurj m
    exact ⟨x, (MatrixRep.Irrep.classicalShadow_eq_kerMaximal x).trans hx⟩
  · rw [MatrixRep.Irrep.classicalShadow_eq_kerMaximal] at h1
    rw [MatrixRep.Irrep.classicalShadow_eq_kerMaximal,
      MatrixRep.Irrep.classicalShadow_eq_kerMaximal] at h12
    exact huniq x₁ x₂ h12 h1
  · obtain ⟨y, hyU, hy⟩ := hτ
    have hy' : y = AlgHom.kerMaximal k (Subalgebra.center k A) τ := MaximalSpectrum.ext hy
    exact hss M τ hchar (hy' ▸ hyU)

end Unicity
