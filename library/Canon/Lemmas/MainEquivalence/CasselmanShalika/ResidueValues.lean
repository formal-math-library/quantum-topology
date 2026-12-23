import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLoopValues
import Canon.MainEquivalence.OrbitResidue

/-!
# Values of the sum of the residues

The sum of the residues of the simple root coordinates of the universal loop of an orbit does not
depend on the coefficients.

## Main results

* `HopfAlgebra.CellDatum.map_residueCharacter_eq`: one loop.
* `HopfAlgebra.CellDatum.map_sum_residueCharacter_eq`: several loops, and more parameters.
-/

universe u

open CategoryTheory MvPolynomial

namespace HopfAlgebra.CellDatum

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type u} {M N : Type*}
  [AddCommGroup M] [AddCommGroup N] (D : CellDatum k H ι M N) (b : D.P.Base)

/-- The sum of the residues does not depend on the coefficients. -/
theorem map_residueCharacter_eq (m : ι → ℤ) (ν : N) {R S : Type u} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S]
    {f : MvPolynomial (D.OrbitIndex b m ν) R →ₐ[k] MvPolynomial (D.OrbitIndex b m ν) S}
    (hf : ∀ i, f (X i) = X i) : f (D.residueCharacter b m ν R) = D.residueCharacter b m ν S := by
  rw [residueCharacter, residueCharacter, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg (·.coeff (-1)) (D.mapCoeff_orbitParameter b m ν f (fun _ => True)
    ⟨i, b.isPos_of_mem_support i.2⟩)
  simp only [hf] at this
  exact this

/-- The sum of all residues of several loops, over an extension of the coefficients by polynomials
in other parameters. -/
theorem map_sum_residueCharacter_eq {J : Type u} [Fintype J] {m : J → ι → ℤ} {ν : N}
    {A B A' B' T : CommAlgCat.{u} k} {f : A ⟶ B} {d : ℕ}
    {e : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (m j) ν) A) ⟶ A'}
    {a : CommAlgCat.of k (MvPolynomial (Σ j, D.OrbitIndex b (m j) ν) (MvPolynomial (Fin d) B)) ⟶ B'}
    {g : A' ⟶ T} {i : B' ⟶ T}
    (h : CommAlgCat.ofHom (mapAlgHom ((IsScalarTower.toAlgHom k B (MvPolynomial (Fin d) B)).comp
      f.hom)) ≫ a ≫ i = e ≫ g) (φ : A) :
    g (e (C φ + ∑ j, rename (Sigma.mk j) (D.residueCharacter b (m j) ν A) :
      MvPolynomial (Σ j, D.OrbitIndex b (m j) ν) A)) =
      i (a (C (C (f φ)) + ∑ j, rename (Sigma.mk j) (D.residueCharacter b (m j) ν _) :
        MvPolynomial (Σ j, D.OrbitIndex b (m j) ν) (MvPolynomial (Fin d) B))) := by
  let t : A →ₐ[k] MvPolynomial (Fin d) B := (IsScalarTower.toAlgHom k B _).comp f.hom
  refine (congr($(h.symm) _)).trans (congrArg (fun x => i (a x)) ?_)
  refine (map_add (mapAlgHom t) _ _).trans (congrArg₂ (· + ·) (map_C _ _)
    ((map_sum (mapAlgHom t) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)))
  refine (map_rename _ _ _).trans (congrArg (rename _) ?_)
  exact D.map_residueCharacter_eq b (m j) ν (f := mapAlgHom t) fun i => map_X _ i

end HopfAlgebra.CellDatum
