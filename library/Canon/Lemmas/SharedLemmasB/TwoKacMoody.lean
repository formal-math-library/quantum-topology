/-
Rouquier's 2-Kac–Moody algebra of a root datum and the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.RootDatumAlgebra
import Canon.Lemmas.KacMoody.Brundan.Isomorphism

/-!
# The two 2-categories that categorify a quantum group

The library has the 2-Kac–Moody algebra of a root datum, after Rouquier
(`Matrix.RootDatumOfType.twoKacMoodyAlgebra`), and the 2-category of Khovanov and Lauda with
bubble parameters (`KacMoody.U`).  For the root datum of a Cartan datum they are isomorphic, by
Brundan's theorem.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

namespace SharedLemmasB

/-- The 2-Kac–Moody algebra of a root datum is isomorphic to the 2-category of Khovanov and Lauda,
by a strict 2-functor that is linear on the 2-morphisms and keeps the weights and the generating
1-morphisms. -/
theorem exists_isIsomorphism_twoKacMoodyAlgebra {I : Type u} {X : Type v} {Y : Type*}
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y]
    [Module.Finite ℤ Y] (C : QuantumGroup.CartanDatum I)
    (D : C.cartan.RootDatumOfType X Y) (k : Type w) [Field k]
    (Q : I → I → MvPolynomial (Fin 2) k) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1) (c : X → I → kˣ)
    (hc : ∀ lam i j, c (lam + D.root j) i = t i j * c lam i)
    [Fact (KacMoody.IsBubbleCompatible D.root D.corootPairing Q c)] :
    ∃ Φ : StrictPseudofunctor (D.twoKacMoodyAlgebra k Q)
        (KacMoody.U k D.root D.corootPairing Q c),
      Φ.IsIsomorphism ∧
      (∀ (a b : D.twoKacMoodyAlgebra k Q) (f g : a ⟶ b) (r : k) (η θ : f ⟶ g),
        Φ.map₂ (r • η + θ) = r • Φ.map₂ η + Φ.map₂ θ) ∧
      ∀ lam : X, Φ.obj (Matrix.RootDatumOfType.twoKacMoodyAlgebra.obj D k Q lam) =
        KacMoody.U.obj k D.root D.corootPairing Q c lam := by
  have hα : ∀ i j, D.corootPairing i (D.root j) = C.cartan i j := D.pairing_coroot_root
  have h := KacMoody.exists_strictPseudofunctor_bijective_of_scalars C D.root
    D.corootPairing hα k Q hQ₀ hQsymm hQ t ht ht₁ c hc
  obtain ⟨Φ, h1, h2, -, h3, -⟩ := h
  exact ⟨Φ, h1, h2, h3⟩

end SharedLemmasB
