import Canon.Lemmas.Unicity.Generic
import Canon.RingTheory.AlmostAzumaya
import Canon.RingTheory.PIDegree

/-!
# Irreducible representations of an affine almost Azumaya algebra

Let `A` be an affine almost Azumaya algebra over an algebraically closed field `k`, with centre
`Z`. Sending a class of irreducible representations to the kernel of its central character gives
a map to the maximal spectrum of `Z`. This file proves that the map is onto, that the dimension
of an irreducible representation is at most the PI-degree of `A`, and that there is a dense open
subset of the maximal spectrum over which the fibres are single classes, of dimension the
PI-degree, and over which every module with a central character is semisimple. It is the
statement of `Unicity.exists_irrep_unicity` in terms of `IsAffineAlmostAzumaya`, `Ring.piDegreeB`
and the maximal spectrum.

## Main results

* `Unicity.piDegree_eq_of_rankOverCenter_eq`
* `Unicity.unicity_of_isAffineAlmostAzumaya`
-/

namespace Unicity

universe u v w

/-- A ring whose rank over its centre is the square of a natural number `N` has PI-degree `N`. -/
theorem piDegree_eq_of_rankOverCenter_eq {R : Type*} [Ring R] {N : ℕ}
    (h : Ring.rankOverCenterB R = ((N ^ 2 : ℕ) : Cardinal)) : Ring.piDegreeB R = N := by
  rw [Ring.piDegreeB, h, Cardinal.toNat_natCast, Nat.sqrt_eq']

/-- **Irreducible representations of an affine almost Azumaya algebra.** Let `A` be an affine
almost Azumaya algebra over an algebraically closed field `k`, with centre `Z`. The map sending a
class of irreducible representations to the kernel of its central character is onto the maximal
spectrum of `Z`; no irreducible representation has dimension more than the PI-degree of `A`; and
there is a dense open set `U` of maximal ideals of `Z` such that two classes with the same image
in `U` are equal and have dimension the PI-degree, and such that every module on which `Z` acts
through a character with kernel in `U` is semisimple. -/
theorem unicity_of_isAffineAlmostAzumaya (k : Type u) (A : Type v) [Field k] [IsAlgClosed k]
    [Ring A] [Algebra k A] (hA : IsAffineAlmostAzumaya k A) :
    Function.Surjective
        (fun x : MatrixRep.Irrep k A => AlgHom.kerMaximal k _ x.centralCharacter) ∧
      (∀ x : MatrixRep.Irrep k A, x.dim ≤ Ring.piDegreeB A) ∧
      ∃ U : Set (MaximalSpectrum (Subalgebra.center k A)), IsOpen U ∧ Dense U ∧
        (∀ x₁ x₂ : MatrixRep.Irrep k A,
          AlgHom.kerMaximal k _ x₁.centralCharacter = AlgHom.kerMaximal k _ x₂.centralCharacter →
          AlgHom.kerMaximal k _ x₁.centralCharacter ∈ U →
          x₁ = x₂ ∧ x₁.dim = Ring.piDegreeB A) ∧
        (∀ (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
          (τ : Subalgebra.center k A →ₐ[k] k),
          (∀ (z : Subalgebra.center k A) (m : M), (z : A) • m = τ z • m) →
          AlgHom.kerMaximal k _ τ ∈ U → IsSemisimpleModule A M) := by
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := hA
  have : IsDomain (Subalgebra.center k A) := center_isDomain_of_prime hp
  have : Algebra.FiniteType k (Subalgebra.center k A) := by
    obtain ⟨s, hs⟩ := hfin
    exact finiteType_center_of_span_eq_top k A s hs
  obtain ⟨N, c, hNpos, hc, hrank, hsurj, hle, huniq, hss⟩ := exists_irrep_unicity.{u, v, w} k A hp
  have hD : Ring.piDegreeB A = N := piDegree_eq_of_rankOverCenter_eq hrank
  rw [hD]
  refine ⟨fun m => ?_, hle, {m | c ∉ m.asIdeal}, isOpen_setOf_notMem_asIdeal _ c,
    dense_setOf_notMem_asIdeal k _ hc, fun x₁ x₂ h12 h1 => ?_, fun M _ _ _ _ τ hchar hτ => ?_⟩
  · obtain ⟨τ, rfl⟩ := surjective_kerMaximal k _ m
    obtain ⟨y, rfl⟩ := hsurj τ
    exact ⟨y, rfl⟩
  · exact huniq x₁ x₂ (injective_kerMaximal k _ h12) h1
  · exact hss M τ hchar hτ

end Unicity
