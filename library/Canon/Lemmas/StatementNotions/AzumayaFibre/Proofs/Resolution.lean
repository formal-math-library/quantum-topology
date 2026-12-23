/-
The exact sequences of the irreducible representations of the classical group.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.Independence

/-!
# Exact sequences from Weyl modules

The pull-back `F` of an irreducible representation of the classical group has an exact sequence
`0 → F → V' → V → F` of objects of finite rank with a derivation of the quantum group at `q`.  At
the central parameters the derivation acts through a basis of Serre's Lie algebra, which is the same
for all representations.

## Main results

* `StatementNotions.AzumayaFibre.exists_basis_resolution`: the exact sequences.
* `StatementNotions.AzumayaFibre.exists_resolution`: the basis is independent modulo the centre.
-/

open CategoryTheory QuantumGroup StatementNotions.SmallHopf Canon.SerreAlgebra
open ReductiveDatum envelopingAlgebra
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

namespace StatementNotions.AzumayaFibre

/-- The centre of Serre's Lie algebra is trivial. -/
theorem toLieAlgebra_eq_zero {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : ∀ y : Matrix.ToLieAlgebra ℂ C.cartan, ⁅x, y⁆ = 0) : x = 0 := by
  have hD := C.isFiniteType_toOther hC
  have : FiniteDimensional ℂ (C.toOther.lieAlgebra ℂ) := finiteDimensional (k := ℂ) hD
  have := isKilling (k := ℂ) hD
  have h : (x : C.toOther.lieAlgebra ℂ) ∈ LieAlgebra.center ℂ (C.toOther.lieAlgebra ℂ) :=
    fun y => (lie_skew y x).symm.trans (neg_eq_zero.2 (hx y))
  rwa [LieAlgebra.center_eq_bot] at h

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The exact sequences of the irreducible representations of the classical group**, with a basis
of Serre's Lie algebra. -/
theorem exists_basis_resolution {w : List I} (hw : G.cartan.IsLongestWord w) :
    ∃ b : Module.Basis ((Fin w.length ⊕ Fin w.length) ⊕ I) ℂ
        (Matrix.ToLieAlgebra ℂ G.cartan.cartan),
      ∀ (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V], Hopf.IsIrreducibleRep L.ρ →
        ∃ (V' V : FreeLusztigRep G ℂ q) (β : pullFree hq.1 L ⟶ V') (α : V' ⟶ V)
          (γ : V ⟶ pullFree hq.1 L) (s : L.V →ₗ[ℂ] V.obj.V)
          (d : Uq.deConciniKacSpecialization ℂ G.cartan q →ₗ[ℂ] L.V →ₗ[ℂ] V'.obj.V),
          Function.Injective β.hom.1 ∧ Function.Exact β.hom.1 α.hom.1 ∧
          Function.Exact α.hom.1 γ.hom.1 ∧ (∀ v, γ.hom.1 (s v) = v) ∧
          (∀ x y, d (x * y) = rep V' (specToSmallHopf G q x) ∘ₗ d y +
            Uq.counitSpec ℂ G.cartan q y • d x) ∧
          (∀ x, α.hom.1 ∘ₗ d x = rep V (specToSmallHopf G q x) ∘ₗ s -
            Uq.counitSpec ℂ G.cartan q x • s) ∧
          ∀ j v, d (centralParameter G q w j) v =
            β.hom.1 (L.ρ (ι G ℂ (serreMap G (b j))) v) := by
  obtain ⟨b, hb⟩ := exists_basis_hasDerivative q hw
  refine ⟨b, fun L _ hL => ?_⟩
  obtain ⟨T⟩ := nonempty_formLattice hq.1 L hL
  obtain ⟨V', V, β, α, γ, s, d, h1, h2, h3, h4, h5, h6, h7⟩ := T.exists_linear_sequence
  refine ⟨V', V, β, α, γ, s, d, h1, h2, h3, h4, h5, h6, fun j v => ?_⟩
  obtain ⟨u, hu, h⟩ := hb j
  exact hu ▸ h7 _ _ (h L T) v

/-- **The exact sequences of the irreducible representations of the classical group.**  The elements
of the Lie algebra are independent modulo the centre. -/
theorem exists_resolution {w : List I} (hw : G.cartan.IsLongestWord w) :
    ∃ z : (Fin w.length ⊕ Fin w.length) ⊕ I → G.lieAlgebra ℂ,
      (∀ c : (Fin w.length ⊕ Fin w.length) ⊕ I → ℂ,
        (∀ (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] (y : G.lieAlgebra ℂ),
          L.ρ (ι G ℂ ⁅∑ j, c j • z j, y⁆) = 0) → c = 0) ∧
      ∀ (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V], Hopf.IsIrreducibleRep L.ρ →
        ∃ (V' V : FreeLusztigRep G ℂ q) (β : pullFree hq.1 L ⟶ V') (α : V' ⟶ V)
          (γ : V ⟶ pullFree hq.1 L) (s : L.V →ₗ[ℂ] V.obj.V)
          (d : Uq.deConciniKacSpecialization ℂ G.cartan q →ₗ[ℂ] L.V →ₗ[ℂ] V'.obj.V),
          Function.Injective β.hom.1 ∧ Function.Exact β.hom.1 α.hom.1 ∧
          Function.Exact α.hom.1 γ.hom.1 ∧ (∀ v, γ.hom.1 (s v) = v) ∧
          (∀ x y, d (x * y) = rep V' (specToSmallHopf G q x) ∘ₗ d y +
            Uq.counitSpec ℂ G.cartan q y • d x) ∧
          (∀ x, α.hom.1 ∘ₗ d x = rep V (specToSmallHopf G q x) ∘ₗ s -
            Uq.counitSpec ℂ G.cartan q x • s) ∧
          ∀ j v, d (centralParameter G q w j) v = β.hom.1 (L.ρ (ι G ℂ (z j)) v) := by
  obtain ⟨b, hb⟩ := exists_basis_resolution (G := G) (q := q) hw
  refine ⟨_, fun c hc => ?_, hb⟩
  obtain ⟨L, _, -, hL⟩ := exists_injective_serreHom hq.1
  have h0 : ∑ j, c j • b j = 0 := toLieAlgebra_eq_zero G.isFiniteType fun y => hL (by
    rw [map_zero]
    refine Eq.trans ?_ (hc L (serreMap G y))
    change L.ρ (ι G ℂ (serreMap G ⁅∑ j, c j • b j, y⁆)) = _
    rw [LieHom.map_lie, map_sum]
    simp only [map_smul])
  exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent c h0)

end StatementNotions.AzumayaFibre

end
