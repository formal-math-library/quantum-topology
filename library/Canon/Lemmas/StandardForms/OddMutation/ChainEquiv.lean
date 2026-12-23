/-
An isomorphism of odd Khovanov complexes from ranks and homology.
-/
import Canon.Khovanov.Odd.SignAssignment
import Canon.Lemmas.Khovanov.Odd.ChainBasis
import Canon.Lemmas.Khovanov.Odd.DifferentialSquare
import Canon.Lemmas.Khovanov.Odd.EdgeDegree
import Canon.Lemmas.StandardForms.OddMutation.FreeComplex

/-!
# Isomorphic complexes from isomorphic homology

Two odd Khovanov complexes over the integers with anticommuting signs, equal ranks in every
bidegree and isomorphic homology in every bidegree are isomorphic, with both gradings.

* `StandardForms.OddMutation.exists_chainEquiv`.
-/

open Diagram OddKhovanov

noncomputable section

namespace StandardForms.OddMutation

/-- **Ranks and homology give the complex.**  Codes with anticommuting signs whose chains have
equal ranks and whose homologies are isomorphic, in every bidegree, have complexes related by a
linear equivalence of the chain groups that keeps both gradings. -/
theorem exists_chainEquiv {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    {a : Arrows P} {a' : Arrows P'} {ε : OddKhovanov.Edge P → ℤˣ}
    {ε' : OddKhovanov.Edge P' → ℤˣ} (hε : IsAnticommuting a ε) (hε' : IsAnticommuting a' ε')
    (hrank : ∀ i j : ℤ, Module.finrank ℤ (chainPiece ℤ P o i j) =
      Module.finrank ℤ (chainPiece ℤ P' o' i j))
    (hH : ∀ i j : ℤ, Nonempty (homology ℤ P o a ε i j ≃+ homology ℤ P' o' a' ε' i j)) :
    ∃ e : ChainGroup ℤ P ≃ₗ[ℤ] ChainGroup ℤ P',
      (∀ i j : ℤ, (chainPiece ℤ P o i j).map e.toLinearMap = chainPiece ℤ P' o' i j) ∧
        e.toLinearMap ∘ₗ differential ℤ a ε = differential ℤ a' ε' ∘ₗ e.toLinearMap := by
  let deg : ∀ (Q : PD), Q.Orientation → KhovanovB.EnhancedState Q → ℤ × ℤ := fun Q q x =>
    (x.height - (Finset.univ.filter fun c => Q.sign q c = -1).card,
      x.qDegree + (Finset.univ.filter fun c => Q.sign q c = 1).card -
        2 * (Finset.univ.filter fun c => Q.sign q c = -1).card)
  have hmem : ∀ (Q : PD) (q : Q.Orientation) (i j : ℤ) (f : ∀ s, CircleExterior ℤ Q s),
      f ∈ chainPiece ℤ Q q i j ↔
        ∀ x, (KhovanovOdd.chainBasis ℤ Q).repr f x ≠ 0 → deg Q q x = (i, j) := fun Q q i j f => by
    rw [KhovanovOdd.mem_chainPiece_iff]
    refine forall₂_congr fun x _ => ?_
    simp only [deg, Prod.ext_iff]
    omega
  have hcard : ∀ p, Nat.card {x // deg P o x = p} = Nat.card {x // deg P' o' x = p} := by
    rintro ⟨i, j⟩
    have h := hrank i j
    rwa [KhovanovOdd.finrank_of_mem_iff_repr (KhovanovOdd.chainBasis ℤ P) _ _ (hmem P o i j),
      KhovanovOdd.finrank_of_mem_iff_repr (KhovanovOdd.chainBasis ℤ P') _ _ (hmem P' o' i j)] at h
  obtain ⟨e, he, hcomm⟩ := exists_linearEquiv_of_homology (KhovanovOdd.chainBasis ℤ P)
    (KhovanovOdd.chainBasis ℤ P') (deg P o) (deg P' o') (differential ℤ a ε)
    (differential ℤ a' ε') (chainPiece ℤ P o) (chainPiece ℤ P' o') (hmem P o) (hmem P' o')
    (fun i j f hf => KhovanovOdd.map_differential_chainPiece_le o a ε i j ⟨f, hf, rfl⟩)
    (fun i j f hf => KhovanovOdd.map_differential_chainPiece_le o' a' ε' i j ⟨f, hf, rfl⟩)
    (fun _ _ f _ => LinearMap.congr_fun (KhovanovOdd.differential_comp_differential hε) f)
    (fun _ _ f _ => LinearMap.congr_fun (KhovanovOdd.differential_comp_differential hε') f)
    hcard hH
  exact ⟨e, he, LinearMap.ext hcomm⟩

end StandardForms.OddMutation
