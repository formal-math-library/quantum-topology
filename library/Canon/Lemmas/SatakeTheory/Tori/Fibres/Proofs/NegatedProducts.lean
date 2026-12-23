import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TwistedProducts

/-!
# Tensor products of negated sheaves

A central automorphism that negates a sheaf negates its tensor products with the sheaves that are
pulled back along maps to which the automorphism is trivial.

## Main results

* `SatakeTheory.Tori.isNegatedBy_mul`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry DerivedGeometry.ClassicalPrestack
  DerivedGeometry.Prestack LanglandsStatement InfinityCat

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k]

/-- The tensor product of a sheaf that is negated by a central automorphism with one that is pulled
back from where this is trivial is negated. -/
theorem isNegatedBy_mul {Y T : ClassicalPrestack k} (β : Y.baseCenter) (hβ : β * β = 1)
    (G : Y.toBasedCategory ⥤ᵇ T.toBasedCategory) (hG : ∀ P, G.map (β.1.app P) = 𝟙 _)
    {N M : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (hN : ∀ e ∈ automorphismLoops β.1.app, IsNegatedBy Y.deRham N e)
    (K : (QCoh T.deRham : SSet.{u + 1}) _⦋0⦌)
    (hM : sheafClass M =
      sheafClass N * pullbackClass (ClassicalPrestack.deRhamMap G) (sheafClass K)) :
    ∀ e ∈ automorphismLoops β.1.app, IsNegatedBy Y.deRham M e := by
  rw [pullbackClass_sheafClass] at hM
  obtain ⟨s, hs, θ, hθ⟩ := (Operators.isTensorOf_pair_iff
    (C := ⟨_, qcohProj _, isSymmetricMonoidal_qcoh _⟩)).2 (sheafClass_eq_mul_iff.1 hM)
  let A : Fin 2 → (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌ :=
    ![N, (ClassicalPrestack.dmodPullback G).app _ K]
  have hs' : ∀ i, ∃ e : SSet.Edge s (A i).1, IsCoCartesianEdge (qcohProj _) e.edge ∧
      (qcohProj _).app _ e.edge = (NFin.rho.{u + 1} 2 i).edge := Fin.forall_fin_two.2 ⟨hs 0, hs 1⟩
  choose π hπ using hs'
  refine isNegatedBy_tensor _ β hβ π hπ θ hθ 0 hN fun i hi => ?_
  obtain rfl : i = 1 := Fin.eq_one_of_ne_zero i hi
  exact ⟨_, G, K, hG, rfl⟩

end SatakeTheory.Tori

end
