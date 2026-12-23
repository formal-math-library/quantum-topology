import Canon.Lemmas.Subfactor.ADE.ArmCount
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.Tower

/-!
# The norm of the principal graph in a Jones tower

The principal graph of an inclusion of factors of type II₁ of finite index, defined by bimodules, is
the graph read off the relative commutants of any Jones tower. So the two have the same norm.

## Main results

* `ComparisonTheorems.StronglyAmenable.isPrincipalGraph_principalGraphOfTower`: the graph of a tower is a
  principal graph.
* `ComparisonTheorems.StronglyAmenable.graphNorm_eq_of_isPrincipalGraph`: every principal graph has the
  norm of the graph of a tower.
-/

namespace ComparisonTheorems.StronglyAmenable

open Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The graph read off the relative commutants of a Jones tower is a principal graph of the
inclusion. -/
theorem isPrincipalGraph_principalGraphOfTower (hT : IsJonesTower N M T e tr) :
    N.IsPrincipalGraph M (principalGraphOfTower hT) :=
  (SmallIndexSubfactors.isPrincipalGraph_iff_isomorphic_tower hT _).2
    ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩

/-- Every principal graph of the inclusion has the norm of the graph read off a Jones tower. -/
theorem graphNorm_eq_of_isPrincipalGraph (hT : IsJonesTower N M T e tr) {V : Type*}
    {Γ : PointedGraph V} (hΓ : N.IsPrincipalGraph M Γ) :
    Γ.graphNorm = (principalGraphOfTower hT).graphNorm := by
  obtain ⟨ε, -, hε⟩ := (SmallIndexSubfactors.isPrincipalGraph_iff_isomorphic_tower hT Γ).1 hΓ
  exact graphNorm_eq_of_underlyingIsomorphic ⟨ε, hε⟩

end ComparisonTheorems.StronglyAmenable
