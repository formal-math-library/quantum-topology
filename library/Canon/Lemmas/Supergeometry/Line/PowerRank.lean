import Canon.Lemmas.Supergeometry.Line.PointRank
import Canon.Supergeometry.EuclideanLine.Twist.Fermionic

/-!
# The ranks of tensor powers of twists

The rank of the algebra that a twist gives to a point is one for constant twists and multiplicative
for tensor products.

## Main results

* `Supermanifold.LineTwist.HasRank.isPower`: the rank of a power.
-/

open TopologicalSpace Set
open scoped Manifold

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf LineBordism.Over

theorem ModuleSheaf.IsFrame.reindex {S : Supermanifold.{u}} {V : ModuleSheaf S} {N : Opens S.space}
    {ι κ : Type} [Fintype ι] [Fintype κ] {e : ι → V.sections N} (he : V.IsFrame e) (f : κ ≃ ι) :
    V.IsFrame (e ∘ f) := by
  refine ⟨fun i => he.1 (f i), fun U h => ?_⟩
  let := functionsTopology S U
  refine (congrArg IsHomeomorph (funext fun a => ?_)).mp
    ((he.2 U h).comp (Homeomorph.piCongrLeft (Y := fun _ => S.functions U) f).isHomeomorph)
  refine (Fintype.linearCombination_apply _ _ _).trans ((f.sum_comp _).symm.trans
    ((Finset.sum_congr rfl fun i _ => ?_).trans (Fintype.linearCombination_apply _ _ _).symm))
  exact congrArg (· • V.restrict h (e (f i)))
    (Equiv.piCongrLeft_apply_apply (fun _ => S.functions U) f a i)

variable {T T' P : LineTwist.{0} 𝓘(ℝ, PUnit.{1}) PUnit.{1}} {m n : ℕ}

theorem FermionicPowers.IsConstant.hasRank (h : IsConstant T) : T.HasRank 1 :=
  let ⟨_, he, _⟩ := h
  LineTwist.hasRank_one (he _).2 ((he _).1.trans (one_smul ℤ _))

namespace LineTwist.HasRank

/-- Tensor products of twists multiply the ranks. -/
theorem isProduct (hT : T.HasRank m) (hT' : T'.HasRank n) (h : FermionicPowers.IsProduct T T' P) :
    P.HasRank (m * n) := by
  obtain ⟨b, hb, -⟩ := h
  obtain ⟨e, he⟩ := hT
  obtain ⟨e', he'⟩ := hT'
  exact ⟨_, ((hb _).isFrame he he').reindex finProdFinEquiv.symm⟩

theorem isPower (hT : T.HasRank m) : ∀ {n : ℕ} {P : LineTwist.{0} 𝓘(ℝ, PUnit.{1}) PUnit.{1}},
    FermionicPowers.IsPower T n P → P.HasRank (m ^ n)
  | 0, _, h => h.hasRank
  | n + 1, _, ⟨_, hQ, h⟩ => pow_succ m n ▸ (hT.isPower hQ).isProduct hT h

end LineTwist.HasRank

end Supermanifold

end
