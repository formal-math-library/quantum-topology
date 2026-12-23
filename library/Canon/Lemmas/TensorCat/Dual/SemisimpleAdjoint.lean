/-
The dual pairing of a finite bimodule category with its dual; a finite semisimple bimodule
category between finite semisimple tensor categories has a semisimple adjoint, its dual.
-/
import Canon.Lemmas.TensorCat.Dual.DualOpHomExactModule
import Canon.Lemmas.TensorCat.Dual.DualPairingSwap
import Canon.Lemmas.TensorCat.Dual.PairingAdjunctionDualOp
import Canon.Lemmas.TensorCat.Dual.PairingAssocDualOp
import Canon.Lemmas.TensorCat.Dual.PairingCoassocDualOp

/-!
# The dual of a finite semisimple bimodule category is its adjoint

Let `M` be a finite bimodule category from `A` to `B` and let `M.dualOp` be its dual, the
opposite category with the two actions twisted by left duals (`TensorCat.FinBimodCat.dualOp`).

* `TensorCat.FinBimodCat.dualOpDualPairing M`: when the internal Hom of `M` is right exact in
  each variable (`TensorCat.FinBimodCat.HasExactInternalHom`), the internal Homs `Hom(m₁, m)`
  in `A` and the internal co-Homs `⟨m₁, m⟩` in `B` of `M` form a dual pairing of `M` with
  `M.dualOp` (`TensorCat.FinBimodCat.DualPairing`).
* `TensorCat.FinBimodCat.nonempty_dualPairing_dualOp`: this holds when `M` is exact as a left
  module category, that is `P ⊙ₗ m` is projective for every projective object `P` of `A`.
* `TensorCat.FinBimodCat.exists_adjunction_of_isSemisimple`: a semisimple `M` between
  semisimple `A` and `B` has an adjoint 1-morphism in the 3-category of finite tensor
  categories whose underlying category is semisimple, provided that the composites of `M`
  with semisimple bimodule categories that occur are semisimple.

The pairing is assembled from the files of this directory that treat the dual of `M`: the
internal Hom pairing (`DualOpHom`), the internal co-Hom pairing (`CohomPairingDualOp`), the
comparisons of their two bracketings (`PairingAssocDualOp`, `PairingCoassocDualOp`) and the
four adjunctions (`PairingAdjunctionDualOp`). A dual pairing gives an adjunction `M.dualOp ⊣ M`
(`TensorCat.FinBimodCat.DualPairing.exists_adjunction`), which is turned around among
semisimple bimodule categories (`TensorCat.FinBimodCat.Adjunction.exists_swap`).
-/

universe w v u

open CategoryTheory MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat.FinBimodCat

section Pairing

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k} (M : FinBimodCat k A B)

attribute [local instance] FinTensorCat.rigidCategory opLinear

/-- The dual pairing of a finite bimodule category `M` with exact internal Homs, from `A` to
`B`, with its dual `M.dualOp`: the pairing `hom` is the internal Hom
`(m, op m₁) ↦ Hom(m₁, m)` in `A`, the pairing `cohom` is the internal co-Hom
`(op m₁, m) ↦ ⟨m₁, m⟩` in `B`, the object of `M` that represents `op m₁` is `m₁` and the
object of the dual that represents `m` is `op m`. -/
noncomputable def dualOpDualPairing [M.HasExactInternalHom] : DualPairing M M.dualOp where
  hom := M.dualOpHom
  homLeftLinear := M.dualOpHomLeftLinear
  homRightLinear := M.dualOpHomRightLinear
  hom_isBimoduleBalanced := M.dualOpHom_isBimoduleBalanced
  cohom := M.dualOpCohom
  cohomLeftLinear := M.dualOpCohomLeftLinear
  cohomRightLinear := M.dualOpCohomRightLinear
  cohom_isBimoduleBalanced := M.dualOpCohom_isBimoduleBalanced
  assoc := M.dualOpAssoc
  isLaxAssociator_assoc := M.isLaxAssociator_dualOpAssoc
  coassoc := M.dualOpCoassoc
  isColaxAssociator_coassoc := M.dualOp_isColaxAssociator_coassoc
  rep n := unop n
  homAdj := M.dualOpHomAdj
  homAdj_counit := M.dualOpHomAdj_counit
  cohomAdj := M.dualOpCohomAdj
  cohomAdj_unit n n' := Quiver.Hom.unop_inj
    ((M.dualOpCohomAdj_unit_app_unop n n').trans
      (congrArg Quiver.Hom.unop (M.dualOpCoassoc_unit n n')).symm)
  corep m := op m
  homAdj' := M.dualOpHomAdj'
  homAdj'_counit := M.dualOpHomAdj'_counit
  cohomAdj' := M.dualOpCohomAdj'
  cohomAdj'_unit :=
    M.dualOpCohomAdj'_unit_of M.dualOpHomAdj' (fun m => M.dualOpHomAdj'_unit_app m _)

/-- A finite bimodule category `M` from `A` to `B` that is exact as a left module category
over `A`, that is `P ⊙ₗ m` is projective for every projective object `P` of `A` and every
object `m` of `M`, has a dual pairing with its dual `M.dualOp`: its internal Hom is right
exact in each variable. -/
theorem nonempty_dualPairing_dualOp
    (hM : ∀ (P : A.carrier) (m : M.carrier), Projective P → Projective (P ⊙ₗ m)) :
    Nonempty (DualPairing M M.dualOp) :=
  haveI : M.HasExactInternalHom := ⟨M.isRightExactBilinear_ihomFunctor_of_projective hM⟩
  ⟨M.dualOpDualPairing⟩

end Pairing

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k}

/-- **A finite semisimple bimodule category has a semisimple adjoint.** Let `M` be a finite
semisimple bimodule category from `A` to `B`, finite semisimple tensor categories. Assume
that for every semisimple finite bimodule category `N` from `B` to `A` every composite `GF`
of `N` and `M` is semisimple, and so are the composites of such a `GF` with `N` and of `M`
with such a `GF`. Then `M` has an adjoint 1-morphism `G` in the 3-category of finite tensor
categories whose underlying category is semisimple: the dual of `M`, the opposite category
with the actions twisted by duals. -/
theorem exists_adjunction_of_isSemisimple (M : FinBimodCat k A B) [IsSemisimple A.carrier]
    [IsSemisimple B.carrier] [IsSemisimple M.carrier]
    (hGF : ∀ (N : FinBimodCat k B A) (GF : FinBimodCat k B B), IsSemisimple N.carrier →
      Nonempty (Composite N M GF) → IsSemisimple GF.carrier)
    (hX : ∀ (N : FinBimodCat k B A) (GF : FinBimodCat k B B) (X : FinBimodCat k B A),
      IsSemisimple N.carrier → Nonempty (Composite N M GF) → Nonempty (Composite GF N X) →
        IsSemisimple X.carrier)
    (hY : ∀ (N : FinBimodCat k B A) (GF : FinBimodCat k B B) (X : FinBimodCat k A B),
      IsSemisimple N.carrier → Nonempty (Composite N M GF) → Nonempty (Composite M GF X) →
        IsSemisimple X.carrier) :
    ∃ (G : FinBimodCat k B A) (_ : Adjunction M G), IsSemisimple G.carrier := by
  have hN : IsSemisimple M.dualOp.carrier := M.isSemisimple_dualOp
  obtain ⟨adj⟩ := M.dualOpDualPairing.nonempty_adjunction_swap (hGF M.dualOp · hN)
    (hX M.dualOp · · hN) (hY M.dualOp · · hN)
  exact ⟨M.dualOp, adj, hN⟩

end TensorCat.FinBimodCat
