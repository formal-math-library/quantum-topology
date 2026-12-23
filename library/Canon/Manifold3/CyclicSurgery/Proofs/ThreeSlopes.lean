/-
At most three slopes have cyclic fillings.
-/
import Canon.Manifold3.CyclicSurgery.Proofs

/-!
# At most three cyclic slopes

* `Manifold3.exists_eq_or_eq_neg_of_four_isCyclic_proved`: of four slopes with cyclic fillings,
  two coincide up to sign.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Manifold3

open Manifold3.CyclicSurgery

universe u

/-- **At most three cyclic slopes**: of any four, two coincide, since three slopes are the most
that lie pairwise at distance at most one.

Route: as in the source, from the cyclic surgery theorem of Culler, Gordon, Luecke and Shalen
(`Manifold3.slopeDistance_le_one_of_isCyclic_proved`); the slopes are counted in
`Manifold3.CyclicSurgery.exists_eq_or_eq_neg_of_forall`. -/
theorem exists_eq_or_eq_neg_of_four_isCyclic_proved {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsf : IsEmpty (SeifertFibration M)) (T : BoundaryTori M 1) (r : Fin 4 → ℤ × ℤ)
    (hr : ∀ i, IsCoprime (r i).1 (r i).2)
    (hc : ∀ i, ∃ (W : Type u) (_ : TopologicalSpace W) (x : W),
      IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
        (fun _ => T.curve 0 (r i).1 (r i).2) W ∧ IsCyclic (FundamentalGroup W x)) :
    ∃ i j, i ≠ j ∧ (r j = r i ∨ r j = -r i) :=
  exists_eq_or_eq_neg_of_forall @slopeDistance_le_one_of_isCyclic_proved
    hM hirr hsf T r hr hc

end Manifold3

end
