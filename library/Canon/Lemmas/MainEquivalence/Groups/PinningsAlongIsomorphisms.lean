import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Reductive
import Canon.Lemmas.MainEquivalence.OpenCell.BasedRootData

/-!
# Pinnings along isomorphisms of groups

A group that is isomorphic to a pinned connected reductive group has a pinning with the same based
root datum.

## Main results

* `MainEquivalence.mapDecomposition`: the root decomposition of an isomorphic group.
* `MainEquivalence.exists_pinning_of_bialgEquiv`: its pinning.
-/

noncomputable section

universe u v

open HopfAlgebra RootPairing

namespace MainEquivalence

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {X : Type u} [AddCommGroup X]

/-- The root decomposition of an isomorphic group. -/
def mapDecomposition {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} {Y : Type u} [AddCommGroup Y]
    {R : RootDatum ι X Y} (F : RootDecomposition φ R) (e : H' ≃ₐc[k] H) :
    RootDecomposition (φ.comp (e : H' →ₐc[k] H)) R :=
  let f : PointDerivation k H →ₗ⁅k⁆ PointDerivation k H' := PointDerivation.map (e : H' →ₐc[k] H)
  have ht (l : X →+ k) : torusLie (φ.comp (e : H' →ₐc[k] H)) l = f (torusLie φ l) := rfl
  { rootVec i := f (F.rootVec i)
    surjective := F.surjective.comp e.surjective
    rootVec_ne_zero i h := F.rootVec_ne_zero i (PointDerivation.ext fun a => by
      obtain ⟨a, rfl⟩ := e.surjective a
      exact congrArg (PointDerivation.toForm k H' · a) h)
    lie_torus l i := by rw [ht, ← f.map_lie, F.lie_torus, map_smul]
    lie_neg i := by rw [ht, ← f.map_lie, F.lie_neg]
    span_eq_top := by
      have hf : Function.Surjective f.toLinearMap := fun η =>
        ⟨PointDerivation.map (e.symm : H →ₐc[k] H') η, PointDerivation.ext fun a =>
          congrArg (PointDerivation.toForm k H' η) (e.symm_apply_apply a)⟩
      have h := congrArg (Submodule.map f.toLinearMap) F.span_eq_top
      rw [Submodule.map_sup, Submodule.map_top, LinearMap.range_eq_top.2 hf, ← LinearMap.range_comp,
        Submodule.map_span, ← Set.range_comp] at h
      exact h }

/-- **Pinnings go along isomorphisms of groups.** -/
theorem exists_pinning_of_bialgEquiv [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] [Module.Finite ℤ X]
    (hH : IsReductive k H) {P : Pinning k H X} {ι : Type v} [Finite ι] {Y : Type u}
    [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base} (hR : P.HasBasedRootDatum R b)
    (e : H' ≃ₐc[k] H) :
    ∃ Q : Pinning k H' X, Q.torus = P.torus.comp (e : H' →ₐc[k] H) ∧ Q.HasBasedRootDatum R b := by
  obtain ⟨ι₀, _, R₀, -, _, ⟨F₀⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨F⟩ := F₀.exists_ofHasBasedRootDatum hR
  obtain ⟨_, -⟩ := hR.isReduced_and_positiveRoots_eq hH
  have : Algebra.FiniteType k H' := .equiv inferInstance (e.symm : H ≃ₐ[k] H')
  exact ⟨(mapDecomposition F e).toPinning (mapDecomposition F e).minimal_isTorus_ker b, rfl,
    (mapDecomposition F e).hasBasedRootDatum_toPinning _ b⟩

end MainEquivalence

end
