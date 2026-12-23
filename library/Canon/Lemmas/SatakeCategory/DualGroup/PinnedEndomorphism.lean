/-
An endomorphism of a pinned group fixing the torus and the pinning is the identity.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.TorusWeights
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.DominantWeight

/-!
# Rigidity of pinned groups

Let `F` be a triangular frame of a connected group `G`. An endomorphism of `G` that is the
identity on the torus and fixes the sum `∑ eᵢ` of the simple root vectors is the identity. It
preserves the weights in `Lie G`, so it fixes each `eᵢ`. The difference between `fⱼ` and its image
commutes with every `eᵢ` and has weight `-αⱼ`, which is not dominant, so it vanishes. So the
differential is the identity, and the group is connected. This gives the uniqueness in the
geometric Satake equivalence with its pinning.

## Main results

* `SatakeCategory.eq_id_of_map_eq`: an endomorphism with trivial differential is the identity.
* `SatakeCategory.eq_id_of_frame`: the rigidity.
-/

noncomputable section

open scoped TensorProduct

open Coalgebra HopfAlgebra WithConv

universe u

namespace SatakeCategory

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- An endomorphism of a connected group is the identity if its differential is. -/
theorem eq_id_of_map_eq [ConnectedSpace (PrimeSpectrum H)] {a : H →ₐc[k] H}
    (h : ∀ ξ, PointDerivation.map a ξ = ξ) : a = BialgHom.id k H := by
  refine BialgHom.ext fun f => sub_eq_zero.1 (eq_zero_of_forall_distribution_eq_zero (k := k)
    fun u => ?_)
  suffices key : toConv ((distribution k H u).ofConv ∘ₗ a.toCoalgHom.toLinearMap) =
      distribution k H u by
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun φ : WithConv (H →ₗ[k] k) => φ.ofConv f) key
  induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction k (PointDerivation k H) with
  | hr r =>
    rw [AlgHom.commutes]
    refine ofConv_injective (LinearMap.ext fun x => ?_)
    simp [LinearMap.convAlgebraMap_apply, CoalgHomClass.counit_comp_apply]
  | hι ξ =>
    rw [distribution_ι]
    exact congrArg toConv (LinearMap.ext fun x =>
      congrArg (fun η => PointDerivation.toForm k H η x) (h ξ))
  | hmul x y hx hy =>
    rw [map_mul, LinearMap.convMul_comp_coalgHom_distrib, hx, hy]
  | hadd x y hx hy =>
    rw [map_add, ofConv_add, LinearMap.add_comp, toConv_add, hx, hy]

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {ι Y : Type*} [AddCommGroup Y]
  {P : RootDatum ι X Y} {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base}

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [Module.Free ℤ X] in
/-- An endomorphism fixing the torus fixes the Lie algebra of the torus. -/
theorem map_torusLie {a : H →ₐc[k] H} (ha : ∀ f, φ (a f) = φ f) (l : X →+ k) :
    PointDerivation.map a (torusLie φ l) = torusLie φ l :=
  PointDerivation.ext fun f => by
    rw [PointDerivation.toForm_map, toForm_torusLie, toForm_torusLie, ha]

/-- An endomorphism that fixes the torus and the sum of the simple root vectors of a frame is the
identity. -/
theorem eq_id_of_frame [ConnectedSpace (PrimeSpectrum H)] [Fintype b.support]
    (F : TriangularFrame φ b) (a : H →ₐc[k] H) (ha : ∀ f, φ (a f) = φ f)
    (he : PointDerivation.map a (∑ i, F.e i) = ∑ i, F.e i) : a = BialgHom.id k H := by
  classical
  let W := FDComod.weightSpace φ (adjointComodule k H)
  let d : PointDerivation k H → PointDerivation k H := fun ξ => PointDerivation.map a ξ - ξ
  have hd : ∀ {ξ : PointDerivation k H} {α : X}, (∀ l, ⁅torusLie φ l, ξ⁆ = l α • ξ) →
      ∀ l, ⁅torusLie φ l, d ξ⁆ = l α • d ξ := by
    intro ξ α hξ l
    have h := congrArg (PointDerivation.map a) (hξ l)
    rw [LieHom.map_lie, map_torusLie ha, map_smul] at h
    rw [lie_sub, h, hξ l, smul_sub]
  have hdist : Function.Injective fun i : b.support => P.root i := fun i j h =>
    Subtype.ext (P.root.injective h)
  have hde : ∀ i, d (F.e i) = 0 := by
    intro j
    have hsum : ∑ i, d (F.e i) = 0 := by
      simp only [d, Finset.sum_sub_distrib, ← map_sum, he, sub_self]
    have hmem : ∀ i : b.support, d (F.e i) ∈ W (P.root i) := fun i =>
      mem_weightSpace_adjointComodule_iff.2 (hd fun l => F.lie_torus_e l i)
    let A := FDComod.act (FDComod.weightFunctional φ (P.root j)) (adjointComodule k H)
    have h : ∑ i, A (d (F.e i)) = 0 :=
      (map_sum A (fun i => d (F.e i)) Finset.univ).symm.trans
        ((congrArg A hsum).trans (map_zero A))
    rw [Finset.sum_eq_single j
      (fun i _ hij => (FDComod.act_weightFunctional_eq φ (adjointComodule k H) (hmem i) _).trans
        (if_neg fun he => hij (hdist he)))
      (fun hj => absurd (Finset.mem_univ j) hj)] at h
    exact ((FDComod.act_weightFunctional_eq φ (adjointComodule k H) (hmem j) _).trans
      (if_pos rfl)).symm.trans h
  have hdf : ∀ i, d (F.f i) = 0 := by
    intro j
    by_contra hne
    have hw : ∀ l, ⁅torusLie φ l, d (F.f j)⁆ = l (-P.root j) • d (F.f j) :=
      hd fun l => by rw [F.lie_torus_f, map_neg]
    have hsing : (F.weightRep (adjointComodule k H)).IsSingular (-P.root j) (d (F.f j)) :=
      ⟨mem_weightSpace_adjointComodule_iff.2 hw, fun i => by
        refine (lieAction_adjointComodule (F.e i) (d (F.f j))).trans ?_
        have hei : PointDerivation.map a (F.e i) = F.e i := sub_eq_zero.1 (hde i)
        have h := congrArg (PointDerivation.map a) (F.lie_e_f i j)
        rw [LieHom.map_lie, hei, apply_ite (PointDerivation.map a), map_torusLie ha, map_zero] at h
        rw [lie_sub, h, F.lie_e_f, sub_self]
        rfl⟩
    have := hsing.coroot'_nonneg hne j.2
    rw [map_neg] at this
    simp at this
  refine eq_id_of_map_eq fun ξ => ?_
  induction ξ using F.induction with
  | ht l => exact map_torusLie ha l
  | he i => exact sub_eq_zero.1 (hde i)
  | hf i => exact sub_eq_zero.1 (hdf i)
  | h0 => exact map_zero _
  | hadd x y hx hy => rw [map_add, hx, hy]
  | hsmul c x hx => rw [map_smul, hx]
  | hlie x y hx hy => rw [LieHom.map_lie, hx, hy]

end SatakeCategory
