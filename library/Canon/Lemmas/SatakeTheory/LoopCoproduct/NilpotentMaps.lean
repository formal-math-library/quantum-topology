import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Pinning
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.HomComodule
import Canon.Lemmas.RootDatum.HighestWeight.CompleteReducibility
import Canon.Lemmas.SatakeTheory.PrincipalNilpotent

/-!
# Linear maps that commute with a maximal torus and a principal nilpotent

A linear map between representations of a connected reductive group that keeps the weights of a
maximal torus and commutes with the principal nilpotent of a pinning is a map of representations:
in the representation on linear maps it is a vector of weight zero killed by the raising
operators, and such a vector is invariant.

## Main results

* `HopfAlgebra.TriangularFrame.mem_homSubmodule_of_sum`: for the raising operators of a frame.
* `HopfAlgebra.Pinning.mem_homSubmodule`: for the principal nilpotent of a pinning.
-/

noncomputable section

open RootPairing

universe u v w

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **A map that keeps the weights and commutes with the sum of the raising operators is a map of
representations.** -/
theorem TriangularFrame.mem_homSubmodule_of_sum {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {H : Type v} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Type w} [AddCommGroup X] [Module.Free ℤ X]
    {ι Y : Type*} [AddCommGroup Y] {R : RootDatum ι X Y} {b : R.Base}
    {φ : H →ₐc[k] AddMonoidAlgebra k X} (T : TriangularFrame φ b) {M N : FDComod k H}
    {g : M →ₗ[k] N}
    (hw : ∀ μ, ∀ x ∈ FDComod.weightSpace φ M μ, g x ∈ FDComod.weightSpace φ N μ)
    (he : ∀ x, g (M.lieAction (∑ i, T.e i) x) = N.lieAction (∑ i, T.e i) (g x)) :
    g ∈ FDComod.homSubmodule M N := by
  classical
  obtain ⟨K, Φ, hΦ⟩ := FDComod.exists_homComodule M N
  obtain ⟨x, rfl⟩ := Φ.surjective g
  have hx : x ∈ (T.weightRep K).wt 0 := K.mem_weightSpace_of_forall_torusLie fun l => by
    rw [map_zero, zero_smul]
    refine Φ.injective ?_
    rw [hΦ, map_zero, sub_eq_zero]
    refine (T.weightRep M).hom_ext fun μ y hy => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, M.lieAction_torusLie_of_mem hy,
      N.lieAction_torusLie_of_mem (hw μ y hy), map_smul]
  have hsum : ∑ i, (T.weightRep K).e i x = 0 := by
    have h : K.lieAction (∑ i, T.e i) x = 0 := Φ.injective ((hΦ _ x).trans
      ((sub_eq_zero.2 (LinearMap.ext fun y => (he y).symm)).trans (map_zero Φ).symm))
    rwa [map_sum, LinearMap.sum_apply] at h
  have hraise : ∀ i, (T.weightRep K).e i x = 0 := fun i => by
    have h := congrArg ((T.weightRep K).component (0 + R.root i)) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single i (fun j _ hj => by
      rw [(T.weightRep K).component_apply_of_mem _ ((T.weightRep K).e_mem j 0 x hx), if_neg]
      exact fun h => hj (Subtype.ext (R.root.injective (add_left_cancel h)))) (by simp),
      (T.weightRep K).component_apply_of_mem _ ((T.weightRep K).e_mem i 0 x hx), if_pos rfl] at h
    exact h
  have hlower : ∀ i, (T.weightRep K).f i x = 0 := fun i => by
    by_cases h0 : x = 0
    · rw [h0, map_zero]
    obtain ⟨p, hp⟩ := (T.weightRep K).opposite.exists_e_pow_eq_zero i x
    obtain ⟨m, hm, hf⟩ := (T.weightRep K).exists_nat_of_singular i hx h0 (hraise i) hp
    rw [map_zero, eq_comm, Nat.cast_eq_zero] at hm
    simpa [hm] using hf
  refine (TriangularFrame.mem_homSubmodule_iff (F := T)).2 ⟨hw, fun i y => ?_, fun i y => ?_⟩
  · have h := (hΦ (T.e i) x).symm.trans ((congrArg Φ (hraise i)).trans (map_zero Φ))
    exact (LinearMap.congr_fun (sub_eq_zero.1 h) y).symm
  · have h := (hΦ (T.f i) x).symm.trans ((congrArg Φ (hlower i)).trans (map_zero Φ))
    exact (LinearMap.congr_fun (sub_eq_zero.1 h) y).symm

/-- **A map that keeps the weights and commutes with the principal nilpotent of a pinning is a map
of representations.** -/
theorem Pinning.mem_homSubmodule {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X)
    {M N : FDComod k H} {g : M →ₗ[k] N}
    (hw : ∀ μ, ∀ x ∈ FDComod.weightSpace P.torus M μ, g x ∈ FDComod.weightSpace P.torus N μ)
    (he : ∀ x, g (PointDerivation.differential M P.principalNilpotent x) =
      PointDerivation.differential N P.principalNilpotent (g x)) :
    g ∈ FDComod.homSubmodule M N := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, -, hb⟩ := F.exists_hasBasedRootDatum
  obtain ⟨T, hT, -⟩ := P.exists_triangularFrame_borel F hb
  refine T.mem_homSubmodule_of_sum hw fun x => ?_
  rw [hT, ← SatakeTheory.principalNilpotent_eq_sum P hb]
  exact he x

end HopfAlgebra

end
