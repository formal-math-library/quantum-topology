import Canon.Lemmas.Published5.Transfer
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence

/-!
# Recognising a Connes fusion by finitely many operators

A Hilbert space `Z` with operators `T x : Y → Z` for sufficiently many bounded vectors `ξ x` of `X`
is the Connes fusion of `X` and `Y` if the operators have the inner products of the bounded vectors.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.ext_of_basis`: the vectors `ξ x ⊠ η` span the fusion.
* `VonNeumannAlgebra.RelativeTensorProduct.exists_unitary`: the unitary map `ξ x ⊠ η ↦ T x η`.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra.RelativeTensorProduct

open StandardForm

universe u

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P} (F : RelativeTensorProduct S X Y)
  {I ι : Type*} [Fintype ι] {ξ : I → S.boundedVectors X} {b : ι → I}

theorem sum_creation_comp_adjoint (h : transfer (fun j => (ξ (b j)).1) 1 = 1) :
    ∑ j, F.creation (ξ (b j)) ∘L ContinuousLinearMap.adjoint (F.creation (ξ (b j))) = 1 := by
  have h1 : (1 : X.space →L[ℂ] X.space) =
      ∑ j, (ξ (b j)).1 ∘L ContinuousLinearMap.adjoint (ξ (b j)).1 := h.symm
  refine (F.mapFirst_sum_comp_adjoint (fun j => ξ (b j)) (fun j => ξ (b j)) 1 h1
    fun _ => rfl).symm.trans (F.ext_tmul fun ζ v => ?_)
  exact F.mapFirst_tmul F 1 _ ζ v

/-- Maps out of a fusion are determined by their values on the `ξ x ⊠ η`. -/
theorem ext_of_basis (h : transfer (fun j => (ξ (b j)).1) 1 = 1) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A B : F.toBimodule.space →L[ℂ] E}
    (h2 : ∀ x η, A (F.tmul (ξ x) η) = B (F.tmul (ξ x) η)) : A = B := by
  have h3 : ∀ x, A ∘L F.creation (ξ x) = B ∘L F.creation (ξ x) := fun x =>
    ContinuousLinearMap.ext (h2 x)
  rw [← A.comp_id, ← B.comp_id, ← ContinuousLinearMap.one_def, ← F.sum_creation_comp_adjoint h,
    ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_finsetSum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← ContinuousLinearMap.comp_assoc, h3, ContinuousLinearMap.comp_assoc]

variable {Z : Type u} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]
  {T : I → (Y.space →L[ℂ] Z)}

/-- The unitary map `ξ x ⊠ η ↦ T x η`. -/
theorem exists_unitary (h : transfer (fun j => (ξ (b j)).1) 1 = 1)
    (h' : transfer (fun j => T (b j)) 1 = 1)
    (hT : ∀ x y, ContinuousLinearMap.adjoint (T x) ∘L T y = Y.left (innerN (ξ x) (ξ y))) :
    ∃ Φ : F.toBimodule.space ≃ₗᵢ[ℂ] Z, ∀ x η, Φ (F.tmul (ξ x) η) = T x η := by
  let Φ : F.toBimodule.space →L[ℂ] Z :=
    ∑ j, T (b j) ∘L ContinuousLinearMap.adjoint (F.creation (ξ (b j)))
  have h1 : ∀ x, Φ ∘L F.creation (ξ x) = T x := fun x => by
    have h2 : ∑ j, T (b j) ∘L ContinuousLinearMap.adjoint (T (b j)) = 1 := h'
    rw [← (T x).id_comp, ← ContinuousLinearMap.one_def, ← h2, ContinuousLinearMap.finsetSum_comp,
      ContinuousLinearMap.finsetSum_comp]
    exact Finset.sum_congr rfl fun j _ => by
      rw [ContinuousLinearMap.comp_assoc, adjoint_creation_comp, ContinuousLinearMap.comp_assoc, hT]
  have h2 : ContinuousLinearMap.adjoint Φ =
      ∑ j, F.creation (ξ (b j)) ∘L ContinuousLinearMap.adjoint (T (b j)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have h3 : ∀ x, ContinuousLinearMap.adjoint Φ ∘L T x = F.creation (ξ x) := fun x => by
    rw [h2, ← (F.creation (ξ x)).id_comp, ← ContinuousLinearMap.one_def,
      ← F.sum_creation_comp_adjoint h, ContinuousLinearMap.finsetSum_comp,
      ContinuousLinearMap.finsetSum_comp]
    exact Finset.sum_congr rfl fun j _ => by
      rw [ContinuousLinearMap.comp_assoc, hT, ContinuousLinearMap.comp_assoc, adjoint_creation_comp]
  have h4 : ContinuousLinearMap.adjoint Φ ∘L Φ = 1 := F.ext_of_basis h fun x η => by
    refine (congrArg (ContinuousLinearMap.adjoint Φ) (DFunLike.congr_fun (h1 x) η)).trans ?_
    exact DFunLike.congr_fun (h3 x) η
  have h5 : Φ ∘L ContinuousLinearMap.adjoint Φ = 1 := by
    rw [h2, ContinuousLinearMap.comp_finsetSum, ← h']
    exact Finset.sum_congr rfl fun j _ => by
      rw [← ContinuousLinearMap.comp_assoc, h1]
      rfl
  refine ⟨LinearIsometryEquiv.ofSurjective ⟨Φ.toLinearMap, fun v => ?_⟩ fun v =>
    ⟨ContinuousLinearMap.adjoint Φ v, DFunLike.congr_fun h5 v⟩, fun x η =>
    DFunLike.congr_fun (h1 x) η⟩
  exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self Φ).2 h4 v

end VonNeumannAlgebra.RelativeTensorProduct
