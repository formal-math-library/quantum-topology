import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.BraidingUnique
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.TensorBaseChange

/-!
# Extension of scalars of R-matrix braidings

An R-matrix braiding goes over, along a map of the scalars into a domain, to the R-matrix braiding
of the extensions with the image of the Cartan part, if the parameter is no root of unity there.

## Main results

* `Canon.WeightRepresentation.IsRMatrixBraiding.baseChange`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon.WeightRepresentation

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} {κ : X → X → Sˣ} {V W : WeightRepresentation R q}
  {c : tensor V W ⟶ tensor W V} (T : Type u) [CommRing T] [Algebra S T]

/-- An R-matrix braiding extends to the R-matrix braiding of the extensions. -/
theorem IsRMatrixBraiding.baseChange [IsDomain T] (hc : IsRMatrixBraiding κ c)
    (hD : D.IsFiniteType) (hq : Nonempty I → ∀ n : ℕ, 0 < n → baseParameter T q ^ n ≠ 1)
    {d : tensor (V.baseChange T) (W.baseChange T) ⟶ tensor (W.baseChange T) (V.baseChange T)}
    (hd : IsRMatrixBraiding (fun μ ν => baseParameter T (κ μ ν)) d) :
    (baseChangeTensor T V W).inv ≫ mapBaseChange T c ≫ (baseChangeTensor T W V).hom = d := by
  classical
  refine (IsRMatrixBraiding.eq_of_apply_singular hd hD hq fun μ u hu hE ν y hy => ?_).symm
  set G := (baseChangeTensor T V W).inv ≫ mapBaseChange T c ≫ (baseChangeTensor T W V).hom with hG
  obtain ⟨θ, ⟨h0, -, -, -⟩, hser⟩ := hc.exists_series
  obtain ⟨s, hs⟩ := V.exists_monomialE_support (HighestVector.rootHom_injective (R := R) hD)
  -- the series on extended weight vectors
  have key : ∀ v ∈ V.weightSpace μ, ∀ w ∈ W.weightSpace ν,
      G.toLinearMap ((1 ⊗ₜ[S] v) ⊗ₜ[T] (1 ⊗ₜ[S] w)) = ∑ a ∈ insert [] s, (θ a).sum fun b r =>
        algebraMap S T (r * (κ (μ + (a.map R.root).sum) (ν - (a.map R.root).sum) : S)) •
          ((1 ⊗ₜ[S] W.monomialF b w) ⊗ₜ[T] (V.monomialE a).baseChange T (1 ⊗ₜ v)) := by
    intro v hv w hw
    obtain ⟨t, ht, h⟩ := hser μ ν v hv w hw
    have e : (baseChangeTensor T V W).inv.toLinearMap ((1 ⊗ₜ[S] v) ⊗ₜ[T] (1 ⊗ₜ[S] w)) =
        1 ⊗ₜ[S] (v ⊗ₜ[S] w) := by
      rw [← baseChangeTensor_tmul T V W]
      exact LinearMap.congr_fun (congrArg Hom.toLinearMap (baseChangeTensor T V W).hom_inv_id) _
    rw [hG, comp_toLinearMap, comp_toLinearMap, LinearMap.comp_apply, LinearMap.comp_apply, e,
      mapBaseChange_toLinearMap, LinearMap.baseChange_tmul, h,
      Finset.sum_subset (Finset.subset_union_left (s₂ := insert [] s)) fun a _ ha => by
        simp [ht a ha], TensorProduct.tmul_sum, map_sum]
    symm
    rw [Finset.sum_subset (Finset.subset_union_right (s₁ := t)) fun a _ ha => by
      simp [hs a fun h => ha (Finset.mem_insert_of_mem h)]]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.sum, Finsupp.sum, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.baseChange_tmul, TensorProduct.tmul_smul,
      ← baseChangeTensor_tmul T W V 1 (W.monomialF b w) (V.monomialE a v)]
    exact ((congrArg _ (algebraMap_smul T _ _).symm).trans (LinearMap.map_smul _ _ _)).symm
  -- on a vector killed by every `E i` only the leading term is left
  have hkill : ∀ a : List I, a ≠ [] → (V.monomialE a).baseChange T u = 0 := fun a ha => by
    obtain ⟨l, i, rfl⟩ := (List.eq_nil_or_concat a).resolve_left ha
    rw [List.concat_eq_append, monomialE_append, LinearMap.baseChange_mul, Module.End.mul_apply,
      show V.monomialE [i] = V.E i by simp [monomialE]]
    exact (congrArg _ (hE i)).trans (map_zero _)
  have hleft : ∀ w ∈ W.weightSpace ν, G.toLinearMap (u ⊗ₜ[T] (1 ⊗ₜ[S] w)) =
      ((baseParameter T (κ μ ν) : Tˣ) : T) • ((1 ⊗ₜ[S] w) ⊗ₜ[T] u) := fun w hw => by
    let F : T ⊗[S] V.space →ₗ[T] (T ⊗[S] W.space) ⊗[T] (T ⊗[S] V.space) :=
      ∑ a ∈ insert [] s, (θ a).sum fun b r =>
        algebraMap S T (r * (κ (μ + (a.map R.root).sum) (ν - (a.map R.root).sum) : S)) •
          (TensorProduct.mk T (T ⊗[S] W.space) (T ⊗[S] V.space) (1 ⊗ₜ[S] W.monomialF b w) ∘ₗ
            (V.monomialE a).baseChange T)
    have hF := V.mem_of_mem_baseChangeWeightSpace T (N := ⊥)
      (G.toLinearMap ∘ₗ (TensorProduct.mk T (T ⊗[S] V.space) (T ⊗[S] W.space)).flip (1 ⊗ₜ[S] w)
        - F) (fun v hv => by
        rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]
        simp only [F, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
          LinearMap.sum_apply, Finsupp.sum, LinearMap.smul_apply]
        exact key v hv w hw) hu
    rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at hF
    refine hF.trans ?_
    simp only [F, LinearMap.sum_apply, Finsupp.sum, LinearMap.smul_apply, LinearMap.comp_apply,
      TensorProduct.mk_apply]
    have : Nontrivial S := (algebraMap S T).domain_nontrivial
    rw [Finset.sum_eq_single [] (fun a _ ha => by simp [hkill a ha])
      (fun hn => absurd (Finset.mem_insert_self [] s) hn), h0,
      Finsupp.support_single _ (one_ne_zero (α := S))]
    simp [monomialE, monomialF, Module.End.one_eq_id, baseParameter]
  have hright := W.mem_of_mem_baseChangeWeightSpace T (N := ⊥)
    (G.toLinearMap ∘ₗ TensorProduct.mk T (T ⊗[S] V.space) (T ⊗[S] W.space) u -
      ((baseParameter T (κ μ ν) : Tˣ) : T) •
        (TensorProduct.mk T (T ⊗[S] W.space) (T ⊗[S] V.space)).flip u)
    (fun w hw => by
      rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]
      exact hleft w hw) hy
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at hright
  exact hright

end Canon.WeightRepresentation

end
