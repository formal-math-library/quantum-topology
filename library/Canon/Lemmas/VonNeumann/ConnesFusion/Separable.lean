import Canon.Lemmas.VonNeumann.AdjunctionSeparable
import Canon.Lemmas.VonNeumann.ConnesFusion.Faithful

/-!
# A factor of a separable fusion is separable

If the fusion `X ⊠ Y` is separable, countably many bounded vectors of `X` occur in a dense set of
elementary tensors. When the left action on `Y` is faithful, a bounded vector orthogonal to all of
them is zero, so they span `X` over the separable standard space.

## Main results

* `VonNeumannAlgebra.RelativeTensorProduct.separableSpace_first`: the first factor is separable.
* `VonNeumannAlgebra.RelativeTensorProduct.left_injective_of_injective`: a faithful fusion has a
  faithful first factor.
-/

universe u

open TopologicalSpace
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.RelativeTensorProduct

open StandardForm

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P} (F : RelativeTensorProduct S X Y)

/-- If the left action on the fusion is injective, so is that on the first factor. -/
theorem left_injective_of_injective (h : Function.Injective F.toBimodule.left) :
    Function.Injective X.left := fun a b hab => by
  refine h (ContinuousLinearMap.ext_on F.dense_span ?_)
  rintro _ ⟨⟨ξ, η⟩, rfl⟩
  exact (F.left_tmul_comp a ξ η).trans <| (congrArg (fun t => F.tmul t η)
    (Subtype.ext (by simp only [coe_boundedVectorsComp, hab]))).trans (F.left_tmul_comp b ξ η).symm

include F in
/-- The first factor of a separable fusion is separable if the second has an injective left action
and the standard space is separable. -/
theorem separableSpace_first [SeparableSpace S.space] [SeparableSpace F.toBimodule.space]
    (hY : Function.Injective Y.left) : SeparableSpace X.space := by
  obtain ⟨C, hCG, hC, huC⟩ := exists_countable_subset_closure_span
    (IsSeparable.of_separableSpace (Set.univ : Set F.toBimodule.space)) fun z _ => F.dense_span z
  choose q hq using hCG
  have : Countable C := hC.to_subtype
  set R := ⋃ c : C, Set.range ((q c.2).1 : S.space →L[ℂ] X.space) with hR
  set W := (Submodule.span ℂ R).topologicalClosure with hW
  have hWsep : IsSeparable (W : Set X.space) := by
    rw [hW, Submodule.topologicalClosure_coe, isSeparable_closure]
    exact (IsSeparable.iUnion fun c =>
      isSeparable_range ((q c.2).1 : S.space →L[ℂ] X.space).continuous).span
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  -- the projection to the complement commutes with the right action
  have hinv : ∀ y, ∀ x ∈ W, (X.right y).unop x ∈ W := fun y => by
    refine Submodule.topologicalClosure_minimal _ (t := W.comap (X.right y).unop.toLinearMap)
      (Submodule.span_le.2 ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage (X.right y).unop.continuous)
    intro x hx
    obtain ⟨c, v, rfl⟩ := Set.mem_iUnion.1 hx
    refine Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_iUnion.2
      ⟨c, (S.right y).unop v, ?_⟩))
    exact DFunLike.congr_fun (mem_boundedVectors.1 (q c.2).1.2 y) v
  have hinv' : ∀ y, ∀ x ∈ Wᗮ, (X.right y).unop x ∈ Wᗮ := fun y x hx => by
    refine (W.mem_orthogonal _).2 fun w hw => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← MulOpposite.unop_star, ← map_star]
    exact (W.mem_orthogonal _).1 hx _ (hinv _ w hw)
  have hP : ∀ y, Wᗮ.starProjection ∘L (X.right y).unop =
      (X.right y).unop ∘L Wᗮ.starProjection := fun y => ContinuousLinearMap.ext fun x => by
    refine Submodule.eq_starProjection_of_mem_orthogonal (hinv' y _
      (Wᗮ.starProjection_apply_mem x)) ?_
    show (X.right y).unop x - (X.right y).unop (Wᗮ.starProjection x) ∈ Wᗮᗮ
    rw [← map_sub, W.orthogonal_orthogonal]
    refine hinv y _ ?_
    have hsub := Wᗮ.sub_starProjection_mem_orthogonal x
    rwa [W.orthogonal_orthogonal] at hsub
  have hzero : Wᗮ.starProjection = 0 := eq_zero_of_forall_comp_eq_zero (S := S) fun ξ => by
    refine congrArg Subtype.val (F.eq_zero_of_forall_tmul_eq_zero hY
      (ξ := S.boundedVectorsComp Wᗮ.starProjection hP ξ) fun η => ?_)
    refine ext_inner_left ℂ fun z => ?_
    rw [inner_zero_right]
    refine (closure_minimal (Submodule.span_le (p := (ℂ ∙ F.tmul
      (S.boundedVectorsComp Wᗮ.starProjection hP ξ) η)ᗮ).2 fun c hc => ?_)
      (Submodule.isClosed_orthogonal _) (huC (Set.mem_univ z)) : z ∈ _) |>
      Submodule.mem_orthogonal_singleton_iff_inner_left.1
    refine Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_
    rw [← hq hc, F.inner_tmul, show innerN (q hc).1
      (S.boundedVectorsComp Wᗮ.starProjection hP ξ) = 0 from S.rep_injective ?_]
    · simp
    rw [rep_innerN, map_zero]
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    show ⟪w, ContinuousLinearMap.adjoint ((q hc).1 : S.space →L[ℂ] X.space)
      (Wᗮ.starProjection _)⟫_ℂ = ⟪w, (0 : S.space)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact (W.mem_orthogonal _).1 (Wᗮ.starProjection_apply_mem _) _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span
        (Set.mem_iUnion.2 ⟨⟨c, hc⟩, w, rfl⟩)))
  rw [← isSeparable_univ_iff]
  refine hWsep.mono fun x _ => ?_
  rw [SetLike.mem_coe, ← W.orthogonal_orthogonal, ← Submodule.starProjection_apply_eq_zero_iff,
    hzero, zero_apply]

end VonNeumannAlgebra.RelativeTensorProduct
