import Canon.Lemmas.Supergeometry.TensorSheaf.CompletedTensor
import Canon.Lemmas.Supergeometry.TensorSheaf.Scalars

/-!
# Tensor products of families of complex vector spaces are completed projective tensor products

## Main results

* `FurtherNotions.Scalars.isTensor_iff_completedProjective`: a bilinear map makes its target the tensor
  product over the functions with values in `𝕜` exactly when the sections on every open set are the
  completed projective tensor product over these functions.
* `FurtherNotions.Scalars.exists_isTensor_completedProjective`: any two families have a tensor product.
-/

open TopologicalSpace Supermanifold ModuleSheaf UniformSpace
open ProjectiveTensorProduct (tmul)

noncomputable section

universe u

namespace FurtherNotions.Scalars

variable {𝕜 : Type} [RCLike 𝕜] {S : Supermanifold.{u}} {V V' W : ModuleSheaf S}
  {s : Scalars 𝕜 V} {s' : Scalars 𝕜 V'}

/-- The relations of the tensor product over the functions with values in `𝕜`: functions and numbers
may be moved from one factor to the other. -/
theorem tensorRelations_eq (U : Opens S.space) : tensorRelations
    (V.mulRight.postcomp (s.operator RCLike.I)) (V'.mulLeft.postcomp (s'.operator RCLike.I)) U =
      Submodule.span ℝ
        ({u | ∃ (a : S.functions U) (x : V.sections U) (y : V'.sections U),
            u = tmul x (a • y) - tmul (evenPart a • x + oddComponent a • V.parity U x) y} ∪
          {u | ∃ (c : 𝕜) (x : V.sections U) (y : V'.sections U),
            u = tmul (s.app U c x) y - tmul x (s'.app U c y)}) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ (⟨a, x, y, rfl⟩ | ⟨(a : S.functions U), x, y, rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨a, x, y, rfl⟩)
    · rw [SetLike.mem_coe,
        ← sub_sub_sub_cancel_right _ _ (tmul (V.smulRight a x) (s'.app U RCLike.I y))]
      exact sub_mem (Submodule.subset_span (Or.inr ⟨RCLike.I, V.smulRight a x, y, rfl⟩))
        (Submodule.subset_span (Or.inl ⟨a, x, s'.app U RCLike.I y,
          congrArg (tmul x · - _) (s'.app_smul U RCLike.I a y)⟩))
  · rintro _ (⟨a, x, y, rfl⟩ | ⟨c, x, y, rfl⟩)
    · exact Submodule.subset_span (Or.inl ⟨a, x, y, rfl⟩)
    · rw [s.app_eq, s'.app_eq, ProjectiveTensorProduct.add_tmul, ProjectiveTensorProduct.tmul_add,
        ProjectiveTensorProduct.smul_tmul, ProjectiveTensorProduct.tmul_smul,
        ProjectiveTensorProduct.smul_tmul, ProjectiveTensorProduct.tmul_smul,
        add_sub_add_left_eq_sub, ← smul_sub]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨(1 : S.functions U), x, y,
        congrArg₂ (tmul · y - tmul x ·) (congrArg _ (V.smulRight_one x).symm)
          (congrArg _ (one_smul (S.functions U) y).symm)⟩))

/-- A bilinear map `m` of families of vector spaces over `𝕜` makes its target `W` the tensor product
of `V` and `V'` exactly when it is linear over `𝕜` in both arguments and the sections of `W` on
every open set are the completed projective tensor product of those of `V` and `V'` over the
functions with values in `𝕜`: the completion of the projective tensor product over `ℝ` modulo the
relations that move functions, with the sign rule, and numbers from one factor to the other. -/
theorem isTensor_iff_completedProjective {t : Scalars 𝕜 W} {m : Bilinear V V' W} :
    s.IsTensor s' t m ↔ s.IsBilinear s' t m ∧ ∀ U,
      ∃ e : Completion (ProjectiveTensorProduct ℝ (V.sections U) (V'.sections U) ⧸ Submodule.span ℝ
          ({u | ∃ (a : S.functions U) (x : V.sections U) (y : V'.sections U),
              u = tmul x (a • y) - tmul (evenPart a • x + oddComponent a • V.parity U x) y} ∪
            {u | ∃ (c : 𝕜) (x : V.sections U) (y : V'.sections U),
              u = tmul (s.app U c x) y - tmul x (s'.app U c y)})) ≃L[ℝ] W.sections U,
        ∀ x y, e (Completion.coe' (Submodule.Quotient.mk (tmul x y))) = m.app U x y := by
  suffices s.IsTensor s' t m ↔ s.IsBilinear s' t m ∧ m.IsTensorOver
      (V.mulRight.postcomp (s.operator RCLike.I)) (V'.mulLeft.postcomp (s'.operator RCLike.I)) by
    rw [this, Bilinear.isTensorOver_iff_tensorSections]
    refine and_congr_right fun _ => forall_congr' fun U => ?_
    rw [← tensorRelations_eq]
    exact Iff.rfl
  refine ⟨fun h => ⟨h.1, ?_⟩, fun ⟨h, h'⟩ => ?_⟩
  · obtain ⟨t₀, h₀⟩ := exists_isTensor_of_isTensorOver (isTensorOver_tensorOverMap
      (V.mulRight.postcomp (s.operator RCLike.I)) (V'.mulLeft.postcomp (s'.operator RCLike.I)))
    obtain ⟨L, ⟨hL, hL'⟩, -⟩ := h₀.2 W t m h.1
    obtain ⟨M, ⟨hM, hM'⟩, -⟩ := h.2 _ t₀ _ h₀.1
    refine Bilinear.isTensorOver_iff_tensorSections.2 fun U => ⟨Operator.sectionsEquiv (L := L)
      (M := M) ((h₀.2 _ t₀ _ h₀.1).unique ⟨fun U c x => (congrArg _ (hL U c x)).trans (hM U c _),
        fun U x y => (congrArg _ (hL' U x y)).trans (hM' U x y)⟩ ⟨fun _ _ _ => rfl,
          fun _ _ _ => rfl⟩) ((h.2 W t m h.1).unique
            ⟨fun U c x => (congrArg _ (hM U c x)).trans (hL U c _),
              fun U x y => (congrArg _ (hM' U x y)).trans (hL' U x y)⟩
            ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) U, hL' U⟩
  · obtain ⟨t₁, h₁⟩ := exists_isTensor_of_isTensorOver h'
    suffices t₁ = t from this ▸ h₁
    have (c : 𝕜) : t₁.operator c = t.operator c :=
      (h'.2 W (m.postcomp (t.operator c)) fun U x a y => congrArg (t.app U c) (h'.1 U x a y)).unique
        (fun U x y => (h₁.1 U c x y).1.symm.trans (h U c x y).1) fun _ _ _ => rfl
    exact Scalars.ext (funext fun U => AlgHom.ext fun c =>
      congrFun (congrArg Operator.app (this c)) U)

variable (s s') in
/-- Any two families of vector spaces over `𝕜` have a tensor product, whose sections on every open
set are the completed projective tensor product over the functions with values in `𝕜`. -/
theorem exists_isTensor_completedProjective :
    ∃ (W : ModuleSheaf S) (t : Scalars 𝕜 W) (m : Bilinear V V' W), s.IsTensor s' t m :=
  ⟨_, (exists_isTensor_of_isTensorOver (isTensorOver_tensorOverMap
    (V.mulRight.postcomp (s.operator RCLike.I)) (V'.mulLeft.postcomp (s'.operator RCLike.I)))).imp
      fun _ h => ⟨_, h⟩⟩

end FurtherNotions.Scalars

end
