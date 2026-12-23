import Canon.Lemmas.Supergeometry.TensorSheaf.Universal

/-!
# Tensor products of families are completed projective tensor products on each open set

## Main results

* `Supermanifold.ModuleSheaf.Bilinear.isTensorOver_iff_completedProjective`: a bilinear map makes its
  target the tensor product over a family of algebras exactly when the sections on every open set
  are the completed projective tensor product.
* `Supermanifold.ModuleSheaf.Bilinear.isTensor_iff_completedQuotient`: the same over the functions.
-/

open TopologicalSpace UniformSpace
open ProjectiveTensorProduct (tmul)

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf

variable {S : Supermanifold.{u}} {A V V' W : ModuleSheaf S}

/-- An operator that is a homeomorphism on every open set has an inverse. -/
theorem Operator.exists_inverse (L : Operator V W) (e : ∀ U, V.sections U ≃L[ℝ] W.sections U)
    (h : ∀ U x, L.app U x = e U x) : ∃ L' : Operator W V, ∀ U y, L'.app U y = (e U).symm y := by
  have h' (U y) : L.app U ((e U).symm y) = y := (h U _).trans ((e U).apply_symm_apply y)
  refine ⟨⟨fun U => (e U).symm.toLinearMap, fun U => (e U).symm.continuous, fun {U U'} i y => ?_,
    fun U a y => ?_, fun U y => ?_⟩, fun U y => rfl⟩ <;> refine (e _).injective ?_
  · exact ((e U).apply_symm_apply _).trans ((congrArg (W.restrict i) (h' U' y)).symm.trans
      ((L.natural i _).symm.trans (h U _)))
  · exact ((e U).apply_symm_apply _).trans ((congrArg (a • ·) (h' U y)).symm.trans
      ((L.map_smul U a _).symm.trans (h U _)))
  · exact ((e U).apply_symm_apply _).trans ((congrArg (W.parity U) (h' U y)).symm.trans
      ((L.map_parity U _).symm.trans (h U _)))

/-- Operators that are inverse to each other are homeomorphisms on every open set. -/
def Operator.sectionsEquiv {L : Operator V W} {M : Operator W V} (h : M.comp L = .id V)
    (h' : L.comp M = .id W) (U : Opens S.space) : V.sections U ≃L[ℝ] W.sections U :=
  ⟨⟨L.app U, M.app U, LinearMap.congr_fun (congrFun (congrArg Operator.app h) U),
    LinearMap.congr_fun (congrFun (congrArg Operator.app h') U)⟩, L.continuous U, M.continuous U⟩

namespace Bilinear

variable {m : Bilinear V V' W} {r : Bilinear V A V} {l : Bilinear A V' V'}

/-- Tensor products over `A` are the families isomorphic to the sheaf of completed projective tensor
products. -/
theorem isTensorOver_iff_tensorSections : m.IsTensorOver r l ↔
    ∀ U, ∃ e : TensorSections r l U ≃L[ℝ] W.sections U, ∀ x y, e (.tmul x y) = m.app U x y := by
  have h₀ := isTensorOver_tensorOverMap r l
  refine ⟨fun h U => ?_, fun h => ?_⟩
  · obtain ⟨L, hL, -⟩ := h₀.2 W m h.1
    obtain ⟨M, hM, -⟩ := h.2 _ _ h₀.1
    exact ⟨Operator.sectionsEquiv (L := L) (M := M)
      ((h₀.2 _ _ h₀.1).unique (fun U x y => (congrArg _ (hL U x y)).trans (hM U x y))
        fun _ _ _ => rfl)
      ((h.2 W m h.1).unique (fun U x y => (congrArg _ (hM U x y)).trans (hL U x y))
        fun _ _ _ => rfl) U, hL U⟩
  · choose e he using h
    have hm U x a y : m.app U (r.app U x a) y = m.app U x (l.app U a y) := by
      rw [← he, ← he, TensorSections.tmul_app]
    obtain ⟨L, hL, -⟩ := h₀.2 W m hm
    have hLe (U x) : L.app U x = e U x := DFunLike.congr_fun (TensorSections.hom_ext
      (L := ⟨L.app U, L.continuous U⟩) (L' := (e U).toContinuousLinearMap)
        fun x y => (hL U x y).trans (he U x y).symm) x
    obtain ⟨M, hM⟩ := L.exists_inverse e hLe
    refine ⟨hm, fun W' b hb => ?_⟩
    obtain ⟨K, hK, hu⟩ := h₀.2 W' b hb
    refine ⟨K.comp M, fun U x y => ?_, fun K' hK' => ?_⟩
    · refine (congrArg (K.app U) ((hM U _).trans ?_)).trans (hK U x y)
      exact (e U).symm_apply_eq.2 (he U x y).symm
    · rw [← hu (K'.comp L) fun U x y => (congrArg _ (hL U x y)).trans (hK' U x y)]
      exact Operator.ext (funext fun U => LinearMap.ext fun x => congrArg (K'.app U)
        ((congrArg (L.app U) (hM U x)).trans ((hLe U _).trans ((e U).apply_symm_apply x))).symm)

/-- A bilinear map makes its target the tensor product over `A` exactly when the sections on every
open set are the completed projective tensor product over the functions and `A`: the completion of
the projective tensor product over `ℝ` modulo the relations that move functions, with the sign rule,
and sections of `A` from one factor to the other. -/
theorem isTensorOver_iff_completedProjective : m.IsTensorOver r l ↔ ∀ U,
    ∃ e : Completion (ProjectiveTensorProduct ℝ (V.sections U) (V'.sections U) ⧸ Submodule.span ℝ
        ({u | ∃ (a : S.functions U) (x : V.sections U) (y : V'.sections U),
            u = tmul x (a • y) - tmul (evenPart a • x + oddComponent a • V.parity U x) y} ∪
          {u | ∃ (a : A.sections U) (x : V.sections U) (y : V'.sections U),
            u = tmul (r.app U x a) y - tmul x (l.app U a y)})) ≃L[ℝ] W.sections U,
      ∀ x y, e (Completion.coe' (Submodule.Quotient.mk (tmul x y))) = m.app U x y :=
  isTensorOver_iff_tensorSections

/-- The zero map. -/
def zeroMap (V V' W : ModuleSheaf S) : Bilinear V V' W where
  app _ := 0
  continuous _ := continuous_const
  natural _ _ _ := (map_zero _).symm
  app_smul_left _ _ _ _ := (smul_zero _).symm
  app_smul_right _ _ _ _ := by simp
  app_parity _ _ _ := map_zero _

/-- A bilinear map makes its target the tensor product over the functions exactly when the sections
on every open set are the completed projective tensor product over the functions: the completion of
the projective tensor product over `ℝ` modulo the relations that move functions, with the sign rule,
from one factor to the other. -/
theorem isTensor_iff_completedQuotient : m.IsTensor ↔ ∀ U,
    ∃ e : Completion (ProjectiveTensorProduct ℝ (V.sections U) (V'.sections U) ⧸ Submodule.span ℝ
        {u | ∃ (a : S.functions U) (x : V.sections U) (y : V'.sections U),
          u = tmul x (a • y) - tmul (evenPart a • x + oddComponent a • V.parity U x) y}) ≃L[ℝ]
        W.sections U,
      ∀ x y, e (Completion.coe' (Submodule.Quotient.mk (tmul x y))) = m.app U x y := by
  have h₀ {W' : ModuleSheaf S} (b : Bilinear V V' W') U x (a : V.sections U) y :
      b.app U ((zeroMap V V V).app U x a) y = b.app U x ((zeroMap V V' V').app U a y) :=
    (LinearMap.congr_fun (map_zero (b.app U)) y).trans (map_zero (b.app U x)).symm
  have h : m.IsTensor ↔ m.IsTensorOver (zeroMap V V V) (zeroMap V V' V') :=
    ⟨fun h => ⟨h₀ m, fun W' b _ => h W' b⟩, fun h W' b => h.2 W' b (h₀ b)⟩
  rw [h, isTensorOver_iff_completedProjective]
  refine forall_congr' fun U => ?_
  have h₁ : Submodule.span ℝ {u : ProjectiveTensorProduct ℝ (V.sections U) (V'.sections U) |
      ∃ (a x : V.sections U) (y : V'.sections U), u =
        tmul ((zeroMap V V V).app U x a) y - tmul x ((zeroMap V V' V').app U a y)} = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨a, x, y, rfl⟩
    exact sub_eq_zero.2 ((TensorProduct.zero_tmul _ y).trans (TensorProduct.tmul_zero _ x).symm)
  rw [Submodule.span_union, h₁, sup_bot_eq]

end Bilinear

end Supermanifold.ModuleSheaf

end
