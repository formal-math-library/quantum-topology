import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.Proofs.EvaluationValues

/-!
# The class of degree two on the de Rham prestack of the Picard stack

The class of `pt/𝔾ₘ` pulled back by evaluation at a rational point of a curve is additive along
every tensor product map of the Picard stack, and non-zero on the curve when it survives along an
Abel–Jacobi map.

See more: Laumon, *Transformation de Fourier généralisée*, Section 6.

## Main results

* `LanglandsSpectral.RK1.exists_evaluationClass`.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat InfinityFoundations
open MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
open LanglandsStatement ClassicalLanglands AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves pretriangulated_hoSheaves

section Values

variable {K : CommRingCat.{u}}

/-- The tensor product of two trivial values is trivial. -/
theorem isTrivialised_tensorValue
    {μ : ((classifyingGm K).prod (classifyingGm K)).toBasedCategory ⥤ᵇ
      (classifyingGm K).toBasedCategory}
    (hμ : ∀ P : ClassicalPrestack.FiberProductPoint (classifyingGm K).toFinal
        (classifyingGm K).toFinal,
      ∃ h : (P.snd : Pseudofunctor.Grothendieck (classifyingGmPoints K)).base =
          (P.fst : Pseudofunctor.Grothendieck (classifyingGmPoints K)).base,
        (μ.obj P : Pseudofunctor.Grothendieck (classifyingGmPoints K)) =
          ⟨(P.fst : Pseudofunctor.Grothendieck (classifyingGmPoints K)).base,
            LineBundleTensor.tensorFiber
              (P.fst : Pseudofunctor.Grothendieck (classifyingGmPoints K)).fiber
              (((classifyingGmPoints K).map (eqToHom h).toLoc).toFunctor.obj
                (P.snd : Pseudofunctor.Grothendieck (classifyingGmPoints K)).fiber)⟩)
    (P : ClassicalPrestack.FiberProductPoint (classifyingGm K).toFinal (classifyingGm K).toFinal)
    (h₁ : IsTrivialised P.fst) (h₂ : IsTrivialised P.snd) : IsTrivialised (μ.obj P) := by
  obtain ⟨h, hP⟩ := hμ P
  let s : (classifyingGm K).obj :=
    ⟨(P.fst : Pseudofunctor.Grothendieck (classifyingGmPoints K)).base,
      ((classifyingGmPoints K).map (eqToHom h).toLoc).toFunctor.obj
        (P.snd : Pseudofunctor.Grothendieck (classifyingGmPoints K)).fiber⟩
  let m : P.snd ⟶ s := { base := eqToHom h, fiber := 𝟙 _ }
  have h₃ : IsTrivialised s := h₂.of_hom m
  rw [hP]
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₃⟩ := h₃
  exact ⟨Scheme.Modules.tensorMapIso e₁ e₃ ≪≫ Scheme.Modules.tensorUnitIso _⟩

end Values

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x : 𝟙_ (Over (AlgebraicGeometry.Spec (CommRingCat.of k))) ⟶ X)
  (a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)

/-- **The class on `Pic_dR`**: pulled back from `pt/𝔾ₘ`, additive along tensor product maps,
non-zero on the curve. -/
theorem exists_evaluationClass
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})} (i : L ≅
      (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (hD : ∀ c : unitSheaf (ClassicalPrestack.deRham (k := k) (classifyingGm (CommRingCat.of k))) ⟶
        (hoPullback (toPoint (ClassicalPrestack.deRham (k := k)
          (classifyingGm (CommRingCat.of k))))).obj L, c ≠ 0 →
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (a.comp (evaluationAt x))) c ≠ 0) :
    ∃ e : unitSheaf (ClassicalPrestack.deRham (k := k) (picardPrestack X)) ⟶
        (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (picardPrestack X)))).obj L,
      (∃ c, e = pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (evaluationAt x)) c) ∧
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) a) e ≠ 0 ∧
      ∀ m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
        HasTensorValues m →
        pointClassPullback (ClassicalPrestack.deRhamMap (k := k) m) e =
          pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareFst X)) e +
            pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareSnd X)) e := by
  obtain ⟨c, hc, -, hop⟩ := exists_classifyingGmClass_operations i
  obtain ⟨μ, hμ⟩ := exists_tensorGm (CommRingCat.of k)
  obtain ⟨v, w, hvw⟩ := hop μ
  let ev := evaluationAt x
  let e := pointClassPullback (ClassicalPrestack.deRhamMap (k := k) ev) c
  have hea : pointClassPullback (ClassicalPrestack.deRhamMap (k := k) a) e ≠ 0 := by
    rw [pointClassPullback_deRhamMap_comp]
    exact hD c hc
  have he : e ≠ 0 := fun h => hea (by rw [h, pointClassPullback_zero])
  refine ⟨e, ⟨c, rfl⟩, hea, fun m hm => ?_⟩
  exact pointClassPullback_eq_add_of_square (k := k) i (trivialPicardPoint X) m ev μ hvw he
    (pointClassPullback_eq_of_areVerticallyIso x _ _
      (fun q _ => areVerticallyIso_tensorMap x hm hμ q)
      (fun _ h₁ h₂ => isTrivialised_tensorValue hμ _ h₁ h₂) c)
    (pointClassPullback_eq_of_areVerticallyIso x _ _
      (fun q _ => areVerticallyIso_unitRight x hm q) (fun _ h₁ _ => h₁) c)
    (pointClassPullback_eq_of_areVerticallyIso x _ _
      (fun q _ => areVerticallyIso_unitLeft x hm q) (fun _ _ h₂ => h₂) c)

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
