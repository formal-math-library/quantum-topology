import Canon.Lemmas.ClassicalLanglands.Picard.MapValues
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ClassifyingGmClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorValues

/-!
# Additivity of classes of degree two pulled back by evaluation

A class of degree two pulled back by evaluation adds along an operation on pairs whose value keeps
both axes, and the values of tensor product maps at a rational point are the tensor products of
the values.

See more: Laumon, *Transformation de Fourier généralisée*, Section 6.

## Main results

* `LanglandsSpectral.RK1.pointClassPullback_eq_add_of_square`;
* `LanglandsSpectral.RK1.areVerticallyIso_tensorMap`.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat InfinityFoundations
open MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
open LanglandsStatement ClassicalLanglands AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves pretriangulated_hoSheaves

variable {k : Type u} [Field k] [CharZero k]

/-- The unit scalar acts as the identity. -/
theorem scalarEnd_id (V : Prestack k) : scalarEnd V (𝟙 _) = 𝟙 (unitSheaf V) := by
  simp [scalarEnd]

/-- A scalar fixing a non-zero class is one. -/
theorem eq_id_of_scalarEnd_comp_eq {V : Prestack k}
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    {e : unitSheaf V ⟶ (hoPullback (toPoint V)).obj L} (he : e ≠ 0)
    {v : unitSheaf (Prestack.point k) ⟶ unitSheaf (Prestack.point k)} (hv : scalarEnd V v ≫ e = e) :
    v = 𝟙 _ := by
  by_contra hne
  have := isIso_of_ne_zero_point k (v - 𝟙 _) (sub_ne_zero.2 hne)
  have : IsIso (scalarEnd V (v - 𝟙 _)) := by
    unfold scalarEnd
    infer_instance
  refine he ?_
  rw [← cancel_epi (scalarEnd V (v - 𝟙 _)), comp_zero, scalarEnd_sub, Preadditive.sub_comp, hv,
    scalarEnd_id, Category.id_comp, sub_self]

/-- Pulled back along a map through the final prestack, a class of degree two is zero. -/
theorem pointClassPullback_of_base {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})}
    (i : L ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧) {P Q : ClassicalPrestack k}
    (F : P.toBasedCategory ⥤ᵇ (ClassicalPrestack.base k).toBasedCategory)
    (G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ Q.toBasedCategory)
    (e : unitSheaf Q.deRham ⟶ (hoPullback (toPoint Q.deRham)).obj L) :
    pointClassPullback (ClassicalPrestack.deRhamMap (F.comp G)) e = 0 := by
  refine (pointClassPullback_comp (ClassicalPrestack.deRhamMap F)
    (ClassicalPrestack.deRhamMap G) e).symm.trans ?_
  rw [eq_zero_of_class_base two_ne_zero i (pointClassPullback _ e), pointClassPullback_zero]

/-- Classes pull back along composites. -/
theorem pointClassPullback_deRhamMap_comp
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})} {U V W : ClassicalPrestack k}
    (F : U.toBasedCategory ⥤ᵇ V.toBasedCategory) (G : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (d : unitSheaf W.deRham ⟶ (hoPullback (toPoint W.deRham)).obj L) :
    pointClassPullback (ClassicalPrestack.deRhamMap F)
        (pointClassPullback (ClassicalPrestack.deRhamMap G) d) =
      pointClassPullback (ClassicalPrestack.deRhamMap (F.comp G)) d :=
  pointClassPullback_comp _ _ d

/-- Where both coefficients of the operation are tested on an axis, a pulled-back class adds. -/
theorem pointClassPullback_eq_add_of_axes
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})} {P Q B : ClassicalPrestack k}
    (p₁ p₂ m : P.toBasedCategory ⥤ᵇ Q.toBasedCategory)
    (s D₁ D₂ : Q.toBasedCategory ⥤ᵇ P.toBasedCategory)
    (O : Q.toBasedCategory ⥤ᵇ Q.toBasedCategory)
    (ev : Q.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (μ : (B.prod B).toBasedCategory ⥤ᵇ B.toBasedCategory)
    (hs₁ : s.comp p₁ = BasedFunctor.id _) (hs₂ : s.comp p₂ = BasedFunctor.id _)
    (h₁₁ : D₁.comp p₁ = BasedFunctor.id _) (h₁₂ : D₁.comp p₂ = O)
    (h₂₁ : D₂.comp p₁ = O) (h₂₂ : D₂.comp p₂ = BasedFunctor.id _)
    {c : unitSheaf B.deRham ⟶ (hoPullback (toPoint B.deRham)).obj L}
    {v w : unitSheaf (Prestack.point k) ⟶ unitSheaf (Prestack.point k)}
    (hvw : pointClassPullback (ClassicalPrestack.deRhamMap μ) c =
      scalarEnd (B.prod B).deRham v ≫ pointClassPullback (ClassicalPrestack.deRhamMap
          (ClassicalPrestack.fiberProductFst B.toFinal B.toFinal)) c +
        scalarEnd (B.prod B).deRham w ≫ pointClassPullback (ClassicalPrestack.deRhamMap
          (ClassicalPrestack.fiberProductSnd B.toFinal B.toFinal)) c)
    (he : pointClassPullback (ClassicalPrestack.deRhamMap ev) c ≠ 0)
    (hO : pointClassPullback (ClassicalPrestack.deRhamMap O)
      (pointClassPullback (ClassicalPrestack.deRhamMap ev) c) = 0)
    (hm : pointClassPullback (ClassicalPrestack.deRhamMap (m.comp ev)) c =
      pointClassPullback (ClassicalPrestack.deRhamMap
        ((ClassicalPrestack.prodLift (p₁.comp ev) (p₂.comp ev)).comp μ)) c)
    (ha₁ : pointClassPullback (ClassicalPrestack.deRhamMap (((p₁.comp D₁).comp m).comp ev)) c =
      pointClassPullback (ClassicalPrestack.deRhamMap (p₁.comp ev)) c)
    (ha₂ : pointClassPullback (ClassicalPrestack.deRhamMap (((p₂.comp D₂).comp m).comp ev)) c =
      pointClassPullback (ClassicalPrestack.deRhamMap (p₂.comp ev)) c) :
    pointClassPullback (ClassicalPrestack.deRhamMap m)
        (pointClassPullback (ClassicalPrestack.deRhamMap ev) c) =
      pointClassPullback (ClassicalPrestack.deRhamMap p₁)
          (pointClassPullback (ClassicalPrestack.deRhamMap ev) c) +
        pointClassPullback (ClassicalPrestack.deRhamMap p₂)
          (pointClassPullback (ClassicalPrestack.deRhamMap ev) c) := by
  have hid : ∀ d, pointClassPullback (L := L) (ClassicalPrestack.deRhamMap
      (BasedFunctor.id Q.toBasedCategory)) d = d := fun d => pointClassPullback_id d
  let ev2 := ClassicalPrestack.prodLift (p₁.comp ev) (p₂.comp ev)
  have hf : ev2.comp (ClassicalPrestack.fiberProductFst B.toFinal B.toFinal) = p₁.comp ev := rfl
  have hg : ev2.comp (ClassicalPrestack.fiberProductSnd B.toFinal B.toFinal) = p₂.comp ev := rfl
  have h1 : pointClassPullback (ClassicalPrestack.deRhamMap m)
      (pointClassPullback (ClassicalPrestack.deRhamMap ev) c) =
      scalarEnd _ v ≫ pointClassPullback (ClassicalPrestack.deRhamMap p₁)
          (pointClassPullback (ClassicalPrestack.deRhamMap ev) c) +
        scalarEnd _ w ≫ pointClassPullback (ClassicalPrestack.deRhamMap p₂)
          (pointClassPullback (ClassicalPrestack.deRhamMap ev) c) := by
    rw [pointClassPullback_deRhamMap_comp, hm, ← pointClassPullback_deRhamMap_comp, hvw,
      pointClassPullback_add, pointClassPullback_scalarEnd_comp, pointClassPullback_scalarEnd_comp,
      pointClassPullback_deRhamMap_comp, pointClassPullback_deRhamMap_comp, hf, hg,
      pointClassPullback_deRhamMap_comp, pointClassPullback_deRhamMap_comp]
  have haxis : ∀ pr D : _, s.comp pr = BasedFunctor.id _ →
      pointClassPullback (ClassicalPrestack.deRhamMap (((pr.comp D).comp m).comp ev)) c =
        pointClassPullback (ClassicalPrestack.deRhamMap (pr.comp ev)) c →
      pointClassPullback (ClassicalPrestack.deRhamMap D)
        (pointClassPullback (ClassicalPrestack.deRhamMap m)
          (pointClassPullback (ClassicalPrestack.deRhamMap ev) c)) =
        pointClassPullback (ClassicalPrestack.deRhamMap ev) c := fun pr D hs h => by
    rw [← pointClassPullback_deRhamMap_comp, ← pointClassPullback_deRhamMap_comp,
      ← pointClassPullback_deRhamMap_comp, ← pointClassPullback_deRhamMap_comp] at h
    have h' := congrArg (pointClassPullback (ClassicalPrestack.deRhamMap s)) h
    rwa [pointClassPullback_deRhamMap_comp s pr, hs, hid, pointClassPullback_deRhamMap_comp s pr,
      hs, hid] at h'
  have k₁ := haxis p₁ D₁ hs₁ ha₁
  rw [h1, pointClassPullback_add, pointClassPullback_scalarEnd_comp,
    pointClassPullback_scalarEnd_comp, pointClassPullback_deRhamMap_comp D₁,
    pointClassPullback_deRhamMap_comp D₁, h₁₁, h₁₂, hid, hO, comp_zero,
    add_zero] at k₁
  have k₂ := haxis p₂ D₂ hs₂ ha₂
  rw [h1, pointClassPullback_add, pointClassPullback_scalarEnd_comp,
    pointClassPullback_scalarEnd_comp, pointClassPullback_deRhamMap_comp D₂,
    pointClassPullback_deRhamMap_comp D₂, h₂₁, h₂₂, hid, hO, comp_zero,
    zero_add] at k₂
  rw [h1, eq_id_of_scalarEnd_comp_eq he k₁, eq_id_of_scalarEnd_comp_eq he k₂, scalarEnd_id,
    Category.id_comp, Category.id_comp]

/-- On the square of a prestack with a point, an operation whose value keeps both axes adds
pulled-back classes of degree two. -/
theorem pointClassPullback_eq_add_of_square
    {L : hoFunctor.obj (QCoh (Prestack.point k) : SSet.{u + 1})} (i : L ≅
      (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    {Q B : ClassicalPrestack k}
    (G : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ Q.toBasedCategory)
    (m : (Q.prod Q).toBasedCategory ⥤ᵇ Q.toBasedCategory)
    (ev : Q.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (μ : (B.prod B).toBasedCategory ⥤ᵇ B.toBasedCategory)
    {c : unitSheaf B.deRham ⟶ (hoPullback (toPoint B.deRham)).obj L}
    {v w : unitSheaf (Prestack.point k) ⟶ unitSheaf (Prestack.point k)}
    (hvw : pointClassPullback (ClassicalPrestack.deRhamMap μ) c =
      scalarEnd (B.prod B).deRham v ≫ pointClassPullback (ClassicalPrestack.deRhamMap
          (ClassicalPrestack.fiberProductFst B.toFinal B.toFinal)) c +
        scalarEnd (B.prod B).deRham w ≫ pointClassPullback (ClassicalPrestack.deRhamMap
          (ClassicalPrestack.fiberProductSnd B.toFinal B.toFinal)) c)
    (he : pointClassPullback (ClassicalPrestack.deRhamMap ev) c ≠ 0)
    (hm : pointClassPullback (ClassicalPrestack.deRhamMap (m.comp ev)) c =
      pointClassPullback (ClassicalPrestack.deRhamMap
        ((ClassicalPrestack.prodLift
          ((ClassicalPrestack.fiberProductFst Q.toFinal Q.toFinal).comp ev)
          ((ClassicalPrestack.fiberProductSnd Q.toFinal Q.toFinal).comp ev)).comp μ)) c)
    (ha₁ : pointClassPullback (ClassicalPrestack.deRhamMap
        ((((ClassicalPrestack.fiberProductFst Q.toFinal Q.toFinal).comp
          (ClassicalPrestack.prodLift (BasedFunctor.id _) (Q.toFinal.comp G))).comp m).comp ev)) c =
      pointClassPullback (ClassicalPrestack.deRhamMap
        ((ClassicalPrestack.fiberProductFst Q.toFinal Q.toFinal).comp ev)) c)
    (ha₂ : pointClassPullback (ClassicalPrestack.deRhamMap
        ((((ClassicalPrestack.fiberProductSnd Q.toFinal Q.toFinal).comp
          (ClassicalPrestack.prodLift (Q.toFinal.comp G) (BasedFunctor.id _))).comp m).comp ev)) c =
      pointClassPullback (ClassicalPrestack.deRhamMap
        ((ClassicalPrestack.fiberProductSnd Q.toFinal Q.toFinal).comp ev)) c) :
    pointClassPullback (ClassicalPrestack.deRhamMap m)
        (pointClassPullback (ClassicalPrestack.deRhamMap ev) c) =
      pointClassPullback (ClassicalPrestack.deRhamMap
          (ClassicalPrestack.fiberProductFst Q.toFinal Q.toFinal))
          (pointClassPullback (ClassicalPrestack.deRhamMap ev) c) +
        pointClassPullback (ClassicalPrestack.deRhamMap
          (ClassicalPrestack.fiberProductSnd Q.toFinal Q.toFinal))
          (pointClassPullback (ClassicalPrestack.deRhamMap ev) c) :=
  pointClassPullback_eq_add_of_axes _ _ m
    (ClassicalPrestack.prodLift (X := Q) (Y := Q) (BasedFunctor.id _) (BasedFunctor.id _)) _ _
    (Q.toFinal.comp G) ev μ rfl rfl rfl rfl rfl rfl hvw he
    (pointClassPullback_of_base i Q.toFinal G _) hm ha₁ ha₂

section Values

variable {K : CommRingCat.{u}} {X : Over (AlgebraicGeometry.Spec K)}
  (x : 𝟙_ (Over (AlgebraicGeometry.Spec K)) ⟶ X)

/-- At a point, two maps to `pt/𝔾ₘ` give values joined over the identity. -/
def AreVerticallyIso {P : ClassicalPrestack K} (q : P.obj)
    (F F' : P.toBasedCategory ⥤ᵇ (classifyingGm K).toBasedCategory) : Prop :=
  ∃ (h : (classifyingGm K).p.obj (F.obj q) = (classifyingGm K).p.obj (F'.obj q))
    (f : F.obj q ⟶ F'.obj q), (classifyingGm K).p.map f = eqToHom h

/-- The value of a tensor map is the tensor product of the two values. -/
theorem areVerticallyIso_tensorMap
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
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
    (q : (picardSquare X).obj) :
    AreVerticallyIso q (m.comp (evaluationAt x))
      ((ClassicalPrestack.prodLift ((picardSquareFst X).comp (evaluationAt x))
        ((picardSquareSnd X).comp (evaluationAt x))).comp μ) := by
  obtain ⟨h, hq⟩ := hμ ((ClassicalPrestack.prodLift ((picardSquareFst X).comp (evaluationAt x))
    ((picardSquareSnd X).comp (evaluationAt x))).obj q)
  exact exists_vertical_evaluationAt_tensor x ((picardSquareFst X).obj q)
    ((picardSquareSnd X).obj q) (m.obj q)
    (((picardSquareFst X).w_obj q).trans (m.w_obj q).symm)
    (((picardSquareSnd X).w_obj q).trans (m.w_obj q).symm) (hm q).some _ h hq

/-- Tensoring with the trivial bundle on the right keeps the value. -/
theorem areVerticallyIso_unitRight
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
    (q : (picardSquare X).obj) :
    AreVerticallyIso q ((((picardSquareFst X).comp (ClassicalPrestack.prodLift (BasedFunctor.id _)
      ((ClassicalPrestack.toFinal (picardPrestack X)).comp (trivialPicardPoint X)))).comp m).comp
        (evaluationAt x))
      ((picardSquareFst X).comp (evaluationAt x)) := by
  let D : (picardPrestack X).toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory :=
    ClassicalPrestack.prodLift (BasedFunctor.id _)
      ((ClassicalPrestack.toFinal (picardPrestack X)).comp (trivialPicardPoint X))
  let b := (picardSquareFst X).obj q
  exact exists_vertical_evaluationAt_unit x b (m.obj (D.obj b)) ((picardPrestack X).p.obj b)
    (((picardSquareFst X).w_obj (D.obj b)).trans (m.w_obj (D.obj b)).symm)
    (((picardSquareSnd X).w_obj (D.obj b)).trans (m.w_obj (D.obj b)).symm) (hm (D.obj b)).some

/-- Tensoring with the trivial bundle on the left keeps the value. -/
theorem areVerticallyIso_unitLeft
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
    (q : (picardSquare X).obj) :
    AreVerticallyIso q ((((picardSquareSnd X).comp (ClassicalPrestack.prodLift
      ((ClassicalPrestack.toFinal (picardPrestack X)).comp (trivialPicardPoint X))
        (BasedFunctor.id _))).comp m).comp (evaluationAt x))
      ((picardSquareSnd X).comp (evaluationAt x)) := by
  let D : (picardPrestack X).toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory :=
    ClassicalPrestack.prodLift
      ((ClassicalPrestack.toFinal (picardPrestack X)).comp (trivialPicardPoint X))
      (BasedFunctor.id _)
  let b := (picardSquareSnd X).obj q
  exact exists_vertical_evaluationAt_unit x b (m.obj (D.obj b)) ((picardPrestack X).p.obj b)
    (((picardSquareSnd X).w_obj (D.obj b)).trans (m.w_obj (D.obj b)).symm)
    (((picardSquareFst X).w_obj (D.obj b)).trans (m.w_obj (D.obj b)).symm)
    ((hm (D.obj b)).some ≪≫ Scheme.Modules.tensorSwap _ _)

end Values

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
