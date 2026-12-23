import Canon.Lemmas.SatakeTheory.Tori.Equivalence.PicardChart
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ProductClass
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SchemeUnit

/-!
# Classes of degree two on the Picard stack of a curve

A class of degree two on the de Rham prestack of the Picard stack that vanishes on constant line
bundles is, on line bundles of degree zero, the pullback of a class of the Jacobian.  As the
Jacobian is smooth and proper, such a class is nilpotent there.

See more: Laumon, *Transformation de Fourier généralisée*, Section 6.

## Main results

* `SatakeTheory.Tori.exists_jacobianClass`.
-/

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry SSet InfinityCat InfinityFoundations
  ClassicalLanglands DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
  LanglandsSpectral.RK1 LanglandsStatement.RankOne

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves hasZeroObject_hoSheaves additive_shift_hoSheaves pretriangulated_hoSheaves

/-- A class that vanishes on `pt/𝔾ₘ` comes from the other factor on families that factor through the
product. -/
theorem exists_class_of_prod {k : Type u} [Field k] [CharZero k] {P S G : ClassicalPrestack k}
    (hG : G = classifyingGm (CommRingCat.of k))
    (hneg : ∀ j : ℤ, j < 0 → ∀ e : LanglandsSpectral.unitSheaf S.deRham ⟶
      (hoPullback (Prestack.toPoint S.deRham)).obj
        ((LanglandsSpectral.unitSheaf (Prestack.point k))⟦j⟧), e = 0)
    (hend : ∀ φ : LanglandsSpectral.unitSheaf S.deRham ⟶ LanglandsSpectral.unitSheaf S.deRham,
      ∃ v, φ = scalarEnd S.deRham v)
    (s : (base k).toBasedCategory ⥤ᵇ S.toBasedCategory)
    (q : (S.prod G).toBasedCategory ⥤ᵇ P.toBasedCategory)
    {L : hoFunctor.obj (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})}
    (i : L ≅ (LanglandsSpectral.unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    (τ : LanglandsSpectral.unitSheaf P.deRham ⟶ (hoPullback (Prestack.toPoint P.deRham)).obj L)
    (hτ : pointClassPullback (ClassicalPrestack.deRhamMap
      ((prodLift (G.toFinal.comp s) (BasedFunctor.id _)).comp q)) τ = 0) :
    ∃ σ : LanglandsSpectral.unitSheaf S.deRham ⟶ (hoPullback (Prestack.toPoint S.deRham)).obj L,
      ∀ {Y : ClassicalPrestack k} {b : Y.toBasedCategory ⥤ᵇ P.toBasedCategory}
        (f : Y.toBasedCategory ⥤ᵇ (S.prod G).toBasedCategory), Nonempty (f.comp q ⟶ b) →
        pointClassPullback (ClassicalPrestack.deRhamMap b) τ = pointClassPullback
          (ClassicalPrestack.deRhamMap (f.comp (fiberProductFst S.toFinal G.toFinal))) σ := by
  obtain ⟨σ, hσ⟩ := exists_eq_pointClassPullback_fst hneg hend s i hG
    (pointClassPullback (ClassicalPrestack.deRhamMap q) τ)
    ((pointClassPullback_deRhamMap_comp _ q τ).trans hτ)
  refine ⟨σ, fun {Y b} f ⟨α⟩ => ?_⟩
  rw [← pointClassPullback_eq_of_iso α, ← pointClassPullback_deRhamMap_comp, hσ,
    pointClassPullback_deRhamMap_comp]

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

include x in
/-- **Classes of degree two that vanish on constant line bundles** come from the Jacobian, on line
bundles of degree zero. -/
theorem exists_jacobianClass [CharZero k]
    {t : (base k).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ht : Nonempty (bundleAt (t.obj (CommAlgCat.of k k)) ≅ SheafOfModules.unit _)) :
    ∃ (W : Over (Spec (CommRingCat.of k))) (n : ℕ) (_ : SmoothOfRelativeDimension n W.hom)
      (_ : IsProper W.hom)
      (i : (classifyingGm (CommRingCat.of k)).toBasedCategory ⥤ᵇ
        (picardPrestack X).toBasedCategory),
      Nonempty ((trivialPointGm (CommRingCat.of k)).comp i ⟶ t) ∧
      ∀ {L : hoFunctor.obj (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})}
        (_ : L ≅ (LanglandsSpectral.unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
        (τ : LanglandsSpectral.unitSheaf (ClassicalPrestack.deRham (k := k) (picardPrestack X)) ⟶
          (hoPullback (Prestack.toPoint
            (ClassicalPrestack.deRham (k := k) (picardPrestack X)))).obj L),
        pointClassPullback (k := k) (ClassicalPrestack.deRhamMap (k := k) i) τ = 0 →
        ∃ σ : LanglandsSpectral.unitSheaf (ClassicalPrestack.deRham (k := k) (schemePrestack W)) ⟶
            (hoPullback (Prestack.toPoint
              (ClassicalPrestack.deRham (k := k) (schemePrestack W)))).obj L,
          ∀ {Y : ClassicalPrestack k}
            (b : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory),
            (∀ y, HasDegree 0 (b.obj y)) →
            ∃ f : Y.toBasedCategory ⥤ᵇ (schemePrestack W).toBasedCategory,
              pointClassPullback (k := k) (ClassicalPrestack.deRhamMap (k := k) b) τ =
                pointClassPullback (k := k) (ClassicalPrestack.deRhamMap (k := k) f) σ := by
  obtain ⟨W, r, n, hs, hp, hW, ⟨o⟩⟩ := exists_jacobian x
  obtain ⟨q, s, hi, hq⟩ := exists_picardChart x r ht
  refine ⟨W, n, hs, hp, (prodLift ((classifyingGm (CommRingCat.of k)).toFinal.comp s)
    (BasedFunctor.id _)).comp q, hi, ?_⟩
  intro L i τ hτ
  have : Smooth W.hom := SmoothOfRelativeDimension.smooth (n := n) _
  obtain ⟨y, hy⟩ := exists_isDeterminedAt_schemeDeRham o
  obtain ⟨σ, hσ⟩ := exists_class_of_prod (k := k) (P := picardPrestack X)
    (S := schemePrestack W) rfl (fun _ hj => hy.eq_zero_of_pointClass_neg hj)
    hy.exists_eq_scalarEnd s q i τ hτ
  exact ⟨σ, fun {Y} b hb => (hq b hb).imp' _ hσ⟩

end SatakeTheory.Tori

end
