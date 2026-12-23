import Canon.Lemmas.SatakeTheory.VacuumChart.Slice

/-!
# Sections of a torus bundle over a cover

The family of a torus bundle on a curve has sections over a cover by two charts on which the bundle
has sections, with the same transition.

## Main result

* `SatakeTheory.CoarseFunctor.nonempty_torusFrame`
-/

noncomputable section

open TensorProduct CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SplitTorus BunUnipotent BunUnipotent.Cospan HopfAlgebra LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [Algebra.FinitePresentation k (AddMonoidAlgebra k Λ)] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} {D : TwoChartCover X.hom}
  (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))

/-- **Sections of a torus bundle on two charts** are sections of its family, with the transition. -/
theorem nonempty_torusFrame (hc₀ : c.chart₀ = chartι D.isAffineOpen₀)
    (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)
    (B : Restriction (H := AddMonoidAlgebra k Λ) D
      ⟨.of k k, F.pullback (fst X ((algSpec (CommRingCat.of k)).obj (.op (.of k k))))⟩) :
    Nonempty (B.family.Frame (TwoChartTorsor.torusTransition (overlapPoint D c))) := by
  have h := F.isPullback_pullbackFst (fst X ((algSpec (CommRingCat.of k)).obj (.op (.of k k))))
  let q₀ : (Spec (.of (k ⊗[k] D.toTwoChartCurve.A₀))).asOver (Spec (.of k)) ⟶
    affineBase (chartAlg X.hom D.U₀) := algHomEquivSpec Algebra.TensorProduct.includeRight
  let q₁ : (Spec (.of (k ⊗[k] D.toTwoChartCurve.A₁))).asOver (Spec (.of k)) ⟶
    affineBase (chartAlg X.hom D.U₁) := algHomEquivSpec Algebra.TensorProduct.includeRight
  let q : (Spec (.of (k ⊗[k] D.toTwoChartCurve.A))).asOver (Spec (.of k)) ⟶
    affineBase (chartAlg X.hom (D.U₀ ⊓ D.U₁)) := algHomEquivSpec Algebra.TensorProduct.includeRight
  have h₀ : (q₀ ≫ c.sect₀) ≫ F.proj = D.chart₀ k ≫ fst _ _ := by
    rw [Category.assoc, c.sect₀_proj, hc₀]
    exact (prodChart_fst _ _).symm
  have h₁ : (q₁ ≫ c.sect₁) ≫ F.proj = D.chart₁ k ≫ fst _ _ := by
    rw [Category.assoc, c.sect₁_proj, hc₁]
    exact (prodChart_fst _ _).symm
  have e₀ : algHomEquivSpec ((D.toTwoChartCurve.res₀ k).restrictScalars k) ≫ q₀ =
      q ≫ affineMap (chartAlgRes X.hom inf_le_left) := by
    refine (algHomEquivSpec_comp _ _).symm.trans (Eq.trans ?_ (algHomEquivSpec_comp _ _))
    exact congrArg algHomEquivSpec (AlgHom.ext fun _ ↦ rfl)
  have e₁ : algHomEquivSpec ((D.toTwoChartCurve.res₁ k).restrictScalars k) ≫ q₁ =
      q ≫ affineMap (chartAlgRes X.hom inf_le_right) := by
    refine (algHomEquivSpec_comp _ _).symm.trans (Eq.trans ?_ (algHomEquivSpec_comp _ _))
    exact congrArg algHomEquivSpec (AlgHom.ext fun _ ↦ rfl)
  have hact {S : Over (Spec (CommRingCat.of k))} (x : S ⟶ (F.pullback (fst X _)).tot) (g) :
      (lift x g ≫ (F.pullback _).act) ≫
        F.pullbackFst (fst X ((algSpec (CommRingCat.of k)).obj (.op (.of k k)))) =
          lift (x ≫ F.pullbackFst _) g ≫ F.act := by
    rw [Category.assoc, F.act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd]
  refine (B.isRealisation.exists_frame (h.lift_snd _ _ h₀) (h.lift_snd _ _ h₁)
    (h.hom_ext ?_ ?_)).nonempty
  · refine Eq.trans ?_ (hact _ _).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h.lift_fst _ _ h₁)).trans ?_)
    refine ((reassoc_of% e₁) c.sect₁).trans ?_
    rw [c.transition, comp_lift_assoc]
    refine congrArg (· ≫ F.act) (congrArg₂ lift ?_ ?_)
    · refine ((reassoc_of% e₀) c.sect₀).symm.trans ?_
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (h.lift_fst _ _ h₀))).symm
    · exact (algHomEquivSpec_comp _ _).symm
  · have hproj {S : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor P.toBorelTorus.torusGroup
        (X ⊗ affineBase (.of k k))} (x : S ⟶ Q.tot) (g) :
        (lift x g ≫ Q.act) ≫ Q.proj = x ≫ Q.proj := by
      rw [Category.assoc, Q.act_proj, lift_fst_assoc]
    refine Eq.trans ?_ (hproj _ _).symm
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (h.lift_snd _ _ h₁))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (h.lift_snd _ _ h₀))).symm
    exact (D.isPullback_chart k).w.symm

end SatakeTheory.CoarseFunctor

end
