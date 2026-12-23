import Canon.Lemmas.MainEquivalence.Chart.TorusFrame
import Canon.Lemmas.MainEquivalence.VacuumCharacter.LinearForms

/-!
# Transitions of bundles with sections over a frame

A frame of a torus bundle gives two charts with sections in the sense of `BunUnipotent.TwoCharts`.
If a point of `Bun_N` is glued by a point of the Borel subgroup, which is the product of a point of
the unipotent radical and the transition of the torus bundle, then the first factor is its
transition.

## Main definitions

* `LanglandsStatement.TorusFrame.twoCharts`: the charts of a frame.

## Main results

* `LanglandsStatement.TorusFrame.IsGluedBy.exists_isTransition`: the transition of a glued bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra HopfAlgebra.BorelTorus TensorProduct ClassicalLanglands BunUnipotent
open BunUnipotent.Cospan PositiveGradedBialgebra
open scoped MonObj

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} (w : TorusFrame F)

/-- The charts of a frame with the sections and their transition. -/
def twoCharts : TwoCharts Λ X F (.of k w.curve.A₀) (.of k w.curve.A₁) (.of k w.curve.A)
    (CommAlgCat.ofHom w.curve.i₀) (CommAlgCat.ofHom w.curve.i₁) where
  chart₀ := w.cover.ι₀
  chart₁ := w.cover.ι₁
  isPullback := w.cover.isPullback_ι
  isOpenPair := w.cover.isOpenPair_ι
  sect₀ := w.sect₀
  sect₁ := w.sect₁
  point := w.point
  sect₀_proj := w.sect₀_proj
  sect₁_proj := w.sect₁_proj
  transition := w.transition

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The charts of the product with an affine scheme, for both orders of the factors. -/
theorem algHomEquivSpec_comm_prodChart {A R : Type u} [CommRing A] [Algebra k A] [CommRing R]
    [Algebra k R] (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) :
    algHomEquivSpec (Algebra.TensorProduct.comm k R A).toAlgHom ≫ prodChart j R =
      chartIncl (R := .of k A) j (.of k R) := by
  have e₀ : (Algebra.TensorProduct.comm k R A).toAlgHom.comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeLeft := AlgHom.ext fun x ↦ by simp
  have e₁ : (Algebra.TensorProduct.comm k R A).toAlgHom.comp Algebra.TensorProduct.includeLeft =
      Algebra.TensorProduct.includeRight := AlgHom.ext fun x ↦ by simp
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prodChart_fst, ← algHomEquivSpec_comp_assoc, e₀]
    exact (chartIncl_fst (R := .of k A) j (.of k R)).symm
  · rw [Category.assoc, prodChart_snd, ← algHomEquivSpec_comp, e₁]
    exact (chartIncl_snd (R := .of k A) j (.of k R)).symm

variable {w} {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
  (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

include hinj hr

/-- **A bundle glued by a point of the Borel subgroup has this point as its transition.** -/
theorem IsGluedBy.exists_isTransition {a : BunUnipotentPoint P X F}
    {γ : Points k H (a.borel.algebra ⊗[k] w.curve.A)} (h : w.IsGluedBy a γ)
    {n : Points k (H ⧸ P.radical) (w.curve.A ⊗[k] a.borel.algebra)}
    (hn : pointsMap k H (Algebra.TensorProduct.comm k a.borel.algebra w.curve.A).toAlgHom γ =
      subgroupPoints P.radical n * HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
        ((Algebra.TensorProduct.includeLeft :
          w.curve.A →ₐ[k] w.curve.A ⊗[k] a.borel.algebra).toMonoidHom.comp w.point)) :
    ∃ (e₀ : (w.twoCharts.frame a.borel.algebra).piece₀ ⟶ a.borel.torsor.tot)
      (e₁ : (w.twoCharts.frame a.borel.algebra).piece₁ ⟶ a.borel.torsor.tot),
      (w.twoCharts.frame a.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
        P.radicalInclusion a.borel.torsor a.toFixed e₀ e₁ (radicalPoint _ n) := by
  obtain ⟨g, e₀, e₁, hγ, p₀, p₁, q₀, q₁, ht⟩ := h
  obtain ⟨hf, hf'⟩ := (inducesTorusTorsor_iff hinj hr).1 a.fixed
  let K := a.borel.algebra
  have hK {A : Type u} [CommRing A] [Algebra k A]
      {S : Over (Spec (CommRingCat.of k))} (s : (Spec (.of A)).asOver (Spec (.of k)) ⟶ S) :
      algHomEquivSpec (Algebra.TensorProduct.comm k K A).toAlgHom ≫
        algHomEquivSpec Algebra.TensorProduct.includeRight ≫ s =
          algHomEquivSpec Algebra.TensorProduct.includeLeft ≫ s := by
    rw [← algHomEquivSpec_comp_assoc]
    exact congrArg (algHomEquivSpec · ≫ s) (AlgHom.ext fun x ↦ by simp)
  refine ⟨algHomEquivSpec (Algebra.TensorProduct.comm k a.borel.algebra w.curve.A₀).toAlgHom ≫ e₀,
    algHomEquivSpec (Algebra.TensorProduct.comm k a.borel.algebra w.curve.A₁).toAlgHom ≫ e₁,
    hf', hf, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) p₀).trans
      (algHomEquivSpec_comm_prodChart _))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) p₁).trans
      (algHomEquivSpec_comm_prodChart _))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) q₀).trans (hK _))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) q₁).trans (hK _))
  · let R := w.curve.A ⊗[k] K
    let c : K ⊗[k] w.curve.A →ₐ[k] R := (Algebra.TensorProduct.comm k K w.curve.A).toAlgHom
    let t : Multiplicative Λ →* R := (Algebra.TensorProduct.includeLeft :
      w.curve.A →ₐ[k] R).toMonoidHom.comp w.point
    let N' : Points k (H ⧸ P.borel) R := Points.ofAlgHom k _ ((pointHom n).comp
      (P.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical))
    let T' : Points k (H ⧸ P.borel) R := Points.ofAlgHom k _ ((AddMonoidAlgebra.lift k R Λ t).comp
      (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ))
    have hN : subgroupPoints P.borel N' = subgroupPoints P.radical n :=
      Units.ext (WithConv.ext (AlgHom.ext fun _ ↦ rfl))
    have hT : subgroupPoints P.borel T' =
        HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t :=
      Units.ext (WithConv.ext (AlgHom.ext fun _ ↦ rfl))
    have hG : Points.ofAlgHom k _ (c.comp g) = N' * T' := subgroupPoints_injective P.borel (by
      rw [map_mul, hN, hT]
      refine Eq.trans ?_ hn
      rw [← hγ]
      exact Units.ext (WithConv.ext (AlgHom.ext fun _ ↦ rfl)))
    have hp : (w.twoCharts.frame K).point = charPoint t :=
      affineMap_charPoint (chartLeft (.of k w.curve.A) K) w.point
    have key : algHomEquivSpec (c.comp g) = (radicalPoint (.of k R) n ≫ P.radicalInclusion) *
        ((w.twoCharts.frame K).point ≫ P.torusInclusion) := by
      rw [hp]
      have hG' := congrArg (fun q : Points k (H ⧸ P.borel) R ↦ algHomEquivSpec (pointHom q)) hG
      exact (hG'.trans (algHomEquivSpec_mul N'.val T'.val)).trans
        (congrArg₂ (· * ·) (algHomEquivSpec_comp (pointHom n)
            (P.radicalRestriction : H ⧸ P.borel →ₐ[k] H ⧸ P.radical))
          (algHomEquivSpec_comp (AddMonoidAlgebra.lift k R Λ t)
            (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ)))
    have h₀ : algHomEquivSpec c ≫ algHomEquivSpec ((w.curve.res₀ K).restrictScalars k) =
        (w.twoCharts.frame K).res₀ ≫
          algHomEquivSpec (Algebra.TensorProduct.comm k K w.curve.A₀).toAlgHom := by
      have : c.comp ((w.curve.res₀ K).restrictScalars k) =
          (Algebra.TensorProduct.map w.curve.i₀ (AlgHom.id k K)).comp
            (Algebra.TensorProduct.comm k K w.curve.A₀).toAlgHom :=
        Algebra.TensorProduct.ext' fun _ _ ↦ rfl
      exact (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec this).trans
        (algHomEquivSpec_comp _ _))
    have h₁ : algHomEquivSpec c ≫ algHomEquivSpec ((w.curve.res₁ K).restrictScalars k) =
        (w.twoCharts.frame K).res₁ ≫
          algHomEquivSpec (Algebra.TensorProduct.comm k K w.curve.A₁).toAlgHom := by
      have : c.comp ((w.curve.res₁ K).restrictScalars k) =
          (Algebra.TensorProduct.map w.curve.i₁ (AlgHom.id k K)).comp
            (Algebra.TensorProduct.comm k K w.curve.A₁).toAlgHom :=
        Algebra.TensorProduct.ext' fun _ _ ↦ rfl
      exact (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec this).trans
        (algHomEquivSpec_comp _ _))
    rw [← key]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₁) h₁.symm)).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (algHomEquivSpec c ≫ ·) ht)).trans ?_
    rw [comp_lift_assoc, ← algHomEquivSpec_comp]
    refine congrArg (lift · (algHomEquivSpec (c.comp g)) ≫ a.borel.torsor.act) ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e₀) h₀).trans (Category.assoc _ _ _))

end LanglandsStatement.TorusFrame
