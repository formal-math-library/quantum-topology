import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Canon.Lemmas.MainEquivalence.Uniformisation.ConstantDerivation
import Canon.Lemmas.MainEquivalence.Uniformisation.CovectorValues
import Canon.Lemmas.MainEquivalence.Uniformisation.PointCover

/-!
# Constant derivations on the charts of a curve

A bundle changed by a loop at a point is constant off the point. So on each algebra over an affine
chart whose points avoid this point there is a constant derivation, over the derivation of the chart
that is constant along the curve.

## Main definitions and results

* `ClassicalLanglands.dualChartHom`: the map of a chart over the dual numbers.
* `ClassicalLanglands.Glueing.exists_isConstantDerivation_chart`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TensorProduct TrivSqZeroExt
open ClassicalLanglands.BunG
open HopfAlgebra (AffineTorsor)

namespace ClassicalLanglands

variable {k : Type u} [Field k] {A R S : Type u} [CommRing A] [Algebra k A] [CommRing R]
  [Algebra k R] [CommRing S] [Algebra k S]

/-- The map of a chart over the dual numbers that is constant along the curve. -/
def dualChartHom (χ : R ⊗[k] A →ₐ[k] S) : DualNumber R ⊗[k] A →ₐ[k] DualNumber S :=
  Algebra.TensorProduct.lift (HopfAlgebra.dualNumberMap (χ.comp Algebra.TensorProduct.includeLeft))
    ((inlAlgHom k S S).comp (χ.comp Algebra.TensorProduct.includeRight)) fun _ _ ↦ .all _ _

theorem dualChartHom_tmul (χ : R ⊗[k] A →ₐ[k] S) (r : DualNumber R) (a : A) :
    dualChartHom χ (r ⊗ₜ a) = inl (χ (r.fst ⊗ₜ a)) + inr (χ (r.snd ⊗ₜ a)) := by
  have h (s : R) : χ (s ⊗ₜ 1) * χ (1 ⊗ₜ a) = χ (s ⊗ₜ a) := by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [dualChartHom, Algebra.TensorProduct.lift_tmul, HopfAlgebra.dualNumberMap_apply]
  ext <;> simp [h]

theorem fst_dualChartHom (χ : R ⊗[k] A →ₐ[k] S) (b : DualNumber R ⊗[k] A) :
    (dualChartHom χ b).fst =
      χ (Algebra.TensorProduct.map (fstHom k R R) (AlgHom.id k A) b) := by
  refine DFunLike.congr_fun (f := (fstHom k S S).comp (dualChartHom χ)) (g := χ.comp
    (Algebra.TensorProduct.map (fstHom k R R) (AlgHom.id k A))) ?_ b
  exact Algebra.TensorProduct.ext' fun r a ↦ by simp [dualChartHom_tmul]

theorem snd_comp_dualChartHom (χ : R ⊗[k] A →ₐ[k] S) :
    (sndHom S S).restrictScalars k ∘ₗ (dualChartHom χ).toLinearMap =
      χ.toLinearMap ∘ₗ ((sndHom R R).restrictScalars k).rTensor A :=
  TensorProduct.ext' fun r a ↦ by simp [dualChartHom_tmul]

theorem dualChartHom_comp_inl (χ : R ⊗[k] A →ₐ[k] S) :
    (dualChartHom χ).comp (Algebra.TensorProduct.map (inlAlgHom k R R) (AlgHom.id k A)) =
      (inlAlgHom k S S).comp χ :=
  Algebra.TensorProduct.ext' fun r a ↦ by simp [dualChartHom_tmul]

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X)

/-- A map to a chart that avoids the point is one to the part off the point. -/
theorem exists_comp_offMap (v : R ⊗[k] A →ₐ[k] S) (hv : ∀ p : PrimeSpectrum S, j.left (p.comap
    (v.comp Algebra.TensorProduct.includeRight).toRingHom) ≠ ratPointImage x) :
    ∃ c : (Spec (.of S)).asOver (Spec (.of k)) ⟶ (pointCover ht).off.obj (op (.of k R)),
      c ≫ (pointCover ht).offMap.app (op (.of k R)) = algHomEquivSpec v ≫ prodChart j R := by
  have hf : (algHomEquivSpec v ≫ prodChart j R) ≫ fst X _ =
      algHomEquivSpec (v.comp (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A)) ≫ j := by
    rw [Category.assoc, prodChart_fst, algHomEquivSpec_comp, Category.assoc]
  exact (openOver_lift (punctureAt x ((algSpec (.of k)).obj (op (.of k R))))
    (algHomEquivSpec v ≫ prodChart j R) (by
      rintro _ ⟨p, rfl⟩
      have := congrArg (fun g : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X ↦ g.left p) hf
      exact fun h ↦ hv p (this.symm.trans h))).exists

instance (B : (CommAlgCat.{u} k)ᵒᵖ) : Mono ((pointCover ht).offMap.app B) :=
  ⟨fun _ _ h ↦ hom_ext_openInclusion h⟩

variable {ht j} in
/-- Maps to the part off the point are natural in the parameter. -/
theorem comp_map_offMap {R' : Type u} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
    {v : R' ⊗[k] A →ₐ[k] S}
    {c : (Spec (.of S)).asOver (Spec (.of k)) ⟶ (pointCover ht).off.obj (op (.of k R'))}
    (hc : c ≫ (pointCover ht).offMap.app (op (.of k R')) = algHomEquivSpec v ≫ prodChart j R') :
    c ≫ (pointCover ht).off.map (CommAlgCat.ofHom f).op ≫
      (pointCover ht).offMap.app (op (.of k R)) =
        algHomEquivSpec (v.comp (Algebra.TensorProduct.map f (AlgHom.id k A))) ≫ prodChart j R := by
  have h : algHomEquivSpec v ≫ prodChart j R' ≫ (X ◁ algHomEquivSpec f) =
      algHomEquivSpec (v.comp (Algebra.TensorProduct.map f (AlgHom.id k A))) ≫ prodChart j R := by
    rw [algHomEquivSpec_comp, Category.assoc, algHomEquivSpec_map_prodChart (ι := j) f (by simp)]
  exact (congrArg (c ≫ ·) ((pointCover ht).offMap.naturality (CommAlgCat.ofHom f).op)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (X ◁ algHomEquivSpec f)) hc).trans
      ((Category.assoc _ _ _).trans h)))

namespace Glueing

open SatakeTheory.CoarseFunctor
open scoped MonObj

variable {ht j} {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {P : OffPoint (LanglandsStatement.hopfGroup k H) (pointCover ht)}
  {g : (pointCover ht).meet.obj (op (dualNumbers P.algebra)) ⟶ LanglandsStatement.hopfGroup k H}
  {E : Glueing P} {F : Glueing ((P.push (toDualNumbers P.algebra)).move g)}
  {N₁ : AffineTorsor k H (P.algebra ⊗[k] A)} {N₂ : AffineTorsor k H (DualNumber P.algebra ⊗[k] A)}
  {e₁ : N₁.torsor.tot ⟶ E.torsor.tot} {f₂ : N₂.torsor.tot ⟶ F.torsor.tot}
  {q : AffineTorsor.Hom (Algebra.TensorProduct.map (fstHom k P.algebra P.algebra) (AlgHom.id k A))
    N₂ N₁} {N : AffineTorsor k H S} {χ : P.algebra ⊗[k] A →ₐ[k] S}

/-- **Constant derivations on the part of a chart off the point.** -/
theorem exists_isConstantDerivation_chart
    (w : (pointCover ht).meet.map (ofDualNumbers P.algebra).op ≫ g = 1)
    (h₁ : BeilinsonDrinfeldGrassmannian.IsBaseChange N₁.torsor E.torsor (prodChart j P.algebra) e₁)
    (h₂ : BeilinsonDrinfeldGrassmannian.IsBaseChange N₂.torsor F.torsor
      (prodChart j (DualNumber P.algebra)) f₂)
    (hq : q.specMap ≫ f₂ = e₁ ≫ (F.hom E (OffPoint.moveTo P.ofConstant w)).torsor.hom)
    (a : AffineTorsor.Hom χ N₁ N) (hχ : ∀ p : PrimeSpectrum S, j.left (p.comap
      (χ.comp Algebra.TensorProduct.includeRight).toRingHom) ≠ ratPointImage x) :
    ∃ τ : N₂ →ₗ[k] N, IsTorsorDerivation (a.comp q (χ := χ.comp (Algebra.TensorProduct.map
      (fstHom k P.algebra P.algebra) (AlgHom.id k A))) fun _ ↦ rfl) (χ.toLinearMap ∘ₗ
        ((sndHom P.algebra P.algebra).restrictScalars k).rTensor A) τ ∧
      IsConstantDerivation e₁ f₂ q a.toAlgHom τ := by
  have hr : (dualChartHom χ).comp Algebra.TensorProduct.includeRight =
      (inlAlgHom k S S).comp (χ.comp Algebra.TensorProduct.includeRight) :=
    AlgHom.ext fun a ↦ by simp [dualChartHom_tmul]
  obtain ⟨c, hc⟩ := exists_comp_offMap ht j (dualChartHom χ) fun p ↦ by
    rw [hr]
    exact hχ (p.comap (inlAlgHom k S S).toRingHom)
  have h := exists_isConstantDerivation P.toPush_ofConstant w h₁ h₂ hq a (v := dualChartHom χ)
    (fst_dualChartHom χ) (c := c) hc
    ((comp_map_offMap (inlAlgHom k P.algebra P.algebra) hc).trans
      (congrArg (algHomEquivSpec · ≫ prodChart j P.algebra) (dualChartHom_comp_inl χ)))
  rwa [snd_comp_dualChartHom] at h

end Glueing

end ClassicalLanglands

end
