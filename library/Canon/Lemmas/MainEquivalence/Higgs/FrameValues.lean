import Canon.Lemmas.MainEquivalence.Higgs.FirstOrderFrames
import Canon.Lemmas.MainEquivalence.Uniformisation.ConstantFrame

/-!
# The class of a bundle changed by a loop in a frame on the disc

Let a bundle be changed by the loop `1 + ε u` at a point of a curve. Near the point a lift of the
derivation `ε ↦ 1` to the new bundle and the constant lift off the point differ by a section of the
adjoint bundle, which is `u` in the frame up to tangent vectors without poles.

## Main results

* `ClassicalLanglands.Glueing.exists_adjointValue_add_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open BeilinsonDrinfeldGrassmannian HopfAlgebra LaurentSeries TensorProduct
open IsUniformizerAt (expansionWith)
open SatakeTheory.CoarseFunctor
open scoped MonObj PowerSeries LaurentSeries

namespace ClassicalLanglands.Glueing

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t} {A : Type u} [CommRing A]
  [Algebra k A] {j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} {ε : A →ₐ[k] k⟦X⟧}
  [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {P : OffPoint (LanglandsStatement.hopfGroup k H) (pointCover ht)} {E : Glueing P}
  {N₁ : AffineTorsor k H (P.algebra ⊗[k] A)} {N₂ : AffineTorsor k H (DualNumber P.algebra ⊗[k] A)}
  {e₁ : N₁.torsor.tot ⟶ E.torsor.tot} {u : tangentSpace k H P.algebra⸨X⸩}
  {F : Glueing ((P.push (toDualNumbers P.algebra)).move
    (loopSection k H (dualNumbers P.algebra) (tangentLoop u)))} {f₂ : N₂.torsor.tot ⟶ F.torsor.tot}
  {q : AffineTorsor.Hom (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k P.algebra P.algebra)
    (AlgHom.id k A)) N₂ N₁}
  {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S] {Q : AffineTorsor k H B}
  {χ : P.algebra ⊗[k] A →ₐ[k] B} {d : ℕ} (e : Module.Basis (Fin d) k (adjointComodule k H))

/-- **The class of the bundle changed by the loop `1 + ε u`** is `u` in the frame on the disc, up to
tangent vectors without poles. -/
theorem exists_adjointValue_add_eq
    (w : (pointCover ht).meet.map (ofDualNumbers P.algebra).op ≫
      loopSection k H (dualNumbers P.algebra) (tangentLoop u) = 1)
    (hε : discMap ht = algHomEquivSpec ε ≫ j)
    (h₂ : IsBaseChange N₂.torsor F.torsor (prodChart j (DualNumber P.algebra)) f₂)
    (hq : q.specMap ≫ f₂ = e₁ ≫ (F.hom E (OffPoint.moveTo P.ofConstant w)).torsor.hom)
    {σ : N₁ →ₐ[k] P.algebra⟦X⟧} (hσ : N₁.pointEquiv σ ≫ e₁ = E.frame)
    (hσ' : σ.comp (IsScalarTower.toAlgHom k (P.algebra ⊗[k] A) N₁) = expansionWith ε P.algebra)
    {f : P.algebra⸨X⸩ →ₐ[k] S} {a : AffineTorsor.Hom χ N₁ Q} {ρ : Q →ₐ[k] S}
    (hρ : ∀ y, ρ (a.toAlgHom y) = f (ofPowerSeriesAlgHom k P.algebra (σ y))) {τ : N₂ →ₗ[k] Q}
    (hτ : IsTorsorDerivation (a.comp q (χ := χ.comp (Algebra.TensorProduct.map
      (TrivSqZeroExt.fstHom k P.algebra P.algebra) (AlgHom.id k A))) fun _ ↦ rfl) (χ.toLinearMap ∘ₗ
        ((TrivSqZeroExt.sndHom P.algebra P.algebra).restrictScalars k).rTensor A) τ)
    (hτc : IsConstantDerivation e₁ f₂ q a.toAlgHom τ) {δ : N₂ →ₗ[k] N₁}
    (hδ : IsTorsorDerivation q
      (((TrivSqZeroExt.sndHom P.algebra P.algebra).restrictScalars k).rTensor A) δ)
    {v : Q.rows (adjointCoeff e)} (hv : ∀ y, (AffineTorsor.rowsEquivVertical e Q v).1
      (a.toAlgHom (q.toAlgHom y)) = a.toAlgHom (δ y) - τ y) :
    ∃ v', AffineTorsor.adjointValue e ρ v +
      tangentBaseChange (f.comp (ofPowerSeriesAlgHom k _)) v' = tangentBaseChange f u := by
  obtain ⟨β, c, hβ, hβ', hβσ, hc⟩ := exists_constantFrame w hε h₂ hq hσ hσ' f
  obtain ⟨c', hc', hcc⟩ := hτc.comp ρ
  have hρa : ρ.comp a.toAlgHom = (f.comp (ofPowerSeriesAlgHom k P.algebra)).comp σ := AlgHom.ext hρ
  have hβD (b : DualNumber P.algebra ⊗[k] A) := (congrArg TrivSqZeroExt.snd
    (DFunLike.congr_fun hβ' b)).trans ((LinearMap.congr_fun (snd_comp_dualChartHom
      (expansionWith ε P.algebra)) b).trans (DFunLike.congr_fun hσ' _).symm)
  have h : c = c' := by
    refine N₂.pointEquiv.injective (hc.eq_of_isBaseChange h₂ (hρa ▸ hcc) ?_)
    rw [AffineTorsor.pointEquiv_proj, AffineTorsor.pointEquiv_proj]
    exact congrArg _ (AlgHom.ext (AffineTorsor.frame_algebraMap_eq hτ hρ hβ hβσ hβD hc'))
  exact AffineTorsor.exists_adjointValue_add_eq_of_derivation hδ hρ hβ hβσ hβD hc' e h hv

end ClassicalLanglands.Glueing
