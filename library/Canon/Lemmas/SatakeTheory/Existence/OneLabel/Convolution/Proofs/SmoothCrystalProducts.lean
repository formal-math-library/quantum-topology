/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.CompositeClassHoms
import Canon.Lemmas.LanglandsSatake.Convolution.GraphProductLinear
import Canon.Lemmas.LanglandsSatake.Fibre.PointProductsInstance
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.RigidComposites
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.PulledSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SmoothProducts

/-!
# Products of crystals on smooth schemes that compose

Dual product classes of quasi-coherent D-modules on irreducible smooth schemes that compose give
products of their crystals.

## Main results

* `SatakeTheory.nonempty_smoothProducts`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsSatake LanglandsSpectral
  MonoidalCategory SSet
open DerivedGeometry.Prestack (schemeDeRham QCoh underlyingPullback)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory

attribute [local instance] additiveColours isIso_compMap_app isIso_idMap_app isIso_theta
  isIso_assocM SheafOfModules.hasExt smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
  (hE : ∀ X, (E X).IsEquivalence)
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hp : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hext : KeepsExternalProducts E) {Y W : ℕ → ℕ → SmoothSpace k}
  {μ : ∀ {a b c}, a ≤ b → b ≤ c →
    (((smoothExternalSystem k).tensor.obj (Y b c)).obj (Y a b) ⟶ Y a c)}
  {hμ : ∀ {a b c e} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e),
    (smoothAssociatorSystem k).assocV (Y c e) (Y b c) (Y a b) ≫
        (smoothExternalSystem k).tmap (𝟙 _) (μ hab hbc) ≫ μ (hab.trans hbc) hce =
      (smoothExternalSystem k).tmap (μ hbc hce) (𝟙 _) ≫ μ hab (hbc.trans hce)}
  {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮] [Preadditive 𝒮] [Linear k 𝒮] {I : Type*}
  {s : I → 𝒮} {n : I → ℕ} {d : ℕ → ℕ → ℕ → ℕ} (ι : ∀ a b, Y a b ⟶ W a b)
  {B : I → ∀ a b, (W a b).Modules}
  (Ψ : DualProductClasses k (smoothAssociatorSystem k) hμ d s fun i a b =>
    ((smoothPullbackSystem k).pull (ι a b)).obj (B i a b))
  (hY : ∀ {a b}, a ≤ b → smoothSeparatedFiniteType k (Y a b).toOver)
  (hY' : ∀ {a b}, a ≤ b → IrreducibleSpace (Y a b).toOver.left)
  (hW : ∀ {a b}, a ≤ b → smoothSeparatedFiniteType k (W a b).toOver)
  (hB : ∀ i {a b}, a + n i ≤ b → isQuasicoherentDModule (W a b).toOver (B i a b)) (D : ℕ → ℕ → ℤ)
  (hD : ∀ {a b c}, a ≤ b → b ≤ c → D b c + D a b = D a c + d a b c)
  {v : ∀ (i : I) {a b : ℕ}, a + n i ≤ b → sheafColours ((schemeDeRham k).obj (W a b).toOver)}
  {z : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b), k → (v i h ⟶ v i h)}
  (hv : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b), (smoothDerivedSystem hE hloc hp hext).IsValue
    (hW (by omega)) (D a b) (hB i h) (v i h) (z i h))

include Ψ hY hY' hD hv in
/-- **Products of crystals on smooth schemes** from dual product classes of D-modules. -/
theorem nonempty_smoothProducts : Nonempty (SchemeProducts (PullbackComp.sheaves k)
    (Y := fun a b => (Y a b).toOver) (fun hab hbc => (μ hab hbc).map) s
      (K := fun i {a b} h => (colourPullback ((schemeDeRham k).map (ι a b).map)).obj (v i h))
      fun i {a b} h c => (colourPullback ((schemeDeRham k).map (ι a b).map)).map (z i h c)) := by
  have h : HasRigidProducts k qcModules qcModules_pull qcModules_ext μ :=
    hasRigidProducts_of_eq μ (fun {a b} h => ⟨hY' h, by
      have := (hY h).2.1
      exact ⟨by rw [terminal.hom_ext (terminal.from (Y a b).toOver.left)
        ((Y a b).toOver.hom ≫ terminal.from _)]; infer_instance⟩⟩) (fun _ => rfl) _ _
  exact ((smoothDerivedSystem hE hloc hp hext).nonempty_products (PullbackComp.sheaves k).smooth
    (smoothAssociatorSystem k) ι Ψ hY hW hB D hD hv assocV_smoothFst assocV_smoothSnd_smoothFst
    assocV_smoothSnd_smoothSnd h).map fun P => P.toSchemeProducts

end SatakeTheory

end
