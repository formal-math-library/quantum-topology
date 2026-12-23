import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedLifts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedParts

/-!
# Objects with chosen images after equivalences

A functor over a functor of operations reads objects over the operations as objects over their
images.  If both the source and the target of a map `R` of such objects are read by equivalences,
then the objects of the target with chosen images, with a lift of a part along `R`, are the same
before and after the reading.

## Main definitions

* `MainEquivalence.PointArrows.transformationComp`: morphisms after an equivalence.

## Main results

* `MainEquivalence.PointArrows.exists_imagedLifts`: the comparison.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd)

noncomputable section

namespace MainEquivalence.PointArrows

/-- Morphisms to a prestack go to one with a map to it that has an inverse. -/
def transformationComp {k : Type u} [CommRing k] {X Z W : ClassicalPrestack k}
    {A : X.toBasedCategory ⥤ᵇ Z.toBasedCategory} {I : Z.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {B : X.toBasedCategory ⥤ᵇ W.toBasedCategory} {K : W.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (κ : I.comp K ⟶ BasedFunctor.id _) (α : A.comp I ⟶ B) : A ⟶ B.comp K :=
  BasedCategory.whiskerLeft A (invTransformation κ) ≫ BasedCategory.whiskerRight α K

variable {k : Type u} [Field k] {B B' : Type (u + 1)} [Category.{0} B] [Category.{0} B']
  {J : B ⥤ B'} {ρ σ : B} {C C' D D' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  [Category.{u} D] [Category.{u} D'] {p : C ⥤ B × CommAlgCat.{u} k}
  {p' : C' ⥤ B × CommAlgCat.{u} k} {q : D ⥤ B' × CommAlgCat.{u} k}
  {q' : D' ⥤ B' × CommAlgCat.{u} k}
  {hp : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hp' : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {hr : ∀ (a : C') {d : B × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ}
  {hr' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g}
  {hq : ∀ (a : D) {d : B' × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : D) (φ : a ⟶ b), q.IsHomLift f φ}
  {hq' : ∀ {a b c : D} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {hs : ∀ (a : D') {d : B' × CommAlgCat.{u} k} (f : q'.obj a ⟶ d),
    ∃ (b : D') (φ : a ⟶ b), q'.IsHomLift f φ}
  {hs' : ∀ {a b c : D'} (φ : a ⟶ b) (g : a ⟶ c) (w : q'.obj b ⟶ q'.obj c),
    q'.map φ ≫ w = q'.map g → ∃! χ : b ⟶ c, q'.map χ = w ∧ φ ≫ χ = g}
  {R : C ⥤ C'} {hR : R ⋙ p' = p} {S : D ⥤ D'} {hS : S ⋙ q' = q}
  {I : C ⥤ D} {hI : I ⋙ q = p ⋙ J.prod (𝟭 _)} {I' : C' ⥤ D'} {hI' : I' ⋙ q' = p' ⋙ J.prod (𝟭 _)}
  {K : ∀ τ, (operationFibre q hq hq' (J.obj τ)).toBasedCategory ⥤ᵇ
    (operationFibre p hp hp' τ).toBasedCategory}
  (κ : ∀ τ, (fibreFunctor I J hI hp hp' hq hq' τ).comp (K τ) ⟶ BasedFunctor.id _)
  {K' : ∀ τ, (operationFibre q' hs hs' (J.obj τ)).toBasedCategory ⥤ᵇ
    (operationFibre p' hr hr' τ).toBasedCategory}
  (κ' : ∀ τ, (fibreFunctor I' J hI' hr hr' hs hs' τ).comp (K' τ) ⟶ BasedFunctor.id _)

include κ κ' in
/-- **The square of objects with chosen images** after equivalences of the objects over the
operations. -/
theorem exists_imagedLifts {o : ρ ⟶ σ} (h : R ⋙ I' = I ⋙ S)
    (h₁ : ∀ τ, IsPointEquivalence (fibreFunctor I J hI hp hp' hq hq' τ))
    (h₂ : ∀ τ, IsPointEquivalence (fibreFunctor I' J hI' hr hr' hs hs' τ)) :
    ∃ Ψ : (fiberProduct (imagedAlong (hlift := hs) (hfac := hs') (J.map o))
          (imagedMap (hlift := hq) (hfac := hq') hS (J.obj σ))).toBasedCategory ⥤ᵇ
        (imageLifts hp hp' hr hr' R hR o).toBasedCategory,
      IsPointEquivalence Ψ ∧
        Nonempty ((pairLift
          (imagedMap (hlift := hq) (hfac := hq') (hlift' := hs) (hfac' := hs') hS (J.obj ρ))
            (imagedAlong (J.map o)) (eqToHom (imagedAlong_imagedMap hS _ _).symm)).comp
              Ψ ⟶ ((forgetImages q hq hq' (J.obj ρ)).comp (K ρ)).comp
                (toImageLifts hp hp' hr hr' R hR o)) ∧
        Nonempty (Ψ.comp (fiberProductFst _ _) ⟶
          (fiberProductFst _ _).comp ((forgetImages q' hs hs' (J.obj ρ)).comp (K' ρ))) ∧
        Nonempty (Ψ.comp (fiberProductSnd _ _) ⟶
          (fiberProductSnd _ _).comp ((forgetImages q hq hq' (J.obj σ)).comp (K σ))) := by
  have he := isPointEquivalence_imageLiftsMap (o := o)
    (β := fibreSquare (hp := hp) (hp' := hp') (hr := hr) (hr' := hr') (hq := hq) (hq' := hq')
      (hs := hs) (hs' := hs') (hR := hR) (hS := hS) (hI := hI) (hI' := hI') (eqToHom h)
        fun c => ⟨congrArg q'.obj (Functor.congr_obj h c),
          (congrArg q'.map (eqToHom_app h c)).trans (eqToHom_map _ _)⟩) (h₂ ρ) (h₁ σ) (h₂ σ)
  obtain ⟨Ψ, ψ, ⟨α⟩, ⟨α'⟩, ⟨δ⟩⟩ := exists_liftedSquare he (h₁ ρ)
    (toImageLiftsOver o _ fun _ => (eqToHom h).naturality _)
    (imagedLiftsSquare (hlift := hq) (hfac := hq') (hlift' := hs) (hfac' := hs') hS (J.map o))
  refine ⟨Ψ, he.of_comp_hom (isPointEquivalence_forgetLiftImages hS (J.map o)) α,
    ⟨δ ≫ BasedCategory.whiskerRight (transformationComp (κ ρ) α') _⟩,
    ⟨transformationComp (B := (fiberProductFst _ _).comp (forgetImages q' hs hs' (J.obj ρ))) (κ' ρ)
      (BasedCategory.whiskerRight α (fiberProductFst _ _))⟩,
    ⟨transformationComp (B := (fiberProductSnd _ _).comp (forgetImages q hq hq' (J.obj σ))) (κ σ)
      (BasedCategory.whiskerRight α (fiberProductSnd _ _))⟩⟩

end MainEquivalence.PointArrows

end
