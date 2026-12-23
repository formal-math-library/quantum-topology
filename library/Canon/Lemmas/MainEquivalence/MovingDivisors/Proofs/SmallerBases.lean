import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.DirectImage
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ColourCoefficient

/-!
# Coefficients over smaller bases

Let the coefficients at two points, over an affine scheme, agree for sheaves of some kind, up to a
shift. Then so do those over a smaller base.

## Main result

* `SatakeTheory.MainEquivalence.nonempty_comp_directImage_iso`
-/

noncomputable section

universe u

open CategoryTheory LanglandsSpectral
open CategoryTheory.Functor (isoWhiskerLeft isoWhiskerRight)
open DerivedGeometry (ClassicalPrestack differentialOperators)
open SatakeTheory.CoarseFunctor.Joint (directImage directImageComp)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S B : CommAlgCat.{u} k} [Algebra.Smooth k S] [Algebra.Smooth k B] {X : ClassicalPrestack k}

/-- **Coefficients over a smaller base** of sheaves of a kind on which two coefficients agree. -/
theorem nonempty_comp_directImage_iso {𝒪 : ObjectProperty (sheafColours X.deRham)} {w σ : X.obj}
    [Algebra.Smooth k (X.p.obj w)] [Algebra.Smooth k (X.p.obj σ)] {f : B ⟶ X.p.obj w}
    {ψ : X.p.obj w} {h : B ⟶ X.p.obj σ} {φ : X.p.obj σ} {n : ℤ}
    (e : 𝒪.ι ⋙ colourCoefficient w f ψ ≅ 𝒪.ι ⋙ colourCoefficient σ h φ ⋙ shiftFunctor _ n)
    {J : Type*} [Category* J] {G : J ⥤ sheafColours X.deRham} (hG : ∀ j, 𝒪 (G.obj j)) (g : S ⟶ B)
    {m d : ℤ} (hd : n + m = d) {h' : S ⟶ X.p.obj σ} (hh : g ≫ h = h') {φ' : X.p.obj σ}
    (hφ : φ = φ') :
    Nonempty ((G ⋙ colourCoefficient w f ψ) ⋙ directImage g.hom ⋙ shiftFunctor _ m ≅
      G ⋙ colourCoefficient σ h' φ' ⋙ shiftFunctor _ d) := by
  subst hd hh hφ
  let i := 𝒪.liftCompιIso G hG
  let e₁ : G ⋙ colourCoefficient w f ψ ≅ G ⋙ colourCoefficient σ h φ ⋙ shiftFunctor _ n :=
    isoWhiskerRight i.symm _ ≪≫ Functor.associator _ _ _ ≪≫ isoWhiskerLeft (𝒪.lift G hG) e ≪≫
      (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight i _
  let e₂ : (colourCoefficient σ h φ ⋙ shiftFunctor _ n) ⋙ directImage g.hom ⋙ shiftFunctor _ m ≅
      colourCoefficient σ (g ≫ h) φ ⋙ shiftFunctor _ (n + m) :=
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft (colourCoefficient σ h φ)
      ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight ((directImage g.hom).commShiftIso n) _ ≪≫
        Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (shiftFunctorAdd _ n m).symm) ≪≫
          (Functor.associator _ _ _).symm ≪≫
          isoWhiskerRight (Functor.associator _ _ _ ≪≫ isoWhiskerLeft (colourComplex σ)
            (Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (directImageComp g.hom h.hom).symm)) _
  exact ⟨isoWhiskerRight e₁ _ ≪≫ Functor.associator _ _ _ ≪≫ isoWhiskerLeft G e₂⟩

end SatakeTheory.MainEquivalence

end
