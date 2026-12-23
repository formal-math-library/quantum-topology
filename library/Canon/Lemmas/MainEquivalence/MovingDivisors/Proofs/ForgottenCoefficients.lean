import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedAffineSpace
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.InverseColours
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.KernelCoefficient

/-!
# Coefficients of kernels without the root of the first point

## Main results

* `SatakeTheory.MainEquivalence.nonempty_kernelCoefficient_iso`: coefficients of a kernel in terms of
  sheaves on pairs without the root of the first point.
* `SatakeTheory.MainEquivalence.nonempty_colourCoefficient_mapFirst_iso`: direct images.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory LanglandsSpectral LanglandsStatement
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor.Joint (directImage exponentialTwist)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The direct image of a translated complex. -/
theorem nonempty_directImage_iso {J : Type*} [Category* J] {A S : CommAlgCat.{u} k}
    [Algebra.Smooth k A] [Algebra.Smooth k S]
    {U V : J ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {l m n : ℤ}
    (i : U ≅ V ⋙ shiftFunctor _ l) (f : S ⟶ A) (h : l + m = n) :
    Nonempty ((U ⋙ exponentialTwist 0 ⋙ directImage f.hom) ⋙ shiftFunctor _ m ≅
      (V ⋙ directImage f.hom) ⋙ shiftFunctor _ n) := by
  obtain ⟨t⟩ := nonempty_exponentialTwist_const_iso (k := k) A 0
  rw [map_zero] at t
  exact ⟨Functor.isoWhiskerRight
    (Functor.isoWhiskerRight i (exponentialTwist 0 ⋙ directImage f.hom) ≪≫
      Functor.isoWhiskerLeft (V ⋙ shiftFunctor _ l)
        (Functor.isoWhiskerRight t (directImage f.hom)) ≪≫
      Functor.isoWhiskerLeft V ((directImage f.hom).commShiftIso l)) (shiftFunctor _ m) ≪≫
    Functor.isoWhiskerLeft (V ⋙ directImage f.hom) (shiftFunctorAdd' _ l m n h).symm⟩

variable {S : CommAlgCat.{u} k} {Y B T₂ : ClassicalPrestack k} {L : StackLine Y}
  {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory}
  {g : (fiberProduct ((squareRootGerbeProj L).comp τ) b).obj}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj g.fst)]

/-- The direct image of a sheaf whose complex at a family is a translate. -/
theorem nonempty_colourCoefficient_mapFirst_iso [Algebra.Smooth k S]
    [Algebra.Smooth k ((fiberProduct τ b).p.obj ((mapFirst (squareRootGerbeProj L) τ b).obj g))]
    {J : Type*} [Category* J]
    {U : J ⥤ sheafColours (fiberProduct τ b).deRham}
    {V : J ⥤ DerivedCategory (ModuleCat.{u}
      (differentialOperators k ((squareRootGerbe L).p.obj g.fst)))}
    {l m n : ℤ} (i : U ⋙ colourComplex ((mapFirst (squareRootGerbeProj L) τ b).obj g) ≅
      V ⋙ shiftFunctor _ l) (h : l + m = n) :
    Nonempty (U ⋙ colourCoefficient ((mapFirst (squareRootGerbeProj L) τ b).obj g)
      (fromBase (fiberProductSnd τ b) ((mapFirst (squareRootGerbeProj L) τ b).obj g)) 0 ⋙
        shiftFunctor _ m ≅
      V ⋙ directImage (fromBase (fiberProductSnd ((squareRootGerbeProj L).comp τ) b) g).hom ⋙
        shiftFunctor _ n) :=
  nonempty_directImage_iso (A := (squareRootGerbe L).p.obj g.fst) i
    (fromBase (fiberProductSnd ((squareRootGerbeProj L).comp τ) b) g) h

variable {K : sheafColours (fiberProduct ((squareRootGerbeProj L).comp τ) τ₂).deRham}
  {z : (fiberProduct τ₂ b).obj} (c : FamilyProduct g z)
  [Algebra.Smooth k ((fiberProduct _ _).p.obj c.pair)]
  [Algebra.Smooth k ((fiberProduct τ τ₂).p.obj c.forgetRoot.pair)] (ψ : T₂.p.obj z.fst)

/-- Coefficients in the second point do not see the root of the first one. -/
theorem nonempty_colourCoefficient_forgetRoot_iso :
    Nonempty (colourPullback (deRhamMap (mapFirst (squareRootGerbeProj L) τ τ₂)) ⋙
        colourCoefficient c.pair c.fromLeft (c.fromRight ψ) ≅
      colourCoefficient c.forgetRoot.pair c.forgetRoot.fromLeft (c.forgetRoot.fromRight ψ)) :=
  nonempty_colourPullback_colourCoefficient_iso (mapFirst (squareRootGerbeProj L) τ τ₂)
    (x := c.pair) (y := c.forgetRoot.pair) (𝟙 _) (φ := 𝟙 _) (hφ := IsHomLift.id rfl)
    Function.bijective_id (Category.comp_id _) rfl

/-- **The coefficients of a kernel** are those of sheaves on pairs without the root of the first
point. -/
theorem nonempty_kernelCoefficient_iso
    [Algebra.Smooth k ((fiberProduct τ b).p.obj ((mapFirst (squareRootGerbeProj L) τ b).obj g))]
    {M : sheafColours (fiberProduct τ τ₂).deRham ⥤ sheafColours (fiberProduct τ b).deRham}
    (hM : Nonempty (M ⋙ colourComplex ((mapFirst (squareRootGerbeProj L) τ b).obj g) ≅
      colourCoefficient c.forgetRoot.pair c.forgetRoot.fromLeft (c.forgetRoot.fromRight ψ)))
    {A : ObjectProperty (sheafColours (squareRootGerbe L).deRham)}
    {N : A.FullSubcategory ⥤ sheafColours (fiberProduct τ τ₂).deRham}
    (i : N ⋙ colourPullback (deRhamMap (mapFirst (squareRootGerbeProj L) τ τ₂)) ≅
        A.ι ⋙ colourPullback (deRhamMap (fiberProductFst _ _)) ⋙ tensorRight K) :
    Nonempty ((N ⋙ M) ⋙ colourComplex ((mapFirst (squareRootGerbeProj L) τ b).obj g) ≅
      A.ι ⋙ kernelCoefficient K c ψ) := by
  obtain ⟨j⟩ := hM
  obtain ⟨l⟩ := nonempty_colourCoefficient_forgetRoot_iso c ψ
  exact ⟨Functor.isoWhiskerLeft N (j ≪≫ l.symm) ≪≫ Functor.isoWhiskerRight i
    (colourCoefficient c.pair c.fromLeft (c.fromRight ψ))⟩

end SatakeTheory.MainEquivalence

end
