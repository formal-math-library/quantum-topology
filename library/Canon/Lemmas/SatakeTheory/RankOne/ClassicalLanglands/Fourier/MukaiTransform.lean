import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedPushforward
import Canon.Lemmas.ClassicalLanglands.Fourier.TensorExact
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The transform with an invertible kernel on complexes of quasi-coherent modules

For a flat `p : Z ⟶ X`, an invertible module `P` on `Z` and `f : Z ⟶ Y`, a complex `K` of
quasi-coherent modules on `X` goes to the direct image along `f` of the Čech resolution of
`p^* K ⊗ P`. It keeps quasi-isomorphisms, so it computes `K ↦ R f_* (p^* K ⊗ P)` on unbounded
complexes.

## Main definitions and results

* `ClassicalLanglands.mukaiTransform`
* `ClassicalLanglands.quasiIso_map_mukaiTransform`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (qcProp cechFunctor qcPushforward)

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

/-- An exact functor, followed by functors of complexes that keep quasi-isomorphisms together,
keeps quasi-isomorphisms. -/
private theorem quasiIso_comp_comp_map {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [HasZeroMorphisms C] [CategoryWithHomology A]
    [CategoryWithHomology B] [CategoryWithHomology C] (F : A ⥤ B) [F.PreservesZeroMorphisms]
    (hF : F.PreservesHomology) {G : CochainComplex B ℤ ⥤ CochainComplex B ℤ}
    {H : CochainComplex B ℤ ⥤ CochainComplex C ℤ}
    (hGH : ∀ {K L : CochainComplex B ℤ} (ψ : K ⟶ L) [QuasiIso ψ], QuasiIso (H.map (G.map ψ)))
    {T : CochainComplex A ℤ ⥤ CochainComplex C ℤ}
    (hT : T = F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ G ⋙ H)
    {K L : CochainComplex A ℤ} (φ : K ⟶ L) [QuasiIso φ] : QuasiIso (T.map φ) := by
  subst hT
  have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := ⟨fun i =>
    have := (quasiIsoAt_iff φ i).1 inferInstance
    (quasiIsoAt_iff _ i).2 (ShortComplex.quasiIso_map_of_preservesLeftHomology F
      ((HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) i).map φ))⟩
  exact hGH ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ X)
  (P : Z.left.Modules) [P.IsQuasicoherent] {Y : Scheme.{u}} (f : Z.left ⟶ Y)
  [QuasiCompact f] [QuasiSeparated f] {ι : Type} [LinearOrder ι] [Fintype ι]
  (V : ι → Z.left.Opens) [∀ s : Finset ι, QuasiCompact (s.inf V).ι]

/-- `K ↦ f_* Č(V, p^* K ⊗ P)` on complexes of quasi-coherent modules. -/
def mukaiTransform : CochainComplex (qcProp X.left).FullSubcategory ℤ ⥤
    CochainComplex (qcProp Y).FullSubcategory ℤ :=
  (relativeTensorQuasicoherent p P).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ cechFunctor V ⋙
    (qcPushforward f).mapHomologicalComplex (ComplexShape.up ℤ)

/-- For a flat `p`, an invertible `P` and a cover adapted to `f` the transform keeps
quasi-isomorphisms. -/
theorem quasiIso_map_mukaiTransform (hflat : Flat p.left) (hP : P.IsInvertible)
    (hVf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
      IsAffineOpen (s.inf V ⊓ f ⁻¹ᵁ W))
    {K L : CochainComplex (qcProp X.left).FullSubcategory ℤ} (φ : K ⟶ L) [QuasiIso φ] :
    QuasiIso ((mukaiTransform p P f V).map φ) :=
  quasiIso_comp_comp_map _ (preservesHomology_relativeTensorQuasicoherent p P hflat hP)
    (fun ψ _ => Scheme.Modules.quasiIso_map_cechFunctor_pushforward f V hVf ψ)
    (T := mukaiTransform p P f V) rfl φ

end SatakeTheory.RankOne.ClassicalLanglands

end
