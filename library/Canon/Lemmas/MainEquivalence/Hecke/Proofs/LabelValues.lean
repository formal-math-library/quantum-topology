import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.UnipotentValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WindowKernels
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion

/-!
# The value of a crystal over one label at unipotent loops

A crystal on the chains of one step may have the windows of an object of the Satake category.  Then
its class at a family of unipotent loops over an affine space, translated by a loop over the ring of
coefficients, is that of the kernel of the object, after an extension of this ring.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_pullbackClass_eq_satakeKernel`: the class.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral SSet
open SatakeTheory.OpenWindow SatakeTheory.OneLabel SatakeTheory.LocalHecke
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (sheafClass pullbackClass pullbackClass_sheafClass)
open LanglandsStatement.FactorisationOperation (identity)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [Algebra.FinitePresentation k H] (hH : IsReductive k H) (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)

/-- **The value at one label**: at unipotent loops over a polynomial ring, translated by a loop over
the coefficients, a crystal with the windows of an object of the Satake category has the class of
its kernel, after an extension of the coefficients. -/
theorem exists_forall_pullbackClass_eq_satakeKernel
    {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {V : ρ.SatakeCategory P}
    (hJ : HasWindowsOf hL hH 𝒜 F hρ C J V) {U : X.left.Opens} {t : Γ(X.left, U)}
    (hU : IsAffineOpen U) (ht : IsCoordinate X.hom t)
    {I Λ' Y : Type*} [AddCommGroup Λ'] [AddCommGroup Y] {D : CellDatum k H I Λ' Y}
    {S : CommAlgCat.{u} k} [Algebra.Smooth k S] [IsDomain S] {σ : Type u} [Finite σ]
    {A : CommAlgCat.{u} k} (i : CommAlgCat.of k (MvPolynomial σ S) ≅ A) {f : S ⟶ A}
    (hf : CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _) ≫ i.hom = f) {x : testScheme S ⟶ X}
    {g : LoopGroup k H S} {y : I → LaurentSeries A} {b : (openGrassmannian H U).obj}
    {ψ : A ⟶ (openGrassmannian H U).p.obj b} [IsIso ψ]
    (hx : ∀ l, b.obj.obj.point.chain.points l = testHom (f ≫ ψ) ≫ x)
    (hb : (movingClass hU ht).cls b = (torsorGrassmannian (hopfGroup k H)).map ψ
      (loopTorsorClass k H A ((pointsMap k H (mapCoeffAlgHom f.hom) g)⁻¹ *
        (D.lpos.map fun i => D.x i (y i)).prod))) :
    ∃ (S' : CommAlgCat.{u} k) (_ : Algebra.Smooth k S') (_ : IsDomain S') (p : S ⟶ S')
      (_ : Function.Injective p.hom), ∀ {b' : (openGrassmannian H U).obj} (m : b ⟶ b')
        {f' : S' ⟶ (openGrassmannian H U).p.obj b'} {ψ' : A ⟶ (openGrassmannian H U).p.obj b'}
        (_ : ψ ≫ (openGrassmannian H U).p.map m = ψ') (_ : f ≫ ψ' = p ≫ f'),
          pullbackClass (deRhamMap (pointsTo (openPointChain hL b'))) (sheafClass J.as.as) =
            toSkeleton ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
              ⟨_, ![pointsMap k H (mapCoeffAlgHom (p ≫ f').hom) g, pointsMap k H
                (mapCoeffAlgHom ψ'.hom) (D.lpos.map fun i => D.x i (y i)).prod]⟩))).obj
                  (satakeKernel C V)) := by
  have hg {B : CommAlgCat.{u} k} (ψ : A ⟶ B) :
      pointsMap k H (mapCoeffAlgHom ψ.hom) (pointsMap k H (mapCoeffAlgHom f.hom) g) =
        pointsMap k H (mapCoeffAlgHom (f ≫ ψ).hom) g := by
    rw [pointsMap_pointsMap_apply, ← LaurentSeries.mapCoeffAlgHom_comp]
    rfl
  have hc : (movingClass hU ht).cls b = loopTorsorClass k H _
      ((pointsMap k H (mapCoeffAlgHom (f ≫ ψ).hom) g)⁻¹ *
        (D.lpos.map fun i => D.x i (mapCoeffAlgHom ψ.hom (y i))).prod) := by
    rw [hb, OneLabel.map_loopTorsorClass, map_mul, map_inv, hg, map_list_prod, List.map_map]
    exact congrArg (fun l => loopTorsorClass k H _ (_ * l)) (congrArg List.prod
      (List.map_congr_left fun i _ => D.map_x _ i (y i)))
  obtain ⟨N₀, hN₀⟩ := OneLabel.exists_hasLevel ρ ((pointsMap k H (mapCoeffAlgHom (f ≫ ψ).hom) g)⁻¹ *
    (D.lpos.map fun i => D.x i (mapCoeffAlgHom ψ.hom (y i))).prod)
  have hN := le_max_right N₀ (LevelFunctors.start V)
  obtain ⟨j⟩ := hJ hU ht hN
  obtain ⟨S', h₁, h₂, p, hp, h⟩ := exists_hasWindowValue_of_unipotent hH hU ht 𝒜 F hL J _ hρ j
    (i ≪≫ asIso ψ) (f ≫ ψ) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ) hf)) hx hc
    (hN₀ _ (le_max_left _ _))
  refine ⟨S', h₁, h₂, p, hp, fun {b'} m f' ψ' hψ hf' => ?_⟩
  subst hψ
  have hl : (movingClass hU ht).cls b' = loopTorsorClass k H _
      ((pointsMap k H (mapCoeffAlgHom (p ≫ f').hom) g)⁻¹ * pointsMap k H (mapCoeffAlgHom
        (ψ ≫ (openGrassmannian H U).p.map m).hom) (D.lpos.map fun i => D.x i (y i)).prod) := by
    rw [← (movingClass hU ht).map_cls m, hb, ← hf', ← hg]
    refine (Functor.map_comp_apply _ _ _ _).symm.trans ((OneLabel.map_loopTorsorClass _ _).trans ?_)
    rw [map_mul, map_inv]
  obtain ⟨v⟩ := nonempty_windowValue_iso_satakeKernel hU ht hL J C V hN
    (h m f' ((Category.assoc _ _ _).trans hf')) (l := ![_, _]) hl
  exact (pullbackClass_sheafClass _ J.as.as).trans
    (Quotient.sound ⟨(toSheafColoursIso _).app J ≪≫ v⟩)

end SatakeTheory.MainEquivalence

end
