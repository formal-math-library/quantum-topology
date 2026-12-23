import Canon.LanglandsSatake.Convolution
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.WindowLink

/-!
# The convolution functor in a window of level zero

For functorial pairs `(A x, B x)` of modules on the windows of levels `c` and `b` whose twisted
exterior products have pair charts, the convolution `A x ⋆ B x` is in degree zero, naturally the
lowest cohomology of the direct image of `L A ⊠ B` along the action of graphs, and its pullback to
the graphs of level zero is that of the direct image along the composition of graphs.

## Main results

* `LanglandsSatake.nonempty_convolution_iso_action`
* `LanglandsSatake.nonempty_homology_convolution_iso_composition`
-/

universe u v' u'

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

open LanglandsStatement (MatrixRealisation)

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

/-- A functor of two variables followed by functors, evaluated on functorial pairs. -/
theorem nonempty_iso_of_eq {C A A' B D D' D'' : Type*} [Category C] [Category A]
    [Category A'] [Category B] [Category D] [Category D'] [Category D''] (F₁ : C ⥤ A) (F₂ : C ⥤ B)
    (L : A ⥤ A') (E : A' ⥤ B ⥤ D) (G : D ⥤ D') (G' : D' ⥤ D'') (K : A ⥤ B ⥤ D'')
    (hK : K = (L ⋙ E ⋙ (Functor.whiskeringRight _ _ _).obj G) ⋙
      (Functor.whiskeringRight _ _ _).obj G') {R : C ⥤ D''}
    (e : ((Functor.prod' (F₁ ⋙ L) F₂ ⋙ Functor.uncurry.obj E) ⋙ G) ⋙ G' ≅ R) :
    Nonempty (Functor.prod' F₁ F₂ ⋙ Functor.uncurry.obj K ≅ R) := by
  subst hK
  let s : Functor.prod' F₁ F₂ ⋙ Functor.uncurry.obj ((L ⋙ E ⋙
      (Functor.whiskeringRight _ _ _).obj G) ⋙ (Functor.whiskeringRight _ _ _).obj G') ≅
      ((Functor.prod' (F₁ ⋙ L) F₂ ⋙ Functor.uncurry.obj E) ⋙ G) ⋙ G' :=
    NatIso.ofComponents fun _ => Iso.refl _
  exact ⟨s ≪≫ e⟩

attribute [local instance] smooth_ambientPair smooth_graph_prod_lattice smooth_graph_prod_graph
  MatrixRealisation.smooth_latticeAmbient smooth_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) (b c : ℕ) {C : Type u'} [Category.{v'} C]
  (FA : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))
  (FB : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))

/-- The lifts of the first modules times the second, on pairs of a graph and a lattice. -/
abbrev liftTimes : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (graphPairs ρ b c).obj) :=
  Functor.prod' (FA ⋙ graphLift ρ b c) FB ⋙
    Functor.uncurry.obj (externalProduct (graphAmbient ρ b c) (ρ.latticeAmbient b k))

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (B : HopfAlgebra.BorelTorus k H X)
  {J : SmoothVariety k}
  [SmoothOfRelativeDimension (jetsDimension k H (2 * b)) J.obj.hom]
  (hΦ : ∀ x, IsHolonomicDModule ((liftTimes ρ b c FA FB).obj x))
  (hc : letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    ∀ x, HasPairCharts ρ B (pairVarietyHom ρ b c : graphPairs ρ b c ⟶ ambientPair ρ c c)
      J (jetsDimension k H (2 * b)) b ((liftTimes ρ b c FA FB).obj x))

include hG hΦ hc in
/-- **Convolution is in degree zero, the lowest direct image along the action of graphs.** -/
theorem nonempty_convolution_iso_action :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty (Functor.prod' FA FB ⋙ Functor.uncurry.obj (convolution ρ b c) ≅
      (liftTimes ρ b c FA FB ⋙ singleFunctor _ 0 ⋙
          directImage (pairVarietyHom ρ b c ≫ pairSnd ρ c c).hom ⋙
            homologyFunctor _ (-(jetsDimension k H (2 * b) : ℤ))) ⋙ singleFunctor _ 0) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨e⟩ := nonempty_pairs_push_iso_action (P := hP) hG ρ B (liftTimes ρ b c FA FB) hΦ hc
  refine nonempty_iso_of_eq FA FB (graphLift ρ b c) _ _ _ (convolution ρ b c) ?_ e
  rfl

include hG hΦ hc in
/-- **The link with the composition of graphs.** The cohomology in degree zero of the convolution,
pulled back to the graphs of level zero, is naturally the lowest cohomology of the direct image
along the composition of graphs. -/
theorem nonempty_homology_convolution_iso_composition :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty ((Functor.prod' FA FB ⋙ Functor.uncurry.obj (convolution ρ b c) ⋙
          homologyFunctor _ 0) ⋙ modulePullback (levelZeroHom ρ c).hom ≅
      (liftTimes ρ b c FA FB ⋙ modulePullback (levelZeroPairs ρ b c).hom) ⋙ singleFunctor _ 0 ⋙
        directImage (compositionHom ρ 0 b c).hom ⋙
          homologyFunctor _ (-(jetsDimension k H (2 * b) : ℤ))) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨a⟩ := nonempty_convolution_iso_action ρ b c FA FB hG B hΦ hc
  have := isIso_levelZeroHom ρ c
  have := isIso_levelZeroPairs ρ b c
  obtain ⟨s⟩ := nonempty_lowest_push_square_iso (P := hP) (liftTimes ρ b c FA FB) hΦ
    (levelZeroPairs ρ b c) (levelZeroHom ρ c) (pairVarietyHom ρ b c ≫ pairSnd ρ c c)
    (compositionHom ρ 0 b c) (compositionHom_levelZero ρ b c)
    (-(jetsDimension k H (2 * b) : ℤ))
  exact ⟨Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight a (homologyFunctor _ 0) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (singleFunctorCompHomologyFunctorIso _ 0) ≪≫
      Functor.rightUnitor _) _ ≪≫ s.symm⟩

end SatakePackage.LanglandsSatake

end
