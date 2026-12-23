import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphChartCover

/-!
# The lift to graphs is exact on the modules of bounded level

For holonomic modules that vanish off the loops of level `N` the sections of `q^! A` with support
on the locus of graphs live in one degree. So the lift to graphs, shifted back, is that functor,
and it takes short exact sequences of such modules to short exact sequences.

## Main results

* `DerivedCategory.nonempty_iso_homology_comp_singleFunctor`
* `DerivedCategory.shortExact_map_of_isZero_homology`
* `LanglandsSatake.nonempty_graphLift_singleFunctor_iso`: the lift in its degree.
* `LanglandsSatake.shortExact_map_graphLift`: exactness.
* `LanglandsSatake.isZero_restrictModules_graphLift`: the support.
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry Topology TopologicalSpace
  DerivedGeometry ClassicalLanglands LanglandsStatement DerivedCategory
  SatakePackage.DerivedCategory

open AlgebraicGeometry (LoopGroup)

namespace SatakePackage.DerivedCategory

/-- A functor with values in complexes with cohomology in degree `n` alone is, naturally, that
cohomology in degree `n`. -/
theorem nonempty_iso_homology_comp_singleFunctor {C A : Type*} [Category* C] [Category* A]
    [Abelian A] [HasDerivedCategory A] (F : C ⥤ DerivedCategory A) (n : ℤ)
    (h : ∀ X i, i ≠ n → IsZero ((homologyFunctor A i).obj (F.obj X))) :
    Nonempty (F ≅ F ⋙ homologyFunctor A n ⋙ singleFunctor A n) := by
  have hY (X : C) : ∃ Y, Nonempty (F.obj X ≅ (singleFunctor A n).obj Y) := by
    have : (F.obj X).IsGE n := (isGE_iff _ n).2 fun i hi => h X i hi.ne
    have : (F.obj X).IsLE n := (isLE_iff _ n).2 fun i hi => h X i hi.ne'
    exact exists_iso_singleFunctor_obj_of_isGE_of_isLE (F.obj X) n
  choose Y e using hY
  let ff := Functor.FullyFaithful.ofFullyFaithful (singleFunctor A n)
  let G : C ⥤ A :=
    { obj := Y
      map := fun {X X'} f => ff.preimage ((e X).some.inv ≫ F.map f ≫ (e X').some.hom)
      map_id := fun X => ff.map_injective (by simp)
      map_comp := fun f g => ff.map_injective (by simp) }
  let φ : F ≅ G ⋙ singleFunctor A n :=
    NatIso.ofComponents (fun X => (e X).some) fun f => by simp [G]
  exact ⟨φ ≪≫ Functor.isoWhiskerRight
    ((Functor.rightUnitor G).symm ≪≫
      Functor.isoWhiskerLeft G (singleFunctorCompHomologyFunctorIso A n).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight φ.symm _) _ ≪≫
    Functor.associator _ _ _⟩

/-- A composite of functors with values in complexes with cohomology in degree `n` alone is the
composite with that cohomology, placed in its degree. -/
theorem nonempty_iso_comp_singleFunctor {C B D E A : Type*} [Category* C] [Category* B]
    [Category* D] [Category* E] [Category* A] [Abelian A] [HasDerivedCategory A] (ι : C ⥤ B)
    (F : B ⥤ D) (G : D ⥤ E) (S : E ⥤ DerivedCategory A) {n : ℤ} {L : B ⥤ A}
    (hL : L = F ⋙ G ⋙ S ⋙ homologyFunctor A n)
    (h : ∀ X i, i ≠ n → IsZero ((homologyFunctor A i).obj (S.obj (G.obj (F.obj (ι.obj X)))))) :
    Nonempty (ι ⋙ F ⋙ G ⋙ S ≅ ι ⋙ L ⋙ singleFunctor A n) := by
  subst hL
  exact nonempty_iso_homology_comp_singleFunctor (ι ⋙ F ⋙ G ⋙ S) n h

/-- The cohomology in degree `n` of a composite of triangulated functors is exact on short exact
sequences whose outer terms have no other cohomology. -/
theorem shortExact_map_of_isZero_homology {B A : Type*} [Category* B] [Category* A] [Abelian B]
    [Abelian A] [HasDerivedCategory B] [HasDerivedCategory A]
    (F : DerivedCategory B ⥤ DerivedCategory A) [F.CommShift ℤ] [F.IsTriangulated]
    (G : DerivedCategory A ⥤ DerivedCategory A) [G.CommShift ℤ] [G.IsTriangulated]
    {G' : DerivedCategory A ⥤ DerivedCategory A} (hG : G' = G) {n : ℤ} {L : B ⥤ A}
    [L.PreservesZeroMorphisms] (hL : L = singleFunctor B 0 ⋙ F ⋙ G' ⋙ homologyFunctor A n)
    {S : ShortComplex B} (hS : S.ShortExact)
    (h₁ : ∀ i, i ≠ n →
      IsZero ((homologyFunctor A i).obj (G'.obj (F.obj ((singleFunctor B 0).obj S.X₁)))))
    (h₃ : ∀ i, i ≠ n →
      IsZero ((homologyFunctor A i).obj (G'.obj (F.obj ((singleFunctor B 0).obj S.X₃))))) :
    (S.map L).ShortExact := by
  subst hG hL
  have hT := (F ⋙ G').map_distinguished _ hS.singleTriangle_distinguished
  exact
    { exact := HomologySequence.exact₂ _ hT n
      mono_f := (HomologySequence.mono_homologyMap_mor₁_iff _ hT (n - 1) n (by omega)).2
        ((h₃ _ (by omega)).eq_of_src _ _)
      epi_g := (HomologySequence.epi_homologyMap_mor₂_iff _ hT n (n + 1) (by omega)).2
        ((h₁ _ (by omega)).eq_of_tgt _ _) }

end SatakePackage.DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  DerivedCategory.kInjectiveDerivedCommShift

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M N : ℕ}

include hG P in
/-- **The lift of a family of modules of level `N`, placed in its degree,** is the sections with
support on the locus of their extraordinary inverse images. -/
theorem nonempty_graphLift_singleFunctor_iso
    {Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient (M + N) k)))}
    (hQ : ∀ A, Q A → IsHolonomicDModule A ∧ IsZeroOn A
      ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k)))
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ M (M + N))))
    Nonempty (Q.ι ⋙ singleFunctor _ 0 ⋙ shriekPullback (graphLattice ρ M (M + N)) ⋙
        derivedSupportedSections (graphLocus ρ M (M + N))
          (differentialOperatorSheaf (graphAmbient ρ M (M + N))) ≅
      Q.ι ⋙ graphLift ρ M (M + N) ⋙
        singleFunctor _ (-(jetsDimension k H (2 * M) : ℤ))) := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  exact nonempty_iso_comp_singleFunctor Q.ι _ _ _ rfl fun A i hi =>
    isZero_homology_graphSections hG P ρ (hQ A.obj A.property).1 (hQ A.obj A.property).2 hi

include hG P in
/-- **The lift to graphs is exact on holonomic modules of level `N`.** -/
theorem shortExact_map_graphLift
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient (M + N) k)))} (hS : S.ShortExact)
    (h₁ : IsHolonomicDModule S.X₁ ∧ IsZeroOn S.X₁
      ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩)
    (h₃ : IsHolonomicDModule S.X₃ ∧ IsZeroOn S.X₃
      ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩) :
    (S.map (graphLift ρ M (M + N))).ShortExact := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf (graphAmbient ρ M (M + N)))
  exact shortExact_map_of_isZero_homology (shriekPullback (graphLattice ρ M (M + N)))
    (kInjectiveDerived (supportedSections (graphLocus ρ M (M + N)) _)) rfl rfl hS
    (fun _ hn => isZero_homology_graphSections hG P ρ h₁.1 h₁.2 hn)
    fun _ hn => isZero_homology_graphSections hG P ρ h₃.1 h₃.2 hn

variable (M N) in
omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X]
  [Module.Finite ℤ X] in
/-- **The lift vanishes off the locus of graphs.** -/
theorem isZero_restrictModules_graphLift
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))) :
    IsZero ((restrictModules (graphLocus ρ M N).compl
      (differentialOperatorSheaf (graphAmbient ρ M N))).obj ((graphLift ρ M N).obj A)) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ M N)))
  let := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing
    (graphLocus ρ M N).compl (differentialOperatorSheaf (graphAmbient ρ M N))))
  exact ((homologyFunctor _ _).map_isZero (supportOutside_derivedSupportedSections
    (graphLocus ρ M N) (differentialOperatorSheaf (graphAmbient ρ M N)) _)).of_iso
      (((restrictModules (graphLocus ρ M N).compl _).mapDerivedHomologyIso _).app _).symm

end SatakePackage.LanglandsSatake

end
