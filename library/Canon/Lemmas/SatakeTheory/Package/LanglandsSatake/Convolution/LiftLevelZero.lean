import Canon.LanglandsSatake.ConvolutionPairing
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.InverseImage
import Canon.Lemmas.LanglandsSatake.Convolution.LatticeLevelZero
import Canon.Lemmas.LanglandsSatake.Graph.LoopValues
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OpenImmersion.Surjective
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.DerivedSupportedSections

/-!
# The lift to graphs of loops at level zero

The lattice of a graph identifies the graphs from level `0` to level `b` with the window of level
`b` and their locus with the closure of the points of the loops of level `b`.  So on the modules
that vanish off this closure the lift of level `0` is the inverse image along an isomorphism: an
equivalence with the modules on the graphs.

## Main results

* `LanglandsSatake.preimage_closure_loopClosedPoint_zero`: the locus of level zero.
* `LanglandsSatake.nonempty_graphLift_zero_iso`: the lift of level zero is the inverse image.
* `LanglandsSatake.bijective_graphLift_zero_map`: it is fully faithful on these modules.
* `LanglandsSatake.VanishesOffLevel.isZeroOn_compl`: the modules of level `b` are among them.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands LanglandsStatement TopologicalSpace Opposite

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Restriction

variable {k : Type u} [CommRing k] {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y)
  [IsOpenImmersion j.left]

/-- Where a module vanishes, so does its restriction on the preimage. -/
theorem isZero_restrictModules_restrictDModules
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {W : Y.left.Opens} (h : IsZeroOn M W) {U : V.left.Opens} (hU : U ≤ j.left ⁻¹ᵁ W) :
    IsZero ((restrictModules U (differentialOperatorSheaf V)).obj
      ((restrictDModules j).obj M)) := by
  rw [IsZero.iff_id_eq_zero]
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun O => ?_)
  ext s
  refine @Subsingleton.elim _ (h _ ?_) _ _
  rintro _ ⟨x, ⟨y, _, rfl⟩, rfl⟩
  exact hU y.2

end Restriction

section Support

variable {T : TopCat.{u}} {Z : Closeds T} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (restrictSheafRing Z.compl R))]

/-- Derived sections with support fix what is supported there. -/
theorem isIso_derivedSupportedSectionsι_app {N : DerivedCategory (SheafOfModules.{u} R)}
    (hN : supportOutside Z.compl R N) : IsIso ((derivedSupportedSectionsι Z R).app N) := by
  obtain ⟨a, ha⟩ := (bijective_comp_derivedSupportedSectionsι hN N).2 (𝟙 N)
  refine ⟨a, (bijective_comp_derivedSupportedSectionsι
    (supportOutside_derivedSupportedSections Z R N) N).1 ?_, ha⟩
  dsimp only
  rw [Category.assoc, show a ≫ (derivedSupportedSectionsι Z R).app N = 𝟙 N from ha]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Support

section Locus

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The locus of level zero lies exactly over the closure of the points of the loops. -/
theorem preimage_closure_loopClosedPoint_zero (b : ℕ) :
    (graphLattice ρ 0 b).left.base ⁻¹'
        closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}) =
      graphLocus ρ 0 b := by
  obtain ⟨N, rfl⟩ : ∃ N, b = 0 + N := ⟨b, (Nat.zero_add b).symm⟩
  have := isIso_graphLattice_zero ρ (0 + N)
  let e := TopCat.homeoOfIso (asIso ((Over.forget _ ⋙ Scheme.forgetToTop).map
    (graphLattice ρ 0 (0 + N))))
  have hb : {g | ρ.IsBounded (0 + N) g} = {g : LoopGroup k H k | ρ.IsBounded N g} := by
    simp only [Nat.zero_add]
  rw [hb, coe_graphLocus, loopGraphLocus]
  refine (e.preimage_closure _).trans (congrArg closure ?_)
  refine Set.eq_of_subset_of_subset ?_ ?_
  · rintro x ⟨g, hg, hx⟩
    exact ⟨⟨g, hg⟩, e.injective ((graphLattice_graphPoint_closedPoint ρ hg).trans hx)⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨g.1, g.2, (graphLattice_graphPoint_closedPoint ρ g.2).symm⟩

variable (b : ℕ)

/-- **The lift of level zero is the inverse image along the lattice of a graph**, on the modules
that vanish off the closure of the points of the loops of level `b`. -/
theorem nonempty_graphLift_zero_iso
    (P : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))))
    (hP : ∀ M, P M → IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) :
    Nonempty (P.ι ⋙ graphLift ρ 0 b ≅ P.ι ⋙ modulePullback (graphLattice ρ 0 b)) := by
  let R := differentialOperatorSheaf (graphAmbient ρ 0 b)
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
  let := HasDerivedCategory.standard (SheafOfModules.{u} R)
  let Z := graphLocus ρ 0 b
  let := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing Z.compl R))
  let q := graphLattice ρ 0 b
  have := isIso_graphLattice_zero ρ b
  have : IsIso q.left := inferInstanceAs (IsIso ((Over.forget _).map q))
  have : IsOpenImmersion q.left := inferInstance
  let F := P.ι ⋙ DerivedCategory.singleFunctor _ 0 ⋙ shriekPullback q
  let e : F ≅ (P.ι ⋙ restrictDModules q) ⋙ DerivedCategory.singleFunctor _ 0 :=
    Functor.isoWhiskerLeft P.ι (Functor.isoWhiskerLeft _ (shriekPullbackOpenIso q) ≪≫
      (restrictDModules q).mapDerivedCategorySingleFunctor 0) ≪≫ (Functor.associator _ _ _).symm
  have hF (M : P.FullSubcategory) : supportOutside Z.compl R (F.obj M) := by
    refine IsZero.of_iso ?_ ((restrictModules Z.compl R).mapDerivedCategory.mapIso (e.app M) ≪≫
      ((restrictModules Z.compl R).mapDerivedCategorySingleFunctor 0).app _)
    refine (DerivedCategory.singleFunctor _ 0).map_isZero
      (isZero_restrictModules_restrictDModules q (hP _ M.2) (U := Z.compl) ?_)
    intro x hx hx'
    refine hx ?_
    exact (preimage_closure_loopClosedPoint_zero ρ b).subset hx'
  have := fun M => isIso_derivedSupportedSectionsι_app (hF M)
  let α : F ⋙ derivedSupportedSections Z R ≅ F :=
    NatIso.ofComponents (fun M => asIso ((derivedSupportedSectionsι Z R).app (F.obj M)))
      fun f => (derivedSupportedSectionsι Z R).naturality (F.map f)
  have hd : -(jetsDimension k H (2 * 0) : ℤ) = 0 := by simp [jetsDimension]
  let n : ℤ := -(jetsDimension k H (2 * 0) : ℤ)
  let e₀ : P.ι ⋙ graphLift ρ 0 b ≅ P.ι ⋙ DerivedCategory.singleFunctor _ 0 ⋙ shriekPullback q ⋙
      derivedSupportedSections Z R ⋙ DerivedCategory.homologyFunctor _ n := Iso.refl _
  exact ⟨e₀ ≪≫ Functor.isoWhiskerLeft P.ι (Functor.associator _ _ _).symm ≪≫
    (Functor.associator P.ι _ _).symm ≪≫ (Functor.associator F _ _).symm ≪≫
    Functor.isoWhiskerRight α (DerivedCategory.homologyFunctor _ n) ≪≫
    Functor.isoWhiskerLeft F (eqToIso (congrArg (DerivedCategory.homologyFunctor _) hd)) ≪≫
    Functor.isoWhiskerRight e (DerivedCategory.homologyFunctor _ 0) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0) ≪≫
    Functor.rightUnitor _ ≪≫ Functor.isoWhiskerLeft P.ι (sheafTensorTransferIso q).symm⟩

/-- **The lift of level zero is fully faithful** on the modules that vanish off the closure of the
points of the loops of level `b`. -/
theorem bijective_graphLift_zero_map
    {M N : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩)
    (hN : IsZeroOn N ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) :
    Function.Bijective fun f : M ⟶ N => (graphLift ρ 0 b).map f := by
  let P : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :=
    fun M => IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩
  obtain ⟨e⟩ := nonempty_graphLift_zero_iso ρ b P fun _ h => h
  have := isIso_graphLattice_zero ρ b
  have : IsIso (graphLattice ρ 0 b).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (graphLattice ρ 0 b)))
  have := isIso_unit_restrictDModulesAdjunction (graphLattice ρ 0 b)
      (Scheme.Hom.opensRange_of_isIso _)
  have : (restrictDModules (graphLattice ρ 0 b)).IsEquivalence :=
    (restrictDModulesAdjunction (graphLattice ρ 0 b)).toEquivalence.isEquivalence_functor
  have : (P.ι ⋙ restrictDModules (graphLattice ρ 0 b)).Full := inferInstance
  have : (P.ι ⋙ restrictDModules (graphLattice ρ 0 b)).Faithful := inferInstance
  let i : P.ι ⋙ restrictDModules (graphLattice ρ 0 b) ≅ P.ι ⋙ graphLift ρ 0 b :=
    Functor.isoWhiskerLeft P.ι (sheafTensorTransferIso _).symm ≪≫ e.symm
  have hfull := (Functor.FullyFaithful.ofFullyFaithful _).ofIso i
  exact (hfull.map_bijective ⟨M, hM⟩ ⟨N, hN⟩).comp
    ((ObjectProperty.fullyFaithfulι P).homEquiv (X := ⟨M, hM⟩) (Y := ⟨N, hN⟩)).symm.bijective

end Locus

/-- A module that vanishes off the Schubert varieties of level `N` vanishes off the closure of the
points of the loops of any higher window. -/
theorem VanishesOffLevel.isZeroOn_compl {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X} {N b : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (h : VanishesOffLevel ρ P N b M) :
    IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩ := by
  obtain ⟨S, -, hS⟩ := h
  refine hS _ (disjoint_compl_left.mono_right (Set.iUnion₂_subset fun l _ => ?_))
  exact closure_mono (Set.image_mono fun _ hg => hg.1)

end SatakePackage.LanglandsSatake

end
