import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CompositionBound
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphSpaces
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftInvarianceConverse
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftOfInvariant
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ProductParts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.RepresentingClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.ConvolutionSatake

/-!
# Universal classes along the composition of graphs

Let the direct image of the product of the lifts of two modules of windows along the composition
of graphs be in degrees at least `-d(b)` and its lowest cohomology be holonomic, supported on the
locus and invariant under the jets on both sides. Then that is the lift of a module `T` of the
Satake category of level `c - a`, and there are classes into the product by codimension
through which the maps into `T` from the window are all such classes, as the lift is fully
faithful on the modules of level `c - a`.

## Main results

* `LanglandsSatake.exists_universal_imageClasses`: the universal classes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

open AlgebraicGeometry (LoopGroup)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  SheafOfModules.hasExt smooth_graphAmbient_prod

/-- A functor bijective on the maps of a subcategory is bijective on maps there. -/
private theorem bijective_map_of_ι_comp {C D : Type*} [Category* C] [Category* D]
    {Q : ObjectProperty C} {L : C ⥤ D} {X Y : Q.FullSubcategory}
    (h : Function.Bijective fun g : X.obj ⟶ Y.obj => L.map g)
    {F : Q.FullSubcategory ⥤ D} (hF : Q.ι ⋙ L = F) :
    Function.Bijective fun g : X ⟶ Y => F.map g := by
  subst hF
  exact h.comp InducedCategory.homEquiv.bijective

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X} {c : ℕ}

omit [IsAlgClosed k] in
/-- The direct image of a holonomic module is bounded above. -/
theorem exists_isLE_directImage_single
    [∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    {Y Z : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Z) (hY : smoothSeparated k Y)
    (hZ : smoothSeparated k Z) {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hM : haveI := hY.1; IsHolonomicDModule M) :
    haveI := hY.1
    haveI := hZ.1
    haveI := hY.2.2
    ∃ m : ℤ, ((directImage f).obj ((singleFunctor _ 0).obj M)).IsLE m := by
  have := hY.1
  have := hY.2.2
  have := hZ.1
  have := hZ.2.1
  have : Z.left.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from Z.hom]
    infer_instance⟩
  obtain ⟨-, m, hm⟩ := (holonomicComplexes_directImage f _ (holonomicComplexes_single Y hM)).1
  exact ⟨m, hm⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

variable [∀ Z : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  {a b : ℕ} {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}

include hG in
/-- **Universal classes along the composition of graphs**: the lowest direct image of the product
of the lifts of two modules of windows is a lift, and represents the classes by codimension. -/
theorem exists_universal_imageClasses (hab : a ≤ b) (hbc : b ≤ c) (hA : windowModules ρ P b c A)
    (hB : windowModules ρ P a b B)
    (V : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a c)))
    (e : V ≅ (homologyFunctor _ (-(jetsDimension k H (2 * b) : ℤ))).obj
      ((directImage (graphComp ρ a b c)).obj ((singleFunctor _ 0).obj
        (((externalProduct _ _).obj ((graphLift ρ b c).obj A)).obj ((graphLift ρ a b).obj B)))))
    (hge : ((directImage (graphComp ρ a b c)).obj ((singleFunctor _ 0).obj
      (((externalProduct _ _).obj ((graphLift ρ b c).obj A)).obj
        ((graphLift ρ a b).obj B)))).IsGE (-(jetsDimension k H (2 * b) : ℤ)))
    (hV : haveI := smooth_graphAmbient ρ a c; IsHolonomicDModule V)
    (hV0 : IsZeroOn V (graphLocus ρ a c).compl)
    (hinv : IsInvariantAlong (rightJetAction ρ a c) prod.fst V)
    (hleft : IsInvariantAlong (prod.lift (prod.snd ≫ jetGraph ρ c) prod.fst ≫ graphComp ρ a c c)
      (prod.fst : graphAmbient ρ a c ⨯ affineJetScheme k H (2 * c) ⟶ _) V) :
    ∃ T : (windowModules ρ P a c).FullSubcategory,
      ∃ ψ ∈ windowKinds ρ P T (⟨A, hA⟩ : (windowModules ρ P b c).FullSubcategory)
        (⟨B, hB⟩ : (windowModules ρ P a b).FullSubcategory),
      ∀ Z : (windowModules ρ P a c).FullSubcategory, Set.BijOn
        (fun f : Z ⟶ T => gradedPre
          ((modulePullback (graphComp ρ a b c)).map ((moduleWindowLift ρ P a c).map f)) ψ)
        Set.univ (windowKinds ρ P Z (⟨A, hA⟩ : (windowModules ρ P b c).FullSubcategory)
          (⟨B, hB⟩ : (windowModules ρ P a b).FullSubcategory) : Set _) := by
  have hac : a ≤ c := hab.trans hbc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
  have h := exists_graphLift_iso_of_invariant (M := a) (N := d) hG P ρ (A := V) hV hV0 hinv
  obtain ⟨T, hT, hTW, eT⟩ := h
  have := smooth_graphAmbient ρ a (a + d)
  have hqc := (IsHolonomicDModule (X := graphAmbient ρ a (a + d))).prop_of_iso eT.some.symm hV
  have hsat := isSatakeModule_of_isInvariantAlong_graphLift hG P ρ (M := a) (N := d) hT hTW
    (hleft.of_iso eT.some.symm) hqc.isQuasicoherent
  have hwin : windowModules ρ P a (a + d) T := (windowModules_iff hac).2
    ⟨hsat.1, by rw [Nat.add_sub_cancel_left]; exact hsat.2⟩
  have := smooth_graphAmbient ρ a b
  have := smooth_graphAmbient ρ b (a + d)
  have := smooth_graphComp ρ a b (a + d)
  have := compactSpace_prod (graphAmbient ρ b (a + d)) (graphAmbient ρ a b)
  have hol := isHolonomicDModule_externalProduct (smooth_graphAmbient_prod ρ b (a + d) a b)
    (isHolonomicDModule_graphLift (a := b) ρ hA.1.1)
    (isHolonomicDModule_graphLift (a := a) ρ hB.1.1)
  have hb := exists_isLE_directImage_single (graphComp ρ a b (a + d))
    (compositionPairs ρ a b (a + d)).property (smoothSeparated_graphAmbient ρ a (a + d)) hol
  obtain ⟨m, hm⟩ := hb
  have : ((directImage (graphComp ρ a b (a + d))).obj ((singleFunctor _ 0).obj
      (((externalProduct _ _).obj ((graphLift ρ b (a + d)).obj A)).obj
        ((graphLift ρ a b).obj B)))).IsLE m := hm
  let N : SheafOfModules.{u} (differentialOperatorSheaf
      (graphAmbient ρ b (a + d) ⨯ graphAmbient ρ a b)) :=
    ((externalProduct (graphAmbient ρ b (a + d)) (graphAmbient ρ a b)).obj
      ((graphLift ρ b (a + d)).obj A)).obj ((graphLift ρ a b).obj B)
  have eV : (graphLift ρ a (a + d)).obj T ≅
      (homologyFunctor _ (-(jetsDimension k H (2 * b) : ℤ))).obj
        ((directImage (graphComp ρ a b (a + d))).obj ((singleFunctor _ 0).obj N)) := eT.some ≪≫ e
  have hge' : ((directImage (graphComp ρ a b (a + d))).obj ((singleFunctor _ 0).obj N)).IsGE
      (-(jetsDimension k H (2 * b) : ℤ)) := hge
  have hu := exists_universal_codimensionClasses (graphComp ρ a b (a + d))
    (jetsDimension k H (2 * b)) N ((graphLift ρ a (a + d)).obj T) (b := m) eV
  obtain ⟨ψ, hψ, hbij⟩ := hu
  refine ⟨⟨T, hwin⟩, ψ, hψ, fun Z => ?_⟩
  have hz := Z.property.2.1.isZeroOn_boundedPoints_compl
  rw [Nat.add_sub_cancel_left] at hz
  have hf : Function.Bijective fun f : Z ⟶ ⟨T, hwin⟩ =>
      (moduleWindowLift ρ P a (a + d)).map f := by
    apply bijective_map_of_ι_comp (L := graphLift ρ a (a + d))
    exact bijective_graphLift_map hG P ρ ⟨Z.property.1.1, hz⟩ ⟨hT, hTW⟩
    rfl
  exact (hbij _).comp (Set.bijOn_univ.2 hf)

end SatakePackage.LanglandsSatake

end
