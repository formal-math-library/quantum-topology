import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledColour
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.LocalColour

/-!
# The sheaf of a colour with several labels on discs

The sheaf of a colour with several labels beside a module is pulled back from one on the chains on
discs with a root, which does not see the module.  For one label this is the sheaf
`SatakeTheory.Tori.discSheaf`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.labelsDisc`: the chains on discs, with
  `SatakeTheory.MainEquivalence.labelsDiscChain`, the disc of a chain over the identity of the colour.
* `SatakeTheory.MainEquivalence.labelsDiscSheaf`: the sheaf.
* `SatakeTheory.MainEquivalence.labelsSheaf_eq_pullback`: the sheaf beside a module.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open SatakeTheory.ModuleFibre SatakeTheory.LocalHecke SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (n s : ℕ)

/-- The chains with a root on discs over the identity of a colour. -/
abbrev labelsDisc : ClassicalPrestack k :=
  localFibre hL (LocalHecke.colourIdentity (FactorisationOperad.single.{u + 1} (heckeColour n))
    (0 : Fin 1))

/-- A chain over the identity of a colour beside a module is one on discs. -/
theorem exists_labelsDiscChain (c : (labelsFibre hG n s).obj) :
    ∃ B : RootedColourChain.{u, u + 1} k H X,
      (colourChainInclusion χ hχ).obj B = c.1 ∧ B.operation = labelsColour.{u} n s := by
  obtain ⟨B, hB⟩ := LanglandsSpectral.exists_colourChain_eq χ hχ c.1 (by
    rw [show ((HeckeChain.toBase χ hχ).obj c.1).1 = (labelsColour.{u} n s).whole from c.2]
    exact ⟨_, rfl⟩)
  exact ⟨B, hB, colourOperation_whole_injective
    ((congrArg (fun d => ((HeckeChain.toBase χ hχ).obj d).1) hB).trans c.2)⟩

/-- The chain on the disc. -/
def labelsDiscPoint : (labelsFibre hG n s).obj ⥤ RootedColourChain.{u, u + 1} k H X where
  obj c := (exists_labelsDiscChain hG n s c).choose
  map {c d} φ := (colourChainInclusion χ hχ).preimage
    (eqToHom (exists_labelsDiscChain hG n s c).choose_spec.1 ≫ φ.1 ≫
      eqToHom (exists_labelsDiscChain hG n s d).choose_spec.1.symm)
  map_id c := (colourChainInclusion χ hχ).map_injective <| by
    rw [Functor.map_preimage, CategoryTheory.Functor.map_id]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
  map_comp {a b c} φ ψ := (colourChainInclusion χ hχ).map_injective <| by
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Functor.map_preimage]
    have key : ∀ {p q r : HeckeChain χ hχ} {p' q' r' : HeckeChain χ hχ} (hp : p' = p) (hq : q' = q)
        (hr : r' = r) (f : p ⟶ q) (g : q ⟶ r), eqToHom hp ≫ (f ≫ g) ≫ eqToHom hr.symm =
          (eqToHom hp ≫ f ≫ eqToHom hq.symm) ≫ eqToHom hq ≫ g ≫ eqToHom hr.symm := by
      rintro _ _ _ p q r rfl rfl rfl f g
      simp
    exact key (exists_labelsDiscChain hG n s a).choose_spec.1
      (exists_labelsDiscChain hG n s b).choose_spec.1
      (exists_labelsDiscChain hG n s c).choose_spec.1 φ.1 ψ.1

variable {n s}

/-- It is the given chain. -/
theorem colourChainInclusion_obj_labelsDiscPoint (c : (labelsFibre hG n s).obj) :
    (colourChainInclusion χ hχ).obj ((labelsDiscPoint hG n s).obj c) = c.1 :=
  (exists_labelsDiscChain hG n s c).choose_spec.1

/-- It lies over the identity of the colour. -/
theorem labelsDiscPoint_obj_operation (c : (labelsFibre hG n s).obj) :
    ((labelsDiscPoint hG n s).obj c).operation = labelsColour.{u} n s :=
  (exists_labelsDiscChain hG n s c).choose_spec.2

/-- Its maps are those of the given chains. -/
theorem colourChainInclusion_map_labelsDiscPoint {c d : (labelsFibre hG n s).obj} (φ : c ⟶ d) :
    (colourChainInclusion χ hχ).map ((labelsDiscPoint hG n s).map φ) =
      eqToHom (colourChainInclusion_obj_labelsDiscPoint hG c) ≫ φ.1 ≫
        eqToHom (colourChainInclusion_obj_labelsDiscPoint hG d).symm :=
  (colourChainInclusion χ hχ).map_preimage _

/-- They keep the operation. -/
theorem labelsDiscPoint_map_operation {c d : (labelsFibre hG n s).obj} (φ : c ⟶ d) :
    ((labelsDiscPoint hG n s).map φ).operation = eqToHom ((labelsDiscPoint_obj_operation hG c).trans
      (labelsDiscPoint_obj_operation hG d).symm) := by
  have key : ∀ {x y z : ColourOperation.{u + 1}} (hx : x = z) (hy : y = z) (f : x ⟶ y)
      (h : x.whole = y.whole), (KeptOperation.toWhole algebraEmbedding).map f = eqToHom h →
        f = eqToHom (hx.trans hy.symm) := by
    rintro _ _ _ rfl rfl f h hf
    exact hf
  have key' : ∀ {p q p' q' : HeckeChain χ hχ} (hp : p' = p) (hq : q' = q) (f : p ⟶ q)
      (h : ((HeckeChain.toBase χ hχ).obj p).1 = ((HeckeChain.toBase χ hχ).obj q).1),
        ((HeckeChain.toBase χ hχ).map f).1 = eqToHom h →
          ((HeckeChain.toBase χ hχ).map (eqToHom hp ≫ f ≫ eqToHom hq.symm)).1 =
            eqToHom (by rw [hp, hq, h]) := by
    rintro _ _ _ _ rfl rfl f h hf
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, hf]
  exact key (labelsDiscPoint_obj_operation hG c) (labelsDiscPoint_obj_operation hG d) _ _
    ((congrArg (fun f => ((HeckeChain.toBase χ hχ).map f).1)
      (colourChainInclusion_map_labelsDiscPoint hG φ)).trans
        (key' (colourChainInclusion_obj_labelsDiscPoint hG c)
          (colourChainInclusion_obj_labelsDiscPoint hG d) _ _
            (fiber_map_fst (HeckeChain.toBase χ hχ) φ)))

/-- The operation of the disc of a chain. -/
theorem labelsDiscPoint_operation (c : (labelsFibre hG n s).obj) :
    ((labelsDiscPoint hG n s).obj c).point.chain.operation =
      LocalHecke.colourIdentity (FactorisationOperad.single.{u + 1} (heckeColour n)) (0 : Fin 1) :=
  ((labelsDiscPoint hG n s).obj c).operation_eq.trans
    (congrArg ColourOperation.toFactorisation.obj (labelsDiscPoint_obj_operation hG c))

/-- The maps of the discs keep it. -/
theorem labelsDiscPoint_map_point_operation {c d : (labelsFibre hG n s).obj} (φ : c ⟶ d) :
    ChainPoint.Hom.operation (RootedChainPoint.Hom.chain ((labelsDiscPoint hG n s).map φ).point) =
      eqToHom ((labelsDiscPoint_operation hG c).trans (labelsDiscPoint_operation hG d).symm) := by
  have key : ∀ {x y z w : FactorisationOperation.{u + 1}} (o : x ⟶ y) (e : x = z) (e' : y = w)
      (h : z = w), eqToHom e.symm ≫ o ≫ eqToHom e' = eqToHom h →
        o = eqToHom (e.trans (h.trans e'.symm)) := by
    intro x y z w o e e' h ho
    subst e e' h
    simpa using ho
  refine key _ ((labelsDiscPoint hG n s).obj c).operation_eq
    ((labelsDiscPoint hG n s).obj d).operation_eq
    (congrArg ColourOperation.toFactorisation.obj ((labelsDiscPoint_obj_operation hG c).trans
      (labelsDiscPoint_obj_operation hG d).symm))
    (((labelsDiscPoint hG n s).map φ).operation_eq.trans ?_)
  rw [labelsDiscPoint_map_operation, eqToHom_map]

variable (n s) in
/-- **The disc of a chain** over the identity of a colour. -/
def labelsDiscChain :
    (labelsFibre hG n s).toBasedCategory ⥤ᵇ (labelsDisc hL n).toBasedCategory where
  obj c := ⟨((labelsDiscPoint hG n s).obj c).point, labelsDiscPoint_operation hG c⟩
  map {c d} φ := ⟨((labelsDiscPoint hG n s).map φ).point,
    IsHomLift.of_fac' _ _ _ (labelsDiscPoint_operation hG c) (labelsDiscPoint_operation hG d)
      ((labelsDiscPoint_map_point_operation hG φ).trans (by
        rw [Category.id_comp]
        exact (eqToHom_trans _ _).symm))⟩
  map_id c := Subtype.ext
    (congrArg RootedColourChain.Hom.point ((labelsDiscPoint hG n s).map_id c))
  map_comp φ ψ := Subtype.ext
    (congrArg RootedColourChain.Hom.point ((labelsDiscPoint hG n s).map_comp φ ψ))
  w := by
    have key : ∀ {p q p' q' : HeckeChain χ hχ} (hp : p' = p) (hq : q' = q) (f : p ⟶ q),
        ((HeckeChain.toBase χ hχ).map (eqToHom hp ≫ f ≫ eqToHom hq.symm)).2 =
          eqToHom (by rw [hp]) ≫ ((HeckeChain.toBase χ hχ).map f).2 ≫ eqToHom (by rw [hq]) := by
      rintro _ _ _ _ rfl rfl f
      simp
    exact CategoryTheory.Functor.ext
      (fun c => congrArg (fun d => ((HeckeChain.toBase χ hχ).obj d).2)
        (colourChainInclusion_obj_labelsDiscPoint hG c))
      fun c d φ => (congrArg (fun f => ((HeckeChain.toBase χ hχ).map f).2)
        (colourChainInclusion_map_labelsDiscPoint hG φ)).trans
          (key (colourChainInclusion_obj_labelsDiscPoint hG c)
            (colourChainInclusion_obj_labelsDiscPoint hG d) φ.1)

variable (n s) in
/-- The chain on the disc is the given chain. -/
theorem labelsDiscPoint_comp :
    labelsDiscPoint hG n s ⋙ colourChainInclusion χ hχ = Functor.Fiber.fiberInclusion :=
  CategoryTheory.Functor.ext (colourChainInclusion_obj_labelsDiscPoint hG)
    fun _ _ φ => colourChainInclusion_map_labelsDiscPoint hG φ

variable [CharZero k]

variable (k H X n) in
/-- The points over the identity of a colour, as points of its local Hecke space. -/
abbrev labelsSpacePart : operationPoints (Hecke.localOperations k H X)
    (LocalHecke.colourIdentity (FactorisationOperad.single.{u + 1} (heckeColour n)) (0 : Fin 1)) ⟶
      colourSpace k H X n :=
  pullback.lift (SSet.const (nerveEquiv.symm (colourPart.{u} n))) (pullback.snd _ _)
    (((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))).trans
      ((SSet.comp_const _ _).symm.trans pullback.condition))

section Points

variable (n s)

/-- The points of the local spaces over the identity of a colour among those beside a module. -/
abbrev labelsFromLocal (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) :
    operationPoints (Hecke.localOperations k H X)
        ((KeptOperation.toKept algebraEmbedding).obj (labelsColour.{u} n s)) ⟶
      operationPoints (globalOperations χ hχ) (labelsColour.{u} n s).whole :=
  keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ)
    (labelsColour n s)

instance : IsIso (labelsFromLocal n s χ hχ) :=
  isIso_keptPointsAt_keptColourDgPoints χ hχ (labelsColour n s)

/-- The dg points over the identity of a colour as points of the local spaces over it. -/
def labelsToLocal : (Prestack.dgPoints (labelsFibre hG n s).deRham : SSet.{u + 1}) ⟶
    operationPoints (Hecke.localOperations k H X)
      ((KeptOperation.toKept algebraEmbedding).obj (labelsColour.{u} n s)) :=
  (labelsSpaceIso hG n s).hom ≫ inv (labelsFromLocal n s χ hχ)

/-- The same points as points under the operations with a colour as output. -/
def labelsToKept :
    (Prestack.dgPoints (labelsFibre hG n s).deRham : SSet.{u + 1}) ⟶ keptLocalPoints k H X :=
  labelsToLocal hG n s ≫ toKeptPoints algebraEmbedding (labelsColour.{u} n s)

/-- On the automorphic spaces they are the given points. -/
@[reassoc]
theorem labelsToKept_keptColourDgPoints : labelsToKept hG n s ≫ keptColourDgPoints χ hχ =
    (labelsSpaceIso hG n s).hom ≫ dgPointUnder (labelsColour.{u} n s).whole := by
  have h : labelsFromLocal n s χ hχ ≫ dgPointUnder (labelsColour.{u} n s).whole =
      toKeptPoints algebraEmbedding (labelsColour.{u} n s) ≫ keptColourDgPoints χ hχ :=
    pullback.lift_snd _ _ _
  rw [labelsToKept, Category.assoc, ← h, labelsToLocal, Category.assoc, IsIso.inv_hom_id_assoc]

variable {n s}

/-- The chains of the points over the identity of a colour are those of their discs. -/
theorem keptColourChains_eq_labelsDiscPoint {d : ℕ}
    (z : (Prestack.dgPoints (labelsFibre hG n s).deRham : SSet.{u + 1}) _⦋d⦌) :
    ((keptColourChains k H X).app _ (keptPointsOverColours.app _ ((labelsToKept hG n s).app _ z)) :
        ComposableArrows (RootedColourChain.{u, u + 1} k H X) _) =
      ((ClassicalPrestack.classicalPoints (labelsFibre hG n s)).app _ z :
        ComposableArrows (labelsFibre hG n s).obj _) ⋙ labelsDiscPoint hG n s := by
  refine eq_of_comp_colourChainInclusion (χ := χ) (hχ := hχ) (Eq.trans ?_
    (congrArg (((ClassicalPrestack.classicalPoints (labelsFibre hG n s)).app _ z :
        ComposableArrows (labelsFibre hG n s).obj _) ⋙ ·) (labelsDiscPoint_comp hG n s)).symm)
  refine (toChains_keptColourDgPoints χ hχ ((labelsToKept hG n s).app _ z)).symm.trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((labelsToKept_keptColourDgPoints_assoc hG n s
      (pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ)).trans
        (fibreSpaceIso_hom_chains (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
          (leftFibrations_globalPoints hG) (labelsColour.{u} n s).whole)) (op ⦋d⦌)) z

variable (n s)

/-- The dg points of the local spaces under those over the identity of a colour. -/
theorem labelsToLocal_snd :
    labelsToLocal hG n s ≫ pullback.snd _ _ = labelsToKept hG n s ≫ keptLocalPoints.point := by
  rw [labelsToKept, Category.assoc]
  exact congrArg (labelsToLocal hG n s ≫ ·) (pullback.lift_snd _ _ _).symm

/-- Their chains are the discs. -/
theorem labelsToLocal_chains : (labelsToLocal hG n s ≫ pullback.snd _ _) ≫
    pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toChains k H X = ClassicalPrestack.classicalPoints (labelsFibre hG n s) ≫
        nerveMap (labelsDiscPoint hG n s ⋙ RootedColourChain.toPoint k H X) := by
  rw [labelsToLocal_snd]
  refine SSet.hom_ext fun ⟨⟨d⟩⟩ => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact (keptColourChains_toPoint ((labelsToKept hG n s).app _ z)).symm.trans
    (congrArg (· ⋙ RootedColourChain.toPoint k H X) (keptColourChains_eq_labelsDiscPoint hG z))

/-- They lie over the same dg algebras. -/
theorem labelsToLocal_algebra : (labelsToLocal hG n s ≫ pullback.snd _ _) ≫
    pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k) =
      Prestack.dgPoints.algebra (labelsFibre hG n s).deRham := by
  have h : keptColourDgPoints χ hχ ≫ pullback.snd _ _ =
    keptLocalPoints.point ≫ pullback.snd _ _ := pullback.lift_snd _ _ _
  rw [labelsToLocal_snd, Category.assoc, ← h, labelsToKept_keptColourDgPoints_assoc]
  exact fibreSpaceIso_hom_base _ (existsUnique_factor_of_leftFibrations hG) _ _ _

/-- The points of the discs of chains have the same chains. -/
theorem labelsSpaceIso_chains : (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
    (labelsDiscChain hL hG n s)) ≫ (localSpaceIso hL _).hom ≫ pullback.snd _ _) ≫
      pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toChains k H X = ClassicalPrestack.classicalPoints (labelsFibre hG n s) ≫
          nerveMap (labelsDiscPoint hG n s ⋙ RootedColourChain.toPoint k H X) := by
  have h := fibreSpaceIso_hom_chains (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) (LocalHecke.colourIdentity
      (FactorisationOperad.single.{u + 1} (heckeColour n)) (0 : Fin 1))
  rw [Category.assoc, Category.assoc]
  refine (congrArg (_ ≫ ·) h).trans ?_
  exact ClassicalPrestack.dgPointsMap_classicalPoints (labelsDiscChain hL hG n s) =≫
    nerveMap (Functor.Fiber.fiberInclusion (p := RootedChainPoint.toBase k H X ⋙
      CategoryTheory.Prod.fst _ _) (S := LocalHecke.colourIdentity
        (FactorisationOperad.single.{u + 1} (heckeColour n)) (0 : Fin 1)))

/-- **The point of the disc of a chain** is that of the chain. -/
theorem dgPointsMap_labelsDiscChain : Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
    (labelsDiscChain hL hG n s)) ≫ (localSpaceIso hL _).hom = labelsToLocal hG n s := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    ((Category.assoc _ _ _).trans (dgPointsOver_hom_ext
      ((labelsSpaceIso_chains hL hG n s).trans (labelsToLocal_chains hG n s).symm) ?_))
  have h := fibreSpaceIso_hom_base (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) (LocalHecke.colourIdentity
      (FactorisationOperad.single.{u + 1} (heckeColour n)) (0 : Fin 1))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h)).trans
    (Eq.trans ?_ (labelsToLocal_algebra hG n s).symm))
  exact Prestack.dgPointsMap_algebra _

end Points

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

include hv₀ in
/-- A section on the local Hecke space of a colour is a sheaf on the chains on discs. -/
theorem exists_labelsDiscSheaf : ∃ V : (Prestack.QCoh (labelsDisc hL n).deRham : SSet.{u + 1}) _⦋0⦌,
    Prestack.sectionMap _ V = (localSpaceIso hL _).hom ≫ labelsSpacePart k H X n ≫ v₀ := by
  refine exists_sheaf_eq_map (localSpaceIso hL _).hom (fibreSpaceIso_hom_base _
    (existsUnique_factor_of_leftFibrations hL) _ _ _) ?_
      fun e => hv₀.2 _ (Subsingleton.elim (α := Fin 1) _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (labelsSpacePart k H X n ≫ ·) hv₀.1).trans
    ((comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)))
  · exact pullback.lift_snd_assoc _ _ _ _
  · refine (pullback.lift_fst_assoc _ _ _ _).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ (colourPart_toFinPtd n))))

/-- **The sheaf of a colour on discs.** -/
def labelsDiscSheaf : (Prestack.QCoh (labelsDisc hL n).deRham : SSet.{u + 1}) _⦋0⦌ :=
  (exists_labelsDiscSheaf hL hv₀).choose

/-- Its modules are the values of the section. -/
theorem sectionMap_labelsDiscSheaf : Prestack.sectionMap _ (labelsDiscSheaf hL hv₀) =
    (localSpaceIso hL _).hom ≫ labelsSpacePart k H X n ≫ v₀ :=
  (exists_labelsDiscSheaf hL hv₀).choose_spec

/-- **The sheaf of a colour beside a module comes from discs.** -/
theorem labelsSheaf_eq_pullback : labelsSheaf hG hv₀ s = (Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (labelsDiscChain hL hG n s))).app _ (labelsDiscSheaf hL hv₀) := by
  refine LanglandsTheory.HeckeAction.sheaf_ext ?_
  rw [LanglandsTheory.HeckeAction.sectionMap_underlyingPullback, sectionMap_labelsDiscSheaf,
    sectionMap_labelsSheaf, ← Category.assoc, dgPointsMap_labelsDiscChain, labelsToLocal,
    labelsValue]
  exact (Category.assoc _ _ _).symm

end SatakeTheory.MainEquivalence

end
