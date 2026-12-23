import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourSigns
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourValues

/-!
# The sheaf of a colour on discs

The sheaf of a colour beside a module is pulled back from one on the chains on discs with a root,
which does not see the module.

## Main definitions and results

* `SatakeTheory.Tori.discFibre`, `SatakeTheory.Tori.discChain`: the chains on discs and the disc of a
  chain over the identity of the colour.
* `SatakeTheory.Tori.discSheaf`: the sheaf, with `SatakeTheory.Tori.colourSheaf_eq_pullback`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open SatakeTheory.ModuleFibre SatakeTheory.LocalHecke

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (s : ℕ)

/-- The chains with a root on discs over the identity of a colour with one label. -/
abbrev discFibre : ClassicalPrestack k :=
  localFibre hL (LocalHecke.colourIdentity (FactorisationOperad.single.{u + 1} (heckeColour 0))
    (0 : Fin 1))

/-- A chain over the identity of a colour beside a module is one on discs. -/
theorem exists_discChain (c : (colourFibre hG s).obj) :
    ∃ B : RootedColourChain.{u, u + 1} k H X,
      (colourChainInclusion χ hχ).obj B = c.1 ∧ B.operation = actingColour.{u} s := by
  obtain ⟨B, hB⟩ := LanglandsSpectral.exists_colourChain_eq χ hχ c.1 (by
    rw [show ((HeckeChain.toBase χ hχ).obj c.1).1 = (actingColour.{u} s).whole from c.2]
    exact ⟨_, rfl⟩)
  exact ⟨B, hB, colourOperation_whole_injective
    ((congrArg (fun d => ((HeckeChain.toBase χ hχ).obj d).1) hB).trans c.2)⟩

instance : (colourChainInclusion χ hχ).Faithful := ⟨fun {_ _} _ _ e => congrArg ULift.down e⟩

instance : (colourChainInclusion χ hχ).Full := ⟨fun φ => ⟨φ.down, rfl⟩⟩

/-- The chain on the disc. -/
def discPoint : (colourFibre hG s).obj ⥤ RootedColourChain.{u, u + 1} k H X where
  obj c := (exists_discChain hG s c).choose
  map {c d} φ := (colourChainInclusion χ hχ).preimage
    (eqToHom (exists_discChain hG s c).choose_spec.1 ≫ φ.1 ≫
      eqToHom (exists_discChain hG s d).choose_spec.1.symm)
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
    exact key (exists_discChain hG s a).choose_spec.1 (exists_discChain hG s b).choose_spec.1
      (exists_discChain hG s c).choose_spec.1 φ.1 ψ.1

/-- It is the given chain. -/
theorem colourChainInclusion_obj_discPoint (c : (colourFibre hG s).obj) :
    (colourChainInclusion χ hχ).obj ((discPoint hG s).obj c) = c.1 :=
  (exists_discChain hG s c).choose_spec.1

/-- It lies over the identity of the colour. -/
theorem discPoint_obj_operation (c : (colourFibre hG s).obj) :
    ((discPoint hG s).obj c).operation = actingColour.{u} s :=
  (exists_discChain hG s c).choose_spec.2

/-- Its maps are those of the given chains. -/
theorem colourChainInclusion_map_discPoint {c d : (colourFibre hG s).obj} (φ : c ⟶ d) :
    (colourChainInclusion χ hχ).map ((discPoint hG s).map φ) =
      eqToHom (colourChainInclusion_obj_discPoint hG s c) ≫ φ.1 ≫
        eqToHom (colourChainInclusion_obj_discPoint hG s d).symm :=
  (colourChainInclusion χ hχ).map_preimage _

/-- They keep the operation. -/
theorem discPoint_map_operation {c d : (colourFibre hG s).obj} (φ : c ⟶ d) :
    ((discPoint hG s).map φ).operation = eqToHom ((discPoint_obj_operation hG s c).trans
      (discPoint_obj_operation hG s d).symm) := by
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
  exact key (discPoint_obj_operation hG s c) (discPoint_obj_operation hG s d) _ _
    ((congrArg (fun f => ((HeckeChain.toBase χ hχ).map f).1)
      (colourChainInclusion_map_discPoint hG s φ)).trans
        (key' (colourChainInclusion_obj_discPoint hG s c)
          (colourChainInclusion_obj_discPoint hG s d) _ _
            (fiber_map_fst (HeckeChain.toBase χ hχ) φ)))

/-- The operation of the disc of a chain. -/
theorem discPoint_operation (c : (colourFibre hG s).obj) :
    ((discPoint hG s).obj c).point.chain.operation =
      LocalHecke.colourIdentity (FactorisationOperad.single.{u + 1} (heckeColour 0)) (0 : Fin 1) :=
  ((discPoint hG s).obj c).operation_eq.trans
    (congrArg ColourOperation.toFactorisation.obj (discPoint_obj_operation hG s c))

/-- The maps of the discs keep it. -/
theorem discPoint_map_point_operation {c d : (colourFibre hG s).obj} (φ : c ⟶ d) :
    ChainPoint.Hom.operation (RootedChainPoint.Hom.chain ((discPoint hG s).map φ).point) =
      eqToHom ((discPoint_operation hG s c).trans (discPoint_operation hG s d).symm) := by
  have key : ∀ {x y z w : FactorisationOperation.{u + 1}} (o : x ⟶ y) (e : x = z) (e' : y = w)
      (h : z = w), eqToHom e.symm ≫ o ≫ eqToHom e' = eqToHom h →
        o = eqToHom (e.trans (h.trans e'.symm)) := by
    intro x y z w o e e' h ho
    subst e e' h
    simpa using ho
  refine key _ ((discPoint hG s).obj c).operation_eq ((discPoint hG s).obj d).operation_eq
    (congrArg ColourOperation.toFactorisation.obj ((discPoint_obj_operation hG s c).trans
      (discPoint_obj_operation hG s d).symm)) (((discPoint hG s).map φ).operation_eq.trans ?_)
  rw [discPoint_map_operation, eqToHom_map]

/-- **The disc of a chain** over the identity of a colour. -/
def discChain : (colourFibre hG s).toBasedCategory ⥤ᵇ (discFibre hL).toBasedCategory where
  obj c := ⟨((discPoint hG s).obj c).point, discPoint_operation hG s c⟩
  map {c d} φ := ⟨((discPoint hG s).map φ).point,
    IsHomLift.of_fac' _ _ _ (discPoint_operation hG s c) (discPoint_operation hG s d)
      ((discPoint_map_point_operation hG s φ).trans (by
        rw [Category.id_comp]
        exact (eqToHom_trans _ _).symm))⟩
  map_id c := Subtype.ext (congrArg RootedColourChain.Hom.point ((discPoint hG s).map_id c))
  map_comp φ ψ := Subtype.ext
    (congrArg RootedColourChain.Hom.point ((discPoint hG s).map_comp φ ψ))
  w := by
    have key : ∀ {p q p' q' : HeckeChain χ hχ} (hp : p' = p) (hq : q' = q) (f : p ⟶ q),
        ((HeckeChain.toBase χ hχ).map (eqToHom hp ≫ f ≫ eqToHom hq.symm)).2 =
          eqToHom (by rw [hp]) ≫ ((HeckeChain.toBase χ hχ).map f).2 ≫ eqToHom (by rw [hq]) := by
      rintro _ _ _ _ rfl rfl f
      simp
    exact CategoryTheory.Functor.ext
      (fun c => congrArg (fun d => ((HeckeChain.toBase χ hχ).obj d).2)
        (colourChainInclusion_obj_discPoint hG s c))
      fun c d φ => (congrArg (fun f => ((HeckeChain.toBase χ hχ).map f).2)
        (colourChainInclusion_map_discPoint hG s φ)).trans
          (key (colourChainInclusion_obj_discPoint hG s c)
            (colourChainInclusion_obj_discPoint hG s d) φ.1)

variable [CharZero k]

variable (k H X) in
/-- The points over the identity of a colour, as points of its local Hecke space. -/
abbrev colourSpacePart : operationPoints (Hecke.localOperations k H X)
    (LocalHecke.colourIdentity (FactorisationOperad.single.{u + 1} (heckeColour 0)) (0 : Fin 1)) ⟶
      colourSpace k H X 0 :=
  pullback.lift (SSet.const (nerveEquiv.symm (colourPart.{u} 0))) (pullback.snd _ _)
    (((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))).trans
      ((SSet.comp_const _ _).symm.trans pullback.condition))

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

include hv₀ in
/-- A section on the local Hecke space of a colour is a sheaf on the chains on discs. -/
theorem exists_discSheaf : ∃ V : (Prestack.QCoh (discFibre hL).deRham : SSet.{u + 1}) _⦋0⦌,
    Prestack.sectionMap _ V = (localSpaceIso hL _).hom ≫ colourSpacePart k H X ≫ v₀ := by
  refine exists_sheaf_eq_map (localSpaceIso hL _).hom (fibreSpaceIso_hom_base _
    (existsUnique_factor_of_leftFibrations hL) _ _ _) ?_
      fun e => hv₀.2 _ (Subsingleton.elim (α := Fin 1) _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (colourSpacePart k H X ≫ ·) hv₀.1).trans
    ((comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)))
  · exact pullback.lift_snd_assoc _ _ _ _
  · refine (pullback.lift_fst_assoc _ _ _ _).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ (colourPart_toFinPtd 0))))

/-- **The sheaf of a colour on discs.** -/
def discSheaf : (Prestack.QCoh (discFibre hL).deRham : SSet.{u + 1}) _⦋0⦌ :=
  (exists_discSheaf hL hv₀).choose

/-- Its modules are the values of the section. -/
theorem sectionMap_discSheaf : Prestack.sectionMap _ (discSheaf hL hv₀) =
    (localSpaceIso hL _).hom ≫ colourSpacePart k H X ≫ v₀ :=
  (exists_discSheaf hL hv₀).choose_spec

omit [CharZero k] in
/-- The chain on the disc is the given chain. -/
theorem discPoint_comp :
    discPoint hG s ⋙ colourChainInclusion χ hχ = Functor.Fiber.fiberInclusion :=
  CategoryTheory.Functor.ext (colourChainInclusion_obj_discPoint hG s)
    fun _ _ φ => colourChainInclusion_map_discPoint hG s φ

omit [CharZero k] in
/-- Chains over colours are determined by those of Hecke actions. -/
theorem eq_of_comp_colourChainInclusion {n : ℕ}
    {F G : ComposableArrows (RootedColourChain.{u, u + 1} k H X) n}
    (h : F ⋙ colourChainInclusion χ hχ = G ⋙ colourChainInclusion χ hχ) : F = G := by
  refine CategoryTheory.Functor.ext (fun x => Sum.inl.inj (Collage.right.inj
    (CategoryTheory.Functor.congr_obj h x))) fun x y f =>
      (colourChainInclusion χ hχ).map_injective ?_
  refine (CategoryTheory.Functor.congr_hom h f).trans ?_
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl

/-- The chains of the points over the identity of a colour are those of their discs. -/
theorem keptColourChains_eq_discPoint {n : ℕ}
    (z : (Prestack.dgPoints (colourFibre hG s).deRham : SSet.{u + 1}) _⦋n⦌) :
    ((keptColourChains k H X).app _ (keptPointsOverColours.app _ ((toKeptLocal hG s).app _ z)) :
        ComposableArrows (RootedColourChain.{u, u + 1} k H X) _) =
      ((ClassicalPrestack.classicalPoints (colourFibre hG s)).app _ z :
        ComposableArrows (colourFibre hG s).obj _) ⋙ discPoint hG s :=
  eq_of_comp_colourChainInclusion ((keptColourChains_toKeptLocal hG z).trans
    (congrArg (((ClassicalPrestack.classicalPoints (colourFibre hG s)).app _ z :
        ComposableArrows (colourFibre hG s).obj _) ⋙ ·) (discPoint_comp hG s)).symm)

/-- The dg points of the local spaces under those over the identity of a colour. -/
theorem toLocalOperation_snd :
    toLocalOperation hG s ≫ pullback.snd _ _ = toKeptLocal hG s ≫ keptLocalPoints.point := by
  rw [toKeptLocal, Category.assoc]
  exact congrArg (toLocalOperation hG s ≫ ·) (pullback.lift_snd _ _ _).symm

/-- Their chains are the discs. -/
theorem toLocalOperation_chains : (toLocalOperation hG s ≫ pullback.snd _ _) ≫
    pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toChains k H X = ClassicalPrestack.classicalPoints (colourFibre hG s) ≫
        nerveMap (discPoint hG s ⋙ RootedColourChain.toPoint k H X) := by
  rw [toLocalOperation_snd]
  refine SSet.hom_ext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact (keptColourChains_toPoint ((toKeptLocal hG s).app _ z)).symm.trans
    (congrArg (· ⋙ RootedColourChain.toPoint k H X) (keptColourChains_eq_discPoint hG s z))

/-- The points of the discs of chains have the same chains. -/
theorem localSpaceIso_chains : (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
    (discChain hL hG s)) ≫ (localSpaceIso hL _).hom ≫ pullback.snd _ _) ≫
      pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toChains k H X = ClassicalPrestack.classicalPoints (colourFibre hG s) ≫
          nerveMap (discPoint hG s ⋙ RootedColourChain.toPoint k H X) := by
  have h := fibreSpaceIso_hom_chains (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) (LocalHecke.colourIdentity
      (FactorisationOperad.single.{u + 1} (heckeColour 0)) (0 : Fin 1))
  rw [Category.assoc, Category.assoc]
  refine (congrArg (_ ≫ ·) h).trans ?_
  exact ClassicalPrestack.dgPointsMap_classicalPoints (discChain hL hG s) =≫
    nerveMap (Functor.Fiber.fiberInclusion (p := RootedChainPoint.toBase k H X ⋙
      CategoryTheory.Prod.fst _ _) (S := LocalHecke.colourIdentity
        (FactorisationOperad.single.{u + 1} (heckeColour 0)) (0 : Fin 1)))

omit [CharZero k] in
/-- Maps to the dg points of the local spaces agree when their chains and their algebras do. -/
theorem dgPointsOver_hom_ext {T : SSet.{u + 1}}
    {a b : T ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
    (hc : a ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X =
      b ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X)
    (hR : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) : a = b :=
  SSet.hom_ext fun ⟨⟨_⟩⟩ => ConcreteCategory.hom_ext _ _ fun z => eq_of_chains_algebra
    (ConcreteCategory.congr_hom (NatTrans.congr_app hc _) z)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hR _) z)

/-- **The point of the disc of a chain** is that of the chain. -/
theorem dgPointsMap_discChain : Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
    (discChain hL hG s)) ≫ (localSpaceIso hL _).hom = toLocalOperation hG s := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    ((Category.assoc _ _ _).trans (dgPointsOver_hom_ext
      ((localSpaceIso_chains hL hG s).trans (toLocalOperation_chains hG s).symm) ?_))
  have h₁ := fibreSpaceIso_hom_base (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) (LocalHecke.colourIdentity
      (FactorisationOperad.single.{u + 1} (heckeColour 0)) (0 : Fin 1))
  have h₂ : (toLocalOperation hG s ≫ pullback.snd _ _) ≫
      pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k) =
        Prestack.dgPoints.algebra (colourFibre hG s).deRham := by
    rw [toLocalOperation_snd, toKeptLocal_point]
    exact (Category.assoc _ _ _).trans (toColourSpace_algebra hG)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans h₁)).trans
    (Eq.trans ?_ h₂.symm))
  exact Prestack.dgPointsMap_algebra _

/-- **The sheaf of a colour beside a module comes from discs.** -/
theorem colourSheaf_eq_pullback : colourSheaf hG hv₀ s = (Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (discChain hL hG s))).app _ (discSheaf hL hv₀) := by
  refine LanglandsTheory.HeckeAction.sheaf_ext ?_
  rw [LanglandsTheory.HeckeAction.sectionMap_underlyingPullback, sectionMap_discSheaf,
    sectionMap_colourSheaf_eq, ← Category.assoc, dgPointsMap_discChain, toColourSpace]
  exact Category.assoc _ _ _

end SatakeTheory.Tori

end
