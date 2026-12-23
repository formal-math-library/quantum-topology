import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.CellValues
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.CoreComparison
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.Proofs.FullyFaithfulCores
import Canon.Lemmas.InfinityCat.SegalRow.Proofs.SegalEmbedding
import Canon.Lemmas.InfinityCat.Stable.LeftExactLiftEquivalence
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedNerve
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.StrictCore
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.StrictCategories
import Canon.Lemmas.Supplements.PresentableMorita.StrictOpposites

/-!
# Rigid braided categories among the diagrams of infinity-categories

A rigid braided category is a diagram of infinity-categories indexed by two simplices.  The rigid
braided categories and their equivalences are a union of path components of the space of these
diagrams: as complete Segal spaces the infinity-categories are diagrams of spaces, and there the
rigid braided categories are a class of diagrams that is closed under equivalence.

## Main results

* `Supplements.EquivalenceCategory.exists_core_strictFamily`: classes of diagrams of spaces.
* `Supplements.RigidBraided.isComponentEquivalence_of_categories`
* `Supplements.RigidBraided.isComponentEquivalence_of_oppositeCategories`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat InfinityCat
open CartesianMonoidalCategory (lift)
open CobordismLurie DiagramRectification

noncomputable section

namespace Supplements

/-! ### Families of diagrams and maps to the core -/

section Families

variable {X K L B B' : SSet.{u}}

/-- A weak equivalence is an equivalence onto all path components. -/
theorem isComponentEquivalence_of_isWeakEquivalence {f : X ⟶ B} (hf : IsWeakEquivalence f) :
    IsComponentEquivalence f :=
  isComponentEquivalence_iff_toMetComponents.2 hf.toMetComponents

/-- A map to the core that is naturally equivalent to an equivalence onto path components is one. -/
theorem IsComponentEquivalence.of_core [SSet.Quasicategory B] {f g : X ⟶ (core B : SSet.{u})}
    (hg : IsComponentEquivalence g)
    (h : AreNaturallyEquivalent (f ≫ (core B).ι) (g ≫ (core B).ι)) : IsComponentEquivalence f := by
  obtain ⟨η, h₀, h₁, hη⟩ := h
  have hη' := range_le_core_of_isInvertibleTransformation hη (by
    rw [h₀]
    rintro d _ ⟨x, rfl⟩
    exact (f.app d x).2)
  exact isComponentEquivalence_iff_toMetComponents.2 (isWeakEquivalence_toMetComponents_of_mk_eq
    (HomotopyClass.mk_eq_of_homotopy (homotopyMk (SSet.Subcomplex.lift η hη')
      ((cancel_mono (core B).ι).1 h₀) ((cancel_mono (core B).ι).1 h₁)))
    (isComponentEquivalence_iff_toMetComponents.1 hg))

/-- The same for naturally equivalent families of diagrams. -/
theorem IsComponentEquivalence.of_coreFamily [SSet.Quasicategory B]
    {f g : X ⟶ (core ((ihom K).obj B) : SSet.{u})} (hg : IsComponentEquivalence g)
    (h : AreNaturallyEquivalent (f ▷ _ ≫ coreFamily) (g ▷ _ ≫ coreFamily)) :
    IsComponentEquivalence f := by
  rw [whiskerRight_comp_coreFamily, whiskerRight_comp_coreFamily] at h
  have h' := (h.comp_left (β_ _ _).inv).curry_congr
  rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, MonoidalClosed.curry_uncurry,
    MonoidalClosed.curry_uncurry] at h'
  exact hg.of_core h'

/-- The family of diagrams composed with a map. -/
theorem whiskerRight_coreMap_ihom_comp_coreFamily (f : X ⟶ (core ((ihom K).obj B) : SSet.{u}))
    (F : B ⟶ B') :
    (f ≫ coreMap ((ihom K).map F)) ▷ _ ≫ coreFamily = (f ▷ _ ≫ coreFamily) ≫ F := by
  rw [whiskerRight_comp_coreFamily, whiskerRight_comp_coreFamily, Category.assoc, coreMap_ι,
    ← Category.assoc, MonoidalClosed.uncurry_natural_right, Category.assoc]

/-- The family of restrictions of diagrams. -/
theorem whiskerRight_coreMap_pre_comp_coreFamily (f : X ⟶ (core ((ihom K).obj B) : SSet.{u}))
    (i : L ⟶ K) :
    (f ≫ coreMap ((MonoidalClosed.pre i).app B)) ▷ _ ≫ coreFamily =
      X ◁ i ≫ f ▷ _ ≫ coreFamily := by
  rw [whiskerRight_comp_coreFamily, whiskerRight_comp_coreFamily, Category.assoc, coreMap_ι,
    ← Category.assoc, MonoidalClosed.uncurry_pre_app]
  exact (BraidedCategory.braiding_naturality_right_assoc X i _).symm

/-- The family of diagrams on a product that belongs to a family of diagrams of diagrams. -/
theorem whiskerRight_coreMap_uncurry_comp_coreFamily
    (f : X ⟶ (core ((ihom K).obj ((ihom L).obj B)) : SSet.{u})) :
    (f ≫ coreMap (uncurryFunctors K L B)) ▷ _ ≫ coreFamily =
      (α_ X K L).inv ≫ (f ▷ _ ≫ coreFamily) ▷ L ≫ (β_ _ _).hom ≫ MonoidalClosed.uncurry (𝟙 _) := by
  rw [whiskerRight_comp_coreFamily, whiskerRight_comp_coreFamily, Category.assoc, coreMap_ι,
    ← Category.assoc, uncurry_comp_uncurryFunctors,
    BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
    Category.comp_id, MonoidalClosed.uncurry_natural_left]
  rfl

end Families

/-! ### Classes of diagrams of spaces -/

namespace EquivalenceCategory

variable {n : ℕ} {P : ObjectProperty (NUpleSimplicialSpace.{0} n)}
  (hK : ∀ Y, P Y → ∀ I, SSet.KanComplex (Y.obj I))

/-- The diagrams of Kan complexes in a class. -/
abbrev kanClass (P : ObjectProperty (NUpleSimplicialSpace.{0} n)) : ObjectProperty
    (WideSubcategory (objectwiseHomotopyEquivalences (I := (Fin n → SimplexCategory)ᵒᵖ))) :=
  fun F => P (F.obj ⋙ ObjectProperty.ι _)

/-- The members of a class as diagrams of Kan complexes. -/
def toKanClass : EquivalenceCategory P ⥤ (kanClass P).FullSubcategory where
  obj A := ⟨⟨ObjectProperty.lift _ A.diagram (hK _ A.property)⟩, A.property⟩
  map f := ObjectProperty.homMk
    ⟨{ app := fun I => ObjectProperty.homMk (f.1.app I)
       naturality := fun _ _ g => ObjectProperty.hom_ext _ (f.1.naturality g) },
      (objectwiseHomotopyEquivalences_iff _).2 f.2⟩

/-- The diagrams of Kan complexes in a class as its members. -/
def ofKanClass : (kanClass P).FullSubcategory ⥤ EquivalenceCategory P where
  obj F := ⟨F.obj.obj ⋙ ObjectProperty.ι _, F.property⟩
  map f := ⟨Functor.whiskerRight f.hom.1 _, (objectwiseHomotopyEquivalences_iff _).1 f.hom.2⟩

/-- **A class of diagrams of Kan complexes that is closed under equivalence** is, with the
equivalences, a union of path components of the space of diagrams of spaces. -/
theorem exists_core_strictFamily
    (hP : ∀ {Y Z : NUpleSimplicialSpace.{0} n} (f : Y ⟶ Z), (∀ I, SSet.KanComplex (Y.obj I)) →
      (∀ I, SSet.KanComplex (Z.obj I)) → (∀ I, IsWeakEquivalence (f.app I)) → (P Y ↔ P Z)) :
    ∃ r : nerve (EquivalenceCategory P) ⟶
        (core ((ihom (NDelta.{1} n)).obj (SimplicialNerve Kan.{0})) : SSet.{1}),
      r ▷ _ ≫ coreFamily = strictFamily (forget P) (fun A => hK _ A.property) ∧
        IsComponentEquivalence r := by
  obtain ⟨w, hF, hw⟩ := exists_core_kanDiagrams n
  have : IsIso (nerveMap (toKanClass hK)) := ⟨nerveMap ofKanClass, rfl, rfl⟩
  have hi : IsPathComponentInclusion (nerveMap (kanClass P).ι) :=
    isPathComponentInclusion_nerveMap_ι fun {F G} f => hP (Functor.whiskerRight f.1 _)
      (fun I => (F.obj.obj I).property) (fun I => (G.obj.obj I).property)
      ((objectwiseHomotopyEquivalences_iff _).1 f.2)
  refine ⟨nerveMap (toKanClass hK) ≫ nerveMap (kanClass P).ι ≫ w, ?_, ?_⟩
  · rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hF]
    rfl
  · have hw' := (isComponentEquivalence_of_isWeakEquivalence hw).comp_iff.2
      ⟨_, 𝟙 _, _, Category.id_comp _, isWeakEquivalence_id _, hi⟩
    exact hw'.comp_iff.2
      (isComponentEquivalence_of_isWeakEquivalence (isWeakEquivalence_of_isIso _))

end EquivalenceCategory

/-! ### The last direction -/

/-- A simplex behind a multi-index of length 2. -/
def joinLast : (DeltaN.{u} 2)ᵒᵖ × (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 3)ᵒᵖ where
  obj x := op (.of (appendEntry.obj (x.2.unop.shape 0, x.1.unop.shape)))
  map {x y} f := Quiver.Hom.op (X := DeltaN.of (appendEntry.obj (y.2.unop.shape 0, y.1.unop.shape)))
    (Y := DeltaN.of (appendEntry.obj (x.2.unop.shape 0, x.1.unop.shape)))
    (appendEntry.map (X := (y.2.unop.shape 0, y.1.unop.shape))
      (Y := (x.2.unop.shape 0, x.1.unop.shape)) (f.2.unop 0, f.1.unop))
  map_id x := congrArg Quiver.Hom.op (appendEntry.map_id (x.2.unop.shape 0, x.1.unop.shape))
  map_comp {x y z} f g := congrArg Quiver.Hom.op (appendEntry.map_comp
    (X := (z.2.unop.shape 0, z.1.unop.shape)) (Y := (y.2.unop.shape 0, y.1.unop.shape))
    (Z := (x.2.unop.shape 0, x.1.unop.shape)) (g.2.unop 0, g.1.unop) (f.2.unop 0, f.1.unop))

/-- Every multi-index of length 3 is of this form, up to isomorphism. -/
instance isEquivalence_joinLast : joinLast.{u}.IsEquivalence where
  faithful := ⟨fun {x y f g} h => by
    have h' := congrArg Quiver.Hom.unop h
    refine Prod.ext (Quiver.Hom.unop_inj (funext fun i => ?_))
      (Quiver.Hom.unop_inj (funext fun i => ?_))
    · fin_cases i
      · exact congrFun h' 0
      · exact congrFun h' 1
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact congrFun h' 2⟩
  full := ⟨fun {x y} f => ⟨(Quiver.Hom.op (X := y.1.unop) (Y := x.1.unop)
      (Fin.cons (α := fun i => y.1.unop.shape i ⟶ x.1.unop.shape i) (f.unop 0)
        (Fin.cons (f.unop 1) fun i => i.elim0)),
    Quiver.Hom.op (X := y.2.unop) (Y := x.2.unop)
      (Fin.cons (α := fun i => y.2.unop.shape i ⟶ x.2.unop.shape i) (f.unop 2)
        fun i => i.elim0)),
    Quiver.Hom.unop_inj (funext fun i => by fin_cases i <;> rfl)⟩⟩
  essSurj := ⟨fun z => ⟨(op (.of ((initFunctor 2).obj z.unop.shape)),
      op (.of fun _ => z.unop.shape 2)),
    ⟨Iso.op (X := z.unop) (Y := DeltaN.of (appendEntry.obj _))
      { hom := (relabelLast.hom.app z.unop.shape :)
        inv := (relabelLast.inv.app z.unop.shape :)
        hom_inv_id := relabelLast.hom_inv_id_app z.unop.shape
        inv_hom_id := relabelLast.inv_hom_id_app z.unop.shape }⟩⟩⟩

/-- The pairs of chains are the chains of pairs. -/
instance isIso_nerveProd (A B : Type u) [Category.{0} A] [Category.{0} B] : IsIso (nerveProd A B) :=
  ⟨lift (nerveMap (CategoryTheory.Prod.fst _ _)) (nerveMap (CategoryTheory.Prod.snd _ _)),
    rfl, rfl⟩

/-- The multi-indices of length 3 from pairs. -/
def joinIndices : NDelta.{u} 2 ⊗ NDelta.{u} 1 ⟶ NDelta.{u} 3 :=
  nerveProd _ _ ≫ nerveMap joinLast

/-- The multi-indices of length 3 are equivalent to the pairs. -/
theorem isEquivalence_joinIndices : InfinityCat.IsEquivalence joinIndices.{u} :=
  have : SSet.Quasicategory (nerve (DeltaN.{u} 2)ᵒᵖ ⊗ nerve (DeltaN.{u} 1)ᵒᵖ : SSet.{u}) :=
    quasicategory_tensorObj _ _
  (isEquivalence_of_isIso (nerveProd (DeltaN.{u} 2)ᵒᵖ (DeltaN.{u} 1)ᵒᵖ)).comp
    (CoherentNerve.isEquivalence_nerveMap joinLast.asEquivalence)

/-! ### Rigid braided categories -/

namespace RigidBraided

/-- The infinity-categories of which the rigid braided categories consist, as complete Segal
spaces. -/
def segalSpaces : RigidBraided × (DeltaN.{1} 2)ᵒᵖ ⥤ InftyNCat.{0} 1 :=
  ObjectProperty.lift _ ((𝟭 _).prod (Functor.op { obj := DeltaN.shape, map := fun f => f }) ⋙
    lastRows (EquivalenceCategory.forget _) ⋙ NUpleSimplicialSpace.ofSimplicial) fun x =>
      (NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff _).2
        (isCompleteSegalSpace_lastRows (x.1, op x.2.unop.shape))

/-- The family of these complete Segal spaces. -/
def segalFamily : nerve RigidBraided ⊗ NDelta.{1} 2 ⟶ nerve (InftyNCat.{0} 1) :=
  nerveProd _ _ ≫ nerveMap segalSpaces

/-- The strict diagrams of infinity-categories are those of the complete Segal spaces. -/
theorem smallCategories_categories : smallCategories categories =
    segalFamily ≫ nerveMap segalRow ≫ CoherentNerve.ofNerve CatObj.{0} := by
  unfold smallCategories categories lastCategories
  rw [Functor.uncurry_obj_curry_obj]
  rfl

/-- The spaces of the complete Segal spaces are those of the rigid braided categories. -/
theorem segalSpaces_strictFamily :
    (α_ _ _ _).inv ≫ segalFamily ▷ _ ≫
        strictFamily (ObjectProperty.ι (IsCompleteNFoldSegal.{0} (n := 1)))
          (fun X I => X.property.2.1 I.unop) =
      _ ◁ joinIndices ≫ strictFamily (EquivalenceCategory.forget _) RigidBraided.kanComplex := by
  refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    (Eq.trans (congrArg (· ≫ CoherentNerve.ofNerve Kan.{0}) ?_) (Category.assoc _ _ _)))
  ext d ⟨x, y, z⟩
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i k f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  let x' : ComposableArrows RigidBraided _ := x
  let y' : ComposableArrows (DeltaN.{1} 2)ᵒᵖ _ := y
  let z' : ComposableArrows (DeltaN.{1} 1)ᵒᵖ _ := z
  refine ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans
    (congrArg ((x'.map f).1.app _ ≫ ·) ?_))
  refine ((x'.obj k).diagram.map_comp _ _).symm.trans (congrArg (x'.obj k).diagram.map
    (Quiver.Hom.unop_inj ?_))
  refine (appendEntry.map_comp _ _).symm.trans (congrArg appendEntry.map ?_)
  exact Prod.ext (Category.comp_id _) (Category.id_comp _)

/-- **The rigid braided categories are a union of path components of the diagrams of
infinity-categories**, with their equivalences. -/
theorem isComponentEquivalence_of_categories
    {w : nerve RigidBraided ⟶ (core ((ihom (NDelta.{1} 2)).obj CatInfty.{0}) : SSet.{1})}
    (hw : AreNaturallyEquivalent (w ▷ _ ≫ coreFamily) (smallCategories RigidBraided.categories)) :
    IsComponentEquivalence w := by
  let B : SSet.{1} := SimplicialNerve Kan.{0}
  have : SSet.Quasicategory B := SSet.quasicategory_infinityCategoryOfSpaces
  have : SSet.Quasicategory CatInfty.{0} := Straightening.quasicategory_catInfty
  obtain ⟨G, hG, hGF⟩ := exists_isFullyFaithful_simplicialSpaces
  obtain ⟨r, hr, hr'⟩ := EquivalenceCategory.exists_core_strictFamily
    (P := fun Y : NUpleSimplicialSpace.{0} 3 => IsKMonoidal 2 0 Y ∧ HasAdjoints Y)
    (fun Y hY => RigidBraided.kanComplex ⟨Y, hY⟩) isKMonoidal_and_hasAdjoints_iff
  have hj : IsWeakEquivalence (coreMap ((MonoidalClosed.pre joinIndices.{1}).app B)) :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_coreMap_of_isEquivalence
      (CatTransfer.isEquivalence_pre isEquivalence_joinIndices B))
  have hu : IsWeakEquivalence (coreMap (uncurryFunctors (NDelta.{1} 2) (NDelta.{1} 1) B)) :=
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_coreMap_of_isEquivalence
      (isEquivalence_of_isIso (curryFunctorsIso _ _ B).inv))
  refine (isComponentEquivalence_coreMap_ihom hG.toQuasicategory _).1.comp_iff.1
    ((isComponentEquivalence_of_isWeakEquivalence hu).comp_iff.1 (.of_coreFamily
      ((isComponentEquivalence_of_isWeakEquivalence hj).comp_iff.2 hr') ?_))
  rw [whiskerRight_coreMap_uncurry_comp_coreFamily, whiskerRight_coreMap_ihom_comp_coreFamily,
    whiskerRight_coreMap_pre_comp_coreFamily, hr]
  refine (congrArg (AreNaturallyEquivalent _) segalSpaces_strictFamily).mp ?_
  refine AreNaturallyEquivalent.comp_left (.trans (((hw.comp_right G).whiskerRight _).comp_right _)
    ?_) _
  have e : smallCategories categories ≫ G =
      segalFamily ≫ nerveMap segalRow ≫ CoherentNerve.ofNerve CatObj ≫ G :=
    congrArg (· ≫ G) smallCategories_categories
  rw [e, comp_whiskerRight_assoc]
  exact hGF.comp_left _

/-- **The opposite rigid braided categories** are a union of path components of the diagrams of
infinity-categories, too. -/
theorem isComponentEquivalence_of_oppositeCategories
    {w : nerve RigidBraided ⟶ (core ((ihom (NDelta.{1} 2)).obj CatInfty.{0}) : SSet.{1})}
    (hw : AreNaturallyEquivalent (w ▷ _ ≫ coreFamily) (smallCategories (RigidBraided.categories ⋙
      (Functor.whiskeringRight _ _ _).obj CatObj.strictOpposite))) :
    IsComponentEquivalence w := by
  have : SSet.Quasicategory CatInfty.{0} := Straightening.quasicategory_catInfty
  obtain ⟨T, hT⟩ := exists_isOpposite.{0}
  obtain ⟨h₁, h₂, S, hS, hS'⟩ := hT.isEquivalence
  have h : AreNaturallyEquivalent (smallCategories RigidBraided.categories ≫ T)
      (smallCategories (RigidBraided.categories ⋙
        (Functor.whiskeringRight _ _ _).obj CatObj.strictOpposite)) :=
    hT.areNaturallyEquivalent_ofNerve.comp_left (nerveProd _ _ ≫ nerveMap ((𝟭 _).prod
      (Functor.op { obj := DeltaN.shape, map := fun f => f }) ⋙
        Functor.uncurry.obj RigidBraided.categories))
  have hSe : InfinityCat.IsEquivalence S := ⟨h₂, h₁, T, hS'.symm, hS.symm⟩
  have hc := isComponentEquivalence_coreMap_ihom hSe.isFullyFaithful_mapSpace.toQuasicategory
  refine (hc _).1.comp_iff.1 (isComponentEquivalence_of_categories ?_)
  rw [whiskerRight_coreMap_ihom_comp_coreFamily]
  have h' := hS.symm.comp_left (smallCategories RigidBraided.categories)
  rw [Category.comp_id, ← Category.assoc] at h'
  exact ((hw.trans h.symm).comp_right S).trans h'

end RigidBraided

end Supplements

end
