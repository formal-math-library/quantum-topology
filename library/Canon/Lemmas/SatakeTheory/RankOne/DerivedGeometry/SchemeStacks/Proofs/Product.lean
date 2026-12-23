import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.InfinityCat.MonoLocal
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack.PairsLocality
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.QuotientFibre
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.MappingPrestack.Proofs.MappingStackOfEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.UnderlyingScheme.FibreProduct

/-!
# The stack of a product of schemes

The pairs of points of two schemes over a field are the points of their product, and derived
stacks do not distinguish them from the product of the stacks.  So the stack of a product of
schemes is the product of the stacks, and pullback of sheaves along the comparison is an
equivalence.

See more: Lurie, *Derived algebraic geometry*; Ben-Zvi, Francis and Nadler, *Integral transforms
and Drinfeld centers*, 2.3.

## Main results

* `DerivedGeometry.isPullback_schemePairs`: pairs of points are points of the product.
* `DerivedGeometry.isDerivedStack_prod`: a product of derived stacks is a derived stack.
* `DerivedGeometry.isEquivalence_schemeStackProductComparison`: the stack of a product.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

/-- The pairs of elements over the same object of two functors to sets are those of their
product. -/
theorem isPullback_nerveMap_pairs {C : Type (u + 1)} [Category.{u} C] {P G H : C ⥤ Type u}
    (α : P ⟶ G) (β : P ⟶ H)
    (h : ∀ c, Function.Bijective fun x : P.obj c => (α.app c x, β.app c x)) :
    IsPullback (nerveMap (CategoryOfElements.map α) :
        (nerve P.Elements : SSet.{u + 1}) ⟶ nerve G.Elements)
      (nerveMap (CategoryOfElements.map β)) (nerveMap (CategoryOfElements.π G))
      (nerveMap (CategoryOfElements.π H)) := by
  let K : C ⥤ Type u := (Functor.const C).obj PUnit
  let γ : G ⟶ K := { app := fun c => ↾fun _ => PUnit.unit }
  let δ : H ⟶ K := { app := fun c => ↾fun _ => PUnit.unit }
  have sq := InfinityCat.isPullback_nerveMap_elements (α := α) (β := β) (γ := γ) (δ := δ)
    fun c => (Types.isPullback_iff _ _ _ _).2 ⟨rfl,
      fun _ _ hst => (h c).1 (Prod.ext hst.1 hst.2),
      fun a b _ => (h c).2 (a, b) |>.imp fun _ hx => ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩⟩
  let s : C ⥤ K.Elements :=
    { obj := fun c => K.elementsMk c PUnit.unit
      map := fun f => CategoryOfElements.homMk (K.elementsMk _ PUnit.unit)
        (K.elementsMk _ PUnit.unit) f rfl }
  have : Mono (nerveMap (CategoryOfElements.π K) :
      (nerve K.Elements : SSet.{u + 1}) ⟶ nerve C) := by
    refine (SplitMono.mk (nerveMap s) ?_).mono
    change nerveMap (CategoryOfElements.π K ⋙ s) = nerveMap (𝟭 _)
    refine congrArg nerveMap (CategoryTheory.Functor.ext (fun x => Sigma.ext rfl (heq_of_eq rfl))
      fun x y f => CategoryOfElements.ext _ _ _ ?_)
    obtain ⟨_, ⟨⟩⟩ := x
    obtain ⟨_, ⟨⟩⟩ := y
    change f.1 = 𝟙 _ ≫ f.1 ≫ 𝟙 _
    simp
  have hγ : nerveMap (CategoryOfElements.map γ) ≫ nerveMap (CategoryOfElements.π K) =
      nerveMap (CategoryOfElements.π G) := rfl
  have hδ : nerveMap (CategoryOfElements.map δ) ≫ nerveMap (CategoryOfElements.π K) =
      nerveMap (CategoryOfElements.π H) := rfl
  rw [← hγ, ← hδ]
  exact IsPullback.mk ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq.w).trans
      (Category.assoc _ _ _))⟩
    ⟨PullbackCone.IsLimit.mk _ (fun c => sq.lift c.fst c.snd
        ((cancel_mono (nerveMap (CategoryOfElements.π K))).1
          ((Category.assoc _ _ _).trans (c.condition.trans (Category.assoc _ _ _).symm))))
      (fun c => sq.lift_fst _ _ _) (fun c => sq.lift_snd _ _ _)
      fun c m h₁ h₂ => sq.hom_ext (h₁.trans (sq.lift_fst _ _ _).symm)
        (h₂.trans (sq.lift_snd _ _ _).symm)⟩

variable {k : Type u} [Field k]

/-- **The pairs of points of two schemes over the base are the points of their product.** -/
theorem isPullback_schemePairs {A B W : Over (Spec (CommRingCat.of k))} (p : W ⟶ A) (q : W ⟶ B)
    (h : IsPullback p q (toUnit A) (toUnit B)) :
    let S := Scheme.schemePoints (CommRingCat.of k)
    IsPullback (ClassicalPrestack.pointsMap (ClassicalPrestack.ofFunctorMap (S.map q)))
      (ClassicalPrestack.pointsMap (ClassicalPrestack.ofFunctorMap (S.map p)))
      (ClassicalPrestack.ofFunctor (S.obj B)).pointsProjection
      (ClassicalPrestack.ofFunctor (S.obj A)).pointsProjection :=
  isPullback_nerveMap_pairs _ _ fun _ =>
    ⟨fun _ _ hst => h.hom_ext (congrArg Prod.snd hst) (congrArg Prod.fst hst),
      fun ab => ⟨h.lift ab.2 ab.1 (toUnit_unique _ _),
        Prod.ext (h.lift_snd _ _ _) (h.lift_fst _ _ _)⟩⟩

/-- **A product of derived stacks is a derived stack.** -/
theorem isDerivedStack_prod {Y Z : Over (animatedAlgebras k : SSet.{u + 1})}
    (hY : IsDerivedStack Y) (hZ : IsDerivedStack Z) :
    IsDerivedStack (Over.mk (pullback.snd Y.hom Z.hom ≫ Z.hom)) := by
  have hpt : IsDerivedStack (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))) := by
    have h : ∀ {T T' : Over (animatedAlgebras k)} (g : T ⟶ T'),
        SSet.IsLocalAlong g (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))) := fun {T T'} g => by
      have : Mono (Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1}))).hom :=
        inferInstanceAs (Mono (𝟙 (animatedAlgebras k : SSet.{u + 1})))
      exact SSet.isLocalAlong_of_mono g (MorphismProperty.rlp_of_isIso _ (𝟙 _))
        fun _ => ⟨Over.homMk T'.hom⟩
    exact ⟨MorphismProperty.rlp_of_isIso _ (𝟙 _), fun _ _ _ => h _, fun _ _ _ _ _ _ _ => h _⟩
  have h := isDerivedStack_pullback (W := Y) (S := Over.mk (𝟙 _))
    (Over.homMk Y.hom (Category.comp_id _)) hY.1 hY hpt Z.hom hZ.1
    (by
      change IsDerivedStack (Over.mk (Z.hom ≫ 𝟙 _))
      rwa [Category.comp_id])
  change IsDerivedStack (Over.mk (pullback.snd Y.hom Z.hom ≫ Z.hom ≫ 𝟙 _)) at h
  rwa [Category.comp_id] at h

variable [CharZero k] (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
  (η : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
  (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))

include hη in
/-- **The stack of a product of schemes is the product of their stacks.** -/
theorem isEquivalence_schemeStackProductComparison {A B W : Over (Spec (CommRingCat.of k))}
    (p : W ⟶ A) (q : W ⟶ B) (h : IsPullback p q (toUnit A) (toUnit B)) :
    InfinityCat.IsEquivalence
      (Prestack.Hom.points (Prestack.prod.lift (F.map p) (F.map q))) := by
  have := animatedAlgebras.quasicategory k
  let Z := (Prestack.prod (F.obj A) (F.obj B)).obj
  have hs : IsDerivedStack Z := isDerivedStack_prod (hη A).2.1 (hη B).2.1
  let c := Prestack.prod.lift (F.map p) (F.map q)
  have key : IsUniversalMapTo IsDerivedStack (η.app W ≫ c.hom) := by
    refine ⟨hs.1, hs, fun V hV hV' => ?_⟩
    refine (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj A))
      |>.isLocalAlong_pairs_of_isUniversalMapTo (isEquivalence_toAnimated k) (fun _ =>
        inferInstance)
      (isPullback_schemePairs p q h) (hη A) (hη B) hV
      (fun Y hY => isDerivedStack_mappingFibration_of_isEquivalence (isEquivalence_toAnimated k) hY
        hV')
      (η.app W ≫ c.hom) ?_ ?_
    · exact ((Category.assoc _ _ _).trans (congrArg ((η.app W).left ≫ ·)
        (pullback.lift_fst _ _ _))).trans (congrArg CommaMorphism.left (η.naturality p)).symm
    · exact ((Category.assoc _ _ _).trans (congrArg ((η.app W).left ≫ ·)
        (pullback.lift_snd _ _ _))).trans (congrArg CommaMorphism.left (η.naturality q)).symm
  obtain ⟨e, he, hec⟩ := (hη W).exists_isEquivalenceOver key
  have hce : AreNaturallyEquivalentOver Z.hom e.left c.hom.left :=
    (hη W).areNaturallyEquivalentOver hs.1 hs (f := e) (f' := c.hom) hec
  have := (hη W).1.innerFibration
  have := hs.1.innerFibration
  have : Quasicategory ((F ⋙ ObjectProperty.ι _).obj W).left :=
    quasicategory_of_innerFibration ((F ⋙ ObjectProperty.ι _).obj W).hom
  have := quasicategory_of_innerFibration Z.hom
  exact he.isEquivalence.of_areNaturallyEquivalent hce.areNaturallyEquivalent

include hη in
/-- Pullback of sheaves along the comparison is an equivalence. -/
theorem isEquivalence_underlyingPullback_schemeStackProduct
    [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
    {A B W : Over (Spec (CommRingCat.of k))}
    (p : W ⟶ A) (q : W ⟶ B) (h : IsPullback p q (toUnit A) (toUnit B)) :
    InfinityCat.IsEquivalence
      (Prestack.underlyingPullback (Prestack.prod.lift (F.map p) (F.map q))) :=
  Prestack.isEquivalence_underlyingPullback_of_isEquivalence _
    (isEquivalence_schemeStackProductComparison F η hη p q h)

end SatakeTheory.RankOne.DerivedGeometry

end
