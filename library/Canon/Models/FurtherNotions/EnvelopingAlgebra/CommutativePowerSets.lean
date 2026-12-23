import Canon.Lemmas.InfinityCat.ModuleCategory.OrderedStrictAction
import Canon.Lemmas.InfinityCat.ModuleCategory.StrictModule
import Canon.Lemmas.InfinityCat.ModuleCategory.Values
import Canon.Lemmas.InfinityCat.OrderedMonoidModule
import Canon.Lemmas.InfinityCat.RelationContraction
import Canon.Models.FurtherNotions.EckmannHilton.CommMonoid
import Canon.Models.FurtherNotions.InfinityCat.PowerSets.Module

/-!
# The subsets of a commutative monoid as an algebra

A commutative monoid `M` is an algebra among the sets with the cartesian product.  Taking subsets,
it gives the symmetric monoidal category of the subsets of `M`, with the functor from the subsets of
the point that sends the point to the unit of `M`.

## Main results

* `FurtherNotions.CommutativePowerSets.isAssociatedMap_imageFunctor`: homomorphisms send subsets to
  their images.
* `FurtherNotions.CommutativePowerSets.not_isAssociatedMap_id`: a map out of the trivial algebra is not
  the identity on the subsets of a nontrivial monoid.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat FurtherNotions.AssociatedMap
open scoped Pointwise

noncomputable section

namespace FurtherNotions.CommutativePowerSets

section Strict

variable {F F' : FinPtd.{1} ⥤ PresentableFamily.subcategory.{0, 0}.Obj} (θ : F ⟶ F')

/-- The products of the families of a natural transformation, with the last coordinate for its
source and its target. -/
def products : FinPtd.{0} × Fin 2 ⥤ CatObj.{0} :=
  Functor.prod' (CategoryTheory.Prod.snd _ _)
      (CategoryTheory.Prod.fst _ _ ⋙ FinPtd.changeUniverse.{1, 0}) ⋙
    transformationFunctor θ ⋙
      CoherentNerve.underlying PresentableFamily.subcategory.{0, 0}.inclusion ⋙
        CoherentNerve.underlying CatFamily.product

/-- The map from the source to the target. -/
theorem products_map_raise (i : FinPtd.{0}) :
    (products θ).map (FurtherNotions.AssociatedMap.raise i) = (CoherentNerve.underlying
      CatFamily.product).map ((CoherentNerve.underlying
        PresentableFamily.subcategory.{0, 0}.inclusion).map
          (θ.app (FinPtd.changeUniverse.{1, 0}.obj i))) := by
  refine congrArg (fun φ => (CoherentNerve.underlying CatFamily.product).map
    ((CoherentNerve.underlying PresentableFamily.subcategory.{0, 0}.inclusion).map φ)) ?_
  exact (congrArg (θ.app _ ≫ ·) (F'.map_id _)).trans (Category.comp_id _)

/-- **The diagram of a strict map of algebras** is the strict diagram of the products. -/
theorem diagram_eq_strictDiagram :
    (LeftStraighten.Family.uliftTensorIso NFin.{0} ⦋1⦌).inv ≫ NFin.ofULift ▷ Δ[1] ≫
      (nerveHomotopy θ ≫ CoherentNerve.ofNerve _) ≫ PrLTensor.inclusion ≫ CatInftyTimes.product =
      SSet.uliftFunctor.{1, 0}.map (KanExtension.timesJoin FinPtd.{0} 1) ≫
        strictDiagram (products θ) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (congrArg (CatInftyTimes.product.app d)
    (CoherentNerve.ofOrderFunctor_comp_enriched _ _)).trans ?_
  refine (CoherentNerve.ofOrderFunctor_comp_enriched _ _).trans ?_
  rfl

end Strict

/-- Products of larger subsets are larger. -/
instance (N : Type) [CommMonoid N] : MulLeftMono (Set N) :=
  ⟨fun _ _ _ h => Set.mul_subset_mul_left h⟩

/-- The product of a family of subsets, as an image. -/
theorem image_commMonoidFunctor (N : Type) [CommMonoid N] {a b : FinPtd.{1}} (f : a ⟶ b)
    (j : Fin b.card) (s : Fin a.card → Set N) :
    PowerSets.image ((TypeProd.commMonoidFunctor N).map f) j (fun i => s i.1) =
      ∏ i with f i = some j, s i := by
  let f' : Fin a.card → Option (Fin b.card) := f
  have key (x : ∀ i, f' i = some j → N) : TypeProd.fibreProd N f' j x =
      ∏ i with f' i = some j, if h : f' i = some j then x i h else 1 :=
    (Finset.prod_filter_of_ne (p := fun i => f' i = some j) fun i _ hi => by
      by_contra h
      exact hi (dif_neg h)).symm
  refine Set.ext fun (m : N) => Iff.trans ?_ (Set.mem_finsetProd _ _ m).symm
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => if h : f' i = some j then x i h else 1, fun {i} hi => ?_, (key x).symm⟩
    have h := (Finset.mem_filter.1 hi).2
    exact (congrArg (· ∈ s i) (dif_pos h)).mpr (hx i h)
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun i _ => g i, fun i hi => hg (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
      (key fun i _ => g i).trans
        (Finset.prod_congr rfl fun i hi => dif_pos (Finset.mem_filter.1 hi).2)⟩

section Homomorphism

variable {L M : Type} [CommMonoid L] [CommMonoid M] (φ : L →* M)

/-- A homomorphism of commutative monoids, as a map of algebras among the sets. -/
def homTrans : TypeProd.commMonoidFunctor L ⟶ TypeProd.commMonoidFunctor M where
  app a := ⟨𝟙 a, fun j x => φ (x j rfl)⟩
  naturality {a b} f := TypeProd.hom_ext ((Category.comp_id f).trans (Category.id_comp f).symm)
    fun j x => by
      let f' : Fin a.card → Option (Fin b.card) := f
      let x' : ∀ i, f' i = some j → L := fun i hi => x i (by
        change (f' i).bind some = some j
        rw [hi]
        rfl)
      change φ (TypeProd.fibreProd L f' j x') = TypeProd.fibreProd M f' j fun i hi => φ (x' i hi)
      refine (map_prod φ _ _).trans (Finset.prod_congr rfl fun i _ => ?_)
      split_ifs
      · rfl
      · exact map_one φ

/-- The subsets of the members of the algebras. -/
abbrev subsets : TypeProd.commMonoidFunctor L ⋙ PowerSets.functor ⟶
    TypeProd.commMonoidFunctor M ⋙ PowerSets.functor :=
  Functor.whiskerRight (homTrans φ) PowerSets.functor

/-- The families of subsets of the source. -/
def sourceIso (i : FinPtd.{0}) : ((level (products (subsets φ)) 0).obj i).carrier ≅
    nerve (OrderedElements.Fibre (OrderedMonoidModule.monoidFunctor (Set L)) i) :=
  piNerveIso (Q := fun _ : Fin i.card => Set L)
    { toFun := fun s => ⟨s⟩
      invFun := fun y => y.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun h => ⟨h⟩) fun h => h.down

/-- The families of subsets of the target. -/
def targetIso (i : FinPtd.{0}) : ((level (products (subsets φ)) 1).obj i).carrier ≅
    nerve (OrderedElements.Fibre (OrderedMonoidModule.monoidFunctor (Set M)) i) :=
  piNerveIso (Q := fun _ : Fin i.card => Set M)
    { toFun := fun s => ⟨s⟩
      invFun := fun y => y.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun h => ⟨h⟩) fun h => h.down

/-- The symmetric monoidal functor that sends a subset to its image. -/
def imageFunctor : OrderedElements (OrderedMonoidModule.monoidFunctor (Set L)) ⥤
    OrderedElements (OrderedMonoidModule.monoidFunctor (Set M)) :=
  OrderedElements.lift _ (OrderedElements.π _) (fun x i => φ '' x.val i)
    fun {x y} f (j : Fin y.base.card) => by
      let f' : Fin x.base.card → Option (Fin y.base.card) := f.1
      exact le_of_eq_of_le (Set.image_finsetProd φ
        (Finset.univ.filter fun i => f' i = some j) x.val).symm (Set.image_mono (f.2 j))

/-- The multiplication of the subsets of the source. -/
def sourceStrict : StrictAction (level (products (subsets φ)) 0)
    (nerveMap (imageFunctor φ) ≫ OrderedMonoidModule.proj (Set M)) :=
  OrderedElements.strictAction (sourceIso φ) fun f x =>
    funext fun j => image_commMonoidFunctor L (FinPtd.changeUniverse.{1, 0}.map f) j
      fun i => PowerSets.elements (x i)

/-- The multiplication of the subsets of the target. -/
def targetStrict : StrictAction (level (products (subsets φ)) 1)
    (OrderedMonoidModule.proj (Set M)) :=
  OrderedElements.strictAction (targetIso φ) fun f x =>
    funext fun j => image_commMonoidFunctor M (FinPtd.changeUniverse.{1, 0}.map f) j
      fun i => PowerSets.elements (x i)

/-- The homomorphism on a family of subsets. -/
theorem image_homTrans {a : FinPtd.{1}} (j : Fin a.card) (s : Fin a.card → Set L) :
    PowerSets.image ((homTrans φ).app a) j (fun i => s i.1) = φ '' s j := by
  refine Set.ext fun (m : M) => ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x j rfl, hx j rfl, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun _ _ => x, fun i hi => by
      obtain rfl : i = j := Option.some.inj hi
      exact hx, rfl⟩

/-- The subsets of the target that come from subsets of the source. -/
theorem elements_raise (i : FinPtd.{0}) (x : ((products (subsets φ)).obj (i, 0)).carrier _⦋0⦌)
    (j : Fin i.card) :
    PowerSets.elements ((show ((products (subsets φ)).obj (i, 0)).carrier ⟶
        ((products (subsets φ)).obj (i, 1)).carrier from
      (products (subsets φ)).map (raise i)).app (op ⦋0⦌) x j) = φ '' PowerSets.elements (x j) :=
  (congrArg (fun φ' : (products (subsets φ)).obj (i, 0) ⟶ (products (subsets φ)).obj (i, 1) =>
    PowerSets.elements ((show ((products (subsets φ)).obj (i, 0)).carrier ⟶
      ((products (subsets φ)).obj (i, 1)).carrier from φ').app (op ⦋0⦌) x j))
    (products_map_raise (subsets φ) i)).trans
      (image_homTrans φ (a := FinPtd.changeUniverse.{1, 0}.obj i) j
        fun j => PowerSets.elements (x j))

/-- The homomorphism commutes with the multiplications. -/
theorem raise_act (i : FinPtd.{0}) :
    (show ((products (subsets φ)).obj (i, 0)).carrier ⟶
        ((products (subsets φ)).obj (i, 1)).carrier from
      (products (subsets φ)).map (raise i)) ▷ nerve (Under i) ≫ (targetStrict φ).act i =
      (sourceStrict φ).act i ≫ nerveMap (imageFunctor φ) := by
  refine OrderedElements.nerve_hom_ext _ ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((targetStrict φ).act_proj i)).trans ((whiskerRight_snd_assoc _ _ _).trans
      (((sourceStrict φ).act_proj i).symm.trans (Category.assoc _ _ _).symm)))) fun ⟨x, v⟩ => ?_
  refine (OrderedElements.act_app_vertex (targetIso φ) i _ v).trans
    (Eq.trans ?_ (congrArg ((nerveMap (imageFunctor φ)).app (op ⦋0⦌))
      (OrderedElements.act_app_vertex (sourceIso φ) i x v)).symm)
  refine Eq.trans ?_ (nerveMap_app_mk₀ _ _).symm
  refine congrArg nerveEquiv.symm (congrArg (OrderedElements.mk _)
    (funext fun (j : Fin (nerveEquiv v).right.card) => ?_))
  let f' : Fin i.card → Option (Fin (nerveEquiv v).right.card) := (nerveEquiv v).hom
  refine Eq.trans ?_ (Set.image_finsetProd φ
    (Finset.univ.filter fun i => f' i = some j) fun j => PowerSets.elements (x j)).symm
  refine Eq.trans (b := ∏ l with f' l = some j, PowerSets.elements
    ((show ((products (subsets φ)).obj (i, 0)).carrier ⟶
        ((products (subsets φ)).obj (i, 1)).carrier from
      (products (subsets φ)).map (raise i)).app (op ⦋0⦌) x l)) rfl ?_
  exact Finset.prod_congr rfl fun l _ => elements_raise φ i x l

/-- The functor preserves coCartesian edges. -/
theorem isCoCartesianEdge_imageFunctor
    (e : (nerve (OrderedElements (OrderedMonoidModule.monoidFunctor (Set L)))) _⦋1⦌)
    (he : IsCoCartesianEdge (nerveMap (imageFunctor φ) ≫ OrderedMonoidModule.proj (Set M)) e) :
    IsCoCartesianEdge (OrderedMonoidModule.proj (Set M))
      ((nerveMap (imageFunctor φ)).app _ e) := by
  obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h := (OrderedElements.isCoCartesianEdge_iff _ g).1 he
  rw [nerveMap_app_mk₁]
  refine (OrderedElements.isCoCartesianEdge_iff _ _).2 (funext fun (j : Fin y.base.card) => ?_)
  let f' : Fin x.base.card → Option (Fin y.base.card) := g.1
  exact (Set.image_finsetProd φ (Finset.univ.filter fun i => f' i = some j) x.val).symm.trans
    (congrArg (fun v : Fin y.base.card → Set L => φ '' v j) h)

/-- The map of algebras keeps the numbers of members. -/
theorem nerveHomotopy_homTrans_proj : nerveHomotopy (homTrans φ) ≫ TypeProd.proj = fst _ _ :=
  (nerveHomotopy_comp_nerveMap_eq_whiskerRight (homTrans φ) TypeProd.index).trans
    (nerveHomotopy_id _)

/-- **A homomorphism of commutative monoids**, read in infinity-categories, is the functor that
sends a subset to its image. -/
theorem isAssociatedMap_imageFunctor : IsAssociatedMap (catElements.proj
    ((LeftStraighten.Family.uliftTensorIso NFin.{0} ⦋1⦌).inv ≫ NFin.ofULift ▷ Δ[1] ≫
      nerveHomotopy (homTrans φ) ≫ PowerSets.map ≫ PrLTensor.inclusion ≫ CatInftyTimes.product))
    (OrderedMonoidModule.proj (Set M)) (nerveMap (imageFunctor φ)) := by
  refine isAssociatedMap_of_strictAction (raise_act φ)
    (OrderedElements.isCoCartesianFibration_nerveMap_π _)
    (OrderedElements.isCoCartesianFibration_nerveMap_π _) (isCoCartesianEdge_imageFunctor φ) ?_
  have h : nerveHomotopy (homTrans φ) ≫ PowerSets.map =
      nerveHomotopy (subsets φ) ≫ CoherentNerve.ofNerve _ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ CoherentNerve.ofNerve _)
      (nerveHomotopy_comp_nerveMap_eq_whiskerRight (homTrans φ) PowerSets.functor))
  have h' := (congrArg (fun φ => (LeftStraighten.Family.uliftTensorIso NFin.{0} ⦋1⦌).inv ≫
    NFin.ofULift ▷ Δ[1] ≫ φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) h).trans
      (diagram_eq_strictDiagram (subsets φ))
  exact (congrArg (AreNaturallyEquivalent _) h').mp (areNaturallyEquivalent_refl _)

/-- A commutative monoid is a commutative algebra among the sets. -/
theorem isOperadMap_homTrans :
    IsOperadMap (𝟙 _) TypeProd.proj (ι₁ ≫ nerveHomotopy (homTrans φ)) := by
  refine (congrArg (IsOperadMap (𝟙 _) TypeProd.proj) (ι₁_nerveHomotopy (homTrans φ))).mpr
    ⟨rfl, fun e he => ⟨he.1, ?_⟩⟩
  obtain ⟨a, b, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge TypeProd.proj)
    (nerveMap_app_mk₁ (TypeProd.commMonoidFunctor M) α)).mpr
      ((TypeProd.isCoCartesianEdge_mk₁_iff _).2 fun (j : Fin b.card) => ?_)
  obtain ⟨i, hi, hu⟩ := he.1 j
  have key (x : ∀ i', α i' = some j → M) : TypeProd.fibreProd M α j x = x i hi :=
    (Finset.prod_eq_single i (fun i' _ hne => dif_neg fun h => hne (hu i' h))
      fun h => absurd (Finset.mem_univ i) h).trans (dif_pos hi)
  refine ⟨fun x y hxy => funext fun i' => funext fun hi' => ?_, fun a => ⟨fun _ _ => a, key _⟩⟩
  obtain rfl := hu i' hi'
  exact (key x).symm.trans (hxy.trans (key y))

end Homomorphism

variable (M : Type) [CommMonoid M]

/-- The algebra of `M` among the sets. -/
abbrev algebra : {A : NDelta.{1} 1 ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1) //
    IsDeltaAlg (𝟙 _) (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) A} :=
  ⟨EckmannHilton.commMonoidMap M 1, EckmannHilton.isDeltaAlg_commMonoidMap M 1⟩

/-- The algebra is the commutative algebra of `M`. -/
theorem algebra_fst {L : Type} [CommMonoid L] (φ : L →* M) :
    (algebra M).1 ≫ pullback.fst _ _ = NDelta.cut.{1} 1 ≫ ι₁ ≫ nerveHomotopy (homTrans φ) :=
  (EckmannHilton.commMonoidMap_fst M 1).trans
    (congrArg (NDelta.cut.{1} 1 ≫ ·) (ι₁_nerveHomotopy (homTrans φ)).symm)

/-- The algebra of a nontrivial monoid is not trivial: its unit is not a bijection. -/
theorem exists_not_isCoCartesianEdge [Nontrivial M] : ∃ e, ¬ IsCoCartesianEdge TypeProd.proj
    (((algebra M).1 ≫ pullback.fst _ _).app (op ⦋1⦌) e) := by
  let f : DeltaN.of.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ => ⦋0⦌ :=
    fun _ => SimplexCategory.const _ _ 0
  let F := DeltaN.cut.{1} 1 ⋙ TypeProd.commMonoidFunctor M
  refine ⟨ComposableArrows.mk₁ f.op, fun h => ?_⟩
  have h₁ : IsCoCartesianEdge TypeProd.proj (ComposableArrows.mk₁ (F.map f.op)) :=
    (congrArg (IsCoCartesianEdge TypeProd.proj) ((congrArg (fun φ => φ.app (op ⦋1⦌)
      (ComposableArrows.mk₁ f.op)) (EckmannHilton.commMonoidMap_fst M 1)).trans
        (nerveMap_app_mk₁ F f.op))).mp h
  have h₂ := ((TypeProd.isCoCartesianEdge_mk₁_iff (F.map f.op)).1 h₁ (0 : Fin 1)).2
  obtain ⟨m, n, hmn⟩ := exists_pair_ne M
  obtain ⟨x, hx⟩ := h₂ m
  obtain ⟨y, hy⟩ := h₂ n
  exact hmn (hx.symm.trans ((congrArg _ (funext fun i => (i : Fin 0).elim0)).trans hy))

/-- The functor to the subsets of `M` from those of the point. -/
abbrev unitFunctor : OrderedElements (OrderedMonoidModule.monoidFunctor (Set PUnit.{1})) ⥤
    OrderedElements (OrderedMonoidModule.monoidFunctor (Set M)) :=
  imageFunctor 1

/-- The point is the trivial algebra among the sets. -/
theorem isCoCartesianEdge_homTrans_one (e : (NFin.{1} : SSet.{1}) _⦋1⦌) : IsCoCartesianEdge
    TypeProd.proj ((ι₀ ≫ nerveHomotopy (homTrans (1 : PUnit.{1} →* M))).app _ e) := by
  refine (congrArg (fun φ => IsCoCartesianEdge TypeProd.proj (φ.app _ e))
    (ι₀_nerveHomotopy (homTrans (1 : PUnit.{1} →* M)))).mpr ?_
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [nerveMap_app_mk₁]
  exact (TypeProd.isCoCartesianEdge_mk₁_iff _).2 fun j =>
    ⟨fun _ _ _ => funext fun _ => funext fun _ => rfl, fun _ => ⟨fun _ _ => PUnit.unit, rfl⟩⟩

section Identity

/-- Partial orders with equivalent nerves have the same elements. -/
theorem nonempty_equiv {P Q : Type} [PartialOrder P] [PartialOrder Q] {K : SSet.{0}}
    {a : nerve P ⟶ K} {b : nerve Q ⟶ K} (ha : InfinityCat.IsEquivalence a)
    (hb : InfinityCat.IsEquivalence b) : Nonempty (P ≃ Q) := by
  obtain ⟨_, _, a', ha₁, ha₂⟩ := ha
  obtain ⟨_, _, b', hb₁, hb₂⟩ := hb
  have h₁ : (a ≫ b') ≫ b ≫ a' = 𝟙 _ := by
    refine Relations.eq_of_areNaturallyEquivalent ?_
    have := (hb₂.comp_left a).comp_right a'
    simp only [Category.assoc, Category.comp_id] at this ⊢
    exact this.trans ha₁.symm
  have h₂ : (b ≫ a') ≫ a ≫ b' = 𝟙 _ := by
    refine Relations.eq_of_areNaturallyEquivalent ?_
    have := (ha₂.comp_left b).comp_right b'
    simp only [Category.assoc, Category.comp_id] at this ⊢
    exact this.trans hb₁.symm
  exact ⟨nerveEquiv.symm.trans (Equiv.trans
    ⟨(a ≫ b').app (op ⦋0⦌), (b ≫ a').app (op ⦋0⦌),
      fun x => congrArg (fun φ => φ.app (op ⦋0⦌) x) h₁,
      fun x => congrArg (fun φ => φ.app (op ⦋0⦌) x) h₂⟩ nerveEquiv)⟩

/-- The diagram of a map of algebras among the sets. -/
abbrev diagram (G : NFin.{1} ⊗ Δ[1] ⟶ nerve TypeProd) :
    SSet.uliftFunctor.{1, 0}.obj ((NFin.{0} : SSet.{0}) ⊗ Δ[1]) ⟶ CatInfty.{0} :=
  (LeftStraighten.Family.uliftTensorIso NFin.{0} ⦋1⦌).inv ≫ NFin.ofULift ▷ Δ[1] ≫ G ≫
    PowerSets.map ≫ PrLTensor.inclusion ≫ CatInftyTimes.product

/-- The family of sets at an end of a map of algebras. -/
abbrev sets (G : NFin.{1} ⊗ Δ[1] ⟶ nerve TypeProd) (i : Fin 2) : TypeProd :=
  nerveEquiv (G.app (op ⦋0⦌) (NFin.pt 1, stdSimplex.obj₀Equiv.symm i))

/-- The value at an end. -/
theorem obj_diagram (G : NFin.{1} ⊗ Δ[1] ⟶ nerve TypeProd) (i : Fin 2) :
    (CatInfty.obj ((diagram G).app _ ⟨(NFin.pt 1, stdSimplex.obj₀Equiv.symm i)⟩)).obj =
      piSSet fun c => nerve (Set ((sets G i).mem c)) :=
  rfl

/-- The families of subsets of the members of a family of sets. -/
def Subsets (X : TypeProd) : Type := ∀ c, Set (X.mem c)

instance (X : TypeProd) : PartialOrder (Subsets X) := inferInstanceAs (PartialOrder (∀ _, Set _))

/-- The product of the infinity-categories of subsets. -/
def subsetsIso (X : TypeProd) : piSSet (fun c => nerve (Set (X.mem c))) ≅ nerve (Subsets X) :=
  piNerveIso (Equiv.refl (Subsets X)) (fun h => homOfLE h) fun h => leOfHom h

variable {C X : SSet.{0}} {qC : C ⟶ NFin.{0}} {f : X ⟶ C} {G : NFin.{1} ⊗ Δ[1] ⟶ nerve TypeProd}

/-- The underlying infinity-categories of a map of algebras are those of its families of sets. -/
theorem exists_isEquivalence_sets (h : IsAssociatedMap (catElements.proj (diagram G)) qC f) :
    (∃ a : nerve (Subsets (sets G 0)) ⟶ fibre (f ≫ qC) (NFin.pt 1),
      InfinityCat.IsEquivalence a) ∧
    ∃ b : nerve (Subsets (sets G 1)) ⟶ fibre qC (NFin.pt 1),
      InfinityCat.IsEquivalence b := by
  obtain ⟨a, b, ha, hb, -⟩ := h.exists_values (NFin.pt 1)
  have key (i : Fin 2) {F : SSet.{0}} {a : (CatInfty.obj ((diagram G).app _
      ⟨(cylinderArrows NFin.{0} ≫ arrowEnd _ i).app _ (NFin.pt 1)⟩)).obj ⟶ F}
      (ha : InfinityCat.IsEquivalence a) :
      ∃ a : nerve (Subsets (sets G i)) ⟶ F, InfinityCat.IsEquivalence a := by
    have h' : ∃ a : (CatInfty.obj ((diagram G).app _
        ⟨(NFin.pt 1, stdSimplex.obj₀Equiv.symm i)⟩)).obj ⟶ F, InfinityCat.IsEquivalence a := by
      have h := congrArg (fun φ => φ.app (op ⦋0⦌) (NFin.pt 1)) (cylinderArrows_arrowEnd NFin.{0} i)
      have h' : (lift (𝟙 NFin.{0}) (SSet.const (stdSimplex.obj₀Equiv.symm i))).app (op ⦋0⦌)
          (NFin.pt 1) = (NFin.pt 1, stdSimplex.obj₀Equiv.symm i) :=
        Prod.ext rfl (SSet.const_app_vertex (Z := NFin.{0}) (Y := Δ[1]) _ _)
      rw [← h', ← h]
      exact ⟨a, ha⟩
    obtain ⟨a, ha⟩ := h'
    have := (subsetsIso (sets G i)).isIso_inv
    have := ha.1
    exact ⟨(subsetsIso (sets G i)).inv ≫ a, (isEquivalence_of_isIso _).comp ha⟩
  exact ⟨key 0 ha, key 1 hb⟩

/-- The underlying set of a trivial algebra among the sets has one member. -/
theorem subsingleton_trivial {E : FinPtd.{1} ⥤ TypeProd} (hE : E ⋙ TypeProd.index = 𝟭 _)
    (hc : ∀ {a b : FinPtd.{1}} (f : a ⟶ b) j, Function.Bijective ((E.map f).map j)) :
    Subsingleton (Fin (E.obj (FinPtd.of 1)).card) ∧
      ∀ c, Subsingleton ((E.obj (FinPtd.of 1)).mem c) := by
  have hcard (a : FinPtd.{1}) : (E.obj a).card = a.card :=
    congrArg FinPtd.card (Functor.congr_obj hE a)
  let f : FinPtd.of.{1} 0 ⟶ FinPtd.of 1 := fun i => i.elim0
  have : IsEmpty (Fin (E.obj (FinPtd.of 0)).card) := by
    rw [hcard]
    exact inferInstanceAs (IsEmpty (Fin 0))
  refine ⟨?_, fun c => (Equiv.ofBijective _ (hc f c)).symm.subsingleton⟩
  rw [hcard]
  exact inferInstanceAs (Subsingleton (Fin 1))

/-- So it has at most two subsets. -/
theorem eq_or_eq_of_subsingleton {X : TypeProd} (h₁ : Subsingleton (Fin X.card))
    (h₂ : ∀ c, Subsingleton (X.mem c)) (x y z : Subsets X) : x = y ∨ y = z ∨ x = z := by
  let g (x : Subsets X) : Prop := ∃ c m, m ∈ x c
  have hg : Function.Injective g := fun x y h => funext fun c => Set.ext fun m => by
    have key (x : Subsets X) : m ∈ x c ↔ g x := ⟨fun h => ⟨c, m, h⟩, fun ⟨c', m', h⟩ => by
      obtain rfl := Subsingleton.elim c' c
      exact (h₂ c').elim m' m ▸ h⟩
    rw [key, key, h]
  have key (p q r : Prop) : (p ↔ q) ∨ (q ↔ r) ∨ (p ↔ r) := by tauto
  exact (key (g x) (g y) (g z)).imp (fun h => hg (propext h))
    (Or.imp (fun h => hg (propext h)) fun h => hg (propext h))

/-- The source of a map out of a trivial algebra. -/
theorem subsingleton_sets (hG : G ≫ TypeProd.proj = fst _ _)
    (hc : ∀ e, IsCoCartesianEdge TypeProd.proj ((ι₀ ≫ G).app _ e)) :
    Subsingleton (Fin (sets G 0).card) ∧ ∀ c, Subsingleton ((sets G 0).mem c) := by
  let E := functorOfNerveMap (ι₀ ≫ G)
  have hE : nerveMap E = ι₀ ≫ G := nerveMap_functorOfNerveMap _
  have hi : E ⋙ TypeProd.index = 𝟭 _ := NerveCone.nerveMap_injective
    ((congrArg (· ≫ TypeProd.proj) hE).trans ((congrArg (ι₀ ≫ ·) hG).trans (ι₀_fst _)))
  exact subsingleton_trivial hi fun f j => (TypeProd.isCoCartesianEdge_mk₁_iff _).1
    ((congrArg (IsCoCartesianEdge TypeProd.proj) (nerveMap_app_mk₁ E f)).mp
      ((congrArg (fun φ => IsCoCartesianEdge TypeProd.proj
        (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) hE).mpr (hc _))) j

/-- The family of sets at the end that gives the algebra `M`. -/
theorem sets_eq {M : Type} [CommMonoid M] (i : Fin 2)
    (hA : (algebra M).1 ≫ pullback.fst _ _ =
      NDelta.cut.{1} 1 ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ G) :
    sets G i = (TypeProd.commMonoidFunctor M).obj
      ((DeltaN.cut 1).obj (op (DeltaN.of fun _ => ⦋1⦌))) := by
  have hcut : (NDelta.cut.{1} 1).app _ (NDelta.pt fun _ => ⦋1⦌) = NFin.pt 1 :=
    ComposableArrows.ext₀ rfl
  have h' : (lift (𝟙 NFin.{1}) (SSet.const (stdSimplex.obj₀Equiv.symm i))).app (op ⦋0⦌)
      (NFin.pt 1) = (NFin.pt 1, stdSimplex.obj₀Equiv.symm i) :=
    Prod.ext rfl (SSet.const_app_vertex (Z := NFin.{1}) (Y := Δ[1]) _ _)
  refine ((congrArg (fun v => nerveEquiv (G.app (op ⦋0⦌) v)) h').symm.trans ?_)
  refine (congrArg (fun v => nerveEquiv ((lift (𝟙 NFin.{1}) (SSet.const
    (stdSimplex.obj₀Equiv.symm i)) ≫ G).app (op ⦋0⦌) v)) hcut).symm.trans ?_
  exact congrArg (fun φ => nerveEquiv (φ.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋1⦌)))
    (hA.symm.trans (EckmannHilton.commMonoidMap_fst M 1))

/-- A nontrivial commutative monoid has more subsets than a point. -/
theorem isEmpty_equiv {M : Type} [CommMonoid M] [Nontrivial M] {X : TypeProd}
    (h₁ : Subsingleton (Fin X.card)) (h₂ : ∀ c, Subsingleton (X.mem c)) :
    IsEmpty (Subsets X ≃ Subsets ((TypeProd.commMonoidFunctor M).obj
      ((DeltaN.cut 1).obj (op (DeltaN.of fun _ => ⦋1⦌))))) := ⟨fun e => by
  obtain ⟨m, n, hmn⟩ := exists_pair_ne M
  let s (t : Set M) : Subsets ((TypeProd.commMonoidFunctor M).obj
    ((DeltaN.cut 1).obj (op (DeltaN.of fun _ => ⦋1⦌)))) := fun _ => t
  have hs : Function.Injective s := fun t t' h => congrFun h (0 : Fin 1)
  rcases eq_or_eq_of_subsingleton h₁ h₂ (e.symm (s ∅)) (e.symm (s {m})) (e.symm (s {n}))
    with h | h | h
  · exact Set.singleton_ne_empty m (hs (e.symm.injective h)).symm
  · exact hmn (Set.singleton_injective (hs (e.symm.injective h)))
  · exact Set.singleton_ne_empty n (hs (e.symm.injective h)).symm⟩

/-- A map out of the trivial algebra to a nontrivial commutative monoid is not the identity on
subsets. -/
theorem not_isAssociatedMap_id {M : Type} [CommMonoid M] [Nontrivial M]
    (hG : G ≫ TypeProd.proj = fst _ _)
    (hc : ∀ e, IsCoCartesianEdge TypeProd.proj ((ι₀ ≫ G).app _ e))
    (hA : (algebra M).1 ≫ pullback.fst _ _ = NDelta.cut.{1} 1 ≫ ι₁ ≫ G) :
    ¬ IsAssociatedMap (catElements.proj (diagram G)) qC (𝟙 C) := by
  intro h
  obtain ⟨⟨a, ha⟩, b, hb⟩ := exists_isEquivalence_sets h
  obtain ⟨e⟩ := nonempty_equiv (K := (fibre qC (NFin.pt 1) : SSet.{0})) ha hb
  rw [sets_eq 1 hA] at e
  obtain ⟨h₁, h₂⟩ := subsingleton_sets hG hc
  exact (isEmpty_equiv h₁ h₂).false e

end Identity

end FurtherNotions.CommutativePowerSets
