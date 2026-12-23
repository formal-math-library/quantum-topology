import Canon.Other.Proofs.HigherCategory.PresentableQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DiscreteFibration

/-!
# Restriction between directions of injectively fibrant diagrams

In an injectively fibrant diagram of multi-simplicial spaces over finite pointed sets, restriction
from a direction at one index to the same direction at two indices, over a third, is an injective
fibration of simplicial spaces as soon as the maps of indices cut out a subdiagram of the
corepresentable one. Injective fibrations are discrete fibrations.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

attribute [local simp] pullback.lift_fst pullback.lift_snd

universe u

namespace Canon

namespace SimplicialSpace

variable {X Y : SimplicialSpace.{u}} {F : X ⟶ Y}

/-- An injective fibration of simplicial spaces is a discrete fibration. -/
theorem IsDiscreteFibration.of_isInjectiveFibration (hF : IsInjectiveFibration F) :
    IsDiscreteFibration F := by
  intro K L c hc
  rw [fibration_iff]
  intro A B i hi
  refine ⟨fun {u v} sq ↦ ?_⟩
  have := mono_discreteSpaceMap c
  have hm := fun j ↦ mono_of_anodyneExtensions
    (mapSpace.anodyneExtensions_box_app (discreteSpaceMap c) hi j)
  have := hF (mapSpace.box (discreteSpaceMap c) i) (NatTrans.mono_of_mono_app _)
    fun j ↦ .of_anodyne (mapSpace.anodyneExtensions_box_app (discreteSpaceMap c) hi j)
  have h₁ := sq.w =≫ pullback.fst _ _
  have h₂ := sq.w =≫ pullback.snd _ _
  simp only [relativeRestriction, Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  let top : mapSpace.boxObj (discreteSpaceMap c) i ⟶ X :=
    pushout.desc (mapSpace.homEquiv (v ≫ pullback.snd _ _)) (mapSpace.homEquiv u)
      (by rw [← mapSpace.homEquiv_comp, ← h₂]; rfl)
  let bot : discreteSpace L ⋙ tensorRight B ⟶ Y := mapSpace.homEquiv (v ≫ pullback.fst _ _)
  have sq' : CommSq top (mapSpace.box (discreteSpaceMap c) i) F bot := ⟨by
    refine pushout.hom_ext ?_ ?_
    · dsimp only [mapSpace.box, top]
      rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc]
      refine Eq.trans (b := mapSpace.homEquiv ((v ≫ pullback.snd _ _) ≫ discretePostcomp F K))
        rfl ?_
      rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      rfl
    · dsimp only [mapSpace.box, top]
      rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc]
      refine Eq.trans (b := mapSpace.homEquiv (u ≫ discretePostcomp F L)) rfl ?_
      rw [h₁, mapSpace.homEquiv_comp]⟩
  refine CommSq.HasLift.mk' ⟨mapSpace.homEquiv.symm sq'.lift, ?_, pullback.hom_ext ?_ ?_⟩
  · apply mapSpace.homEquiv.injective
    rw [mapSpace.homEquiv_comp, Equiv.apply_symm_apply]
    have := pushout.inr _ _ ≫= sq'.fac_left
    dsimp only [mapSpace.box, top] at this
    rwa [pushout.inr_desc_assoc, pushout.inr_desc] at this
  · rw [Category.assoc, relativeRestriction, pullback.lift_fst]
    apply mapSpace.homEquiv.injective
    exact (congrArg (· ≫ F) (Equiv.apply_symm_apply mapSpace.homEquiv sq'.lift)).trans sq'.fac_right
  · rw [Category.assoc, relativeRestriction, pullback.lift_snd]
    apply mapSpace.homEquiv.injective
    change Functor.whiskerRight (discreteSpaceMap c) (tensorRight B) ≫
      mapSpace.homEquiv (mapSpace.homEquiv.symm sq'.lift) = _
    rw [Equiv.apply_symm_apply]
    have := pushout.inl _ _ ≫= sq'.fac_left
    dsimp only [mapSpace.box, top] at this
    rwa [pushout.inl_desc_assoc, pushout.inl_desc] at this

end SimplicialSpace

namespace MultiSimplicialSpace

variable {n : ℕ} (i : Fin n)

/-- The directions of a multi-simplicial space, as a diagram in the fixed indices. -/
def directions : MultiSimplicialSpace.{u} n ⥤ (MultiSimplex n)ᵒᵖ ⥤ SimplicialSpace.{u} :=
  (Functor.whiskeringLeft _ _ _).flip ⋙
    (Functor.whiskeringLeft _ _ _).obj ((directionFunctors i).op ⋙ Functor.opHom _ _)

variable {i} {k k' b b' : MultiSimplex n}

/-- Coordinates away from a direction pushed along a map of the fixed indices. -/
abbrev restrictOther (v : k ⟶ k') (g : OtherCoordinates i k b) : OtherCoordinates i k' b :=
  fun l ↦ g l ≫ v l.1

/-- Mixing coordinates is natural in the multi-index. -/
theorem comp_mixMap (u : b' ⟶ b) (g : OtherCoordinates i k b) :
    u ≫ mixMap i k g =
      mixMap i k (fun l ↦ u l.1 ≫ g l) ≫ (directionFunctor i k).map (u i) := by
  funext j
  change u j ≫ mixMap i k g j =
    mixMap i k (fun l ↦ u l.1 ≫ g l) j ≫ (directionFunctor i k).map (u i) j
  rcases eq_or_ne j i with h | h
  · subst h
    rw [directionFunctor_map_self, mixMap, dif_pos rfl, mixMap, dif_pos rfl]
    simp
  · rw [directionFunctor_map_of_ne h, mixMap, dif_neg h, mixMap, dif_neg h]
    simp

/-- A map of the fixed indices is the identity in the direction. -/
theorem directionFunctors_map_app_self (v : k ⟶ k') (a : SimplexCategory) :
    ((directionFunctors i).map v).app a i =
      eqToHom ((directionFunctor_obj_self a).trans (directionFunctor_obj_self a).symm) :=
  dif_pos rfl

/-- Mixing pushed coordinates is mixing followed by the map of the fixed indices. -/
theorem mixMap_restrictOther (v : k ⟶ k') (g : OtherCoordinates i k b) :
    mixMap i k' (restrictOther v g) =
      mixMap i k g ≫ ((directionFunctors i).map v).app (b i) := by
  funext j
  change mixMap i k' (restrictOther v g) j = mixMap i k g j ≫ dite _ _ _
  rcases eq_or_ne j i with h | h
  · subst h
    rw [mixMap, dif_pos rfl, mixMap, dif_pos rfl, dif_pos rfl, eqToHom_trans]
  · rw [mixMap, dif_neg h, mixMap, dif_neg h, dif_neg h]
    simp [restrictOther]

end MultiSimplicialSpace

namespace GammaSpace

open MultiSimplicialSpace

variable {n : ℕ} (i : Fin n)

/-- The directions at all levels of a diagram over finite pointed sets, as a diagram in the level
and the fixed indices. -/
def directionFamily (A : GammaSpace.{u} n) :
    SegalGamma × (MultiSimplex n)ᵒᵖ ⥤ SimplicialSpace.{u} :=
  Functor.uncurry.obj (A.levels ⋙ directions i)

/-- The elements at `x` of the diagram corepresented by an index away from a direction. -/
abbrev RestrictionIndex (w x : SegalGamma × (MultiSimplex n)ᵒᵖ) : Type :=
  (w.1 ⟶ x.1) × OtherCoordinates i w.2.unop x.2.unop

variable {i} {w w' w₀ w₁ w₂ x : SegalGamma × (MultiSimplex n)ᵒᵖ}

/-- The map of corepresented diagrams of a map of indices. -/
abbrev restrictIndex (p : w ⟶ w') (e : RestrictionIndex i w' x) : RestrictionIndex i w x :=
  (p.1 ≫ e.1, restrictOther p.2.unop e.2)

variable (i) in
/-- A square of indices exhibits the corepresented diagram of the middle, away from a direction,
as glued inside that of the first index. -/
structure CutsOut (p₁ : w ⟶ w₁) (p₂ : w ⟶ w₂) (q₁ : w₁ ⟶ w₀) (q₂ : w₂ ⟶ w₀) : Prop where
  injective₁ : ∀ x, Function.Injective (restrictIndex (i := i) (x := x) p₁)
  injective₂ : ∀ x, Function.Injective (restrictIndex (i := i) (x := x) p₂)
  exists_common : ∀ {x} (e₁ : RestrictionIndex i w₁ x) (e₂ : RestrictionIndex i w₂ x),
    restrictIndex p₁ e₁ = restrictIndex p₂ e₂ →
      ∃ e₀, restrictIndex q₁ e₀ = e₁ ∧ restrictIndex q₂ e₀ = e₂

variable {A : GammaSpace.{u} n}

/-- The map to a value given by an element of a corepresented diagram. -/
abbrev indexPush (A : GammaSpace.{u} n) (e : RestrictionIndex i w x) :
    ((A.directionFamily i).obj w).obj (op (x.2.unop i)) ⟶ A.obj x :=
  A.map (X := (w.1, op ((directionFunctor i w.2.unop).obj (x.2.unop i)))) (Y := x)
    (e.1, (mixMap i w.2.unop e.2).op)

/-- Values given by elements are natural. -/
theorem map_indexPush {x' : SegalGamma × (MultiSimplex n)ᵒᵖ} (a : x ⟶ x')
    (e : RestrictionIndex i w x) :
    indexPush A e ≫ A.map a = ((A.directionFamily i).obj w).map (a.2.unop i).op ≫
      indexPush A (x := x') (e.1 ≫ a.1, fun l ↦ a.2.unop l.1 ≫ e.2 l) := by
  refine (A.map_comp _ _).symm.trans (Eq.trans ?_ (A.map_comp _ _))
  refine congrArg A.map (Prod.ext (Category.id_comp _).symm ?_)
  exact Quiver.Hom.unop_inj (comp_mixMap a.2.unop e.2)

/-- Values given by pushed elements are values of the restriction. -/
theorem directionFamily_map_indexPush (p : w ⟶ w') (e : RestrictionIndex i w' x) :
    ((A.directionFamily i).map p).app (op (x.2.unop i)) ≫ indexPush A e =
      indexPush A (restrictIndex p e) := by
  let m : op ((directionFunctor i w.2.unop).obj (x.2.unop i)) ⟶
      op ((directionFunctor i w'.2.unop).obj (x.2.unop i)) :=
    (((directionFunctors i).map p.2.unop).app (x.2.unop i)).op
  change (A.map (Prod.mkHom p.1 (𝟙 (op ((directionFunctor i w.2.unop).obj (x.2.unop i))))) ≫
    A.map (Prod.mkHom (𝟙 w'.1) m)) ≫ A.map _ = A.map _
  rw [← A.map_comp, ← A.map_comp]
  refine congrArg A.map (Prod.ext ?_ ?_)
  · exact congrArg (· ≫ e.1) (Category.comp_id _)
  · exact (congrArg (· ≫ _) (Category.id_comp m)).trans
      (Quiver.Hom.unop_inj (mixMap_restrictOther p.2.unop e.2).symm)

variable {p₁ : w ⟶ w₁} {p₂ : w ⟶ w₂} {q₁ : w₁ ⟶ w₀} {q₂ : w₂ ⟶ w₀}
  {S T : SimplicialSpace.{u}}

variable (i w T) in
/-- Copies of a simplicial space at the elements of the corepresented diagram of an index. -/
abbrev spreadAt : GammaSpace.{u} n := sliceSpread w.1 ((alongDirection i w.2.unop).obj T)

/-- The index of an element of such copies. -/
abbrev spreadIndex {l : SimplexCategoryᵒᵖ} (z : ((spreadAt i w T).obj x).obj l) :
    RestrictionIndex i w x :=
  (z.1.down, z.2.1.down)

variable (p₁ p₂) in
/-- The elements coming from one of two pushed indices. -/
def pushedIndices (x : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    (discreteSSet (ULift.{u} (w.1 ⟶ x.1)) ⊗
      discreteSSet (ULift.{u} (OtherCoordinates i w.2.unop x.2.unop))).Subcomplex where
  obj _ := {e | (∃ e₁, restrictIndex p₁ e₁ = ((e.1.down, e.2.down) : RestrictionIndex i w x)) ∨
    ∃ e₂, restrictIndex p₂ e₂ = ((e.1.down, e.2.down) : RestrictionIndex i w x)}
  map _ _ he := he

variable (p₁ p₂) in
/-- The copies over the pushed indices together with the image of a map. -/
def spreadPart (c : S ⟶ T) (x : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    ((spreadAt i w T).obj x).Subcomplex :=
  ((pushedIndices p₁ p₂ x).unionProd
    (SSet.Subcomplex.range (c.app (op (x.2.unop i))))).preimage (α_ _ _ _).inv

/-- A union product with a subcomplex whose inclusion is a weak equivalence, reassociated,
includes by a weak equivalence. -/
theorem isWeakEquivalence_preimage_unionProd {A B T : SSet.{u}} (U : (A ⊗ B).Subcomplex)
    (C : T.Subcomplex) (hC : IsWeakEquivalence C.ι) :
    IsWeakEquivalence ((U.unionProd C).preimage (α_ A B T).inv).ι := by
  have : Mono ((U : SSet) ◁ C.ι) :=
    ⟨fun g h e ↦ CartesianMonoidalCategory.hom_ext _ _
      (by simpa using e =≫ CartesianMonoidalCategory.fst _ _)
      ((cancel_mono C.ι).1 (by simpa using e =≫ CartesianMonoidalCategory.snd _ _))⟩
  have h₁ := IsWeakEquivalence.of_isPushout
    (SSet.Subcomplex.unionProd.isPushout U C) (hC.whiskerLeft _)
  have h₂ : IsWeakEquivalence (U.unionProd C).ι := by
    refine (IsWeakEquivalence.comp_iff_right h₁).1 ?_
    exact hC.whiskerLeft _
  let V := (U.unionProd C).preimage (α_ A B T).inv
  let f : (V : SSet.{u}) ⟶ (U.unionProd C : SSet.{u}) :=
    (U.unionProd C).fromPreimage (α_ A B T).inv
  have hf : f ≫ (U.unionProd C).ι = V.ι ≫ (α_ A B T).inv :=
    SSet.Subcomplex.fromPreimage_ι _ _
  have : IsIso f := by
    have : Mono (f ≫ (U.unionProd C).ι) := by rw [hf]; infer_instance
    have : Mono f := mono_of_mono f (U.unionProd C).ι
    have : ∀ l, Epi (f.app l) := fun l ↦ (epi_iff_surjective _).2 fun z ↦ by
      obtain ⟨x, hx⟩ : ∃ x, (α_ A B T).inv.app l x = z.1 :=
        ((epi_iff_surjective _).1 inferInstance) z.1
      exact ⟨⟨x, show (α_ A B T).inv.app l x ∈ _ from hx ▸ z.2⟩, Subtype.ext hx⟩
    have : Epi f := NatTrans.epi_of_epi_app _
    exact isIso_of_mono_of_epi f
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso (α_ A B T).inv)).1 ?_
  exact hf ▸ (IsWeakEquivalence.of_isIso f).comp h₂

/-- Adding the pushed copies to the image of a weak equivalence gives one. -/
theorem isWeakEquivalence_spreadPart {c : S ⟶ T} [Mono c] (hc : IsLevelwiseWeakEquivalence c)
    (x : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    IsWeakEquivalence (spreadPart (i := i) p₁ p₂ c x).ι :=
  isWeakEquivalence_preimage_unionProd _ _
    ((IsWeakEquivalence.comp_iff_right (IsWeakEquivalence.of_isIso
      (SSet.Subcomplex.toRange (c.app (op (x.2.unop i)))))).1
      ((SSet.Subcomplex.toRange_ι _).symm ▸ hc _))

variable {c : S ⟶ T} {φ : S ⟶ (A.directionFamily i).obj w}
  {ψ₁ : T ⟶ (A.directionFamily i).obj w₁} {ψ₂ : T ⟶ (A.directionFamily i).obj w₂}

variable (A p₁ p₂ ψ₁ ψ₂) in
/-- Two prescribed maps agree where the pushed indices agree. -/
def AgreeOnCommon : Prop :=
  ∀ ⦃x⦄ (e₁ : RestrictionIndex i w₁ x) (e₂ : RestrictionIndex i w₂ x),
    restrictIndex p₁ e₁ = restrictIndex p₂ e₂ → ∀ ⦃l⦄ (t : (T.obj (op (x.2.unop i))).obj l),
      (indexPush A e₁).app l ((ψ₁.app _).app l t) = (indexPush A e₂).app l ((ψ₂.app _).app l t)

variable (p₁ p₂ c φ ψ₁ ψ₂) in
/-- The value at an element prescribed by three compatible maps. -/
def IsSpreadValue {l : SimplexCategoryᵒᵖ} (z : ((spreadAt i w T).obj x).obj l)
    (y : (A.obj x).obj l) : Prop :=
  (∃ s, (c.app _).app l s = z.2.2 ∧
    y = (indexPush A (spreadIndex z)).app l ((φ.app _).app l s)) ∨
  (∃ e₁, restrictIndex p₁ e₁ = spreadIndex z ∧
    y = (indexPush A e₁).app l ((ψ₁.app _).app l z.2.2)) ∨
  ∃ e₂, restrictIndex p₂ e₂ = spreadIndex z ∧
    y = (indexPush A e₂).app l ((ψ₂.app _).app l z.2.2)

/-- Prescribed values are those on the part. -/
theorem exists_isSpreadValue_iff {l : SimplexCategoryᵒᵖ} (z : ((spreadAt i w T).obj x).obj l) :
    (∃ y, IsSpreadValue p₁ p₂ c φ ψ₁ ψ₂ z y) ↔ z ∈ (spreadPart p₁ p₂ c x).obj l := by
  constructor
  · rintro ⟨y, ⟨s, hs, -⟩ | ⟨e, he, -⟩ | ⟨e, he, -⟩⟩
    · exact Or.inl ⟨trivial, s, hs⟩
    · exact Or.inr ⟨Or.inl ⟨e, he⟩, trivial⟩
    · exact Or.inr ⟨Or.inr ⟨e, he⟩, trivial⟩
  · rintro (⟨-, s, hs⟩ | ⟨⟨e, he⟩ | ⟨e, he⟩, -⟩)
    · exact ⟨_, Or.inl ⟨s, hs, rfl⟩⟩
    · exact ⟨_, Or.inr (Or.inl ⟨e, he, rfl⟩)⟩
    · exact ⟨_, Or.inr (Or.inr ⟨e, he, rfl⟩)⟩

/-- A value is restricted to the one of a pushed index. -/
theorem indexPush_restriction {F : SimplicialSpace.{u}} {u u' : SegalGamma × (MultiSimplex n)ᵒᵖ}
    (p : u ⟶ u') (e : RestrictionIndex i u' x) (α : F ⟶ (A.directionFamily i).obj u)
    {β : F ⟶ (A.directionFamily i).obj u'} (h : α ≫ (A.directionFamily i).map p = β)
    {l : SimplexCategoryᵒᵖ} (t : (F.obj (op (x.2.unop i))).obj l) :
    (indexPush A e).app l ((β.app _).app l t) =
      (indexPush A (restrictIndex p e)).app l ((α.app _).app l t) := by
  subst h
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (directionFamily_map_indexPush p e) l) ((α.app _).app l t)

/-- Prescribed values are unique. -/
theorem IsSpreadValue.unique [Mono c]
    (hp₁ : ∀ x, Function.Injective (restrictIndex (i := i) (x := x) p₁))
    (hp₂ : ∀ x, Function.Injective (restrictIndex (i := i) (x := x) p₂))
    (h₁ : φ ≫ (A.directionFamily i).map p₁ = c ≫ ψ₁)
    (h₂ : φ ≫ (A.directionFamily i).map p₂ = c ≫ ψ₂)
    (hc : AgreeOnCommon A p₁ p₂ ψ₁ ψ₂)
    {l : SimplexCategoryᵒᵖ} {z : ((spreadAt i w T).obj x).obj l} {y y' : (A.obj x).obj l}
    (hy : IsSpreadValue p₁ p₂ c φ ψ₁ ψ₂ z y) (hy' : IsSpreadValue p₁ p₂ c φ ψ₁ ψ₂ z y') :
    y = y' := by
  have hS : ∀ {u} (p : w ⟶ u) {ψ : T ⟶ (A.directionFamily i).obj u},
      φ ≫ (A.directionFamily i).map p = c ≫ ψ → ∀ s e, (c.app _).app l s = z.2.2 →
      restrictIndex p e = spreadIndex z → (indexPush A e).app l ((ψ.app _).app l z.2.2) =
        (indexPush A (spreadIndex z)).app l ((φ.app _).app l s) := fun p _ hp s e hs he ↦ by
    rw [← he, ← hs]
    exact indexPush_restriction p e φ hp s
  have h₁₂ : ∀ e₁ e₂, restrictIndex p₁ e₁ = spreadIndex z → restrictIndex p₂ e₂ = spreadIndex z →
      (indexPush A e₁).app l ((ψ₁.app _).app l z.2.2) =
        (indexPush A e₂).app l ((ψ₂.app _).app l z.2.2) := fun e₁ e₂ he₁ he₂ ↦
    hc e₁ e₂ (he₁.trans he₂.symm) z.2.2
  rcases hy with ⟨s, hs, rfl⟩ | ⟨e₁, he, rfl⟩ | ⟨e₂, he, rfl⟩ <;>
    rcases hy' with ⟨s', hs', rfl⟩ | ⟨e₁', he', rfl⟩ | ⟨e₂', he', rfl⟩
  · obtain rfl : s = s' := (mono_iff_injective ((c.app _).app l)).1 inferInstance
      (hs.trans hs'.symm)
    rfl
  · exact (hS p₁ h₁ s e₁' hs he').symm
  · exact (hS p₂ h₂ s e₂' hs he').symm
  · exact hS p₁ h₁ s' e₁ hs' he
  · rw [hp₁ x (he.trans he'.symm)]
  · exact h₁₂ e₁ e₂' he he'
  · exact hS p₂ h₂ s' e₂ hs' he
  · exact (h₁₂ e₁' e₂ he' he).symm
  · rw [hp₂ x (he.trans he'.symm)]

/-- Prescribed values are natural in the degree. -/
theorem IsSpreadValue.map_degree {l l' : SimplexCategoryᵒᵖ} (g : l ⟶ l')
    {z : ((spreadAt i w T).obj x).obj l} {y : (A.obj x).obj l}
    (hy : IsSpreadValue p₁ p₂ c φ ψ₁ ψ₂ z y) :
    IsSpreadValue p₁ p₂ c φ ψ₁ ψ₂ (((spreadAt i w T).obj x).map g z) ((A.obj x).map g y) := by
  rcases hy with ⟨s, hs, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · refine Or.inl ⟨(S.obj _).map g s, (NatTrans.naturality_apply (c.app _) g s).trans
      (congrArg ((T.obj _).map g) hs), (NatTrans.naturality_apply _ g _).symm.trans ?_⟩
    exact congrArg _ (NatTrans.naturality_apply (φ.app _) g s).symm
  · refine Or.inr (Or.inl ⟨e, he, (NatTrans.naturality_apply _ g _).symm.trans ?_⟩)
    exact congrArg _ (NatTrans.naturality_apply (ψ₁.app _) g z.2.2).symm
  · refine Or.inr (Or.inr ⟨e, he, (NatTrans.naturality_apply _ g _).symm.trans ?_⟩)
    exact congrArg _ (NatTrans.naturality_apply (ψ₂.app _) g z.2.2).symm

/-- Values given by elements of a map of simplicial spaces are natural. -/
theorem map_indexPush_app {x' : SegalGamma × (MultiSimplex n)ᵒᵖ} (a : x ⟶ x')
    {u : SegalGamma × (MultiSimplex n)ᵒᵖ} (e : RestrictionIndex i u x) {F : SimplicialSpace.{u}}
    (α : F ⟶ (A.directionFamily i).obj u) {l : SimplexCategoryᵒᵖ}
    (t : (F.obj (op (x.2.unop i))).obj l) :
    (A.map a).app l ((indexPush A e).app l ((α.app _).app l t)) =
      (indexPush A (x := x') (e.1 ≫ a.1, fun j ↦ a.2.unop j.1 ≫ e.2 j)).app l
        ((α.app _).app l ((F.map (a.2.unop i).op).app l t)) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (map_indexPush a e) l) _).trans ?_
  exact congrArg _ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (α.naturality (a.2.unop i).op) l) t).symm

/-- Prescribed values are natural in the index. -/
theorem IsSpreadValue.map_index {x' : SegalGamma × (MultiSimplex n)ᵒᵖ} (a : x ⟶ x')
    {l : SimplexCategoryᵒᵖ} {z : ((spreadAt i w T).obj x).obj l} {y : (A.obj x).obj l}
    (hy : IsSpreadValue p₁ p₂ c φ ψ₁ ψ₂ z y) :
    IsSpreadValue p₁ p₂ c φ ψ₁ ψ₂ (((spreadAt i w T).map a).app l z) ((A.map a).app l y) := by
  have hres : ∀ {u} (p : w ⟶ u) (e : RestrictionIndex i u x), restrictIndex p e = spreadIndex z →
      restrictIndex (x := x') p (e.1 ≫ a.1, fun j ↦ a.2.unop j.1 ≫ e.2 j) =
        spreadIndex (((spreadAt i w T).map a).app l z) := fun p e he ↦ by
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.1) (congrArg Prod.fst he))
    · exact (Category.assoc _ _ _).trans
        (congrArg (a.2.unop j.1 ≫ ·) (congrFun (congrArg Prod.snd he) j))
  rcases hy with ⟨s, hs, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact Or.inl ⟨(S.map (a.2.unop i).op).app l s,
      (ConcreteCategory.congr_hom (NatTrans.congr_app (c.naturality _) l) s).trans
        (congrArg ((T.map (a.2.unop i).op).app l) hs), map_indexPush_app a _ φ s⟩
  · exact Or.inr (Or.inl ⟨_, hres p₁ e he, map_indexPush_app a e ψ₁ z.2.2⟩)
  · exact Or.inr (Or.inr ⟨_, hres p₂ e he, map_indexPush_app a e ψ₂ z.2.2⟩)

/-- Compatible prescribed maps are the restrictions of a map on all copies. -/
theorem exists_spreadValues (hA : IsInjectivelyFibrant A) [Mono c]
    (hc : IsLevelwiseWeakEquivalence c)
    (hp₁ : ∀ x, Function.Injective (restrictIndex (i := i) (x := x) p₁))
    (hp₂ : ∀ x, Function.Injective (restrictIndex (i := i) (x := x) p₂))
    (h₁ : φ ≫ (A.directionFamily i).map p₁ = c ≫ ψ₁)
    (h₂ : φ ≫ (A.directionFamily i).map p₂ = c ≫ ψ₂)
    (h₀ : AgreeOnCommon A p₁ p₂ ψ₁ ψ₂) :
    ∃ v : spreadAt i w T ⟶ A, ∀ {x l} (z : ((spreadAt i w T).obj x).obj l) (y),
      IsSpreadValue p₁ p₂ c φ ψ₁ ψ₂ z y → (v.app x).app l z = y := by
  let W := spreadAt i w T
  let Sub (x) : (W.obj x).Subcomplex := spreadPart p₁ p₂ c x
  have ex : ∀ {x l} (z : (Sub x : SSet.{u}).obj l), ∃ y, IsSpreadValue p₁ p₂ c φ ψ₁ ψ₂ z.1 y :=
    fun z ↦ (exists_isSpreadValue_iff z.1).2 z.2
  let W' : GammaSpace.{u} n :=
    { obj := fun x ↦ (Sub x).toSSet
      map := fun {x x'} a ↦ SSet.Subcomplex.lift ((Sub x).ι ≫ W.map a) (by
        rintro l _ ⟨z, rfl⟩
        obtain ⟨y, hy⟩ := ex z
        exact (exists_isSpreadValue_iff _).1 ⟨_, hy.map_index a⟩)
      map_id := fun x ↦ by
        refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_id x) l) z.1
      map_comp := fun a a' ↦ by
        refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (W.map_comp a a') l) z.1 }
  let ι : W' ⟶ W := { app := fun x ↦ (Sub x).ι, naturality := fun _ _ _ ↦ rfl }
  let v₀ : W' ⟶ A :=
    { app := fun x ↦
        { app := fun l ↦ ↾fun z ↦ (ex z).choose
          naturality := fun l l' g ↦ by
            ext z
            exact (ex _).choose_spec.unique hp₁ hp₂ h₁ h₂ h₀ ((ex z).choose_spec.map_degree g) }
      naturality := fun x x' a ↦ by
        ext l z
        exact (ex _).choose_spec.unique hp₁ hp₂ h₁ h₂ h₀ ((ex z).choose_spec.map_index a) }
  have : ∀ x, Mono (ι.app x) := fun x ↦ inferInstanceAs (Mono (Sub x).ι)
  obtain ⟨v, hv⟩ := hA ι (NatTrans.mono_of_mono_app _) (isWeakEquivalence_spreadPart hc) v₀
  refine ⟨v, fun {x l} z y hy ↦ ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv x) l)
    ⟨z, (exists_isSpreadValue_iff z).1 ⟨y, hy⟩⟩).trans ?_
  exact (ex _).choose_spec.unique hp₁ hp₂ h₁ h₂ h₀ hy

/-- The value at the identity is the map itself. -/
theorem indexPush_id {F : SimplicialSpace.{u}} {u : SegalGamma × (MultiSimplex n)ᵒᵖ}
    (α : F ⟶ (A.directionFamily i).obj u) {a : SimplexCategoryᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (t : (F.obj a).obj l) :
    (indexPush A (x := (u.1, op ((directionFunctor i u.2.unop).obj a.unop)))
        (𝟙 u.1, otherId i u.2.unop a.unop)).app l
      ((α.app _).app l ((F.map (eqToHom (directionFunctor_obj_self (i := i) (k := u.2.unop)
        a.unop)).op).app l t)) = (α.app a).app l t := by
  refine (congrArg _ (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) l) t)).trans
    ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_comp _ _) l) _).symm.trans ?_
  refine (congrArg (fun f ↦ (A.map f).app l _) ?_).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id _) l) _)
  refine Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun j ↦ ?_))
  change mixMap i u.2.unop (otherId i u.2.unop a.unop) j ≫ (directionFunctor i u.2.unop).map
    (eqToHom (directionFunctor_obj_self a.unop)) j = 𝟙 _
  rcases eq_or_ne j i with hj | hj
  · subst hj
    rw [directionFunctor_map_self, mixMap, dif_pos rfl]
    simp
  · rw [directionFunctor_map_of_ne hj, mixMap, dif_neg hj, otherId]
    simp

/-- A map on all copies with the prescribed value over a pushed index restricts to it. -/
theorem restriction_eq (v : spreadAt i w T ⟶ A) {u : SegalGamma × (MultiSimplex n)ᵒᵖ}
    (p : w ⟶ u) (ψ : T ⟶ (A.directionFamily i).obj u)
    (hv : ∀ {x l} (z : ((spreadAt i w T).obj x).obj l) e, restrictIndex p e = spreadIndex z →
      (v.app x).app l z = (indexPush A e).app l ((ψ.app _).app l z.2.2))
    {a : SimplexCategoryᵒᵖ} {l : SimplexCategoryᵒᵖ} (t : (T.obj a).obj l) :
    (((A.directionFamily i).map p).app a).app l
      ((v.app (w.1, op ((directionFunctor i w.2.unop).obj a.unop))).app l
        (⟨𝟙 w.1⟩, (⟨otherId i w.2.unop a.unop⟩,
          (T.map (eqToHom (directionFunctor_obj_self a.unop)).op).app l t))) =
      (ψ.app a).app l t := by
  let m : op ((directionFunctor i w.2.unop).obj a.unop) ⟶
      op ((directionFunctor i u.2.unop).obj a.unop) :=
    (((directionFunctors i).map p.2.unop).app a.unop).op
  change ((A.map (Prod.mkHom p.1 (𝟙 (op ((directionFunctor i w.2.unop).obj a.unop)))) ≫
    A.map (Prod.mkHom (𝟙 u.1) m))).app l _ = _
  rw [← A.map_comp]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality _) l) _).symm.trans ?_
  refine (hv (x := (u.1, op ((directionFunctor i u.2.unop).obj a.unop))) _
    (𝟙 u.1, otherId i u.2.unop a.unop) ?_).trans ?_
  · refine Prod.ext ?_ (funext fun j ↦ ?_)
    · exact (Category.comp_id p.1).trans
        ((Category.id_comp _).trans (Category.comp_id p.1)).symm
    · change otherId i u.2.unop a.unop j ≫ p.2.unop j.1 =
        (dite _ _ _ ≫ 𝟙 _) ≫ otherId i w.2.unop a.unop j
      rw [dif_neg j.2, otherId, otherId]
      simp
  refine Eq.trans ?_ (indexPush_id ψ t)
  refine congrArg _ (congrArg _ ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (T.map_comp _ _) l) t).symm.trans ?_
  refine congrArg (fun f ↦ (T.map (Quiver.Hom.op f)).app l t) ?_
  change (((directionFunctors i).map p.2.unop).app a.unop i ≫ 𝟙 _) ≫
    eqToHom (directionFunctor_obj_self a.unop) = eqToHom _
  rw [Category.comp_id, directionFunctors_map_app_self]
  exact eqToHom_trans _ _

/-- In an injectively fibrant diagram compatible data on a weakly equivalent part and on the two
pushed indices extend. -/
theorem exists_lift_of_agreeOnCommon (hA : IsInjectivelyFibrant A) [Mono c]
    (hc : IsLevelwiseWeakEquivalence c)
    (hp₁ : ∀ x, Function.Injective (restrictIndex (i := i) (x := x) p₁))
    (hp₂ : ∀ x, Function.Injective (restrictIndex (i := i) (x := x) p₂))
    (h₁ : φ ≫ (A.directionFamily i).map p₁ = c ≫ ψ₁)
    (h₂ : φ ≫ (A.directionFamily i).map p₂ = c ≫ ψ₂)
    (h₀ : AgreeOnCommon A p₁ p₂ ψ₁ ψ₂) :
    ∃ L : T ⟶ (A.directionFamily i).obj w, c ≫ L = φ ∧
      L ≫ (A.directionFamily i).map p₁ = ψ₁ ∧ L ≫ (A.directionFamily i).map p₂ = ψ₂ := by
  obtain ⟨v, hv⟩ := exists_spreadValues hA hc hp₁ hp₂ h₁ h₂ h₀
  let v₁ : (alongDirection i w.2.unop).obj T ⟶ A.levels.obj w.1 :=
    { app := fun b ↦ CartesianMonoidalCategory.lift
        (SSet.const (X := ((alongDirection i w.2.unop).obj T).obj b)
          (Y := discreteSSet (ULift.{u} (w.1 ⟶ w.1))) ⟨𝟙 w.1⟩) (𝟙 _) ≫ v.app (w.1, b)
      naturality := fun b b' u ↦ by
        refine SSet.hom_ext fun l ↦ ?_
        ext t
        refine Eq.trans ?_ (ConcreteCategory.congr_hom
          (NatTrans.congr_app (v.naturality (Prod.mkHom (𝟙 w.1) u : (w.1, b) ⟶ (w.1, b'))) l) _)
        exact congrArg ((v.app (w.1, b')).app l)
            (Prod.ext (ULift.ext _ _ (Category.comp_id (𝟙 w.1)).symm) rfl) }
  let L : T ⟶ (A.directionFamily i).obj w := alongDirectionHomEquiv i w.2.unop T _ v₁
  refine ⟨L, ?_, ?_, ?_⟩
  · refine NatTrans.ext (funext fun a ↦ SSet.hom_ext fun l ↦ ?_)
    ext s
    refine (hv _ _ (Or.inl ⟨(S.map (eqToHom (directionFunctor_obj_self a.unop)).op).app l s,
      ConcreteCategory.congr_hom (NatTrans.congr_app (c.naturality _) l) s, rfl⟩)).trans ?_
    exact indexPush_id φ s
  all_goals
    refine NatTrans.ext (funext fun a ↦ SSet.hom_ext fun l ↦ ?_)
    ext t
  · exact restriction_eq v p₁ _ (fun z e he ↦ hv z _ (Or.inr (Or.inl ⟨e, he, rfl⟩))) t
  · exact restriction_eq v p₂ _ (fun z e he ↦ hv z _ (Or.inr (Or.inr ⟨e, he, rfl⟩))) t

variable (i A) in
/-- Restriction in a direction from the middle index of a square to the fibre product of the two
others. -/
noncomputable abbrev restrictionComparison (sq : p₁ ≫ q₁ = p₂ ≫ q₂) :
    (A.directionFamily i).obj w ⟶
      pullback ((A.directionFamily i).map q₁) ((A.directionFamily i).map q₂) :=
  pullback.lift ((A.directionFamily i).map p₁) ((A.directionFamily i).map p₂)
    (by rw [← Functor.map_comp, ← Functor.map_comp, sq])

/-- In an injectively fibrant diagram restriction along a square of indices cutting out the middle
one is an injective fibration onto the fibre product. -/
theorem isInjectiveFibration_restriction (hA : IsInjectivelyFibrant A) (sq : p₁ ≫ q₁ = p₂ ≫ q₂)
    (h : CutsOut i p₁ p₂ q₁ q₂) : IsInjectiveFibration (restrictionComparison i A sq) := by
  intro S T c hc hw
  refine ⟨fun {φ ψ} hsq ↦ ?_⟩
  have h₁ : φ ≫ (A.directionFamily i).map p₁ = c ≫ ψ ≫ pullback.fst _ _ := by
    simpa using hsq.w =≫ pullback.fst _ _
  have h₂ : φ ≫ (A.directionFamily i).map p₂ = c ≫ ψ ≫ pullback.snd _ _ := by
    simpa using hsq.w =≫ pullback.snd _ _
  have h₀ : AgreeOnCommon A p₁ p₂ (ψ ≫ pullback.fst _ _) (ψ ≫ pullback.snd _ _) := by
    intro x e₁ e₂ he l t
    obtain ⟨e₀, rfl, rfl⟩ := h.exists_common e₁ e₂ he
    exact (indexPush_restriction q₁ e₀ (ψ ≫ pullback.fst _ _) rfl t).symm.trans
      (indexPush_restriction q₂ e₀ (ψ ≫ pullback.snd _ _) (by simp [pullback.condition]) t)
  obtain ⟨L, hL, hL₁, hL₂⟩ :=
    exists_lift_of_agreeOnCommon hA hw h.injective₁ h.injective₂ h₁ h₂ h₀
  exact CommSq.HasLift.mk' ⟨L, hL, pullback.hom_ext (by simp [hL₁]) (by simp [hL₂])⟩

/-- Restriction in a direction at an ordinal is a map of the diagram. -/
theorem directionFamily_map_app {w w' : SegalGamma × (MultiSimplex n)ᵒᵖ} (p : w ⟶ w')
    (a : SimplexCategoryᵒᵖ) :
    ((A.directionFamily i).map p).app a =
      A.map (X := (w.1, op ((directionFunctor i w.2.unop).obj a.unop)))
        (Y := (w'.1, op ((directionFunctor i w'.2.unop).obj a.unop)))
        (p.1, (((directionFunctors i).map p.2.unop).app a.unop).op) := by
  change A.map (Prod.mkHom p.1 (𝟙 (op ((directionFunctor i w.2.unop).obj a.unop)))) ≫
    A.map (Prod.mkHom (𝟙 w'.1) (((directionFunctors i).map p.2.unop).app a.unop).op) = _
  rw [← A.map_comp]
  exact congrArg A.map (Prod.ext (Category.comp_id _) (Category.id_comp _))

/-- Restriction along a map of indices which embeds the corepresented diagram is an injective
fibration. -/
theorem isInjectiveFibration_map (hA : IsInjectivelyFibrant A)
    {w w' : SegalGamma × (MultiSimplex n)ᵒᵖ} (q : w ⟶ w')
    (hq : ∀ x, Function.Injective (restrictIndex (i := i) (x := x) q)) :
    IsInjectiveFibration ((A.directionFamily i).map q) := by
  have h : CutsOut i q q (𝟙 w') (𝟙 w') := by
    refine ⟨hq, hq, fun {x} e₁ e₂ he ↦ ⟨e₁, ?_, ?_⟩⟩
    · exact Prod.ext (Category.id_comp _) (funext fun l ↦ Category.comp_id _)
    · exact (Prod.ext (Category.id_comp _) (funext fun l ↦ Category.comp_id _) :
        restrictIndex (𝟙 w') e₁ = e₁).trans (hq x he)
  have hF := isInjectiveFibration_restriction hA rfl h
  have : IsIso (pullback.fst ((A.directionFamily i).map (𝟙 w'))
      ((A.directionFamily i).map (𝟙 w'))) := inferInstance
  intro S T c hc hw
  have := hF c hc hw
  rw [show (A.directionFamily i).map q = restrictionComparison i A rfl ≫
    pullback.fst ((A.directionFamily i).map (𝟙 w')) ((A.directionFamily i).map (𝟙 w')) from
      (pullback.lift_fst _ _ _).symm]
  infer_instance

end GammaSpace

end Canon
