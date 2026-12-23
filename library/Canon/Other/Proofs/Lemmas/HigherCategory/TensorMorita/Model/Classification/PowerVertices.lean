import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.ExponentialRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.BaseChange
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ConstantExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Restriction

/-!
# Vertices of powers with pinned ends

The vertices of the power of a simplicial space by a simplicial set are the maps into its
vertices. So for a part of a simplicial space, the power whose values at the vertices of the
shape lie in that part has as vertices the maps pinned to the vertices of the part. In an
injectively fibrant simplicial space this pinned power is discretely fibrant with the part.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

attribute [local instance] Functor.functorCategoryMonoidalClosed

/-- The maps with values at vertices in a subcomplex are the fibre product of all maps and the maps
out of the vertices into it. -/
theorem exists_isPullback_pinnedMaps {S D : SSet.{u}} (j : D ⟶ S) [Mono j] (T : S.Subcomplex)
    (hT : SSet.Subcomplex.range j = T) (P : SSet.{u}) :
    ∃ q : (pinnedMaps T P : SSet.{u}) ⟶ (ihom (vertexPart P : SSet.{u})).obj D,
      IsPullback (pinnedMaps T P).ι q ((MonoidalClosed.pre (vertexPart P).ι).app S)
        ((ihom (vertexPart P : SSet.{u})).map j) := by
  subst hT
  have : ∀ l, Mono (j.app l) := fun l ↦ inferInstance
  let j' : D ⟶ (SSet.Subcomplex.range j : SSet.{u}) := SSet.Subcomplex.toRange j
  have : IsIso j' := by
    have : Mono j' := mono_of_mono_fac (SSet.Subcomplex.toRange_ι j)
    exact isIso_of_mono_of_epi _
  have hj : inv j' ≫ j = (SSet.Subcomplex.range j).ι := (IsIso.inv_comp_eq _).2
    (SSet.Subcomplex.toRange_ι j).symm
  let T := SSet.Subcomplex.range j
  have mem : ∀ {A : SSet.{u}} (u : A ⟶ (ihom P).obj S),
      SSet.Subcomplex.range u ≤ pinnedMaps T P ↔ SSet.Subcomplex.range
        ((vertexPart P).ι ▷ A ≫ uncurry u) ≤ T := fun {A} u ↦ by
    rw [range_le_pinnedMaps_iff]
    constructor
    · rintro h l _ ⟨⟨x, a⟩, rfl⟩
      refine h (theVertex x) l ⟨a, ?_⟩
      exact congrArg (fun z ↦ (uncurry u).app l (z, a)) (map_theVertex x)
    · rintro h p l _ ⟨a, rfl⟩
      exact h l ⟨((⟨_, p, rfl⟩ : (vertexPart P : SSet.{u}).obj l), a), rfl⟩
  let w : (vertexPart P : SSet.{u}) ⊗ (pinnedMaps T P : SSet.{u}) ⟶ (T : SSet.{u}) :=
    SSet.Subcomplex.lift ((vertexPart P).ι ▷ _ ≫ uncurry (pinnedMaps T P).ι)
      ((mem _).1 fun _ _ ⟨y, hy⟩ ↦ hy ▸ y.2)
  refine ⟨curry (w ≫ inv j'), .of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
    (fun s ↦ SSet.Subcomplex.lift s.fst ((mem _).2 ?_)) (fun s ↦ SSet.Subcomplex.lift_ι _ _)
    (fun s ↦ ?_) fun s m hm _ ↦ ?_)⟩
  · apply uncurry_injective
    rw [uncurry_pre_app, uncurry_natural_right, uncurry_curry, Category.assoc, hj]
    exact (SSet.Subcomplex.lift_ι _ _).symm
  · have e := congrArg uncurry s.condition
    rw [uncurry_pre_app, uncurry_natural_right] at e
    rw [e]
    rintro l _ ⟨z, rfl⟩
    exact ⟨_, rfl⟩
  · have : Mono ((ihom (vertexPart P : SSet.{u})).map j) := inferInstance
    refine (cancel_mono ((ihom (vertexPart P : SSet.{u})).map j)).1 ?_
    have key : ∀ (g : s.pt ⟶ (pinnedMaps T P : SSet.{u})), g ≫ (pinnedMaps T P).ι = s.fst →
        (g ≫ curry (w ≫ inv j')) ≫ (ihom (vertexPart P : SSet.{u})).map j =
          s.fst ≫ (MonoidalClosed.pre (vertexPart P).ι).app S := fun g hg ↦ by
      apply uncurry_injective
      rw [uncurry_pre_app, ← hg, uncurry_natural_right, uncurry_natural_left, uncurry_natural_left,
        uncurry_curry, Category.assoc, Category.assoc, hj, ← whisker_exchange_assoc]
      exact congrArg (_ ◁ g ≫ ·) (SSet.Subcomplex.lift_ι _ _)
    exact (key _ (SSet.Subcomplex.lift_ι _ _)).trans s.condition
  · rw [← cancel_mono (pinnedMaps T P).ι, hm, SSet.Subcomplex.lift_ι]

namespace SimplicialSpace

variable {P P' : SSet.{u}} {R R' D : SimplicialSpace.{u}}

/-- Pairs of simplices and vertices as vertices of the product. -/
def discreteTensorVertices (P : SSet.{u}) (W : SimplicialSpace.{u}) :
    P ⊗ W.levelVertices ⟶ levelVertices (discreteSpace P ⊗ W) where
  app _ := ↾fun z ↦ z
  naturality _ _ _ := rfl

/-- The vertices of a power as maps into the vertices. -/
noncomputable def powerVertices (P : SSet.{u}) (R : SimplicialSpace.{u}) :
    (R.power P).levelVertices ⟶ (ihom P).obj R.levelVertices :=
  curry (discreteTensorVertices P _ ≫ levelVerticesMap ((ihom.ev (discreteSpace P)).app R))

/-- The vertices of a power are natural in the simplicial space. -/
@[reassoc]
theorem powerVertices_map (P : SSet.{u}) (F : R ⟶ R') :
    levelVerticesMap ((ihom (discreteSpace P)).map F) ≫ powerVertices P R' =
      powerVertices P R ≫ (ihom P).map (levelVerticesMap F) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_right, powerVertices, powerVertices, uncurry_curry,
    uncurry_curry]
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (ihom.ev_naturality (discreteSpace P) F) l) (op ⦋0⦌)) z

/-- The vertices of a power are natural in the shape. -/
@[reassoc]
theorem powerVertices_pre (c : P ⟶ P') (R : SimplicialSpace.{u}) :
    levelVerticesMap ((MonoidalClosed.pre (discreteSpaceMap c)).app R) ≫ powerVertices P R =
      powerVertices P' R ≫ (MonoidalClosed.pre c).app R.levelVertices := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app, powerVertices, powerVertices, uncurry_curry,
    uncurry_curry]
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (MonoidalClosed.id_tensor_pre_app_comp_ev (discreteSpaceMap c) R) l) (op ⦋0⦌)) z

/-- The vertices of a power are the maps into the vertices. -/
instance isIso_powerVertices (P : SSet.{u}) (R : SimplicialSpace.{u}) :
    IsIso (powerVertices P R) := by
  refine isIso_of_yoneda_map_bijective _ fun A ↦ ?_
  let e : (A ⟶ (R.power P).levelVertices) ≃ (A ⟶ (ihom P).obj R.levelVertices) :=
    (discreteHomEquiv A _).symm.trans <|
      ((ihom.adjunction (discreteSpace P)).homEquiv _ _).symm.trans <|
        ((discreteTensorIso P A).homCongr (Iso.refl R)).trans <|
          (discreteHomEquiv (P ⊗ A) R).trans ((ihom.adjunction P).homEquiv _ _)
  convert e.bijective using 1
  funext u
  obtain ⟨φ, rfl⟩ := (discreteHomEquiv A _).surjective u
  apply uncurry_injective
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [uncurry_natural_left, powerVertices, uncurry_curry]
  refine Eq.trans ?_ (uncurry_curry _).symm
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  rfl

variable {ι : D ⟶ R} {M : SimplicialSpace.{u}} {p₁ : M ⟶ R.power P}
  {p₂ : M ⟶ D.power (vertexPart P : SSet.{u})}

/-- The pinned power of an injectively fibrant simplicial space is discretely fibrant with the
part its vertices are pinned to. -/
theorem isDiscretelyFibrant_of_isPullback_power
    (sq : IsPullback p₁ p₂ ((MonoidalClosed.pre (discreteSpaceMap (vertexPart P).ι)).app R)
      ((ihom (discreteSpace (vertexPart P : SSet.{u}))).map ι))
    (hR : IsInjectivelyFibrant R) (hD : D.IsDiscretelyFibrant) : M.IsDiscretelyFibrant :=
  have := mono_discreteSpaceMap (vertexPart P).ι
  ((IsDiscreteFibration.of_isInjectiveFibration
    (isInjectiveFibration_pre (discreteSpaceMap (vertexPart P).ι) hR)).of_isPullback
      sq).isDiscretelyFibrant (hD.power _)

/-- The vertices of the pinned power are the maps pinned to the vertices of the part. -/
theorem exists_iso_pinnedMaps
    (sq : IsPullback p₁ p₂ ((MonoidalClosed.pre (discreteSpaceMap (vertexPart P).ι)).app R)
      ((ihom (discreteSpace (vertexPart P : SSet.{u}))).map ι))
    [Mono ι] (T : R.levelVertices.Subcomplex)
    (hT : SSet.Subcomplex.range (levelVerticesMap ι) = T) :
    ∃ e : M.levelVertices ≅ (pinnedMaps T P : SSet.{u}),
      e.hom ≫ (pinnedMaps T P).ι = levelVerticesMap p₁ ≫ powerVertices P R := by
  have : Mono (levelVerticesMap ι) := inferInstanceAs (Mono (verticesFunctor.map ι))
  obtain ⟨q, hq⟩ := exists_isPullback_pinnedMaps (levelVerticesMap ι) T hT P
  have h : IsPullback (levelVerticesMap p₁ ≫ powerVertices P R)
      (levelVerticesMap p₂ ≫ powerVertices (vertexPart P : SSet.{u}) D)
      ((MonoidalClosed.pre (vertexPart P).ι).app R.levelVertices)
      ((ihom (vertexPart P : SSet.{u})).map (levelVerticesMap ι)) :=
    (sq.map verticesFunctor).of_iso (Iso.refl _) (asIso (powerVertices P R))
      (asIso (powerVertices (vertexPart P : SSet.{u}) D))
      (asIso (powerVertices (vertexPart P : SSet.{u}) R))
      (Category.id_comp _).symm (Category.id_comp _).symm
      (powerVertices_pre (vertexPart P).ι R) (powerVertices_map _ ι)
  exact ⟨h.isoIsPullback _ _ hq, h.isoIsPullback_hom_fst _ _ hq⟩

end SimplicialSpace

end Canon
