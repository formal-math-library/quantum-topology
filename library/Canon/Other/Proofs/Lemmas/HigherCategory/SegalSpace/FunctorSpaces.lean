import Canon.Other.Proofs.HigherCategory.SegalSpace.FunctorCategory
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Core

/-!
# Spaces of maps out of products with shapes

Maps into the spaces of maps `P × Δ^k ⟶ C` are maps out of products with `P`. For the free diagram
on a level these spaces are that level. So for an injectively fibrant symmetric monoidal complete
`n`-fold Segal space `C` and any `P` they form an injectively fibrant complete Segal space in each
direction.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
    Opposite HomotopicalAlgebra

namespace Canon.GammaSpace

variable {n : ℕ} {P C : GammaSpace.{0} n} {X Y : MultiSimplicialSpace.{0} n}

/-- A multi-simplicial space as a diagram constant over Segal's category. -/
abbrev constantLevels (X : MultiSimplicialSpace.{0} n) : GammaSpace.{0} n :=
  CategoryTheory.Prod.snd _ _ ⋙ X

/-- The map out of the product given by a map into the spaces of maps. -/
noncomputable def homSpacesUncurry (φ : X ⟶ homSpaces P C) : P ⊗ constantLevels X ⟶ C where
  app p :=
    { app := fun l ↦ ↾fun z ↦ (((φ.app p.2).app l z.2).app p).app l
        ((z.1, 𝟙 p.2.unop), mapSpace.idSimplex l)
      naturality := fun l l' a ↦ by
        ext ⟨x, y⟩
        refine (congrArg (fun ψ ↦ (ψ.app p).app l'
          (((P.obj p).map a x, 𝟙 p.2.unop), mapSpace.idSimplex l'))
          (NatTrans.naturality_apply (φ.app p.2) a y)).trans ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply (((φ.app p.2).app l y).app p) a
          (((x, 𝟙 p.2.unop), mapSpace.idSimplex l) :
            ((P.obj p).obj l × (p.2.unop ⟶ p.2.unop)) × _))
        refine congrArg (((φ.app p.2).app l y).app p |>.app l') (Prod.ext rfl ?_)
        exact SSet.stdSimplex.objEquiv.injective
          ((Category.id_comp a.unop).trans (Category.comp_id a.unop).symm) }
  naturality p q g := by
    refine SSet.hom_ext fun l ↦ ?_
    ext ⟨x, y⟩
    refine (congrArg (fun ψ ↦ (ψ.app q).app l
      (((P.map g).app l x, 𝟙 q.2.unop), mapSpace.idSimplex l))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g.2) l) y)).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (((φ.app p.2).app l y).naturality g) l)
      (((x, 𝟙 p.2.unop), mapSpace.idSimplex l) :
        ((P.obj p).obj l × (p.2.unop ⟶ p.2.unop)) × _))
    refine congrArg (((φ.app p.2).app l y).app q |>.app l) (Prod.ext (Prod.ext rfl ?_) rfl)
    exact (Category.id_comp g.2.unop).trans (Category.comp_id g.2.unop).symm

/-- The map into the spaces of maps given by a map out of the product. -/
noncomputable def homSpacesCurry (ψ : P ⊗ constantLevels X ⟶ C) : X ⟶ homSpaces P C where
  app k :=
    { app := fun l ↦ ↾fun y ↦
        { app := fun p ↦
            { app := fun l' ↦ ↾fun z ↦ (ψ.app p).app l' (z.1.1,
                (X.map (Quiver.Hom.op (X := p.2.unop) (Y := k.unop) z.1.2)).app l'
                  ((X.obj k).map (SSet.stdSimplex.objEquiv z.2).op y))
              naturality := fun l₁ l₂ a ↦ by
                ext ⟨⟨x, g⟩, t⟩
                refine Eq.trans ?_ (NatTrans.naturality_apply (ψ.app p) a _)
                refine congrArg ((ψ.app p).app l₂) (Prod.ext rfl ?_)
                refine Eq.trans ?_ (NatTrans.naturality_apply (X.map g.op) a _)
                exact congrArg ((X.map g.op).app l₂) (ConcreteCategory.congr_hom
                  ((X.obj k).map_comp (SSet.stdSimplex.objEquiv t).op a) y) }
          naturality := fun p q g ↦ by
            refine SSet.hom_ext fun l₁ ↦ ?_
            ext ⟨⟨x, h⟩, t⟩
            refine Eq.trans ?_
              (ConcreteCategory.congr_hom (NatTrans.congr_app (ψ.naturality g) l₁) _)
            exact congrArg ((ψ.app q).app l₁) (Prod.ext rfl
              (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp h.op g.2) l₁) _)) }
      naturality := fun l₁ l₂ a ↦ by
        ext y
        refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l' ↦ ?_)
        ext ⟨⟨x, g⟩, t⟩
        exact congrArg (fun u ↦ (ψ.app p).app l' (x, (X.map g.op).app l' u))
          (ConcreteCategory.congr_hom
            ((X.obj k).map_comp a (SSet.stdSimplex.objEquiv t).op) y).symm }
  naturality k k' g := by
    refine SSet.hom_ext fun l ↦ ?_
    ext y
    refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l' ↦ ?_)
    ext ⟨⟨x, h⟩, t⟩
    refine congrArg ((ψ.app p).app l') (Prod.ext rfl ?_)
    refine (congrArg ((X.map h.op).app l')
      (NatTrans.naturality_apply (X.map g) (SSet.stdSimplex.objEquiv t).op y).symm).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp g h.op) l') _).symm

/-- Maps into the spaces of maps `P × Δ^k ⟶ C` are maps out of the product with `P`. -/
noncomputable def homSpacesEquiv (P C : GammaSpace.{0} n) (X : MultiSimplicialSpace.{0} n) :
    (X ⟶ homSpaces P C) ≃ (P ⊗ constantLevels X ⟶ C) where
  toFun := homSpacesUncurry
  invFun := homSpacesCurry
  left_inv φ := by
    refine NatTrans.ext (funext fun k ↦ SSet.hom_ext fun l ↦ ?_)
    ext y
    refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l' ↦ ?_)
    ext ⟨⟨x, g⟩, t⟩
    refine (congrArg (fun ψ ↦ (ψ.app p).app l' ((x, 𝟙 p.2.unop), mapSpace.idSimplex l'))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g.op) l') _).trans
        (congrArg ((homSpaces P C).map g.op |>.app l')
          (NatTrans.naturality_apply (φ.app k) (SSet.stdSimplex.objEquiv t).op y)))).trans ?_
    refine congrArg (((φ.app k).app l y).app p |>.app l') (Prod.ext (Prod.ext rfl ?_) ?_)
    · exact Category.id_comp g
    · exact SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv t))
  right_inv ψ := by
    refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦ ?_)
    ext ⟨x, y⟩
    refine congrArg ((ψ.app p).app l) (Prod.ext rfl ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id p.2) l) _).trans
      (ConcreteCategory.congr_hom ((X.obj p.2).map_id l) y)

/-- The correspondence is natural. -/
theorem homSpacesEquiv_comp (f : X ⟶ Y) (φ : Y ⟶ homSpaces P C) :
    homSpacesEquiv P C X (f ≫ φ) =
      P ◁ Functor.whiskerLeft _ f ≫ homSpacesEquiv P C Y φ :=
  rfl

/-- The spaces of maps into an injectively fibrant diagram form an injectively fibrant one. -/
theorem isInjectivelyFibrant_homSpaces (P : GammaSpace.{0} n) (hC : IsInjectivelyFibrant C) :
    IsInjectivelyFibrant (homSpaces P C) := by
  intro A B i hi hw u
  let i' := P ◁ Functor.whiskerLeft (CategoryTheory.Prod.snd SegalGamma _) i
  have (p : SegalGamma × (MultiSimplex n)ᵒᵖ) : Mono (i'.app p) := by
    have : Mono (i.app p.2) := (NatTrans.mono_iff_mono_app i).1 hi _
    refine ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _ ?_
      ((cancel_mono (i.app p.2)).1 ?_)⟩
    · exact ((congrArg (g ≫ ·) (whiskerLeft_fst _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((w =≫ fst _ _).trans
          ((Category.assoc _ _ _).trans (congrArg (h ≫ ·) (whiskerLeft_fst _ _))))))
    · exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (whiskerLeft_snd _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((w =≫ snd _ _).trans
          ((Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (whiskerLeft_snd _ _)).trans
            (Category.assoc _ _ _).symm)))))
  obtain ⟨v, hv⟩ := hC i' (NatTrans.mono_of_mono_app _)
    (fun p ↦ IsWeakEquivalence.whiskerLeft _ (hw p.2)) (homSpacesEquiv P C A u)
  refine ⟨(homSpacesEquiv P C B).symm v, (homSpacesEquiv P C A).injective ?_⟩
  rw [homSpacesEquiv_comp, Equiv.apply_symm_apply, hv]

/-- The mapping space into the spaces of maps is the mapping space out of the product. -/
noncomputable def mapSpaceHomSpacesIso (P C : GammaSpace.{0} n) (X : MultiSimplicialSpace.{0} n) :
    mapSpace X (homSpaces P C) ≅ mapSpace (P ⊗ constantLevels X) C :=
  NatIso.ofComponents (fun l ↦ ((homSpacesEquiv P C (X ⋙ tensorRight _)).trans
    { toFun := fun φ ↦
        (mapSpace.tensorAssocIso P (constantLevels X) (SSet.stdSimplex.obj l.unop)).hom ≫ φ
      invFun := fun φ ↦
        (mapSpace.tensorAssocIso P (constantLevels X) (SSet.stdSimplex.obj l.unop)).inv ≫ φ
      left_inv := fun φ ↦ Iso.inv_hom_id_assoc _ φ
      right_inv := fun φ ↦ Iso.hom_inv_id_assoc _ φ }).toIso)
    fun {l l'} a ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ by
      refine (congrArg (_ ≫ ·) (homSpacesEquiv_comp _ φ)).trans ?_
      refine (Category.assoc _ _ _).symm.trans
        (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
      exact NatTrans.ext (funext fun p ↦ (associator_naturality_right _ _ _).symm)

/-- The correspondence respects restriction. -/
theorem mapSpaceHomSpacesIso_precomp (f : X ⟶ Y) (P C : GammaSpace.{0} n) :
    mapSpace.precomp f (homSpaces P C) ≫ (mapSpaceHomSpacesIso P C X).hom =
      (mapSpaceHomSpacesIso P C Y).hom ≫
        mapSpace.precomp (P ◁ Functor.whiskerLeft (CategoryTheory.Prod.snd _ _) f) C :=
  SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ by
    refine (congrArg (_ ≫ ·) (homSpacesEquiv_comp _ φ)).trans ?_
    refine (Category.assoc _ _ _).symm.trans
      (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
    exact NatTrans.ext (funext fun p ↦ (associator_naturality_middle _ _ _).symm)

/-- Restriction into the spaces of maps is a weak equivalence exactly when restriction along the
product is one. -/
theorem isWeakEquivalence_precomp_homSpaces_iff (f : X ⟶ Y) :
    IsWeakEquivalence (mapSpace.precomp f (homSpaces P C)) ↔ IsWeakEquivalence
      (mapSpace.precomp (P ◁ Functor.whiskerLeft (CategoryTheory.Prod.snd _ _) f) C) := by
  rw [← IsWeakEquivalence.comp_iff_left
      (IsWeakEquivalence.of_isIso (mapSpaceHomSpacesIso P C X).hom),
    mapSpaceHomSpacesIso_precomp,
    IsWeakEquivalence.comp_iff_right
      (IsWeakEquivalence.of_isIso (mapSpaceHomSpacesIso P C Y).hom)]

/-- The diagram corepresented by `⟨m⟩`, constant in the other indices. -/
abbrev freeLevel (n m : ℕ) : GammaSpace.{0} n :=
  CategoryTheory.Prod.fst _ _ ⋙ mapSpace.corep (SegalGamma.mk m)

/-- The product of a free diagram with a shape is corepresentable. -/
def freeLevelShapeIso (m : ℕ) (k : (MultiSimplex n)ᵒᵖ) :
    freeLevel n m ⊗ shape k.unop ≅
      mapSpace.corep ((SegalGamma.mk m, k) : SegalGamma × (MultiSimplex n)ᵒᵖ) :=
  NatIso.ofComponents
    (fun p ↦
      { hom := { app := fun l ↦ ↾fun x ↦
            ((x.1, x.2.op) : (SegalGamma.mk m, k) ⟶ p) }
        inv := { app := fun l ↦ ↾fun x ↦ (x.1, x.2.unop) } })
    fun {p q} g ↦ SSet.hom_ext fun l ↦ by ext x; rfl

/-- The spaces of maps out of a free diagram form a level. -/
noncomputable def homSpacesFreeIso (m : ℕ) (C : GammaSpace.{0} n) :
    homSpaces (freeLevel n m) C ≅ C.level m :=
  NatIso.ofComponents (fun k ↦ mapSpace.isoOfIso (freeLevelShapeIso m k) C ≪≫
    mapSpace.evalCorep _ C) fun {k k'} g ↦ by
      refine SSet.hom_ext fun l ↦ ?_
      ext φ
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality
        ((𝟙 (SegalGamma.mk m), g) : (SegalGamma.mk m, k) ⟶ (SegalGamma.mk m, k'))) l) _)
      refine congrArg ((φ.app _).app l) (Prod.ext (Prod.ext ?_ ?_) rfl)
      · exact (Category.id_comp _).symm
      · change 𝟙 k'.unop ≫ g.unop = g.unop ≫ 𝟙 k.unop; simp

/-- The levels of an injectively fibrant diagram are injectively fibrant. -/
theorem isInjectivelyFibrant_level (hC : IsInjectivelyFibrant C) (m : ℕ) :
    IsInjectivelyFibrant (C.level m) := by
  intro A B i hi hw u
  obtain ⟨v, hv⟩ := isInjectivelyFibrant_homSpaces (freeLevel n m) hC i hi hw
    (u ≫ (homSpacesFreeIso m C).inv)
  exact ⟨v ≫ (homSpacesFreeIso m C).hom, by rw [reassoc_of% hv, Iso.inv_hom_id, Category.comp_id]⟩

/-- Restriction into the spaces of maps is a weak equivalence as soon as restriction along the
products with all multi-simplicial spaces is one into each level. -/
theorem isWeakEquivalence_precomp_homSpaces (hC : IsInjectivelyFibrant C) {f : X ⟶ Y}
    (h : ∀ m (W : MultiSimplicialSpace.{0} n),
      IsWeakEquivalence (mapSpace.precomp (W ◁ f) (C.level m))) (P : GammaSpace.{0} n) :
    IsWeakEquivalence (mapSpace.precomp f (homSpaces P C)) := by
  rw [isWeakEquivalence_precomp_homSpaces_iff]
  let g := Functor.whiskerLeft (CategoryTheory.Prod.snd SegalGamma _) f
  have weq : ∀ {Q R : GammaSpace.{0} n} (e : Q ≅ R),
      IsWeakEquivalence (mapSpace.precomp e.hom C) := fun e ↦
    mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun p ↦ IsWeakEquivalence.of_isIso (e.hom.app p)) hC
  have hj : ∀ j, IsWeakEquivalence (mapSpace.precomp (g ▷ mapSpace.corep j) C) := by
    rintro ⟨⟨m⟩, l⟩
    let e : ∀ T : MultiSimplicialSpace.{0} n, constantLevels T ⊗
        mapSpace.corep ((SegalGamma.mk m, l) : SegalGamma × (MultiSimplex n)ᵒᵖ) ≅
          freeLevel n m ⊗ constantLevels (mapSpace.corep l ⊗ T) := fun T ↦
      NatIso.ofComponents
        (fun p ↦
          { hom := { app := fun i ↦ ↾fun x ↦ (x.2.1, (x.2.2, x.1)) }
            inv := { app := fun i ↦ ↾fun x ↦ (x.2.2, (x.1, x.2.1)) } })
        fun {p q} u ↦ SSet.hom_ext fun i ↦ by ext x; rfl
    have he : g ▷ mapSpace.corep ((SegalGamma.mk m, l) : SegalGamma × (MultiSimplex n)ᵒᵖ) =
        (e X).hom ≫ freeLevel n m ◁ Functor.whiskerLeft _ (mapSpace.corep l ◁ f) ≫ (e Y).inv := by
      refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun i ↦ ?_)
      ext x
      rfl
    have h₁ : IsWeakEquivalence (mapSpace.precomp (mapSpace.corep l ◁ f)
        (homSpaces (freeLevel n m) C)) := by
      let ι := homSpacesFreeIso m C
      have hι : ∀ T, IsWeakEquivalence (mapSpace.postcomp T ι.hom) := fun T ↦
        mapSpace.isWeakEquivalence_postcomp_of_levelwise
          (fun k ↦ IsWeakEquivalence.of_isIso (ι.hom.app k))
          (isInjectivelyFibrant_homSpaces _ hC) (isInjectivelyFibrant_level hC m) T
      refine (IsWeakEquivalence.comp_iff_left (hι _)).1 ?_
      have c : mapSpace.precomp (mapSpace.corep l ◁ f) (homSpaces (freeLevel n m) C) ≫
          mapSpace.postcomp _ ι.hom =
            mapSpace.postcomp _ ι.hom ≫ mapSpace.precomp (mapSpace.corep l ◁ f) (C.level m) :=
        SSet.hom_ext fun i ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
          Category.assoc (Functor.whiskerRight (mapSpace.corep l ◁ f)
            (tensorRight (SSet.stdSimplex.obj i.unop))) φ ι.hom
      rw [c]
      exact (hι _).comp (h m _)
    rw [he, mapSpace.precomp_comp, mapSpace.precomp_comp]
    exact ((weq (e Y).symm).comp ((isWeakEquivalence_precomp_homSpaces_iff _).1 h₁)).comp
      (weq (e X))
  have := mapSpace.isWeakEquivalence_precomp_whiskerRight hC
    (fun j ↦ (mapSpace.isWeakEquivalence_precomp_whiskerRight_corep_iff g C j).2 (hj j)) P
  rw [show P ◁ g = (β_ _ _).hom ≫ g ▷ P ≫ (β_ _ _).hom by simp,
    mapSpace.precomp_comp, mapSpace.precomp_comp]
  exact ((weq (β_ (constantLevels Y) P)).comp this).comp (weq (β_ P (constantLevels X)))

/-- A map restricting invertibly in a direction of all exponentials of the levels restricts
invertibly in that direction of the spaces of maps. -/
theorem restrictionEquivalences_direction_homSpaces (hC : IsInjectivelyFibrant C)
    {K L : SSet.{0}} (c : K ⟶ L) [Mono c] (i : Fin n) (k : MultiSimplex n)
    (h : ∀ m (W : MultiSimplicialSpace.{0} n),
      (MultiSimplicialSpace.direction (diagramExp W (C.level m)) i k).restrictionEquivalences c)
    (P : GammaSpace.{0} n) :
    ((homSpaces P C).direction i k).restrictionEquivalences c := by
  let f := (MultiSimplicialSpace.alongDirection i k).map (discreteSpaceMap c)
  have : Mono (discreteSpaceMap c) := mono_discreteSpaceMap c
  have : Mono f := MultiSimplicialSpace.mono_alongDirection_map (discreteSpaceMap c)
  have hm : ∀ (Z : MultiSimplicialSpace.{0} n), IsInjectivelyFibrant Z →
      ((Z.direction i k).restrictionEquivalences c ↔
        IsWeakEquivalence (mapSpace.precomp f Z)) := fun Z hZ ↦ by
    have := mapSpace.fibration_precomp f hZ
    have := mapSpace.kanComplex (X := (MultiSimplicialSpace.alongDirection i k).obj
      (discreteSpace K)) hZ
    exact ⟨fun h ↦ .of_rlp ((MultiSimplicialSpace.rlp_precomp_alongDirection _ Z _).2 h),
      fun h ↦ (MultiSimplicialSpace.rlp_precomp_alongDirection _ Z _).1 h.rlp_of_fibration⟩
  refine (hm _ (isInjectivelyFibrant_homSpaces P hC)).2
    (isWeakEquivalence_precomp_homSpaces hC (fun m W ↦ ?_) P)
  exact (mapSpace.isWeakEquivalence_precomp_diagramExp_iff f W _).1
    ((hm _ (isInjectivelyFibrant_diagramExp W (isInjectivelyFibrant_level hC m))).1 (h m W))

/-- Into an injectively fibrant symmetric monoidal complete `n`-fold Segal space the spaces of maps
form a complete Segal space in each direction. -/
theorem isCompleteSegalSpace_direction_homSpaces
    (hC : C.IsSymmetricMonoidalCompleteNFoldSegalSpace) (hC' : IsInjectivelyFibrant C)
    (P : GammaSpace.{0} n) (i : Fin n) (k : MultiSimplex n) :
    ((homSpaces P C).direction i k).IsCompleteSegalSpace := by
  have hU := isInjectivelyFibrant_homSpaces P hC'
  have hF := MultiSimplicialSpace.isDiscretelyFibrant_direction hU i k
  let E : ℕ → MultiSimplicialSpace.{0} n → SimplicialSpace := fun m W ↦
    MultiSimplicialSpace.direction (diagramExp W (C.level m)) i k
  have hW : ∀ m W, (E m W).IsCompleteSegalSpace := fun m W ↦
    (hC.isComplete m).isCompleteSegalSpace_direction_diagramExp
      (isInjectivelyFibrant_level hC' m) W i k
  have hFW : ∀ m W, (E m W).IsDiscretelyFibrant := fun m W ↦
    MultiSimplicialSpace.isDiscretelyFibrant_direction
      (isInjectivelyFibrant_diagramExp W (isInjectivelyFibrant_level hC' m)) i k
  have hK : ∀ a, SSet.KanComplex (((homSpaces P C).direction i k).obj a) := fun a ↦
    hU.kanComplex_obj _
  have hS : ((homSpaces P C).direction i k).IsSegalSpace := by
    refine ⟨hK, fun a b ↦ (hF.isHomotopyPullback_iff hK a b).2 ?_⟩
    obtain ⟨e⟩ := SimplicialSpace.nonempty_arrowIso_spineMap ((homSpaces P C).direction i k) a b
    refine (MorphismProperty.rlp _).arrow_mk_iso_iff e |>.1 ?_
    refine restrictionEquivalences_direction_homSpaces hC' _ i k (fun m W ↦ ?_) P
    obtain ⟨e'⟩ := SimplicialSpace.nonempty_arrowIso_spineMap (E m W) a b
    exact (MorphismProperty.rlp _).arrow_mk_iso_iff e' |>.2
      (((hFW m W).isHomotopyPullback_iff (hW m W).isKan a b).1 ((hW m W).segal a b))
  refine (hF.isCompleteSegalSpace_iff hS).2 ?_
  exact restrictionEquivalences_direction_homSpaces hC' _ i k
    (fun m W ↦ ((hFW m W).isCompleteSegalSpace_iff (hW m W).toIsSegalSpace).1 (hW m W)) P

end Canon.GammaSpace
