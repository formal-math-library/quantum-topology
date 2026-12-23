/-
Fusion and braiding of the excitations of objects of the centre.
-/
import Canon.Lemmas.StringNet.BulkFusion.CenterExcitation

/-!
# Fusion and braiding of the excitations of the centre

* `StringNet.BulkFusion.centerFusion`: composing exhibits the excitation of `F ⊗ G` as the
  fusion of those of `F` and `G`.
* `StringNet.BulkFusion.centerUnitIso`: the excitation of the unit is the vacuum.
* `StringNet.BulkFusion.centerExcitationFunctor_full`: the functor from the centre is full and
  faithful.
* `StringNet.BulkFusion.centerFusion_braiding`: the braiding of the centre is the exchange of
  two excitations.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

noncomputable section

namespace StringNet.BulkFusion

attribute [local instance] twoSidedLeftAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (k : Type w) [Field k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C]

/-- The underlying object of an object of the centre. -/
abbrev carrier (Z : DrinfeldCenter C) : C := (DrinfeldCenter.forget C).obj Z

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Passing two objects in turn is passing their product. -/
theorem passage_tensor (F G : DrinfeldCenter C) (x y c : C) :
    passage G x y (c ⊗ carrier F) ≫ passage F x y c ▷ carrier G ≫ (α_ _ _ _).hom =
      (x ◁ (α_ c _ _).hom) ▷ y ≫ passage (F ⊗ G) x y c := by
  simp only [passage, DrinfeldCenter.halfBraiding_tensorObj, DrinfeldCenter.forget_obj_tensor]
  monoidal

/-- Two states joined along their common label. -/
def joinMap (X Y a b c : C) : (b ⟶ c ⊗ X) →ₗ[k] (a ⟶ b ⊗ Y) →ₗ[k] (a ⟶ c ⊗ X ⊗ Y) :=
  LinearMap.mk₂ k (fun e e' => e' ≫ e ▷ Y ≫ (α_ c X Y).hom) (by simp) (by simp) (by simp)
    (by simp)

/-- The pairing `e, e' ↦ e' ≫ e ▷ G` exhibits the excitation of `F ⊗ G` as the fusion of those
of `F` and `G`. -/
def centerFusion (F G : DrinfeldCenter C) :
    BoundaryExcitation.Fusion (centerExcitation F k) (centerExcitation G k)
      (centerExcitation (F ⊗ G) k) where
  pairing a b c := joinMap k (carrier F) (carrier G) a b c
  pairing_mapLeft b c f := fun (e : b ⟶ c ⊗ carrier F) e' => Category.assoc f e' _
  pairing_mapRight a b {c c'} g := fun (e : b ⟶ c ⊗ carrier F) (e' : a ⟶ b ⊗ carrier G) => by
    change e' ≫ (e ≫ g ▷ _) ▷ _ ≫ (α_ c' _ _).hom =
      (e' ≫ e ▷ _ ≫ (α_ c _ _).hom) ≫ g ▷ (carrier F ⊗ carrier G)
    monoidal
  balanced a {b b'} c f := fun (e : b' ⟶ c ⊗ carrier F) (e' : a ⟶ b ⊗ carrier G) => by
    change (e' ≫ f ▷ _) ≫ e ▷ _ ≫ _ = e' ≫ (f ≫ e) ▷ _ ≫ _
    simp
  pairing_strip p a b c := fun (e : b ⟶ c ⊗ carrier F) (e' : a ⟶ b ⊗ carrier G) => by
    change ((p.1 ◁ e') ▷ p.2.unmop ≫ passage G p.1 p.2.unmop b) ≫
        ((p.1 ◁ e) ▷ p.2.unmop ≫ passage F p.1 p.2.unmop c) ▷ _ ≫ (α_ _ _ _).hom =
      (p.1 ◁ (e' ≫ e ▷ _ ≫ (α_ c _ _).hom)) ▷ p.2.unmop ≫ passage (F ⊗ G) p.1 p.2.unmop c
    rw [comp_whiskerRight, Category.assoc, Category.assoc, ← passage_natural_label_assoc,
      passage_tensor]
    monoidal
  universal a c N ν hν := by
    let i : (c ⊗ carrier F) ⊗ carrier G ≅ c ⊗ carrier F ⊗ carrier G := α_ _ _ _
    let j : (a ⟶ c ⊗ carrier F ⊗ carrier G) →ₗ[k] (a ⟶ (c ⊗ carrier F) ⊗ carrier G) :=
      Linear.rightComp k a i.inv
    refine ⟨(ν (c ⊗ carrier F) (𝟙 _)) ∘ₗ j, fun b (e : b ⟶ c ⊗ carrier F)
      (e' : a ⟶ b ⊗ carrier G) => ?_, fun h hh => LinearMap.ext fun
      (z : a ⟶ c ⊗ carrier F ⊗ carrier G) => ?_⟩
    · change ν (c ⊗ carrier F) (𝟙 _) ((e' ≫ e ▷ _ ≫ i.hom) ≫ i.inv) = ν b e e'
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      refine (hν e (𝟙 (c ⊗ carrier F)) e').trans ?_
      exact congrArg (fun t => ν b t e') (Category.comp_id e)
    · refine Eq.trans ?_ (hh (c ⊗ carrier F) (𝟙 _) (z ≫ i.inv))
      change h z = h ((z ≫ i.inv) ≫ 𝟙 _ ▷ _ ≫ i.hom)
      simp

variable (C) in
/-- The excitation of the unit of the centre is the vacuum. -/
def centerUnitIso :
    centerExcitation (𝟙_ (DrinfeldCenter C)) k ≅
      BoundaryExcitation.vacuum k (C × Cᴹᵒᵖ) C where
  hom :=
    { app := fun a b => Linear.rightComp k a (ρ_ b).hom
      mapLeft_app := fun _ f e => Category.assoc f e _
      mapRight_app := fun a b b' g => fun (e : a ⟶ b ⊗ 𝟙_ C) => by
        change (e ≫ g ▷ 𝟙_ C) ≫ (ρ_ b').hom = (e ≫ (ρ_ b).hom) ≫ g
        monoidal
      strip_app := fun p a b => fun (e : a ⟶ b ⊗ 𝟙_ C) => by
        change ((p.1 ◁ e) ▷ p.2.unmop ≫ passage (𝟙_ (DrinfeldCenter C)) p.1 p.2.unmop b) ≫
            (ρ_ _).hom = (p.1 ◁ (e ≫ (ρ_ b).hom)) ▷ p.2.unmop
        simp only [passage, DrinfeldCenter.halfBraiding_unit, DrinfeldCenter.forget_obj_unit,
          Iso.trans_hom, Iso.symm_hom]
        monoidal }
  inv :=
    { app := fun a b => Linear.rightComp k a (ρ_ b).inv
      mapLeft_app := fun _ f e => Category.assoc f e _
      mapRight_app := fun a b b' g => fun (e : a ⟶ b) => by
        change (e ≫ g) ≫ (ρ_ b').inv = (e ≫ (ρ_ b).inv) ≫ g ▷ 𝟙_ C
        monoidal
      strip_app := fun p a b => fun (e : a ⟶ b) => by
        change (p.1 ◁ e) ▷ p.2.unmop ≫ (ρ_ _).inv =
          (p.1 ◁ (e ≫ (ρ_ b).inv)) ▷ p.2.unmop ≫
            passage (𝟙_ (DrinfeldCenter C)) p.1 p.2.unmop b
        simp only [passage, DrinfeldCenter.halfBraiding_unit, DrinfeldCenter.forget_obj_unit,
          Iso.trans_hom, Iso.symm_hom]
        monoidal }
  hom_inv_id := BoundaryExcitation.Hom.ext (funext₂ fun a b => LinearMap.ext fun
    (e : a ⟶ b ⊗ 𝟙_ C) => by
      change (e ≫ (ρ_ b).hom) ≫ (ρ_ b).inv = e
      simp)
  inv_hom_id := BoundaryExcitation.Hom.ext (funext₂ fun a b => LinearMap.ext fun
    (e : a ⟶ b) => by
      change (e ≫ (ρ_ b).inv) ≫ (ρ_ b).hom = e
      simp)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C] in
/-- A morphism of excitations commutes with the string from the left. -/
theorem stripLeft_app {E E' : BoundaryExcitation k (C × Cᴹᵒᵖ) C} (η : E ⟶ E') (x a b : C)
    (e : E.obj a b) :
    η.app (x ⊗ a) (x ⊗ b) (stripLeft E x a b e) = stripLeft E' x a b (η.app a b e) := by
  change η.app (x ⊗ a) (x ⊗ b) (E.mapRight (x ⊗ a) (ρ_ (x ⊗ b)).hom
    (E.mapLeft _ (ρ_ (x ⊗ a)).inv (E.strip (x, mop (𝟙_ C)) a b e))) = _
  rw [η.mapRight_app]
  refine congrArg _ ((η.mapLeft_app _ _ _).trans (congrArg _ ?_))
  exact η.strip_app (x, mop (𝟙_ C)) a b e

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C] in
/-- A morphism of excitations commutes with the string from the right. -/
theorem stripRight_app {E E' : BoundaryExcitation k (C × Cᴹᵒᵖ) C} (η : E ⟶ E') (y a b : C)
    (e : E.obj a b) :
    η.app (a ⊗ y) (b ⊗ y) (stripRight E y a b e) = stripRight E' y a b (η.app a b e) := by
  change η.app (a ⊗ y) (b ⊗ y) (E.mapRight (a ⊗ y) ((λ_ b).hom ▷ y)
    (E.mapLeft _ ((λ_ a).inv ▷ y) (E.strip (𝟙_ C, mop y) a b e))) = _
  rw [η.mapRight_app]
  refine congrArg _ ((η.mapLeft_app _ _ _).trans (congrArg _ ?_))
  exact η.strip_app (𝟙_ C, mop y) a b e

variable (C)

/-- The functor from the centre to excitations is faithful. -/
instance centerExcitationFunctor_faithful : (centerExcitationFunctor C k).Faithful where
  map_injective {F G} f g h := by
    refine DrinfeldCenter.hom_ext ?_
    have h' : (λ_ (carrier F)).inv ≫ 𝟙_ C ◁ (DrinfeldCenter.forget C).map f =
        (λ_ (carrier F)).inv ≫ 𝟙_ C ◁ (DrinfeldCenter.forget C).map g :=
      congrArg (fun t => BoundaryExcitation.Hom.app t _ (𝟙_ C) (λ_ (carrier F)).inv) h
    simpa only [id_whiskerLeft, Iso.inv_hom_id_assoc, cancel_mono] using h'

/-- The functor from the centre to excitations is full. -/
instance centerExcitationFunctor_full : (centerExcitationFunctor C k).Full where
  map_surjective {F G} η := by
    let ν : ∀ b : C, b ⊗ carrier F ⟶ b ⊗ carrier G := fun b => η.app _ b (𝟙 (b ⊗ carrier F))
    have hν : ∀ (a b : C) (e : a ⟶ b ⊗ carrier F), η.app a b e = e ≫ ν b := fun a b e => by
      refine Eq.trans ?_ (η.mapLeft_app b e (𝟙 (b ⊗ carrier F)))
      exact congrArg (η.app a b) (Category.comp_id e).symm
    have hnat : ∀ {b b' : C} (g : b ⟶ b'), g ▷ carrier F ≫ ν b' = ν b ≫ g ▷ carrier G :=
      fun {b b'} g => by
        refine ((hν _ b' (g ▷ carrier F)).symm.trans ?_).trans rfl
        refine Eq.trans ?_ (η.mapRight_app _ g (𝟙 (b ⊗ carrier F)))
        exact congrArg (η.app _ b') (Category.id_comp _).symm
    let f : carrier F ⟶ carrier G := (λ_ _).inv ≫ ν (𝟙_ C) ≫ (λ_ _).hom
    have hf : ν (𝟙_ C) = 𝟙_ C ◁ f := by
      simp only [f, id_whiskerLeft, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
        Category.comp_id]
    have hνf : ∀ x : C, ν x = x ◁ f := fun x => by
      have h := stripLeft_app k η x (carrier F) (𝟙_ C) (λ_ (carrier F)).inv
      erw [stripLeft_centerExcitation, hν, hν, stripLeft_centerExcitation, hf] at h
      rw [← cancel_epi ((ρ_ x).hom ▷ carrier F), hnat]
      calc _ = 𝟙 _ ⊗≫ ((x ◁ (λ_ (carrier F)).inv ≫ (α_ x (𝟙_ C) _).inv) ≫ ν (x ⊗ 𝟙_ C)) ≫
            (ρ_ x).hom ▷ carrier G := by monoidal
        _ = 𝟙 _ ⊗≫ (x ◁ ((λ_ (carrier F)).inv ≫ 𝟙_ C ◁ f) ≫ (α_ x (𝟙_ C) _).inv) ≫
            (ρ_ x).hom ▷ carrier G := by rw [h]
        _ = _ := by monoidal
    refine ⟨DrinfeldCenter.homMk f fun y => ?_, BoundaryExcitation.Hom.ext
      (funext₂ fun a b => LinearMap.ext fun (e : a ⟶ b ⊗ carrier F) => ?_)⟩
    · have h := stripRight_app k η y (carrier F) (𝟙_ C) (λ_ (carrier F)).inv
      erw [stripRight_centerExcitation, hν, hν, stripRight_centerExcitation, hνf, hνf] at h
      calc f ▷ y ≫ (DrinfeldCenter.halfBraiding G y).hom
          = (((λ_ (carrier F)).inv ≫ 𝟙_ C ◁ f) ▷ y ≫ (α_ (𝟙_ C) _ y).hom ≫
              𝟙_ C ◁ (DrinfeldCenter.halfBraiding G y).hom ≫ (α_ (𝟙_ C) y _).inv) ≫
              (λ_ y).hom ▷ carrier G := by monoidal
        _ = (((λ_ (carrier F)).inv ▷ y ≫ (α_ (𝟙_ C) _ y).hom ≫
              𝟙_ C ◁ (DrinfeldCenter.halfBraiding F y).hom ≫ (α_ (𝟙_ C) y _).inv) ≫
              (𝟙_ C ⊗ y) ◁ f) ≫ (λ_ y).hom ▷ carrier G := by rw [h]
        _ = _ := by monoidal
    · change e ≫ b ◁ f = η.app a b e
      rw [hν, hνf]

variable {C}

/-- The braiding of the centre is the exchange of two excitations. -/
theorem centerFusion_braiding (F G : DrinfeldCenter C) (p u q v : C)
    (e : p ⟶ u ⊗ carrier F) (e' : q ⟶ v ⊗ carrier G) :
    ((centerExcitationFunctor C k).map (β_ F G).hom).app (p ⊗ q) (u ⊗ v)
        ((centerFusion k F G).pairing (p ⊗ q) (p ⊗ v) (u ⊗ v)
          (stripRight (centerExcitation F k) v p u e)
          (stripLeft (centerExcitation G k) p q v e')) =
      (centerFusion k G F).pairing (p ⊗ q) (u ⊗ q) (u ⊗ v)
        (stripLeft (centerExcitation G k) u q v e')
        (stripRight (centerExcitation F k) q p u e) := by
  rw [stripLeft_centerExcitation, stripRight_centerExcitation, stripLeft_centerExcitation,
    stripRight_centerExcitation]
  change ((p ◁ e' ≫ (α_ p v _).inv) ≫ (e ▷ v ≫ (α_ u _ v).hom ≫
      u ◁ (DrinfeldCenter.halfBraiding F v).hom ≫ (α_ u v _).inv) ▷ carrier G ≫
      (α_ _ _ _).hom) ≫ (u ⊗ v) ◁ (DrinfeldCenter.forget C).map (β_ F G).hom =
    (e ▷ q ≫ (α_ u _ q).hom ≫ u ◁ (DrinfeldCenter.halfBraiding F q).hom ≫
      (α_ u q _).inv) ≫ (u ◁ e' ≫ (α_ u v _).inv) ▷ carrier F ≫ (α_ _ _ _).hom
  rw [DrinfeldCenter.forget_map_braiding_hom]
  calc _ = 𝟙 _ ⊗≫ (p ◁ e' ≫ e ▷ (v ⊗ carrier G)) ⊗≫
        u ◁ ((α_ _ _ _).inv ≫ (DrinfeldCenter.halfBraiding F v).hom ▷ carrier G ≫ (α_ _ _ _).hom ≫
          v ◁ (DrinfeldCenter.halfBraiding F (carrier G)).hom ≫ (α_ _ _ _).inv) ⊗≫
          𝟙 ((u ⊗ v) ⊗ carrier G ⊗ carrier F) := by
        monoidal
    _ = 𝟙 _ ⊗≫ e ▷ q ⊗≫ u ◁ (carrier F ◁ e' ≫
        (DrinfeldCenter.halfBraiding F (v ⊗ carrier G)).hom) ⊗≫
          𝟙 ((u ⊗ v) ⊗ carrier G ⊗ carrier F) := by
      rw [whisker_exchange, DrinfeldCenter.halfBraiding_tensor]; monoidal
    _ = 𝟙 _ ⊗≫ e ▷ q ⊗≫ u ◁ ((DrinfeldCenter.halfBraiding F q).hom ≫ e' ▷ carrier F) ⊗≫
        𝟙 ((u ⊗ v) ⊗ carrier G ⊗ carrier F) := by
      rw [DrinfeldCenter.halfBraiding_naturality]
    _ = _ := by monoidal

end StringNet.BulkFusion
