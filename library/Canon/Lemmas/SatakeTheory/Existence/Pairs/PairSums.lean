import Canon.Lemmas.SatakeTheory.Existence.FiberSums
import Canon.Lemmas.SatakeTheory.Existence.Pairs.PairFunctor

/-!
# Coproducts of pairs with one member fixed

Let a category be the pullback of two others over a base.  A functor from it keeps the coproducts of
pairs of objects over an object of the base in one member, the other being fixed, when it does so
for one choice of the pairs.

## Main results

* `CategoryTheory.IsPullbackFunctor.symm`: a pullback of categories is symmetric.
* `SatakeTheory.PairOver.isFiberSum_map`: coproducts in the first member are kept.
-/

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆ w

open CategoryTheory Functor Limits InfinityCat

namespace CategoryTheory.IsPullbackFunctor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒜 : Type u₃}
  [Category.{v₃} 𝒜] {ℬ : Type u₄} [Category.{v₄} ℬ] {Φ : 𝒳 ⥤ 𝒜} {Ψ : 𝒳 ⥤ ℬ} {A : 𝒜 ⥤ 𝒮} {B : ℬ ⥤ 𝒮}

/-- **A pullback of categories is symmetric.** -/
theorem symm (h : IsPullbackFunctor Φ Ψ B A) : IsPullbackFunctor Ψ Φ A B where
  isHomLift_map f a b φ hφ := by
    subst_hom_lift Φ f φ
    have := h.isHomLift_map (Ψ.map φ) φ inferInstance
    exact isHomLift_of_arrowMk_eq (arrowMk_eq_of_isHomLift A (B.map (Ψ.map φ)) (Φ.map φ)).symm
  exists_obj a b hab := (h.exists_obj b a hab.symm).imp fun _ => And.symm
  existsUnique_hom f a b ha hb ψ hψ := by
    subst ha hb
    have := isHomLift_of_arrowMk_eq (arrowMk_eq_of_isHomLift B (A.map f) ψ).symm
    obtain ⟨φ, ⟨hφ, rfl⟩, hu⟩ := h.existsUnique_hom ψ rfl rfl f this
    obtain rfl := IsHomLift.eq_of_isHomLift Ψ ψ φ
    refine ⟨φ, ⟨inferInstance, rfl⟩, fun φ' ⟨h₁, h₂⟩ => hu φ' ⟨?_, ?_⟩⟩
    · rw [← h₂]
      infer_instance
    · exact (IsHomLift.eq_of_isHomLift Φ _ φ').symm

end CategoryTheory.IsPullbackFunctor

namespace SatakeTheory.PairOver

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒜 : Type u₃}
  [Category.{v₃} 𝒜] {ℬ : Type u₄} [Category.{v₄} ℬ] {Φ : 𝒳 ⥤ 𝒜} {Ψ : 𝒳 ⥤ ℬ} {A : 𝒜 ⥤ 𝒮} {B : ℬ ⥤ 𝒮}
  (h : IsPullbackFunctor Φ Ψ B A) {R : 𝒮} {a : 𝒜} {b : ℬ}

/-- Objects with the same members are isomorphic. -/
noncomputable def iso (x y : PairOver Φ Ψ A B R a b) (ha : A.obj a = R) (hb : B.obj b = R) :
    x.obj ≅ y.obj where
  hom := map h x y (𝟙 R) (IsHomLift.id ha) (IsHomLift.id hb)
  inv := map h y x (𝟙 R) (IsHomLift.id ha) (IsHomLift.id hb)
  hom_inv_id := hom_ext h (by simp) (by simp)
  inv_hom_id := hom_ext h (by simp) (by simp)

theorem isHomLift_iso_hom (x y : PairOver Φ Ψ A B R a b) (ha : A.obj a = R) (hb : B.obj b = R) :
    (Ψ ⋙ B).IsHomLift (𝟙 R) (iso h x y ha hb).hom :=
  isHomLift_map h _ (IsHomLift.id ha) (IsHomLift.id hb)

variable {𝒞 : Type u₅} [Category.{v₅} 𝒞] {E : 𝒞 ⥤ A.Fiber R} [E.IsEquivalence] {J : 𝒞 ⥤ 𝒳}
  (α : J ⋙ Φ ≅ E ⋙ Fiber.fiberInclusion) (hα : ∀ c, A.IsHomLift (𝟙 R) (α.hom.app c))
  (β : J ⋙ Ψ ≅ (Functor.const 𝒞).obj b) (hβ : ∀ c, B.IsHomLift (𝟙 R) (β.hom.app c))
  {ℳ : Type u₆} [Category.{v₆} ℳ] {T : 𝒳 ⥤ ℳ} {M : ℳ ⥤ 𝒮} (hT : T ⋙ M = Ψ ⋙ B) {Λ : Type w}

include h α hα β hβ hT in
/-- **Coproducts in the first member are kept**, the second one being fixed, when they are for one
choice of the pairs. -/
theorem isFiberSum_map
    (hJ : ∀ {F : Λ → 𝒞} {S : 𝒞} (i : ∀ l, F l ⟶ S), Nonempty (IsColimit (Cofan.mk S i)) →
      IsFiberSum M R fun l => T.map (J.map (i l)))
    {z : Λ → 𝒳} {z' : 𝒳} {u : ∀ l, z l ⟶ z'} (hu : ∀ l, (Ψ ⋙ B).IsHomLift (𝟙 R) (u l))
    (h₁ : IsFiberSum A R fun l => Φ.map (u l)) [∀ l, IsIso (Ψ.map (u l))] (β' : Ψ.obj z' ≅ b)
    (hβ' : B.IsHomLift (𝟙 R) β'.hom) : IsFiberSum M R fun l => T.map (u l) := by
  have hb : B.obj b = R := IsHomLift.codomain_eq B (𝟙 R) β'.hom
  have hl : ∀ l, A.IsHomLift (𝟙 R) (Φ.map (u l)) := fun l => by
    have := hu l
    have := h.isHomLift_map (Ψ.map (u l)) (u l) inferInstance
    exact isHomLift_of_arrowMk_eq ((arrowMk_eq_of_isHomLift A (B.map (Ψ.map (u l))) _).trans
      (arrowMk_eq_of_isHomLift (Ψ ⋙ B) (𝟙 R) (u l)))
  have hz' : A.obj (Φ.obj z') = R := by
    have := h.isHomLift_map (𝟙 (Ψ.obj z')) (𝟙 z') (IsHomLift.id rfl)
    exact (IsHomLift.domain_eq A (B.map (𝟙 (Ψ.obj z'))) (Φ.map (𝟙 z'))).trans
      (IsHomLift.domain_eq B (𝟙 R) β'.hom)
  -- the coproduct in the category that parametrises the first members
  let a' : A.Fiber R := ⟨Φ.obj z', hz'⟩
  let a : Λ → A.Fiber R := fun l => ⟨Φ.obj (z l), IsHomLift.domain_eq A (𝟙 R) (Φ.map (u l))⟩
  let f : ∀ l, a l ⟶ a' := fun l => ⟨Φ.map (u l), hl l⟩
  let c' : 𝒞 := E.objPreimage a'
  let c : Λ → 𝒞 := fun l => E.objPreimage (a l)
  let ε' : E.obj c' ≅ a' := E.objObjPreimageIso a'
  let ε : ∀ l, E.obj (c l) ≅ a l := fun l => E.objObjPreimageIso (a l)
  let e : ∀ l, c l ⟶ c' := fun l => E.preimage ((ε l).hom ≫ f l ≫ ε'.inv)
  have he : ∀ l, E.map (e l) = (ε l).hom ≫ f l ≫ ε'.inv := fun l => E.map_preimage _
  let I : A.Fiber R ⥤ 𝒜 := Fiber.fiberInclusion
  have hsum : IsFiberSum A R fun l => (E.map (e l)).1 :=
    IsFiberSum.of_iso h₁ (fun l => I.mapIso (ε l).symm) (I.mapIso ε'.symm) (fun l => (ε l).inv.2)
      ε'.inv.2 fun l => congrArg Subtype.val ((Iso.inv_comp_eq (ε l)).2 (he l))
  obtain ⟨hc⟩ := (isFiberSum_iff fun l => E.map (e l)).1 hsum
  have key := hJ e ⟨isColimitOfReflects E ((isColimitMapCoconeCofanMkEquiv E c e).symm hc)⟩
  -- its pairs with the second member are the given ones
  let y : ∀ c : 𝒞, PairOver Φ Ψ A B R (E.obj c).1 b := fun c =>
    ⟨J.obj c, α.app c, β.app c, hα c, hβ c⟩
  have hs : ∀ l, B.IsHomLift (𝟙 R) (Ψ.map (u l) ≫ β'.hom) := fun l => by
    have := hu l
    have := isHomLift_map_of_comp Ψ B (𝟙 R) (u l)
    exact Category.comp_id (𝟙 R) ▸ (inferInstance : B.IsHomLift (𝟙 R ≫ 𝟙 R) _)
  let x' : PairOver Φ Ψ A B R (E.obj c').1 b :=
    ⟨z', (I.mapIso ε').symm, β', ε'.inv.2, hβ'⟩
  let x : ∀ l, PairOver Φ Ψ A B R (E.obj (c l)).1 b := fun l =>
    ⟨z l, (I.mapIso (ε l)).symm, asIso (Ψ.map (u l)) ≪≫ β', (ε l).inv.2, hs l⟩
  have hlT : ∀ {z z' : 𝒳} (v : z ⟶ z'), (Ψ ⋙ B).IsHomLift (𝟙 R) v →
      M.IsHomLift (𝟙 R) (T.map v) := fun v hv => by
    rw [← hT] at hv
    exact isHomLift_map_of_comp T M (𝟙 R) v
  refine key.of_iso (fun l => T.mapIso (iso h (y (c l)) (x l) (E.obj (c l)).2 hb))
    (T.mapIso (iso h (y c') x' (E.obj c').2 hb)) (fun l => hlT _ (isHomLift_iso_hom h _ _ _ _))
    (hlT _ (isHomLift_iso_hom h _ _ _ _)) fun l => ?_
  refine (T.map_comp _ _).symm.trans ((congrArg T.map ?_).trans (T.map_comp _ _))
  refine hom_ext (x := y (c l)) (y := x') h ?_ ?_
  · have e₁ : (y (c l)).fstMap (y c') (J.map (e l)) = (E.map (e l)).1 :=
      (Iso.inv_comp_eq _).2 (α.hom.naturality (e l))
    have e₂ : (x l).fstMap x' (u l) = (E.map (e l)).1 := (congrArg Subtype.val (he l)).symm
    rw [fstMap_comp (y (c l)) (x l) x', fstMap_comp (y (c l)) (y c') x', e₁, e₂]
    simp [iso]
  · have e₁ : (y (c l)).sndMap (y c') (J.map (e l)) = 𝟙 b :=
      (Iso.inv_comp_eq _).2 (β.hom.naturality (e l))
    have e₂ : (x l).sndMap x' (u l) = 𝟙 b := by simp [sndMap, x, x']
    rw [sndMap_comp (y (c l)) (x l) x', sndMap_comp (y (c l)) (y c') x', e₁, e₂]
    simp [iso]

end SatakeTheory.PairOver
