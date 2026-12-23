import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.InvertibleGammaLine
import Canon.Lemmas.HigherFusion.Condensation.CompletenessModels
import Canon.Lemmas.HigherFusion.Condensation.FullSubArrows
import Canon.Lemmas.HigherFusion.Condensation.HoCatToNerve
import Canon.Lemmas.HigherFusion.Condensation.ModelExistence
import Canon.Lemmas.HigherFusion.Condensation.ShapeObjects
import Canon.Models.HigherFusion.Condensation.MonadNerve
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Condensation monads in nerves

In the homotopy category of a walking 1-condensation every object is a retract of `X`. So, where
every isomorphism is an identity, a condensation monad in the nerve of a category is an
idempotent, and it splits when idempotents split.

## Main results

* `HigherFusion.isCondensationComplete_nerve_iff`: the nerve is condensation complete exactly when
  idempotents split.
* `HigherFusion.exists_idempotent_classifying`: monads into it are idempotents.
* `HigherFusion.exists_extension_fullSub`, `HigherFusion.natTrans_eq_of_fullSubι_comp_eq`: maps
  into such nerves extend uniquely from a full subobject of which all objects are retracts.
-/

universe v v' u u'

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion

/-- Let every object be a retract of an object with the property `P`.  A functor on the objects
with the property into a category in which idempotents split extends to all objects: the value
at a retract is the splitting of the value of its idempotent. -/
theorem exists_extension_of_retracts {H : Type u'} [Category.{v'} H] (P : ObjectProperty H)
    {C : Type u} [Category.{v} C] [IsIdempotentComplete C] (G : P.FullSubcategory ⥤ C)
    (hP : ∀ z : H, ∃ (x : P.FullSubcategory) (r : x.obj ⟶ z) (s : z ⟶ x.obj), s ≫ r = 𝟙 z) :
    ∃ F : H ⥤ C, Nonempty (P.ι ⋙ F ≅ G) := by
  choose x r s w using hP
  let mid {z z' : H} (h : z ⟶ z') : G.obj (x z) ⟶ G.obj (x z') :=
    G.map (ObjectProperty.homMk (r z ≫ h ≫ s z'))
  have mid_comp {z₁ z₂ z₃ : H} (h : z₁ ⟶ z₂) (h' : z₂ ⟶ z₃) :
      mid h ≫ mid h' = mid (h ≫ h') := by
    rw [← G.map_comp]
    congr 1
    ext
    simp [reassoc_of% (w z₂)]
  choose b j p hjp hpj using fun z : H =>
    IsIdempotentComplete.idempotents_split (G.obj (x z)) (mid (𝟙 z))
      (by rw [mid_comp, Category.id_comp])
  refine ⟨
    { obj := b
      map := fun {z z'} h => j z ≫ mid h ≫ p z'
      map_id := fun z => by rw [← hpj, Category.assoc, reassoc_of% (hjp z), hjp]
      map_comp := fun {z₁ z₂ z₃} h h' => by
        simp only [Category.assoc]
        rw [reassoc_of% (hpj z₂), reassoc_of% (mid_comp (𝟙 z₂) h'), reassoc_of% mid_comp] },
    ⟨NatIso.ofComponents (fun z₀ =>
    { hom := j z₀.obj ≫ G.map (ObjectProperty.homMk (r z₀.obj))
      inv := G.map (ObjectProperty.homMk (s z₀.obj)) ≫ p z₀.obj
      hom_inv_id := ?_
      inv_hom_id := ?_ }) (fun {z₀ z₁} f => ?_)⟩⟩
  · have e : G.map (ObjectProperty.homMk (r z₀.obj) : x z₀.obj ⟶ z₀) ≫
        G.map (ObjectProperty.homMk (s z₀.obj)) = p z₀.obj ≫ j z₀.obj := by
      rw [hpj, ← G.map_comp]
      congr 1
      ext
      simp
    change _ = 𝟙 (b z₀.obj)
    rw [Category.assoc, reassoc_of% e, hjp, Category.comp_id, hjp]
  · rw [Category.assoc, reassoc_of% (hpj z₀.obj)]
    simp only [mid, ← G.map_comp]
    rw [← G.map_id]
    congr 1
    ext
    simp [w]
  · change (j z₀.obj ≫ mid f.hom ≫ p z₁.obj) ≫ j z₁.obj ≫ _ = (j z₀.obj ≫ _) ≫ G.map f
    rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% (hpj z₁.obj)]
    simp only [mid, ← G.map_comp]
    congr 2
    ext
    simp [w]

/-- Let every object be a retract of a value of a full functor `K`.  Functors into a category in
which every isomorphism is an identity are equal when they agree after `K`. -/
theorem functor_eq_of_retracts {H₀ : Type u'} [Category.{v'} H₀] {H : Type u'} [Category.{v'} H]
    (K : H₀ ⥤ H) [K.Full] {C : Type u} [Category.{u} C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    (hK : ∀ z : H, ∃ (x : H₀) (r : K.obj x ⟶ z) (s : z ⟶ K.obj x), s ≫ r = 𝟙 z)
    {F F' : H ⥤ C} (h : K ⋙ F = K ⋙ F') : F = F' := by
  choose x r s w using hK
  let e {z : H} : F.obj (K.obj (x z)) ⟶ F'.obj (K.obj (x z)) := eqToHom (Functor.congr_obj h _)
  have mid : ∀ {z z' : H} (g : K.obj (x z) ⟶ K.obj (x z')), F.map g ≫ e = e ≫ F'.map g := by
    intro z z' g
    obtain ⟨g, rfl⟩ := K.map_surjective g
    have hg := Functor.congr_hom h g
    change F.map (K.map g) = _ ≫ F'.map (K.map g) ≫ _ at hg
    simp only [e]
    rw [hg, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  let η : F ≅ F' := NatIso.ofComponents (fun z =>
    { hom := F.map (s z) ≫ e ≫ F'.map (r z)
      inv := F'.map (s z) ≫ eqToHom (Functor.congr_obj h (x z)).symm ≫ F.map (r z)
      hom_inv_id := by
        have m := mid (z := z) (z' := z) (r z ≫ s z)
        simp only [Category.assoc]
        rw [← F'.map_comp_assoc (r z) (s z), ← reassoc_of% m, ← F.map_comp_assoc,
          reassoc_of% (w z)]
        have q : F.map (s z) ≫ F.map (r z) = 𝟙 _ := by rw [← F.map_comp, w z, F.map_id]
        simp [e, q]
      inv_hom_id := by
        have m := mid (z := z) (z' := z) (r z ≫ s z)
        simp only [Category.assoc]
        rw [← F.map_comp_assoc (r z) (s z), reassoc_of% m]
        have q : F'.map (s z) ≫ F'.map (r z) = 𝟙 _ := by rw [← F'.map_comp, w z, F'.map_id]
        simp [e, q] }) fun {z z'} f => by
    have m := mid (z := z) (z' := z') (r z ≫ f ≫ s z')
    change F.map f ≫ F.map (s z') ≫ e ≫ F'.map (r z') = (F.map (s z) ≫ e ≫ F'.map (r z)) ≫ _
    rw [show F.map f ≫ F.map (s z') ≫ e ≫ F'.map (r z') =
        F.map (s z) ≫ F.map (r z ≫ f ≫ s z') ≫ e ≫ F'.map (r z') by
      rw [← F.map_comp_assoc, ← F.map_comp_assoc, reassoc_of% (w z)], reassoc_of% m]
    simp only [Category.assoc, ← F'.map_comp, w z', Category.comp_id]
  choose he hη using fun z => hC _ _ (η.hom.app z) inferInstance
  refine CategoryTheory.Functor.ext he fun z z' f => ?_
  have n := η.hom.naturality f
  rw [hη z, hη z'] at n
  rw [← reassoc_of% n]
  simp

/-- A map of Segal spaces that induces isomorphisms of the spaces of arrows induces a full and
faithful functor of homotopy categories. -/
theorem hoCat_map_full_faithful_of_isIso {X Y : NUpleSimplicialSpace.{u} 1} (f : X ⟶ Y)
    (hX : IsSegalSpace X.zeroSlice) (hY : IsSegalSpace Y.zeroSlice)
    [∀ x y, IsIso (homSpaceMap f x y)] : (hoCat.map f).Full ∧ (hoCat.map f).Faithful := by
  refine ⟨⟨fun {p q} g => ?_⟩, ⟨fun {p q} g g' h => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hY (show hoCat.mk (objMap f x) ⟶ _ from g)
    refine ⟨hoCat.homMk (objMap (inv (homSpaceMap f x y)) b),
      (hoCat.map_map_homMk f _).trans ?_⟩
    exact congrArg (fun φ : Y.homSpace _ _ ⟶ Y.homSpace _ _ => hoCat.homMk (objMap φ b))
      (IsIso.inv_hom_id (homSpaceMap f x y))
  · obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hX g
    obtain ⟨a', rfl⟩ := hoCat.exists_homMk_eq hX g'
    rw [hoCat.map_map_homMk, hoCat.map_map_homMk] at h
    have h' := congrArg (SSet.mapπ₀ ((inv (homSpaceMap f x y)).app (op (zeroIndex 0))))
      (hoCat.π₀_mk_eq_of_homMk_eq hY h)
    have e : ∀ c : (X.homSpace x y).Obj,
        objMap (inv (homSpaceMap f x y)) (objMap (homSpaceMap f x y) c) = c := fun c =>
      congrArg (fun φ : X.homSpace x y ⟶ X.homSpace x y => objMap φ c)
        (IsIso.hom_inv_id (homSpaceMap f x y))
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ?_)
    rw [← e a, ← e a']
    exact ((SSet.mapπ₀_mk _ _).symm.trans h').trans (SSet.mapπ₀_mk _ _)

/-- A constant map in the first entry factors through the zero multi-index. -/
theorem firstHom_const_eq {a : SimplexCategory} (k : Fin (a.len + 1)) :
    firstHom 0 (SimplexCategory.const ⦋0⦌ a k) =
      toZero (firstIndex 0 ⦋0⦌) ≫ firstVertex 0 k := by
  funext l
  fin_cases l
  apply SimplexCategory.Hom.ext
  ext z
  fin_cases z
  rfl

section Nerve

variable {C : Type u} [Category.{u} C]

/-- Maps into the nerve of a category with discrete levels that agree at objects and at arrows are
equal. -/
theorem natTrans_eq_of_edges {X : NUpleSimplicialSpace.{u} 1}
    {γ γ' : X ⟶ discreteSpace.obj (nerve C)} (h₀ : ∀ x : X.Obj, objMap γ x = objMap γ' x)
    (h₁ : ∀ e : (X.obj (op (firstIndex 0 ⦋1⦌))) _⦋0⦌,
      (γ.app _).app (op ⦋0⦌) e = (γ'.app _).app (op ⦋0⦌) e) : γ = γ' := by
  ext1
  funext k
  obtain ⟨K⟩ := k
  refine discrete_hom_ext fun s => ?_
  apply (CategoryTheory.Nerve.strictSegal C).spineInjective
  change (nerve C).spine (K 0).len _ = (nerve C).spine (K 0).len _
  refine SSet.Path.ext ?_ ?_
  · funext j
    let v : zeroIndex 1 ⟶ K := fun l =>
      SimplexCategory.const ⦋0⦌ (K l) (Fin.cast (by rw [Subsingleton.elim l 0]) j)
    exact (congrArg (fun f => f.app (op ⦋0⦌) s) (γ.naturality v.op)).symm.trans
      ((h₀ _).trans (congrArg (fun f => f.app (op ⦋0⦌) s) (γ'.naturality v.op)))
  · funext j
    let w : firstIndex 0 ⦋1⦌ ⟶ K := fun l =>
      Fin.cases (motive := fun l => firstIndex 0 ⦋1⦌ l ⟶ K l)
        (SimplexCategory.mkOfSucc j) (fun l => l.elim0) l
    exact (congrArg (fun f => f.app (op ⦋0⦌) s) (γ.naturality w.op)).symm.trans
      ((h₁ _).trans (congrArg (fun f => f.app (op ⦋0⦌) s) (γ'.naturality w.op)))

/-- Two maps into a nerve whose functors on homotopy categories agree at the class of an arrow
agree at the arrow. -/
theorem app_eq_of_map_homOfEdge_heq {X : NUpleSimplicialSpace.{u} 1}
    {γ γ' : X ⟶ discreteSpace.obj (nerve C)} {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y)
    (hx : objMap γ x = objMap γ' x) (hy : objMap γ y = objMap γ' y)
    (h : HEq ((hoCat.map γ ⋙ hoCat.ofNerve C).map (hoCat.homOfEdge e hs ht))
      ((hoCat.map γ' ⋙ hoCat.ofNerve C).map (hoCat.homOfEdge e hs ht))) :
    (γ.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) e =
      (γ'.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) e := by
  let a : (X.homSpace x y).Obj := mapSpace.point X.zeroSlice e hs ht
  have value : ∀ δ : X ⟶ discreteSpace.obj (nerve C),
      (hoCat.map δ ⋙ hoCat.ofNerve C).map (hoCat.homOfEdge e hs ht) =
        nerve.homEquiv (discreteSpace.homObjEquiv (nerve C) (objMap δ x) (objMap δ y)
          (objMap (homSpaceMap δ x y) a)) := fun δ =>
    (congrArg (hoCat.ofNerve C).map (hoCat.map_map_homMk δ a)).trans
      (hoCat.lift_map_homMk (X := discreteSpace.obj (nerve C)) _ _ _ _ _)
  have ha : (hoPullback.fst _ _).app (op ⦋0⦌) a = e :=
    ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _))).trans (SSet.yonedaEquiv_const _)
  have edge : ∀ δ : X ⟶ discreteSpace.obj (nerve C),
      discreteSpace.homEdge (nerve C) (objMap δ x) (objMap δ y)
          (objMap (homSpaceMap δ x y) a) =
        (δ.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) e := fun δ =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (homSpaceMap_app_comp_fst δ x y (op (zeroIndex 0))) (op ⦋0⦌)) a).trans
      (congrArg (fun z => (δ.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) z) ha)
  have cast : ∀ {p q p' q' : (nerve C) _⦋0⦌} (E : SSet.Edge p q) (E' : SSet.Edge p' q'),
      p = p' → q = q' → HEq (nerve.homEquiv E) (nerve.homEquiv E') → E.edge = E'.edge := by
    rintro p q p' q' E E' rfl rfl hE
    rw [nerve.homEquiv.injective (eq_of_heq hE)]
  rw [value, value] at h
  exact ((edge γ).symm.trans (cast _ _ hx hy h)).trans (edge γ')

/-- A map into a nerve sends an arrow to the value of its functor at the class of the arrow. -/
theorem app_eq_mk₁_map_homOfEdge {X : NUpleSimplicialSpace.{u} 1}
    (γ : X ⟶ discreteSpace.obj (nerve C)) {x y : X.Obj} (e : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y) :
    (γ.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) e =
      (ComposableArrows.mk₁ ((hoCat.map γ ⋙ hoCat.ofNerve C).map (hoCat.homOfEdge e hs ht)) :
        ComposableArrows C 1) := by
  let a : (X.homSpace x y).Obj := mapSpace.point X.zeroSlice e hs ht
  have value : (hoCat.map γ ⋙ hoCat.ofNerve C).map (hoCat.homOfEdge e hs ht) =
      nerve.homEquiv (discreteSpace.homObjEquiv (nerve C) (objMap γ x) (objMap γ y)
        (objMap (homSpaceMap γ x y) a)) :=
    (congrArg (hoCat.ofNerve C).map (hoCat.map_map_homMk γ a)).trans
      (hoCat.lift_map_homMk (X := discreteSpace.obj (nerve C)) _ _ _ _ _)
  have ha : (hoPullback.fst _ _).app (op ⦋0⦌) a = e :=
    ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _))).trans (SSet.yonedaEquiv_const _)
  have edge : discreteSpace.homEdge (nerve C) (objMap γ x) (objMap γ y)
        (objMap (homSpaceMap γ x y) a) =
      (γ.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) e :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (homSpaceMap_app_comp_fst γ x y (op (zeroIndex 0))) (op ⦋0⦌)) a).trans
      (congrArg (fun z => (γ.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) z) ha)
  refine Eq.trans ?_ ((congrArg (fun v => ComposableArrows.mk₁ v) value).trans
    (nerve.mk₁_homEquiv_apply _)).symm
  exact edge.symm.trans (ComposableArrows.ext₁ rfl rfl
    (((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- Two maps into the nerve of a category with discrete levels that induce the same functor on
homotopy categories are equal. -/
theorem natTrans_eq_of_hoCat_map_eq {X : NUpleSimplicialSpace.{u} 1}
    {γ γ' : X ⟶ discreteSpace.obj (nerve C)}
    (h : hoCat.map γ ⋙ hoCat.ofNerve C = hoCat.map γ' ⋙ hoCat.ofNerve C) : γ = γ' := by
  have h₀ : ∀ x : X.Obj, objMap γ x = objMap γ' x := fun x =>
    nerveEquiv.injective (Functor.congr_obj h (hoCat.mk x))
  refine natTrans_eq_of_edges h₀ fun e => ?_
  have ends : ∀ k : Fin 2,
      (X.map (firstHom 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)).op).app (op ⦋0⦌) e =
        X.objZero ((X.map (firstVertex 0 (a := ⦋1⦌) k).op).app (op ⦋0⦌) e) := fun k => by
    rw [firstHom_const_eq, op_comp, X.map_comp]
    rfl
  exact app_eq_of_map_homOfEdge_heq e (ends 0) (ends 1) (h₀ _) (h₀ _) (by rw [h])

/-- A map from the presentation of the walking 1-condensation to a nerve is determined by its
triangle. -/
theorem shapeHom_ext {φ φ' : condensationPresentation.{u} 1 ⟶ discreteSpace.obj (nerve C)}
    (h : generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ) =
      generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ')) : φ = φ' := by
  have hloop : pushout.inl _ _ ≫ φ = pushout.inl _ _ ≫ φ' := by
    refine pushout.hom_ext (representable_hom_ext h) (representable_hom_ext ?_)
    have e := (firstVertex_inl_loopTriangle.{u} 0).1
    change generatorValue (loopTriangleY 0 ≫ _) = generatorValue (loopTriangleY 0 ≫ _)
    rw [← e, Category.assoc, Category.assoc, generatorValue_representableMap_comp,
      generatorValue_representableMap_comp, h]
  refine pushout.hom_ext hloop ?_
  let P := (condensationPresentationData.{u} 0).1
  let x := generatorValue (condensationPresentationData.{u} 0).2.1
  let r (φ : condensationPresentation.{u} 1 ⟶ discreteSpace.obj (nerve C)) :
      suspension.obj P ⟶ discreteSpace.obj (nerve C) := pushout.inr _ _ ≫ φ
  have cond : suspendedPair (condensationPresentationData.{u} 0).2.1
      (condensationPresentationData.{u} 0).2.2 ≫
      r φ = suspendedPair (condensationPresentationData.{u} 0).2.1 (condensationPresentationData.{u}
          0).2.2 ≫
        r φ' := by
    change _ ≫ pushout.inr _ _ ≫ φ = _ ≫ pushout.inr _ _ ≫ φ'
    exact ((pushout.condition_assoc φ).symm.trans (congrArg _ hloop)).trans
      (pushout.condition_assoc φ')
  have hx : ((r φ).app _).app (op ⦋0⦌) (suspendedPoint x) =
      ((r φ').app _).app (op ⦋0⦌) (suspendedPoint x) := by
    have h' := congrArg (fun f => generatorValue (pushout.inl _ _ ≫ f)) cond
    simp only [suspendedPair, pushout.inl_desc_assoc] at h'
    have e : ∀ ρ : suspension.obj P ⟶ discreteSpace.obj (nerve C),
        generatorValue (suspendedArrow (condensationPresentationData.{u} 0).2.1 ≫ ρ) =
          (ρ.app _).app (op ⦋0⦌) (suspendedPoint x) := fun ρ =>
      congrArg ((ρ.app _).app (op ⦋0⦌)) (generatorValue_desc _)
    rw [e, e] at h'
    exact h'
  have h₀ : ∀ i : Fin 2, objMap (r φ) (suspensionPt P i) = objMap (r φ') (suspensionPt P i) := by
    intro i
    have e : ((suspension.obj P).map (firstVertex 0 (a := ⦋1⦌) i).op).app (op ⦋0⦌)
        (suspendedPoint x) = suspensionPt P i :=
      SuspensionSimplex.ext_of_isConstantMap (Category.comp_id _) rfl 
    rw [← e]
    exact ((congrArg (fun f => f.app (op ⦋0⦌) (suspendedPoint x))
      ((r φ).naturality (firstVertex 0 (a := ⦋1⦌) i).op)).trans
        (congrArg (((discreteSpace.obj (nerve C)).map (firstVertex 0 i).op).app (op ⦋0⦌)) hx)).trans
        (congrArg (fun f => f.app (op ⦋0⦌) (suspendedPoint x))
          ((r φ').naturality (firstVertex 0 (a := ⦋1⦌) i).op)).symm
  refine natTrans_eq_of_edges (fun v => ?_) (fun p => ?_)
  · obtain ⟨i, rfl⟩ := exists_eq_suspensionPt P v
    exact h₀ i
  by_cases hp : IsConstantMap p.1.1.down
  · have e : p = ((suspension.obj P).map (toZero (firstIndex 0 ⦋1⦌)).op).app (op ⦋0⦌)
        (suspensionPt P (p.1.1.down.toOrderHom 0)) :=
      SuspensionSimplex.ext_of_isConstantMap (hom_one_ext (SimplexCategory.Hom.ext _ _ (by
        ext z; rfl)) (SimplexCategory.Hom.ext _ _ (by
        ext z
        exact congrArg Fin.val hp.symm))) hp
    rw [e]
    exact ((congrArg (fun f => f.app (op ⦋0⦌)
        (suspensionPt P (p.1.1.down.toOrderHom 0)))
        ((r φ).naturality (toZero (firstIndex 0 ⦋1⦌)).op)).trans
      (congrArg (((discreteSpace.obj (nerve C)).map (toZero (firstIndex 0 ⦋1⦌)).op).app (op ⦋0⦌))
        (h₀ _))).trans (congrArg (fun f => f.app (op ⦋0⦌)
        (suspensionPt P (p.1.1.down.toOrderHom 0)))
        ((r φ').naturality (toZero (firstIndex 0 ⦋1⦌)).op)).symm
  · obtain ⟨z, rfl⟩ := exists_suspensionEdge_app_eq P (k := op (zeroIndex 0)) p hp
    have hz : SSet.π₀.mk (X := P.obj (op (zeroIndex 0))) z = SSet.π₀.mk x := by
      refine Eq.trans (b := SSet.π₀.mk (X := P.obj (op (zeroIndex 0)))
        (SSet.stdSimplex.obj₀Equiv.symm 0)) ?_ (congrArg SSet.π₀.mk
          (generatorValue_desc (D := P) (a := zeroIndex 0) (SSet.stdSimplex.obj₀Equiv.symm 0)).symm)
      obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective z
      fin_cases j
      · rfl
      · refine (SSet.π₀.sound (SSet.Edge.mk (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) ?_ ?_)).symm <;>
          exact SSet.stdSimplex.objEquiv.injective (by decide)
    have hπ := congrArg (SSet.mapπ₀ ((suspensionEdge P).app (op (zeroIndex 0)))) hz
    erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hπ
    have val : ∀ ρ : suspension.obj P ⟶ discreteSpace.obj (nerve C),
        (ρ.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌)
            (((suspensionEdge P).app (op (zeroIndex 0))).app (op ⦋0⦌) z) =
          (ρ.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) (suspendedPoint x) := fun ρ => by
      have h' := congrArg (discreteHomEquiv (ρ.app (op (firstIndex 0 ⦋1⦌)))) hπ
      erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h'
      exact h'
    exact ((val _).trans hx).trans (val _).symm

end Nerve

section Retract

variable {R : NUpleSimplicialSpace.{u} 1} (i : condensationPresentation.{u} 1 ⟶ R)

/-- In a complete Segal space under the presentation the composite `Y ⟶ X ⟶ Y` of the triangle is
an isomorphism of the homotopy category. -/
theorem exists_isIso_comp (hR : IsCompleteNFoldSegal R) :
    ∃ (f : hoCat.mk (objMap i (condensationPresentationY 1)) ⟶ hoCat.mk (objMap i
        (condensationPresentationX 1)))
      (g : hoCat.mk (objMap i (condensationPresentationX 1)) ⟶
        hoCat.mk (objMap i (condensationPresentationY 1))), IsIso (f ≫ g) ∧
      ∀ {C : Type u} [Category.{u} C] {γ γ' : R ⟶ discreteSpace.obj (nerve C)},
        objMap γ (objMap i (condensationPresentationX 1)) = objMap γ' (objMap i
            (condensationPresentationX 1)) →
        objMap γ (objMap i (condensationPresentationY 1)) = objMap γ' (objMap i
            (condensationPresentationY 1)) →
        HEq ((hoCat.map γ ⋙ hoCat.ofNerve C).map f) ((hoCat.map γ' ⋙ hoCat.ofNerve C).map f) →
        HEq ((hoCat.map γ ⋙ hoCat.ofNerve C).map g) ((hoCat.map γ' ⋙ hoCat.ofNerve C).map g) →
        i ≫ γ = i ≫ γ' := by
  obtain ⟨h₀, h₁, h₂⟩ := map_shapeTriangle i
  have hv : ∀ (k : Fin 3) (z : R.Obj),
      (R.map (firstVertex 0 (a := ⦋2⦌) k).op).app (op ⦋0⦌) (shapeTriangle i) = z →
      triangleVertex R.zeroSlice (shapeTriangle i) k = R.objZero z := by
    rintro k z rfl
    change (R.map (firstHom 0 (SimplexCategory.const ⦋0⦌ ⦋2⦌ k)).op).app (op ⦋0⦌) _ = _
    rw [firstHom_const_eq, op_comp, R.map_comp]
    rfl
  refine ⟨_, _, (congrArg (fun v => IsIso v) (hoCat.homOfEdge_comp_of_triangle R (shapeTriangle i)
    (hv 0 _ h₀) (hv 1 _ h₁) (hv 2 _ h₂))).mpr ?_, fun {C _ γ γ'} hx hy hf hg => ?_⟩
  swap
  · refine shapeHom_ext ((CategoryTheory.Nerve.strictSegal C).spineInjective ?_)
    change (nerve C).spine 2 ((γ.app _).app (op ⦋0⦌) (shapeTriangle i)) =
      (nerve C).spine 2 ((γ'.app _).app (op ⦋0⦌) (shapeTriangle i))
    refine SSet.Path.ext ?_ ?_
    · funext k
      have n : ∀ δ : R ⟶ discreteSpace.obj (nerve C),
          (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ k).op
              ((δ.app _).app (op ⦋0⦌) (shapeTriangle i)) =
            objMap δ ((R.map (firstVertex 0 (a := ⦋2⦌) k).op).app (op ⦋0⦌) (shapeTriangle i)) :=
        fun δ => (congrArg (fun f => f.app (op ⦋0⦌) (shapeTriangle i))
          (δ.naturality (firstVertex 0 (a := ⦋2⦌) k).op)).symm
      refine (n γ).trans (Eq.trans ?_ (n γ').symm)
      fin_cases k
      · exact (congrArg (objMap γ) h₀).trans (hy.trans (congrArg (objMap γ') h₀).symm)
      · exact (congrArg (objMap γ) h₁).trans (hx.trans (congrArg (objMap γ') h₁).symm)
      · exact (congrArg (objMap γ) h₂).trans (hy.trans (congrArg (objMap γ') h₂).symm)
    · funext k
      change (nerve C).map (SimplexCategory.mkOfSucc k).op _ =
        (nerve C).map (SimplexCategory.mkOfSucc k).op _
      fin_cases k
      · erw [show SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ (2 : Fin 3) by decide]
        exact ((δ_app_eq γ 2 _).symm.trans (app_eq_of_map_homOfEdge_heq _
          ((edgeSource_δ R.zeroSlice _ 2).trans (hv 0 _ h₀))
          ((edgeTarget_δ R.zeroSlice _ 2).trans (hv 1 _ h₁)) hy hx hf)).trans (δ_app_eq γ' 2 _)
      · erw [show SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ (0 : Fin 3) by decide]
        exact ((δ_app_eq γ 0 _).symm.trans (app_eq_of_map_homOfEdge_heq _
          ((edgeSource_δ R.zeroSlice _ 0).trans (hv 1 _ h₁))
          ((edgeTarget_δ R.zeroSlice _ 0).trans (hv 2 _ h₂)) hx hy hg)).trans (δ_app_eq γ' 0 _)
  have hS : IsSegalSpace R.zeroSlice := hR.1.1.isSegalSpace_curry_comp_evaluation (zeroIndex 0)
  have kan : ∀ m : ℕ, SSet.KanComplex (R.zeroSlice _⦋m⦌) := fun m =>
    hR.2.1 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))
  rw [GammaLine.isIso_homOfEdge_iff hS]
  refine (isInvertible_congr_of_π₀_mk_eq kan
    (b := (R.zeroSlice.σ 0).app (op ⦋0⦌) (R.objZero (objMap i (condensationPresentationY 1)))) ?_).2
    (isInvertible_degenerate _ _)
  let h : suspension.obj (condensationPresentationData.{u} 0).1 ⟶ R := pushout.inr _ _ ≫ i
  have hπ := congrArg (SSet.mapπ₀ (h.app (op (firstIndex 0 ⦋1⦌)))) π₀_mk_suspendedPoint_eq
  erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hπ
  have cond : loopTrianglePair.{u} 0 ≫ pushout.inl _ _ ≫ i =
      suspendedPair (condensationPresentationData.{u} 0).2.1 (condensationPresentationData.{u}
          0).2.2 ≫ h :=
    pushout.condition_assoc i
  have side : ∀ {q : representable.{u} (zeroIndex 0) ⟶ (condensationPresentationData.{u} 0).1}
      {m : representable.{u} (firstIndex 0 ⦋1⦌) ⟶ R}, suspendedArrow q ≫ h = m →
      generatorValue m =
        (h.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) (suspendedPoint (generatorValue q)) := by
    rintro q m rfl
    exact congrArg (fun z => (h.app _).app (op ⦋0⦌) z) (generatorValue_desc _)
  have hl := congrArg (fun f => pushout.inl _ _ ≫ f) cond
  have hr := congrArg (fun f => pushout.inr _ _ ≫ f) cond
  simp only [loopTrianglePair, suspendedPair, pushout.inl_desc_assoc, pushout.inr_desc_assoc,
    Category.assoc] at hl hr
  have el : (R.zeroSlice.δ (1 : Fin 3)).app (op ⦋0⦌) (shapeTriangle i) =
      generatorValue (representableMap (firstHom 0 (SimplexCategory.δ (1 : Fin 3))) ≫
        pushout.inl _ _ ≫ pushout.inl _ _ ≫ i) :=
    (generatorValue_representableMap_comp _ _).symm
  have er : (R.zeroSlice.σ 0).app (op ⦋0⦌) (R.objZero (objMap i (condensationPresentationY 1))) =
      generatorValue (representableMap (toZero (firstIndex 0 ⦋1⦌)) ≫ loopTriangleY 0 ≫
        pushout.inl _ _ ≫ i) := by
    rw [generatorValue_representableMap_comp]
    have e : firstHom 0 (SimplexCategory.σ (0 : Fin 1)) ≫ toZero (firstIndex 0 ⦋0⦌) =
        toZero (firstIndex 0 ⦋1⦌) := by
      funext l
      fin_cases l
      exact Subsingleton.elim _ _
    rw [← e, op_comp, R.map_comp]
    rfl
  exact (el.trans (side hl.symm)) ▸ (er.trans (side hr.symm)) ▸ hπ

/-- In a walking condensation whose objects all lie in the components of `X` and `Y`, every
object is a retract of one in the component of `X` in the homotopy category. -/
theorem exists_retract (hR : IsCompleteNFoldSegal R)
    (hXY : ∀ z : R.Obj, SSet.π₀.mk z = SSet.π₀.mk (objMap i (condensationPresentationX 1)) ∨
      SSet.π₀.mk z = SSet.π₀.mk (objMap i (condensationPresentationY 1))) (z : R.Obj) :
    ∃ (x : R.Obj) (_ : SSet.π₀.mk x = SSet.π₀.mk (objMap i (condensationPresentationX 1)))
      (r : hoCat.mk x ⟶ hoCat.mk z) (s : hoCat.mk z ⟶ hoCat.mk x), s ≫ r = 𝟙 _ := by
  rcases hXY z with h | h
  · exact ⟨z, h, 𝟙 _, 𝟙 _, Category.id_comp _⟩
  · obtain ⟨f, g, hfg, -⟩ := exists_isIso_comp i hR
    have := hR.2.1 (zeroIndex 1)
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
    obtain ⟨u⟩ := hoCat.nonempty_iso_of_edge e
    exact ⟨_, rfl, g ≫ inv (f ≫ g) ≫ u.inv, u.hom ≫ f, by
      simp [← Category.assoc f g]⟩

end Retract

/-- The functor of a map sends the class of an edge to the class of its image. -/
theorem exists_map_homOfEdge_eq {X Y : NUpleSimplicialSpace.{u} 1} (f : X ⟶ Y) {x y : X.Obj}
    (a : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource X.zeroSlice a = X.objZero x)
    (ht : edgeTarget X.zeroSlice a = X.objZero y) :
    ∃ hs' ht', (hoCat.map f).map (hoCat.homOfEdge a hs ht) =
      hoCat.homOfEdge (x := objMap f x) (y := objMap f y)
        ((f.app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) a) hs' ht' := by
  let φ : X.zeroSlice ⟶ Y.zeroSlice :=
    Functor.whiskerRight (curryMap f) ((evaluation _ _).obj (op (zeroIndex 0)))
  have hz : ∀ z : X.Obj, (φ.app (op ⦋0⦌)).app (op ⦋0⦌) (X.objZero z) = Y.objZero (objMap f z) :=
    fun z => ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.naturality (toZero (firstIndex 0 ⦋0⦌)).op) (op ⦋0⦌)) z
  refine ⟨(edgeSource_map φ a).trans ((congrArg _ hs).trans (hz x)),
    (edgeTarget_map φ a).trans ((congrArg _ ht).trans (hz y)), (hoCat.map_map_homMk f _).trans
      (congrArg (fun t => hoCat.homMk (x := objMap f x) (y := objMap f y) t) ?_)⟩
  dsimp only [objMap, homSpaceMap, hoPullbackFunctor.map]
  exact congrArg SSet.yonedaEquiv ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _)))

/-- Let every object of a complete Segal space `R` be a retract in the homotopy category of one
in the components `S`.  A map of the full subobject on `S` into the nerve of a category in which
idempotents split and every isomorphism is an identity extends to `R`. -/
theorem exists_extension_fullSub {R : NUpleSimplicialSpace.{u} 1} (hR : IsCompleteNFoldSegal R)
    {S : Set (SSet.π₀ (R.obj (op (zeroIndex 1))))}
    (hret : ∀ z : R.Obj, ∃ (x : R.Obj) (_ : SSet.π₀.mk x ∈ S)
      (r : hoCat.mk x ⟶ hoCat.mk z) (s : hoCat.mk z ⟶ hoCat.mk x), s ≫ r = 𝟙 _)
    {C : Type u} [Category.{u} C] [IsIdempotentComplete C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    (α' : fullSub R S ⟶ discreteSpace.obj (nerve C)) :
    ∃ β : R ⟶ discreteSpace.obj (nerve C), fullSubι R S ≫ β = α' := by
  have hM : IsCompleteNFoldSegal (fullSub R S) := Condensation.isCompleteNFoldSegal_fullSub hR S
  have id_app : ∀ (v : zeroIndex 1 ⟶ zeroIndex 1) (x : R.Obj),
      (R.map v.op).app (op ⦋0⦌) x = x := fun v x => by
    rw [hom_zeroIndex_ext v (𝟙 _), op_id, R.map_id]
    rfl
  let P : ObjectProperty (hoCat R) := fun z =>
    ∃ x : R.Obj, hoCat.mk x = z ∧ SSet.π₀.mk x ∈ S
  let K := hoCat.map (fullSubι R S)
  let A := hoCat.map α' ⋙ hoCat.ofNerve C
  have hK : ∀ z, P (K.obj z) := by
    intro z
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 z
    refine ⟨x.1, rfl, ?_⟩
    have h := mem_componentsSubcomplex_zero.1 (x.2 (𝟙 _))
    rw [id_app] at h
    exact h
  have : ∀ x y, IsIso (homSpaceMap (fullSubι R S) x y) := fun x y =>
    Condensation.isIso_homSpaceMap_fullSubι R S x y
  obtain ⟨hfull, hfaithful⟩ : K.Full ∧ K.Faithful := hoCat_map_full_faithful_of_isIso _
    (hM.1.1.isSegalSpace_curry_comp_evaluation (zeroIndex 0))
    (hR.1.1.isSegalSpace_curry_comp_evaluation (zeroIndex 0))
  let K' := P.lift K hK
  have : K'.EssSurj := ⟨fun ⟨_, x, hx, hπ⟩ => ⟨hoCat.mk
    (⟨x, fun v => mem_componentsSubcomplex_zero.2 ((congrArg SSet.π₀.mk (id_app v x)).symm ▸ hπ)⟩ :
      (fullSub R S).Obj),
    ⟨eqToIso (ObjectProperty.FullSubcategory.ext hx)⟩⟩⟩
  have : K'.IsEquivalence := {}
  have hP : ∀ z : hoCat R, ∃ (x : P.FullSubcategory) (r : x.obj ⟶ z) (s : z ⟶ x.obj),
      s ≫ r = 𝟙 z := by
    intro z
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 z
    obtain ⟨x, hx, r, s, h⟩ := hret y
    exact ⟨⟨hoCat.mk x, x, rfl, hx⟩, r, s, h⟩
  obtain ⟨F, ⟨ε⟩⟩ := exists_extension_of_retracts P (K'.inv ⋙ A) hP
  let η : K ⋙ F ≅ A := Functor.isoWhiskerLeft K' ε ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight K'.asEquivalence.unitIso.symm A ≪≫ A.leftUnitor
  have hη : K ⋙ F = A := by
    choose h e using fun z => hC _ _ (η.hom.app z) inferInstance
    refine CategoryTheory.Functor.ext h fun z z' f => ?_
    have n := η.hom.naturality f
    rw [e z, e z'] at n
    rw [← reassoc_of% n]
    simp
  obtain ⟨β, hβ⟩ := exists_natTrans_of_hoCat_functor hC hR.1 F
  have hedge : ∀ e : ((fullSub R S).obj (op (firstIndex 0 ⦋1⦌))) _⦋0⦌,
      ((fullSubι R S ≫ β).app _).app (op ⦋0⦌) e = (α'.app _).app (op ⦋0⦌) e := by
    intro e
    let M := fullSub R S
    let v (k : Fin 2) : M.Obj := (M.map (firstVertex 0 (a := ⦋1⦌) k).op).app (op ⦋0⦌) e
    have ends : ∀ k : Fin 2,
        (M.map (firstHom 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)).op).app (op ⦋0⦌) e =
          M.objZero (v k) := fun k => by
      rw [firstHom_const_eq, op_comp, M.map_comp]
      rfl
    obtain ⟨hs', ht', hm⟩ := exists_map_homOfEdge_eq (fullSubι R S)
      (x := v 0) (y := v 1) e (ends 0) (ends 1)
    refine ((hβ _ _ _ hs' ht').trans ?_).trans
      (app_eq_mk₁_map_homOfEdge α' e (ends 0) (ends 1)).symm
    have cast : ∀ {a b a' b' : C} (f : a ⟶ b) (g : a' ⟶ b'), a = a' → b = b' → HEq f g →
        (ComposableArrows.mk₁ f : ComposableArrows C 1) = ComposableArrows.mk₁ g := by
      rintro a b a' b' f g rfl rfl hfg
      rw [eq_of_heq hfg]
    refine (congrArg (fun w => ComposableArrows.mk₁ (F.map w)) hm.symm).trans ?_
    refine cast ((K ⋙ F).map (hoCat.homOfEdge e (ends 0) (ends 1))) _
      (congrArg (fun G : _ ⥤ C => G.obj (hoCat.mk (v 0))) hη)
      (congrArg (fun G : _ ⥤ C => G.obj (hoCat.mk (v 1))) hη) ?_
    rw [hη]
  have hobj : ∀ x : (fullSub R S).Obj,
      objMap (fullSubι R S ≫ β) x = objMap α' x := by
    intro x
    let M := fullSub R S
    have e : ∀ γ : M ⟶ discreteSpace.obj (nerve C), objMap γ x =
        ((discreteSpace.obj (nerve C)).map (firstVertex 0 (a := ⦋1⦌) 0).op).app (op ⦋0⦌)
          ((γ.app _).app (op ⦋0⦌) ((M.map (toZero (firstIndex 0 ⦋1⦌)).op).app (op ⦋0⦌) x)) := by
      intro γ
      have n := congrArg (fun f => f.app (op ⦋0⦌) ((M.map (toZero (firstIndex 0 ⦋1⦌)).op).app
        (op ⦋0⦌) x)) (γ.naturality (firstVertex 0 (a := ⦋1⦌) 0).op)
      refine Eq.trans ?_ n
      change objMap γ x = (γ.app _).app (op ⦋0⦌) ((M.map _).app _ ((M.map _).app _ x))
      rw [← NatTrans.comp_app_apply (M.map (toZero (firstIndex 0 ⦋1⦌)).op)
        (M.map (firstVertex 0 (a := ⦋1⦌) 0).op), ← M.map_comp, ← op_comp,
        firstVertex_comp_toZero, op_id, M.map_id]
      rfl
    rw [e, e, hedge]
  have hαβ : fullSubι R S ≫ β = α' := natTrans_eq_of_edges hobj hedge
  exact ⟨β, hαβ⟩

/-- Let every object of a complete Segal space `R` be a retract in the homotopy category of one
in the components `S`.  Two maps of `R` into the nerve of a category in which every isomorphism is
an identity are equal when they agree on the full subobject on `S`. -/
theorem natTrans_eq_of_fullSubι_comp_eq {R : NUpleSimplicialSpace.{u} 1}
    (hR : IsCompleteNFoldSegal R) {S : Set (SSet.π₀ (R.obj (op (zeroIndex 1))))}
    (hret : ∀ z : R.Obj, ∃ (x : R.Obj) (_ : SSet.π₀.mk x ∈ S)
      (r : hoCat.mk x ⟶ hoCat.mk z) (s : hoCat.mk z ⟶ hoCat.mk x), s ≫ r = 𝟙 _)
    {C : Type u} [Category.{u} C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    {β β' : R ⟶ discreteSpace.obj (nerve C)} (h : fullSubι R S ≫ β = fullSubι R S ≫ β') :
    β = β' := by
  have hM : IsCompleteNFoldSegal (fullSub R S) := Condensation.isCompleteNFoldSegal_fullSub hR S
  have : ∀ x y, IsIso (homSpaceMap (fullSubι R S) x y) := fun x y =>
    Condensation.isIso_homSpaceMap_fullSubι R S x y
  obtain ⟨hfull, -⟩ := hoCat_map_full_faithful_of_isIso (fullSubι R S)
    (hM.1.1.isSegalSpace_curry_comp_evaluation (zeroIndex 0))
    (hR.1.1.isSegalSpace_curry_comp_evaluation (zeroIndex 0))
  refine natTrans_eq_of_hoCat_map_eq (functor_eq_of_retracts (hoCat.map (fullSubι R S)) hC
    (fun z => ?_) (by rw [← Functor.assoc, ← Functor.assoc, ← hoCat.map_comp,
      ← hoCat.map_comp, h]))
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 z
  obtain ⟨x, hx, r, s, w⟩ := hret y
  exact ⟨hoCat.mk ⟨x, fun v => mem_componentsSubcomplex_zero.2 (by
    rwa [hom_zeroIndex_ext v (𝟙 _), op_id, R.map_id])⟩, r, s, w⟩

/-- Condensation monads split in the nerve of a category in which idempotents split and every
isomorphism is an identity. -/
theorem splits_of_isIdempotentComplete {R : NUpleSimplicialSpace.{u} 1}
    (i : condensationPresentation.{u} 1 ⟶ R) (hR : IsCompleteNFoldSegal R)
    (hXY : ∀ z : R.Obj, SSet.π₀.mk z = SSet.π₀.mk (objMap i (condensationPresentationX 1)) ∨
      SSet.π₀.mk z = SSet.π₀.mk (objMap i (condensationPresentationY 1)))
    {C : Type u} [Category.{u} C] [IsIdempotentComplete C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    (φ : (coherentNat (modelMonad i) (discreteSpace.obj (nerve C))) _⦋0⦌) :
    SplitsIn i φ := by
  obtain ⟨α, rfl⟩ := exists_natTrans_eq_of_discrete
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C) φ
  obtain ⟨β, hαβ⟩ := exists_extension_fullSub hR
    (fun z => exists_retract i hR hXY z) hC (S := monadComponent i) α
  exact ⟨coherentNat.ofNatTrans β, congrArg SSet.π₀.mk
    ((coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans hαβ))⟩

/-- Two splittings of one idempotent are equal when every isomorphism is an identity. -/
theorem heq_of_split_eq {C : Type u} [Category.{u} C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) {X X' Y Y' : C}
    (hX : X = X') {g : X ⟶ Y} {f : Y ⟶ X} {g' : X' ⟶ Y'} {f' : Y' ⟶ X'} (h : f ≫ g = 𝟙 Y)
    (h' : f' ≫ g' = 𝟙 Y') (e : HEq (g ≫ f) (g' ≫ f')) : Y = Y' ∧ HEq f f' ∧ HEq g g' := by
  subst hX
  have e := eq_of_heq e
  have : IsIso (f ≫ g') := ⟨f' ≫ g, by
    rw [Category.assoc, ← Category.assoc g' f', ← e, Category.assoc, h, Category.comp_id, h],
    by rw [Category.assoc, ← Category.assoc g f, e, Category.assoc, h', Category.comp_id, h']⟩
  obtain ⟨rfl, k⟩ := hC _ _ (f ≫ g') inferInstance
  rw [eqToHom_refl] at k
  have hg : g' = g := by
    rw [← Category.comp_id g', ← h', ← Category.assoc, ← e, Category.assoc, k, Category.comp_id]
  subst hg
  refine ⟨rfl, heq_of_eq ?_, HEq.rfl⟩
  rw [← Category.comp_id f, ← Category.id_comp f', ← h, Category.assoc, ← e, Category.comp_id,
    ← Category.assoc, h, Category.id_comp]

/-- In a category without other isomorphisms than identities, a functor sends the idempotent of a
retraction to the composite of the two images. -/
theorem map_comp_inv_comp {H : Type u'} [Category.{v'} H] {C : Type u} [Category.{u} C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) (F : H ⥤ C) {X Y : H}
    (f : Y ⟶ X) (g : X ⟶ Y) [IsIso (f ≫ g)] :
    F.map (g ≫ inv (f ≫ g) ≫ f) = F.map g ≫ F.map f ∧ F.map f ≫ F.map g = 𝟙 _ := by
  obtain ⟨_, e⟩ := hC _ _ (F.map (inv (f ≫ g))) inferInstance
  obtain ⟨_, e'⟩ := hC _ _ (F.map (f ≫ g)) inferInstance
  exact ⟨by rw [F.map_comp, F.map_comp, e, eqToHom_refl, Category.id_comp],
    by rw [← F.map_comp, e', eqToHom_refl]⟩

/-- Over a free model two maps into a nerve without isomorphisms but identities are equal when they
agree at `X` and at the composite of the two arrows of the triangle there. -/
theorem eq_of_composite_heq {R : NUpleSimplicialSpace.{u} 1} (i : condensationPresentation.{u} 1 ⟶
    R)
    (hi : IsFreeOn i) {C : Type u} [Category.{u} C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    {f : hoCat.mk (objMap i (condensationPresentationY 1)) ⟶ hoCat.mk (objMap i
        (condensationPresentationX 1))}
    {g : hoCat.mk (objMap i (condensationPresentationX 1)) ⟶ hoCat.mk (objMap i
        (condensationPresentationY 1))}
    [IsIso (f ≫ g)] {β β' : R ⟶ discreteSpace.obj (nerve C)}
    (hext : objMap β (objMap i (condensationPresentationX 1)) =
        objMap β' (objMap i (condensationPresentationX 1)) →
      objMap β (objMap i (condensationPresentationY 1)) = objMap β' (objMap i
          (condensationPresentationY 1)) →
      HEq ((hoCat.map β ⋙ hoCat.ofNerve C).map f) ((hoCat.map β' ⋙ hoCat.ofNerve C).map f) →
      HEq ((hoCat.map β ⋙ hoCat.ofNerve C).map g) ((hoCat.map β' ⋙ hoCat.ofNerve C).map g) →
      i ≫ β = i ≫ β')
    (hX : objMap β (objMap i (condensationPresentationX 1)) =
      objMap β' (objMap i (condensationPresentationX 1)))
    (he : HEq ((hoCat.map β ⋙ hoCat.ofNerve C).map g ≫ (hoCat.map β ⋙ hoCat.ofNerve C).map f)
      ((hoCat.map β' ⋙ hoCat.ofNerve C).map g ≫ (hoCat.map β' ⋙ hoCat.ofNerve C).map f)) :
    β = β' := by
  obtain ⟨hY, hf, hg⟩ := heq_of_split_eq hC (congrArg nerveEquiv hX)
    (map_comp_inv_comp hC (hoCat.map β ⋙ hoCat.ofNerve C) f g).2
    (map_comp_inv_comp hC (hoCat.map β' ⋙ hoCat.ofNerve C) f g).2 he
  have hiβ : i ≫ β = i ≫ β' := hext hX (nerveEquiv.injective hY) hf hg
  have hπ : SSet.π₀.mk (coherentNat.ofNatTrans β) = SSet.π₀.mk (coherentNat.ofNatTrans β') := by
    refine (hi.2 _ ((discreteSpace.isCompleteNFoldSegal_nerve_iff C).2 hC)).bijective_mapπ₀.1 ?_
    erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
      coherentNat.precomp_ofNatTrans, hiβ]
  exact natTrans_eq_of_π₀_mk_eq
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C) hπ

/-- The walking condensation monad classifies idempotents: it has an idempotent endomorphism of
`X`, and in a category in which idempotents split and every isomorphism is an identity each
idempotent is the value there of exactly one condensation monad. -/
theorem exists_idempotent_classifying {R : NUpleSimplicialSpace.{u} 1}
    (i : condensationPresentation.{u} 1 ⟶ R) (hi : IsFreeOn i)
    (hM : IsCompleteNFoldSegal (modelMonad i))
    (hXY : ∀ z : R.Obj, SSet.π₀.mk z = SSet.π₀.mk (objMap i (condensationPresentationX 1)) ∨
      SSet.π₀.mk z = SSet.π₀.mk (objMap i (condensationPresentationY 1))) :
    ∃ (x₀ : (modelMonad i).Obj) (e₀ : hoCat.mk x₀ ⟶ hoCat.mk x₀),
      objMap (modelMonadι i) x₀ = objMap i (condensationPresentationX 1) ∧
      e₀ ≫ e₀ = e₀ ∧
      ∀ {C : Type u} [Category.{u} C] [IsIdempotentComplete C],
        (∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) →
        ∀ (a : C) (e : a ⟶ a), e ≫ e = e →
          ∃! α : modelMonad i ⟶ discreteSpace.obj (nerve C),
            ∃ h : (hoCat.map α ⋙ hoCat.ofNerve C).obj (hoCat.mk x₀) = a,
              (hoCat.map α ⋙ hoCat.ofNerve C).map e₀ = eqToHom h ≫ e ≫ eqToHom h.symm := by
  obtain ⟨f, g, hfg, hext⟩ := exists_isIso_comp i hi.1
  have id_app : ∀ (v : zeroIndex 1 ⟶ zeroIndex 1) (x : R.Obj),
      (R.map v.op).app (op ⦋0⦌) x = x := fun v x => by
    rw [hom_zeroIndex_ext v (𝟙 _), op_id, R.map_id]
    rfl
  let x₀ : (modelMonad i).Obj := ⟨objMap i (condensationPresentationX 1), fun v =>
    mem_componentsSubcomplex_zero.2 (congrArg SSet.π₀.mk (id_app v _))⟩
  let K := hoCat.map (modelMonadι i)
  have : ∀ x y, IsIso (homSpaceMap (modelMonadι i) x y) := fun x y =>
    Condensation.isIso_homSpaceMap_fullSubι R (monadComponent i) x y
  obtain ⟨hfull, hfaithful⟩ : K.Full ∧ K.Faithful := hoCat_map_full_faithful_of_isIso _
    (hM.1.1.isSegalSpace_curry_comp_evaluation (zeroIndex 0))
    (hi.1.1.1.isSegalSpace_curry_comp_evaluation (zeroIndex 0))
  obtain ⟨e₀, he₀⟩ := K.map_surjective
    (show K.obj (hoCat.mk x₀) ⟶ K.obj (hoCat.mk x₀) from g ≫ inv (f ≫ g) ≫ f)
  refine ⟨x₀, e₀, rfl, K.map_injective ?_, fun {C _ _} hC a e w => ?_⟩
  · rw [K.map_comp, he₀]
    change (g ≫ inv (f ≫ g) ≫ f) ≫ g ≫ inv (f ≫ g) ≫ f = g ≫ inv (f ≫ g) ≫ f
    simp only [Category.assoc]
    rw [← Category.assoc f g, IsIso.hom_inv_id_assoc]
  have value : ∀ β : R ⟶ discreteSpace.obj (nerve C),
      HEq ((hoCat.map (modelMonadι i ≫ β) ⋙ hoCat.ofNerve C).map e₀)
        ((hoCat.map β ⋙ hoCat.ofNerve C).map g ≫ (hoCat.map β ⋙ hoCat.ofNerve C).map f) := by
    intro β
    rw [hoCat.map_comp, ← (map_comp_inv_comp hC (hoCat.map β ⋙ hoCat.ofNerve C) f g).1]
    exact heq_of_eq (congrArg (fun v => (hoCat.map β ⋙ hoCat.ofNerve C).map v) he₀)
  obtain ⟨b, j, p, hjp, hpj⟩ := IsIdempotentComplete.idempotents_split a e w
  obtain ⟨G, hG⟩ := (hi.2 _ WalkingRetract.isCompleteNFoldSegal_nerve).bijective_mapπ₀.2
    (SSet.π₀.mk (coherentNat.ofNatTrans toWalkingRetract.{u}))
  obtain ⟨G, rfl⟩ := SSet.π₀.mk_surjective G
  obtain ⟨G, rfl⟩ := exists_natTrans_eq_of_discrete
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve WalkingRetract.{u}) G
  erw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hG
  have hG' : i ≫ G = toWalkingRetract.{u} := natTrans_eq_of_π₀_mk_eq
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve WalkingRetract.{u}) hG
  let G' : R ⟶ discreteSpace.obj (nerve WalkingRetract.{u}) := G
  have hG'' : i ≫ G' = toWalkingRetract.{u} := hG'
  let β := G' ≫ discreteSpace.map (nerveMap (WalkingRetract.desc p j hjp))
  have hFβ : hoCat.map β ⋙ hoCat.ofNerve C =
      (hoCat.map G' ⋙ hoCat.ofNerve _) ⋙ WalkingRetract.desc p j hjp := by
    rw [hoCat.map_comp, Functor.assoc, hoCat.map_nerveMap_comp_ofNerve, Functor.assoc]
  have hbig : (hoCat.map G' ⋙ hoCat.ofNerve _).obj (hoCat.mk (objMap i (condensationPresentationX
      1))) =
      WalkingRetract.big :=
    congrArg nerveEquiv ((congrArg (fun φ => objMap φ (condensationPresentationX 1)) hG'').trans
      objMap_toWalkingRetract_X)
  have hsmall : (hoCat.map G' ⋙ hoCat.ofNerve _).obj
      (hoCat.mk (objMap i (condensationPresentationY 1))) = WalkingRetract.small :=
    congrArg nerveEquiv ((congrArg (fun φ => objMap φ (condensationPresentationY 1)) hG'').trans
      objMap_toWalkingRetract_Y)
  have key : ∀ {P Q : WalkingRetract.{u}} (hP : P = .big) (hQ : Q = .small) (k : P ⟶ Q)
      (l : Q ⟶ P), HEq ((WalkingRetract.desc p j hjp).map k ≫
        (WalkingRetract.desc p j hjp).map l) e := by
    rintro P Q rfl rfl k l
    change WalkingRetract.Hom _ _ at k l
    cases k
    cases l
    exact heq_of_eq hpj
  have hβ : HEq ((hoCat.map (modelMonadι i ≫ β) ⋙ hoCat.ofNerve C).map e₀) e := by
    refine (value β).trans ?_
    rw [hFβ]
    exact key hbig hsmall _ _
  have hobj : (hoCat.map (modelMonadι i ≫ β) ⋙ hoCat.ofNerve C).obj
      (hoCat.mk x₀) = a := by
    rw [hoCat.map_comp, Functor.assoc, hFβ]
    exact congrArg (WalkingRetract.desc p j hjp).obj hbig
  refine ⟨modelMonadι i ≫ β,
    ⟨hobj, (CategoryTheory.conj_eqToHom_iff_heq _ _ hobj hobj).2 hβ⟩, fun α ⟨h, hα⟩ => ?_⟩
  obtain ⟨ψ, hψ⟩ := splits_of_isIdempotentComplete i hi.1 hXY hC (coherentNat.ofNatTrans α)
  obtain ⟨β', rfl⟩ := exists_natTrans_eq_of_discrete
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C) ψ
  erw [coherentNat.precomp_ofNatTrans] at hψ
  have hαβ : modelMonadι i ≫ β' = α := natTrans_eq_of_π₀_mk_eq
    (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C) hψ
  let β₁ : R ⟶ discreteSpace.obj (nerve C) := β'
  have hαβ₁ : modelMonadι i ≫ β₁ = α := hαβ
  subst hαβ₁
  have hX : objMap β₁ (objMap i (condensationPresentationX 1)) =
      objMap β (objMap i (condensationPresentationX 1)) := nerveEquiv.injective (h.trans hobj.symm)
  exact congrArg _ (eq_of_composite_heq i hi hC hext hX
    (((value β₁).symm.trans ((CategoryTheory.conj_eqToHom_iff_heq _ _ h h).1 hα)).trans
      (hβ.symm.trans (value β))))

/-- A walking condensation monad of a free model is a complete Segal space. -/
theorem isCompleteNFoldSegal_walkingCondensationMonad {n : ℕ} {R : NUpleSimplicialSpace.{u} n}
    (i : condensationPresentation.{u} n ⟶ R) (hi : IsFreeOn i) :
    IsCompleteNFoldSegal (modelMonad i) :=
  Condensation.isCompleteNFoldSegal_fullSub hi.1 _

/-- Where every isomorphism is an identity, the nerve of a category with discrete levels is
condensation complete exactly when idempotents split in the category. -/
theorem isCondensationComplete_nerve_iff {C : Type u} [Category.{u} C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) :
    IsCondensationComplete (discreteSpace.obj (nerve C)) ↔ IsIdempotentComplete C := by
  refine ⟨fun h => ⟨fun a e w => ?_⟩, fun h =>
    isCondensationComplete_succ_of_models (fun _ _ => trivial) fun R i hi φ => ?_⟩
  · obtain ⟨R, i, hi⟩ := HigherFusion.exists_walkingCondensation.{u} 1
    obtain ⟨b, p, j, h₁, h₂⟩ := exists_split_of_isCondensationComplete i hi h e w
    exact ⟨b, j, p, h₁, h₂⟩
  · exact splits_of_isIdempotentComplete i hi.1
      (Condensation.π₀_mk_obj_eq_X_or_Y hi) hC φ


/-- Where every isomorphism is an identity, a condensation monad in a nerve has at most one
splitting. -/
theorem splitting_unique {R : NUpleSimplicialSpace.{u} 1} (i : condensationPresentation.{u} 1 ⟶ R)
    (hi : IsFreeOn i) {C : Type u} [Category.{u} C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    {β β' : R ⟶ discreteSpace.obj (nerve C)}
    (h : modelMonadι i ≫ β = modelMonadι i ≫ β') : β = β' := by
  obtain ⟨f, g, hfg, hext⟩ := exists_isIso_comp i hi.1
  have id_app : ∀ (v : zeroIndex 1 ⟶ zeroIndex 1) (x : R.Obj),
      (R.map v.op).app (op ⦋0⦌) x = x := fun v x => by
    rw [hom_zeroIndex_ext v (𝟙 _), op_id, R.map_id]
    rfl
  let x₀ : (modelMonad i).Obj := ⟨objMap i (condensationPresentationX 1), fun v =>
    mem_componentsSubcomplex_zero.2 (congrArg SSet.π₀.mk (id_app v _))⟩
  let K := hoCat.map (modelMonadι i)
  have : ∀ x y, IsIso (homSpaceMap (modelMonadι i) x y) := fun x y =>
    Condensation.isIso_homSpaceMap_fullSubι R (monadComponent i) x y
  obtain ⟨hfull, -⟩ : K.Full ∧ K.Faithful := hoCat_map_full_faithful_of_isIso _
    ((isCompleteNFoldSegal_walkingCondensationMonad i hi).1.1.isSegalSpace_curry_comp_evaluation
      (zeroIndex 0))
    (hi.1.1.1.isSegalSpace_curry_comp_evaluation (zeroIndex 0))
  obtain ⟨e₀, he₀⟩ := K.map_surjective
    (show K.obj (hoCat.mk x₀) ⟶ K.obj (hoCat.mk x₀) from g ≫ inv (f ≫ g) ≫ f)
  have value : ∀ γ : R ⟶ discreteSpace.obj (nerve C),
      HEq ((hoCat.map (modelMonadι i ≫ γ) ⋙ hoCat.ofNerve C).map e₀)
        ((hoCat.map γ ⋙ hoCat.ofNerve C).map g ≫ (hoCat.map γ ⋙ hoCat.ofNerve C).map f) := by
    intro γ
    rw [hoCat.map_comp, ← (map_comp_inv_comp hC (hoCat.map γ ⋙ hoCat.ofNerve C) f g).1]
    exact heq_of_eq (congrArg (fun v => (hoCat.map γ ⋙ hoCat.ofNerve C).map v) he₀)
  have hX : objMap β (objMap i (condensationPresentationX 1)) =
      objMap β' (objMap i (condensationPresentationX 1)) := congrArg (fun γ => objMap γ x₀) h
  have he : HEq ((hoCat.map (modelMonadι i ≫ β) ⋙ hoCat.ofNerve C).map e₀)
      ((hoCat.map (modelMonadι i ≫ β') ⋙ hoCat.ofNerve C).map e₀) := by rw [h]
  exact eq_of_composite_heq i hi hC hext hX ((value β).symm.trans (he.trans (value β')))

end HigherFusion
