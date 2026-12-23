/-
Units and the order of factors in tensor products of 2-morphisms of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionSquares
import Canon.Lemmas.StatementNotions.Dicategory.TensorAssociator
import Canon.StatementNotions.Dicategory.TensorSymmetry

/-!
# Laws of units and of the symmetry of tensor products

The isomorphisms for the unit and for the two orders of factors are natural in 2-morphisms and
compatible with composites and identities.

## Main results

* `StatementNotions.HomotopyTwoCategory.corresponds_braidingOne`,
  `StatementNotions.HomotopyTwoCategory.corresponds_leftUnitorOne`,
  `StatementNotions.HomotopyTwoCategory.corresponds_rightUnitorOne`: naturality.
* `StatementNotions.HomotopyTwoCategory.corresponds_braidingOne_id`,
  `StatementNotions.HomotopyTwoCategory.corresponds_leftUnitorOne_id`,
  `StatementNotions.HomotopyTwoCategory.corresponds_rightUnitorOne_id`: identities.
* `StatementNotions.HomotopyTwoCategory.corresponds_braidingOne_comp`,
  `StatementNotions.HomotopyTwoCategory.corresponds_leftUnitorOne_comp`,
  `StatementNotions.HomotopyTwoCategory.corresponds_rightUnitorOne_comp`: composites.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

namespace Smc

variable {W X Y : smc.{u, v}.Obj} {x y x' y' a b a' b' : X.carrier}

/-- Equal isomorphisms with units are equal. -/
theorem isEqUpTo_cancelUnit {l m : W ⟶ X} (h : l = m)
    {e : x ≅ l.toFunctor.obj (𝟙_ W.carrier) ⊗ y} {e' : x' ≅ m.toFunctor.obj (𝟙_ W.carrier) ⊗ y'}
    (he : IsEqUpTo e.hom e'.hom) (hy : y = y') :
    IsEqUpTo (cancelUnit l e).hom (cancelUnit m e').hom := by
  subst h hy
  obtain rfl := he.left
  obtain rfl : e = e' := Iso.ext (eq_of_isEqUpTo he)
  exact isEqUpTo_refl _

/-- The image of an isomorphism with a unit. -/
theorem map_cancelUnit (l : W ⟶ X) (m : X ⟶ Y) (e : x ≅ l.toFunctor.obj (𝟙_ W.carrier) ⊗ y) :
    m.toFunctor.map (cancelUnit l e).hom = (cancelUnit (l ≫ m) (mapTensorIso m e)).hom := by
  have hc : (unitComparison (l ≫ m)).inv =
      m.toFunctor.map (unitComparison l).inv ≫ (unitComparison m).inv := rfl
  have hl : (λ_ (m.toFunctor.obj y)).hom = ((unitComparison m).hom ⊗ₘ 𝟙 (m.toFunctor.obj y)) ≫
      (tensorator m (𝟙_ X.carrier) y).hom ≫ m.toFunctor.map (λ_ y).hom := by
    rw [tensorHom_id]
    exact Functor.LaxMonoidal.left_unitality m.toFunctor y
  have hn := tensorator_naturality m (unitComparison l).inv (𝟙 y)
  show m.toFunctor.map (e.hom ≫ ((unitComparison l).inv ⊗ₘ 𝟙 y) ≫ (λ_ y).hom) =
    (m.toFunctor.map e.hom ≫ (tensorator m _ y).inv) ≫
      ((unitComparison (l ≫ m)).inv ⊗ₘ 𝟙 (m.toFunctor.obj y)) ≫ (λ_ (m.toFunctor.obj y)).hom
  rw [hc, hl, Functor.map_comp, Functor.map_comp, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← Category.assoc, ← hn, m.toFunctor.map_id]
  simp only [tensorHom_id, ← comp_whiskerRight_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The isomorphism of a tensor product with the unit is the left unitor. -/
theorem cancelUnit_id (x : X.carrier) : cancelUnit (𝟙 X) (Iso.refl (𝟙_ X.carrier ⊗ x)) = λ_ x := by
  have h : (unitComparison (𝟙 X)).inv ⊗ₘ 𝟙 x = 𝟙 (𝟙_ X.carrier ⊗ x) := id_tensorHom_id _ _
  exact Iso.ext ((Category.id_comp _).trans
    ((congrArg (· ≫ (λ_ x).hom) h).trans (Category.id_comp (λ_ x).hom)))

/-- The image of a left unitor. -/
theorem map_leftUnitor (m : X ⟶ Y) (x : X.carrier) : m.toFunctor.map (λ_ x).hom =
    (cancelUnit m (mapTensorIso m (Iso.refl (𝟙_ X.carrier ⊗ x)))).hom := by
  rw [← cancelUnit_id, map_cancelUnit]
  exact eq_of_isEqUpTo (isEqUpTo_cancelUnit (Category.id_comp m) (isEqUpTo_refl _) rfl)

/-- An isomorphism with a unit, after a morphism. -/
theorem comp_cancelUnit_hom {l : W ⟶ X} (i : x' ⟶ x) {e : x ≅ l.toFunctor.obj (𝟙_ W.carrier) ⊗ y}
    {e' : x' ≅ l.toFunctor.obj (𝟙_ W.carrier) ⊗ y} (h : i ≫ e.hom = e'.hom) :
    i ≫ (cancelUnit l e).hom = (cancelUnit l e').hom := by
  simp [cancelUnit, reassoc_of% h]

/-- Equal isomorphisms with the two orders are equal. -/
theorem isEqUpTo_swapTensor {e : x ≅ a ⊗ b} {f : y ≅ b ⊗ a} {e' : x' ≅ a' ⊗ b'} {f' : y' ≅ b' ⊗ a'}
    (he : IsEqUpTo e.hom e'.hom) (hf : IsEqUpTo f.hom f'.hom) (ha : a = a') (hb : b = b') :
    IsEqUpTo (swapTensor e f).hom (swapTensor e' f').hom := by
  subst ha hb
  exact isEqUpTo_comp he (isEqUpTo_comp (isEqUpTo_refl _) hf.isoInv)

/-- The image of an isomorphism between the two orders. -/
theorem map_swapTensor (m : X ⟶ Y) (e : x ≅ a ⊗ b) (f : y ≅ b ⊗ a) :
    m.toFunctor.map (swapTensor e f).hom =
      (swapTensor (mapTensorIso m e) (mapTensorIso m f)).hom := by
  have h : (tensorator m a b).hom ≫ m.toFunctor.map (β_ a b).hom =
      (β_ (m.toFunctor.obj a) (m.toFunctor.obj b)).hom ≫ (tensorator m b a).hom :=
    Functor.LaxBraided.braided a b
  show m.toFunctor.map (e.hom ≫ (β_ a b).hom ≫ f.inv) = (m.toFunctor.map e.hom ≫
    (tensorator m a b).inv) ≫ (β_ (m.toFunctor.obj a) (m.toFunctor.obj b)).hom ≫
      (tensorator m b a).hom ≫ m.toFunctor.map f.inv
  rw [Functor.map_comp, Functor.map_comp, Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, reassoc_of% h]

/-- The image of a braiding. -/
theorem map_braiding (m : X ⟶ Y) (x y : X.carrier) : m.toFunctor.map (β_ x y).hom =
    (swapTensor (mapTensorIso m (Iso.refl (x ⊗ y))) (mapTensorIso m (Iso.refl (y ⊗ x)))).hom := by
  rw [← map_swapTensor]
  simp [swapTensor]

/-- Two ways around a square of isomorphisms with the two orders. -/
theorem comp_swapTensor_hom (e : x ≅ a ⊗ b) (f : y ≅ b ⊗ a) (e' : x' ≅ a ⊗ b) (f' : y' ≅ b ⊗ a) :
    (e ≪≫ e'.symm).hom ≫ (swapTensor e' f').hom = (swapTensor e f).hom ≫ (f ≪≫ f'.symm).hom := by
  simp [swapTensor]

end Smc

namespace HomBicategory

open CellClasses Smc

variable {C : Dicategory smc.{u, v}} {x y p q x' y' p' q' r t : C.C₁.carrier}
  {h g k k' : C.C₂.carrier}

/-- A tensor product of a 2-cell with a unit is joined to it. -/
theorem IsTensorCell.joins_cancelUnit {l : C.C₀ ⟶ C.C₂} {l₁ l₂ : C.C₀ ⟶ C.C₁}
    {e : x ≅ l₁.toFunctor.obj (𝟙_ C.C₀.carrier) ⊗ y}
    {f : x' ≅ l₂.toFunctor.obj (𝟙_ C.C₀.carrier) ⊗ y'}
    (hk : IsTensorCell e f (l.toFunctor.obj (𝟙_ C.C₀.carrier)) h k) (h₁ : l ≫ C.s₁ = l₁)
    (h₂ : l ≫ C.t₁ = l₂) (hy : C.src₁ h = y) (hy' : C.tgt₁ h = y') :
    Joins C.toCells (cancelUnit l₁ e).hom (cancelUnit l₂ f).hom k h := by
  obtain ⟨i, is, it⟩ := hk
  exact ⟨cancelUnit l i,
    (isEqUpTo_of_eq (map_cancelUnit l C.s₁ i)).trans (isEqUpTo_cancelUnit h₁ is hy),
    (isEqUpTo_of_eq (map_cancelUnit l C.t₁ i)).trans (isEqUpTo_cancelUnit h₂ it hy')⟩

/-- The tensor products of two 2-cells in the two orders are joined. -/
theorem IsTensorCell.joins_swapTensor {e : x ≅ p ⊗ q} {f : y ≅ r ⊗ t} {e' : x' ≅ q ⊗ p}
    {f' : y' ≅ t ⊗ r} (hk : IsTensorCell e f h g k) (hk' : IsTensorCell e' f' g h k')
    (hp : C.src₁ h = p) (hq : C.src₁ g = q) (hr : C.tgt₁ h = r) (ht : C.tgt₁ g = t) :
    Joins C.toCells (swapTensor e e').hom (swapTensor f f').hom k k' := by
  obtain ⟨i, is, it⟩ := hk
  obtain ⟨j, js, jt⟩ := hk'
  exact ⟨swapTensor i j,
    (isEqUpTo_of_eq (map_swapTensor C.s₁ i j)).trans (isEqUpTo_swapTensor is js hp hq),
    (isEqUpTo_of_eq (map_swapTensor C.t₁ i j)).trans (isEqUpTo_swapTensor it jt hr ht)⟩

/-- Composites of isomorphisms with the two orders. -/
theorem mapH_swapTensor (e : x ≅ p ⊗ q) (e' : x' ≅ p' ⊗ q') (f : y ≅ q ⊗ p) (f' : y' ≅ q' ⊗ p') (w)
    (hp : C.tgt₀ p = C.src₀ p') (hq : C.tgt₀ q = C.src₀ q') (v v') :
    mapH (swapTensor e f).hom (swapTensor e' f').hom w =
      (swapTensor (hcompTensorIso e e' w.left hp hq v)
        (hcompTensorIso f f' w.right hq hp v')).hom := by
  let d := pairTensorIso (x := ⟨x, x', w.left⟩) (a := ⟨p, p', hp⟩) (b := ⟨q, q', hq⟩) e e' v
  let d' := pairTensorIso (x := ⟨y, y', w.right⟩) (a := ⟨q, q', hq⟩) (b := ⟨p, p', hp⟩) f f' v'
  have h₁ : mapTensorIso (fst C.t₀ C.s₀) d = e := mapTensorIso_fst_pairTensorIso ..
  have h₂ : mapTensorIso (snd C.t₀ C.s₀) d = e' := mapTensorIso_snd_pairTensorIso ..
  have h₁' : mapTensorIso (fst C.t₀ C.s₀) d' = f := mapTensorIso_fst_pairTensorIso ..
  have h₂' : mapTensorIso (snd C.t₀ C.s₀) d' = f' := mapTensorIso_snd_pairTensorIso ..
  refine Eq.trans (congrArg C.hcomp.toFunctor.map (StrictPullback.hom_ext ?_ ?_))
    (map_swapTensor C.hcomp d d')
  · refine Eq.trans ?_ (map_swapTensor (fst C.t₀ C.s₀) d d').symm
    rw [h₁, h₁']
    rfl
  · refine Eq.trans ?_ (map_swapTensor (snd C.t₀ C.s₀) d d').symm
    rw [h₂, h₂']
    rfl

variable (C) in
/-- A 0-cell with the identity of it, twice. -/
def idPair : C.C₀ ⟶ C.H :=
  lift C.id₁ C.id₁ (C.id₁_target.trans C.id₁_source.symm)

/-- The source of the 2-cell that absorbs an identity is a composite of identities. -/
theorem id₁_rightId_source : (C.id₁ ≫ C.rightId) ≫ C.s₁ = idPair C ≫ C.hcomp := by
  rw [Category.assoc, C.rightId_source, ← Category.assoc]
  congr 1
  refine pullback_hom_ext ?_ ?_
  · rw [Category.assoc, Cells.rightUnitPair, lift_fst, idPair, lift_fst, Category.comp_id]
  · rw [Category.assoc, Cells.rightUnitPair, lift_snd, idPair, lift_snd, ← Category.assoc,
      C.id₁_target, Category.id_comp]

/-- The target of the 2-cell that absorbs an identity is an identity. -/
theorem id₁_rightId_target : (C.id₁ ≫ C.rightId) ≫ C.t₁ = C.id₁ := by
  rw [Category.assoc, C.rightId_target, Category.comp_id]

/-- Composites of isomorphisms with identities of the unit. -/
theorem mapH_cancelUnit (e : x ≅ C.idCell₁ (𝟙_ C.C₀.carrier) ⊗ y)
    (e' : x' ≅ C.idCell₁ (𝟙_ C.C₀.carrier) ⊗ y') (w h₁ h₂ v) :
    mapH (cancelUnit C.id₁ e).hom (cancelUnit C.id₁ e').hom w =
      (cancelUnit (idPair C ≫ C.hcomp) (hcompTensorIso e e' w.left h₁ h₂ v)).hom := by
  let d := pairTensorIso (x := ⟨x, x', w.left⟩) (a := (idPair C).toFunctor.obj (𝟙_ C.C₀.carrier))
    (b := ⟨y, y', h₂⟩) e e' v
  have hd : mapTensorIso (fst C.t₀ C.s₀) d = e := mapTensorIso_fst_pairTensorIso ..
  have hd' : mapTensorIso (snd C.t₀ C.s₀) d = e' := mapTensorIso_snd_pairTensorIso ..
  refine Eq.trans (congrArg C.hcomp.toFunctor.map (StrictPullback.hom_ext (eq_of_isEqUpTo ?_)
    (eq_of_isEqUpTo ?_))) (map_cancelUnit (idPair C) C.hcomp d)
  · exact ((isEqUpTo_of_eq (map_cancelUnit (idPair C) (fst C.t₀ C.s₀) d)).trans
      (isEqUpTo_cancelUnit (lift_fst ..) (isEqUpTo_of_eq (congrArg Iso.hom hd)) rfl)).symm
  · exact ((isEqUpTo_of_eq (map_cancelUnit (idPair C) (snd C.t₀ C.s₀) d)).trans
      (isEqUpTo_cancelUnit (lift_snd ..) (isEqUpTo_of_eq (congrArg Iso.hom hd')) rfl)).symm

variable {a a' a'' b b' b'' : C.C₀.carrier}

/-- The isomorphism for the unit is over the left unitor of the sources. -/
theorem leftUnitorOne_source (D : HomBicategory C a a') :
    IsEqUpTo (C.s₀.toFunctor.map (leftUnitorOne D).hom) (λ_ a).hom :=
  (isEqUpTo_of_eq (map_cancelUnit C.id₁ C.s₀ _)).trans
    ((isEqUpTo_cancelUnit (e' := Iso.refl (𝟙_ C.C₀.carrier ⊗ a)) C.id₁_source
      ((isEqToHom_tensorOneIso_source _ _).isEqUpTo (tensorOne _ D).2.1) D.2.1).trans
        (isEqUpTo_of_eq (congrArg Iso.hom (cancelUnit_id a))))

/-- The isomorphism for the unit is over the left unitor of the targets. -/
theorem leftUnitorOne_target (D : HomBicategory C a a') :
    IsEqUpTo (C.t₀.toFunctor.map (leftUnitorOne D).hom) (λ_ a').hom :=
  (isEqUpTo_of_eq (map_cancelUnit C.id₁ C.t₀ _)).trans
    ((isEqUpTo_cancelUnit (e' := Iso.refl (𝟙_ C.C₀.carrier ⊗ a')) C.id₁_target
      ((isEqToHom_tensorOneIso_target _ _).isEqUpTo (tensorOne _ D).2.2) D.2.2).trans
        (isEqUpTo_of_eq (congrArg Iso.hom (cancelUnit_id a'))))

/-- The isomorphism for the two orders is over the braiding of the sources. -/
theorem braidingOne_source (D : HomBicategory C a a') (E : HomBicategory C b b') :
    IsEqUpTo (C.s₀.toFunctor.map (braidingOne D E).hom) (β_ a b).hom := by
  refine (isEqUpTo_of_eq (map_swapTensor C.s₀ _ _)).trans ((isEqUpTo_swapTensor
    (e' := Iso.refl (a ⊗ b)) (f' := Iso.refl (b ⊗ a))
    ((isEqToHom_tensorOneIso_source _ _).isEqUpTo (tensorOne D E).2.1)
    ((isEqToHom_tensorOneIso_source _ _).isEqUpTo (tensorOne E D).2.1) D.2.1 E.2.1).trans
      (isEqUpTo_of_eq ?_))
  simp [swapTensor]

/-- The isomorphism for the two orders is over the braiding of the targets. -/
theorem braidingOne_target (D : HomBicategory C a a') (E : HomBicategory C b b') :
    IsEqUpTo (C.t₀.toFunctor.map (braidingOne D E).hom) (β_ a' b').hom := by
  refine (isEqUpTo_of_eq (map_swapTensor C.t₀ _ _)).trans ((isEqUpTo_swapTensor
    (e' := Iso.refl (a' ⊗ b')) (f' := Iso.refl (b' ⊗ a'))
    ((isEqToHom_tensorOneIso_target _ _).isEqUpTo (tensorOne D E).2.2)
    ((isEqToHom_tensorOneIso_target _ _).isEqUpTo (tensorOne E D).2.2) D.2.2 E.2.2).trans
      (isEqUpTo_of_eq ?_))
  simp [swapTensor]

/-- The isomorphism for the unit on the right is over the right unitor of the sources. -/
theorem rightUnitorOne_source (D : HomBicategory C a a') :
    IsEqUpTo (C.s₀.toFunctor.map (rightUnitorOne D).hom) (ρ_ a).hom := by
  rw [← braiding_leftUnitor, rightUnitorOne, Iso.trans_hom, Functor.map_comp]
  exact isEqUpTo_comp (braidingOne_source D _) (leftUnitorOne_source D)

/-- The isomorphism for the unit on the right is over the right unitor of the targets. -/
theorem rightUnitorOne_target (D : HomBicategory C a a') :
    IsEqUpTo (C.t₀.toFunctor.map (rightUnitorOne D).hom) (ρ_ a').hom := by
  rw [← braiding_leftUnitor, rightUnitorOne, Iso.trans_hom, Functor.map_comp]
  exact isEqUpTo_comp (braidingOne_target D _) (leftUnitorOne_target D)

end HomBicategory

namespace HomotopyTwoCategory

open HomBicategory HomotopyOneCategory CellClasses Smc Bicategory
open scoped CategoryTheory.Prod

variable {C : Dicategory smc.{u, v}} {a b c a' b' c' : HomotopyTwoCategory C}

section Factors

variable {M : Type*} [Bicategory M] (T : M × M ⥤ᵖ M) (u : M)

/-- The unit constraint of a tensor product with a fixed left factor. -/
theorem sectR_comp_mapId (X : M) :
    (((Prod.sectR u M).toPseudofunctor.comp T).mapId X).hom = (T.mapId (u, X)).hom :=
  (congrArg (· ≫ (T.mapId (u, X)).hom) (T.map₂_id _)).trans (Category.id_comp _)

/-- The unit constraint of a tensor product with a fixed right factor. -/
theorem sectL_comp_mapId (X : M) :
    (((Prod.sectL M u).toPseudofunctor.comp T).mapId X).hom = (T.mapId (X, u)).hom :=
  (congrArg (· ≫ (T.mapId (X, u)).hom) (T.map₂_id _)).trans (Category.id_comp _)

end Factors

/-- Equal classes correspond to equal classes. -/
theorem Corresponds.of_eq {D E : a ⟶ b} {D' E' : a' ⟶ b'} {p : D.as.1 ⟶ D'.as.1}
    {q : E.as.1 ⟶ E'.as.1} {x x' : D ⟶ E} {y y' : D' ⟶ E'} (h : Corresponds p q x y) (hx : x = x')
    (hy : y = y') : Corresponds p q x' y' :=
  hx ▸ hy ▸ h

/-! ### The two orders of factors -/

/-- The tensor products of two classes in the two orders correspond. -/
theorem corresponds_braidingOne {D E : a ⟶ b} {D' E' : a' ⟶ b'} (x : D ⟶ E) (y : D' ⟶ E') :
    Corresponds (D := (tensor C).map (D ×ₘ D')) (E := (tensor C).map (E ×ₘ E'))
      (D' := (tensor C).map (D' ×ₘ D)) (E' := (tensor C).map (E' ×ₘ E))
      (braidingOne D.as D'.as).hom (braidingOne E.as E'.as).hom (tensorClass x y)
      (tensorClass y x) := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep x
  obtain ⟨g, rfl⟩ := Quotient.exists_rep y
  exact ⟨_, _, rfl, rfl, (isTensorTwo_tensorTwo h g).isTensorCell.joins_swapTensor
    (isTensorTwo_tensorTwo g h).isTensorCell h.2.1 g.2.1 h.2.2 g.2.2⟩

/-- The tensor products of identities in the two orders correspond. -/
theorem corresponds_braidingOne_id (a b : HomotopyTwoCategory C) :
    Corresponds (D := (tensor C).map (𝟙 (a, b))) (E := 𝟙 ((tensor C).obj (a, b)))
      (D' := (tensor C).map (𝟙 (b, a))) (E' := 𝟙 ((tensor C).obj (b, a)))
      (braidingOne (idOne C a.cell) (idOne C b.cell)).hom
      (C.id₁.toFunctor.map (β_ a.cell b.cell).hom) ((tensor C).mapId (a, b)).hom
      ((tensor C).mapId (b, a)).hom :=
  (isCompanionClass_tensor_mapId a b).corresponds (isCompanionClass_tensor_mapId b a)
    ((congrArg (_ ≫ ·) (map_braiding C.id₁ a.cell b.cell)).trans (comp_swapTensor_hom _ _ _ _))

/-- The tensor products of composites in the two orders correspond. -/
theorem corresponds_braidingOne_comp (f : a ⟶ b) (g : b ⟶ c) (f' : a' ⟶ b') (g' : b' ⟶ c') (w) :
    Corresponds (D := (tensor C).map ((f ≫ g) ×ₘ (f' ≫ g')))
      (E := (tensor C).map (f ×ₘ f') ≫ (tensor C).map (g ×ₘ g'))
      (D' := (tensor C).map ((f' ≫ g') ×ₘ (f ≫ g)))
      (E' := (tensor C).map (f' ×ₘ f) ≫ (tensor C).map (g' ×ₘ g))
      (braidingOne (hcomp f.as g.as) (hcomp f'.as g'.as)).hom
      (mapH (braidingOne f.as f'.as).hom (braidingOne g.as g'.as).hom w)
      ((tensor C).mapComp (f ×ₘ f') (g ×ₘ g')).hom ((tensor C).mapComp (f' ×ₘ f) (g' ×ₘ g)).hom :=
  (isCompanionClass_tensor_mapComp (f ×ₘ f') (g ×ₘ g')).corresponds
    (isCompanionClass_tensor_mapComp (f' ×ₘ f) (g' ×ₘ g))
    ((congrArg (_ ≫ ·) (mapH_swapTensor _ _ _ _ w _ _ (isEqUpTo_tensorOneIso f.as g.as f'.as g'.as)
      (isEqUpTo_tensorOneIso f'.as g'.as f.as g.as))).trans (comp_swapTensor_hom _ _ _ _))

/-! ### The unit -/

/-- The isomorphism for the unit on the left is over the left unitors. -/
theorem isOver_leftUnitorOne (f : a ⟶ b) : IsOver (D := (tensor C).map (𝟙 (tensorUnit C) ×ₘ f))
    (E := f) (λ_ a.cell).hom (λ_ b.cell).hom (leftUnitorOne f.as).hom :=
  ⟨leftUnitorOne_source f.as, leftUnitorOne_target f.as⟩

/-- The tensor product of a class with the unit corresponds to it. -/
theorem corresponds_leftUnitorOne {D E : a ⟶ b} (x : D ⟶ E) :
    Corresponds (D := (tensor C).map (𝟙 (tensorUnit C) ×ₘ D))
      (E := (tensor C).map (𝟙 (tensorUnit C) ×ₘ E)) (D' := D) (E' := E) (leftUnitorOne D.as).hom
      (leftUnitorOne E.as).hom (tensorClass (𝟙 (𝟙 (tensorUnit C))) x) x := by
  obtain ⟨h, rfl⟩ := Quotient.exists_rep x
  exact ⟨_, h, rfl, rfl, (isTensorTwo_tensorTwo (𝟙 _) h).isTensorCell.joins_cancelUnit
    (l := C.id₁ ≫ C.id₂) (by rw [Category.assoc, C.id₂_source, Category.comp_id])
    (by rw [Category.assoc, C.id₂_target, Category.comp_id]) h.2.1 h.2.2⟩

/-- The tensor product of an identity with the unit corresponds to it. -/
theorem corresponds_leftUnitorOne_id (a : HomotopyTwoCategory C) :
    Corresponds (D := (tensor C).map (𝟙 (tensorUnit C, a)))
      (E := 𝟙 ((tensor C).obj (tensorUnit C, a))) (D' := 𝟙 a) (E' := 𝟙 a)
      (leftUnitorOne (idOne C a.cell)).hom (C.id₁.toFunctor.map (λ_ a.cell).hom)
      ((tensor C).mapId (tensorUnit C, a)).hom (𝟙 (𝟙 a)) :=
  (isCompanionClass_tensor_mapId (tensorUnit C) a).corresponds (isCompanionClass_id (𝟙 a))
    (((congrArg (_ ≫ ·) (map_leftUnitor C.id₁ a.cell)).trans
      (comp_cancelUnit_hom _ (trans_symm_hom_comp _ _))).trans (Category.comp_id _).symm)

/-- The tensor product of a 1-morphism with a composite of identities of the unit. -/
theorem corresponds_rightUnitor_unit (D : a ⟶ b) :
    Corresponds (D := (tensor C).map ((𝟙 (tensorUnit C) ≫ 𝟙 (tensorUnit C)) ×ₘ D))
      (E := (tensor C).map (𝟙 (tensorUnit C) ×ₘ D)) (D' := D) (E' := D)
      (cancelUnit (idPair C ≫ C.hcomp) (tensorOneIso (hcomp (unitOne C) (unitOne C)) D.as)).hom
      (leftUnitorOne D.as).hom (tensorClass (Bicategory.rightUnitor (𝟙 (tensorUnit C))).hom (𝟙 D))
      (𝟙 D) :=
  ⟨_, 𝟙 D.as, rfl, rfl, (isTensorTwo_tensorTwo (rightOne _) (𝟙 D.as)).isTensorCell.joins_cancelUnit
    id₁_rightId_source id₁_rightId_target (𝟙 D.as : D.as ⟶ D.as).2.1 (𝟙 D.as : D.as ⟶ D.as).2.2⟩

/-- The tensor product of a composite with the unit corresponds to it. -/
theorem corresponds_leftUnitorOne_comp (f : a ⟶ b) (g : b ⟶ c) (w) :
    Corresponds (D := (tensor C).map (𝟙 (tensorUnit C) ×ₘ (f ≫ g)))
      (E := (tensor C).map (𝟙 (tensorUnit C) ×ₘ f) ≫ (tensor C).map (𝟙 (tensorUnit C) ×ₘ g))
      (D' := f ≫ g) (E' := f ≫ g) (leftUnitorOne (hcomp f.as g.as)).hom
      (mapH (leftUnitorOne f.as).hom (leftUnitorOne g.as).hom w)
      (tensorClass (Bicategory.rightUnitor (𝟙 (tensorUnit C))).inv (𝟙 (f ≫ g)) ≫
        ((tensor C).mapComp (𝟙 (tensorUnit C) ×ₘ f) (𝟙 (tensorUnit C) ×ₘ g)).hom) (𝟙 (f ≫ g)) := by
  have h := corresponds_rightUnitor_unit (f ≫ g)
  let x := (tensor C).map₂Iso (f := (𝟙 (tensorUnit C) ≫ 𝟙 (tensorUnit C)) ×ₘ (f ≫ g))
    (g := 𝟙 (tensorUnit C) ×ₘ (f ≫ g))
    (Iso.prod (Bicategory.rightUnitor (𝟙 (tensorUnit C))) (Iso.refl (f ≫ g)))
  have h' : Corresponds _ _ x.inv (𝟙 (f ≫ g)) :=
    Corresponds.symm (x := x) (y := Iso.refl (f ≫ g)) h h.source h.target
  have k := (isCompanionClass_tensor_mapComp (𝟙 (tensorUnit C) ×ₘ f)
    (𝟙 (tensorUnit C) ×ₘ g)).corresponds (isCompanionClass_id (f ≫ g))
    (((congrArg (_ ≫ ·) (mapH_cancelUnit _ _ w _ _ (isEqUpTo_tensorOneIso _ _ _ _))).trans
      (comp_cancelUnit_hom _ (trans_symm_hom_comp _ _))).trans (Category.comp_id _).symm)
  have := h'.comp k
  rwa [Category.comp_id] at this

/-- The isomorphism for the unit on the right is over the right unitors. -/
theorem isOver_rightUnitorOne (f : a ⟶ b) : IsOver (D := (tensor C).map (f ×ₘ 𝟙 (tensorUnit C)))
    (E := f) (ρ_ a.cell).hom (ρ_ b.cell).hom (rightUnitorOne f.as).hom :=
  ⟨rightUnitorOne_source f.as, rightUnitorOne_target f.as⟩

/-- The tensor product of a class with the unit on its right corresponds to it. -/
theorem corresponds_rightUnitorOne {D E : a ⟶ b} (x : D ⟶ E) :
    Corresponds (D := (tensor C).map (D ×ₘ 𝟙 (tensorUnit C)))
      (E := (tensor C).map (E ×ₘ 𝟙 (tensorUnit C))) (D' := D) (E' := E)
      (rightUnitorOne D.as).hom (rightUnitorOne E.as).hom
      (tensorClass x (𝟙 (𝟙 (tensorUnit C)))) x :=
  (corresponds_braidingOne x _).trans (corresponds_leftUnitorOne x)

/-- The tensor product of an identity with the unit on its right corresponds to it. -/
theorem corresponds_rightUnitorOne_id (a : HomotopyTwoCategory C) :
    Corresponds (D := (tensor C).map (𝟙 (a, tensorUnit C)))
      (E := 𝟙 ((tensor C).obj (a, tensorUnit C))) (D' := 𝟙 a) (E' := 𝟙 a)
      (rightUnitorOne (idOne C a.cell)).hom (C.id₁.toFunctor.map (ρ_ a.cell).hom)
      ((tensor C).mapId (a, tensorUnit C)).hom (𝟙 (𝟙 a)) := by
  have e : C.id₁.toFunctor.map (ρ_ a.cell).hom = C.id₁.toFunctor.map (β_ a.cell (𝟙_ _)).hom ≫
      C.id₁.toFunctor.map (λ_ a.cell).hom := by
    rw [← braiding_leftUnitor, Functor.map_comp]
  exact ((corresponds_braidingOne_id a (tensorUnit C)).trans
    (corresponds_leftUnitorOne_id a)).congr rfl e.symm rfl

/-- The tensor product of a composite with the unit on its right corresponds to it. -/
theorem corresponds_rightUnitorOne_comp (f : a ⟶ b) (g : b ⟶ c) (w) :
    Corresponds (D := (tensor C).map ((f ≫ g) ×ₘ 𝟙 (tensorUnit C)))
      (E := (tensor C).map (f ×ₘ 𝟙 (tensorUnit C)) ≫ (tensor C).map (g ×ₘ 𝟙 (tensorUnit C)))
      (D' := f ≫ g) (E' := f ≫ g) (rightUnitorOne (hcomp f.as g.as)).hom
      (mapH (rightUnitorOne f.as).hom (rightUnitorOne g.as).hom w)
      (tensorClass (𝟙 (f ≫ g)) (Bicategory.leftUnitor (𝟙 (tensorUnit C))).inv ≫
        ((tensor C).mapComp (f ×ₘ 𝟙 (tensorUnit C)) (g ×ₘ 𝟙 (tensorUnit C))).hom) (𝟙 (f ≫ g)) := by
  have w₁ := (braidingOne_target f.as (unitOne C)).trans (braidingOne_source g.as (unitOne C)).symm
  have w₂ := (leftUnitorOne_target f.as).trans (leftUnitorOne_source g.as).symm
  have e : mapH (braidingOne f.as (unitOne C)).hom (braidingOne g.as (unitOne C)).hom w₁ ≫
      mapH (leftUnitorOne f.as).hom (leftUnitorOne g.as).hom w₂ =
        mapH (rightUnitorOne f.as).hom (rightUnitorOne g.as).hom w :=
    (C.hcomp.toFunctor.map_comp _ _).symm
  rw [unitors_inv_equal, ← e]
  exact ((corresponds_braidingOne (𝟙 (f ≫ g)) _).comp
    (corresponds_braidingOne_comp f g (𝟙 _) (𝟙 _) w₁)).trans
      (corresponds_leftUnitorOne_comp f g w₂)

end HomotopyTwoCategory

end StatementNotions
