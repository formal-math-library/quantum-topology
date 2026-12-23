/-
Tensor products of the 1-morphisms that isomorphisms of 0-cells of a dicategory object give.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionLifts
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Associator

/-!
# Tensor products of companions

The 1-morphism that a tensor product of isomorphisms of 0-cells gives is isomorphic to the tensor
product of their 1-morphisms, and the squares of isomorphisms of 1-cells have tensor products.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.tensorMap`: tensor products of isomorphisms of 1-cells.
* `StatementNotions.HomotopyTwoCategory.liftTensor`: the comparison for a tensor product.

## Main results

* `StatementNotions.HomotopyTwoCategory.companionSquare_tensor`,
  `StatementNotions.HomotopyTwoCategory.Fits.tensorNat`: tensor products of squares.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
  FieldTheoryResults.Dicategory
open scoped CategoryTheory.Prod

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory HomotopyOneCategory CellClasses Smc

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable {C : Dicategory smc.{u, v}} {a b c d a' b' c' d' : HomotopyTwoCategory C}

/-- The tensor product of isomorphisms of 1-cells, between tensor products of 1-morphisms. -/
def tensorMap {D : a ⟶ b} {D' : a' ⟶ b'} {E : c ⟶ d} {E' : c' ⟶ d'} (p : D.as.1 ⟶ D'.as.1)
    (q : E.as.1 ⟶ E'.as.1) : ((tensor C).map (D ×ₘ E)).as.1 ⟶ ((tensor C).map (D' ×ₘ E')).as.1 :=
  (tensorOneIso D.as E.as).hom ≫ (p ⊗ₘ q) ≫ (tensorOneIso D'.as E'.as).inv

/-- Morphisms between equal objects may be absorbed. -/
theorem isEqUpTo_conj {A : Type*} [Category A] {x y z w x' y' : A} {i : x ≅ y} {f : y ⟶ z}
    {j : w ≅ z} {g : x' ⟶ y'} (hi : IsEqToHom i.hom) (hf : IsEqUpTo f g) (hj : IsEqToHom j.hom) :
    IsEqUpTo (i.hom ≫ f ≫ j.inv) g := by
  obtain ⟨rfl, hi⟩ := hi
  obtain ⟨rfl, hj⟩ := hj
  obtain rfl : i = Iso.refl _ := Iso.ext (by simpa using hi)
  obtain rfl : j = Iso.refl _ := Iso.ext (by simpa using hj)
  simpa using hf

section

variable {D : a ⟶ b} {D' : a' ⟶ b'} {E : c ⟶ d} {E' : c' ⟶ d'} {p : D.as.1 ⟶ D'.as.1}
  {q : E.as.1 ⟶ E'.as.1}

/-- It is over the tensor products of the isomorphisms of 0-cells. -/
theorem IsOver.tensorMap {φ : a.cell ⟶ a'.cell} {ψ : b.cell ⟶ b'.cell} {φ' : c.cell ⟶ c'.cell}
    {ψ' : d.cell ⟶ d'.cell} (h : IsOver φ ψ p) (h' : IsOver φ' ψ' q) :
    IsOver (D := (tensor C).map (D ×ₘ E)) (E := (tensor C).map (D' ×ₘ E')) (φ ⊗ₘ φ') (ψ ⊗ₘ ψ')
      (HomotopyTwoCategory.tensorMap p q) :=
  ⟨(isEqUpTo_of_eq (map_comp_tensorHom_comp C.s₀ _ _ p q)).trans
    (isEqUpTo_conj (isEqToHom_tensorOneIso_source _ _) (isEqUpTo_tensorHom h.1 h'.1)
      (isEqToHom_tensorOneIso_source _ _)),
  (isEqUpTo_of_eq (map_comp_tensorHom_comp C.t₀ _ _ p q)).trans
    (isEqUpTo_conj (isEqToHom_tensorOneIso_target _ _) (isEqUpTo_tensorHom h.2 h'.2)
      (isEqToHom_tensorOneIso_target _ _))⟩

/-- Tensor products of corresponding classes correspond. -/
theorem Corresponds.tensorClass {F : a ⟶ b} {F' : a' ⟶ b'} {G : c ⟶ d} {G' : c' ⟶ d'}
    {p' : F.as.1 ⟶ F'.as.1} {q' : G.as.1 ⟶ G'.as.1} {x : D ⟶ F} {y : D' ⟶ F'} {x' : E ⟶ G}
    {y' : E' ⟶ G'} (h : Corresponds p p' x y) (h' : Corresponds q q' x' y') :
    Corresponds (D := (tensor C).map (D ×ₘ E)) (E := (tensor C).map (F ×ₘ G))
      (D' := (tensor C).map (D' ×ₘ E')) (E' := (tensor C).map (F' ×ₘ G'))
      (tensorMap p q) (tensorMap p' q') (HomotopyTwoCategory.tensorClass x x')
      (HomotopyTwoCategory.tensorClass y y') := by
  obtain ⟨h, k, rfl, rfl, e, es, et⟩ := h
  obtain ⟨h', k', rfl, rfl, e', es', et'⟩ := h'
  obtain ⟨i, is, it⟩ := isTensorTwo_tensorTwo h h'
  obtain ⟨j, js, jt⟩ := isTensorTwo_tensorTwo k k'
  refine ⟨tensorTwo h h', tensorTwo k k', rfl, rfl, i ≪≫ (e ⊗ᵢ e') ≪≫ j.symm, ?_, ?_⟩
  · refine (isEqUpTo_of_eq (map_comp_tensorHom_comp C.s₁ i j e.hom e'.hom)).trans ?_
    exact isEqUpTo_comp is (isEqUpTo_comp (isEqUpTo_tensorHom es es') js.isoInv)
  · refine (isEqUpTo_of_eq (map_comp_tensorHom_comp C.t₁ i j e.hom e'.hom)).trans ?_
    exact isEqUpTo_comp it (isEqUpTo_comp (isEqUpTo_tensorHom et et') jt.isoInv)

end

/-- The square of the tensor product of isomorphisms. -/
theorem tensorMap_comp_hom {D : a ⟶ b} {D' : a' ⟶ b'} {E : c ⟶ d} {E' : c' ⟶ d'}
    (p : D.as.1 ⟶ D'.as.1) (q : E.as.1 ⟶ E'.as.1) :
    tensorMap p q ≫ (tensorOneIso D'.as E'.as).hom = (tensorOneIso D.as E.as).hom ≫ (p ⊗ₘ q) := by
  have key {A : Type u} [Category.{v} A] {x y z w : A} (i : x ≅ y) (f : y ⟶ z) (j : w ≅ z) :
      (i.hom ≫ f ≫ j.inv) ≫ j.hom = i.hom ≫ f := by simp
  exact key _ _ _

/-- A square of isomorphisms, with two of them inverted. -/
theorem comp_of_square {A : Type*} [Category A] {k l m n k' l' : A} {i : k ≅ l} {j : m ≅ l}
    {i' : k' ≅ l'} {j' : n ≅ l'} {f : m ⟶ n} {g : l ⟶ l'} (h : f ≫ j'.hom = j.hom ≫ g) :
    (i ≪≫ j.symm).hom ≫ f = (i.hom ≫ g ≫ i'.inv) ≫ (i' ≪≫ j'.symm).hom := by
  rw [← cancel_mono j'.hom]
  simp [h]

/-- Tensor products of isomorphisms are composable when the factors are. -/
theorem tensorMap_composable {D : a ⟶ b} {D' : a' ⟶ b'} {E : b ⟶ c} {E' : b' ⟶ c'}
    {x y z x' y' z' : HomotopyTwoCategory C} {F : x ⟶ y} {F' : x' ⟶ y'} {G : y ⟶ z} {G' : y' ⟶ z'}
    {p : D.as.1 ⟶ D'.as.1} {q : E.as.1 ⟶ E'.as.1} {r : F.as.1 ⟶ F'.as.1} {s : G.as.1 ⟶ G'.as.1}
    (w : IsEqUpTo (C.t₀.toFunctor.map p) (C.s₀.toFunctor.map q))
    (w' : IsEqUpTo (C.t₀.toFunctor.map r) (C.s₀.toFunctor.map s)) :
    IsEqUpTo (C.t₀.toFunctor.map (tensorMap p r)) (C.s₀.toFunctor.map (tensorMap q s)) :=
  ((isEqUpTo_of_eq (map_comp_tensorHom_comp C.t₀ _ _ p r)).trans
    (isEqUpTo_conj (isEqToHom_tensorOneIso_target _ _) (isEqUpTo_tensorHom w w')
      (isEqToHom_tensorOneIso_target _ _))).trans
  ((isEqUpTo_of_eq (map_comp_tensorHom_comp C.s₀ _ _ q s)).trans
    (isEqUpTo_conj (isEqToHom_tensorOneIso_source _ _) (isEqUpTo_refl _)
      (isEqToHom_tensorOneIso_source _ _))).symm

/-- The comparisons of composites of tensor products correspond. -/
theorem corresponds_tensor_mapComp {D : a ⟶ b} {D' : a' ⟶ b'} {E : b ⟶ c} {E' : b' ⟶ c'}
    {x y z x' y' z' : HomotopyTwoCategory C} {F : x ⟶ y} {F' : x' ⟶ y'} {G : y ⟶ z} {G' : y' ⟶ z'}
    {p : D.as.1 ⟶ D'.as.1} {q : E.as.1 ⟶ E'.as.1} {r : F.as.1 ⟶ F'.as.1} {s : G.as.1 ⟶ G'.as.1}
    (w : IsEqUpTo (C.t₀.toFunctor.map p) (C.s₀.toFunctor.map q))
    (w' : IsEqUpTo (C.t₀.toFunctor.map r) (C.s₀.toFunctor.map s)) :
    Corresponds (D := (tensor C).map ((D ≫ E) ×ₘ (F ≫ G)))
      (E := (tensor C).map (D ×ₘ F) ≫ (tensor C).map (E ×ₘ G))
      (D' := (tensor C).map ((D' ≫ E') ×ₘ (F' ≫ G')))
      (E' := (tensor C).map (D' ×ₘ F') ≫ (tensor C).map (E' ×ₘ G'))
      (tensorMap (D := D ≫ E) (D' := D' ≫ E') (E := F ≫ G) (E' := F' ≫ G') (mapH p q w)
        (mapH r s w')) (mapH (tensorMap p r) (tensorMap q s) (tensorMap_composable w w'))
      ((tensor C).mapComp (D ×ₘ F) (E ×ₘ G)).hom ((tensor C).mapComp (D' ×ₘ F') (E' ×ₘ G')).hom :=
  (isCompanionClass_tensor_mapComp (D ×ₘ F) (E ×ₘ G)).corresponds
    (isCompanionClass_tensor_mapComp (D' ×ₘ F') (E' ×ₘ G'))
    (comp_of_square (mapH_comp_hcompTensorIso (tensorMap_comp_hom p r) (tensorMap_comp_hom q s)
      (tensorMap_composable w w') w w' (isEqUpTo_tensorOneIso ..) (isEqUpTo_tensorOneIso ..)))

/-- The comparisons of tensor products of identities correspond. -/
theorem corresponds_tensor_mapId (φ : a.cell ⟶ a'.cell) (ψ : b.cell ⟶ b'.cell) :
    Corresponds (D := (tensor C).map (𝟙 a ×ₘ 𝟙 b)) (E := 𝟙 ((tensor C).obj (a, b)))
      (D' := (tensor C).map (𝟙 a' ×ₘ 𝟙 b')) (E' := 𝟙 ((tensor C).obj (a', b')))
      (tensorMap (D := 𝟙 a) (D' := 𝟙 a') (E := 𝟙 b) (E' := 𝟙 b') (C.id₁.toFunctor.map φ)
        (C.id₁.toFunctor.map ψ)) (C.id₁.toFunctor.map (φ ⊗ₘ ψ)) ((tensor C).mapId (a, b)).hom
      ((tensor C).mapId (a', b')).hom :=
  (isCompanionClass_tensor_mapId a b).corresponds (isCompanionClass_tensor_mapId a' b')
    (comp_of_square (mapTensorIso_naturality C.id₁
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The isomorphism from a tensor product of identities to that of the 1-morphisms of `φ` and `ψ` is
over an identity. -/
theorem isOver_tensorArrow (φ : a.cell ⟶ a'.cell) (ψ : b.cell ⟶ b'.cell) :
    IsOver (D := (tensor C).map (𝟙 a ×ₘ 𝟙 b))
      (E := (tensor C).map (companionHom φ ×ₘ companionHom ψ)) (𝟙 _) (φ ⊗ₘ ψ)
      (tensorMap (companionArrow φ) (companionArrow ψ)) := by
  have := (isOver_companionArrow φ).tensorMap (isOver_companionArrow ψ)
  rwa [id_tensorHom_id] at this

/-- The 1-morphism of a tensor product is the tensor product of the 1-morphisms. -/
def companionTensor (φ : a.cell ⟶ a'.cell) (ψ : b.cell ⟶ b'.cell) :
    (companionHom (φ ⊗ₘ ψ) : (tensor C).obj (a, b) ⟶ (tensor C).obj (a', b')) ≅
      (tensor C).map (companionHom φ ×ₘ companionHom ψ) :=
  transport (D := 𝟙 ((tensor C).obj (a, b))) (isOver_companionArrow (φ ⊗ₘ ψ))
    (isOver_tensorArrow φ ψ) ((tensor C).mapId (a, b)).symm

/-- It corresponds to the comparison of tensor products of identities. -/
theorem corresponds_companionTensor (φ : a.cell ⟶ a'.cell) (ψ : b.cell ⟶ b'.cell) :
    Corresponds (D := 𝟙 ((tensor C).obj (a, b))) (E := (tensor C).map (𝟙 a ×ₘ 𝟙 b))
      (E' := (tensor C).map (companionHom φ ×ₘ companionHom ψ))
      (companionArrow (a := (tensor C).obj (a, b)) (a' := (tensor C).obj (a', b')) (φ ⊗ₘ ψ))
      (tensorMap (companionArrow φ) (companionArrow ψ)) ((tensor C).mapId (a, b)).inv
      (companionTensor φ ψ).hom :=
  corresponds_transport (D := 𝟙 ((tensor C).obj (a, b))) (isOver_companionArrow (φ ⊗ₘ ψ))
    (isOver_tensorArrow φ ψ) ((tensor C).mapId (a, b)).symm

/-- Tensor products of squares are squares. -/
theorem companionSquare_tensor {D : a ⟶ b} {E : a' ⟶ b'} {D' : c ⟶ d} {E' : c' ⟶ d'}
    {φ : a.cell ⟶ a'.cell} {ψ : b.cell ⟶ b'.cell} {φ' : c.cell ⟶ c'.cell} {ψ' : d.cell ⟶ d'.cell}
    {i : D.as.1 ⟶ E.as.1} {j : D'.as.1 ⟶ E'.as.1} (h : IsOver φ ψ i) (h' : IsOver φ' ψ' j) :
    (tensor C).map (D ×ₘ D') ◁ (companionTensor ψ ψ').hom ≫
        ((tensorAssociator C).tensorNat (companionSquare h) (companionSquare h')).hom =
      (companionSquare (h.tensorMap h')).hom ≫
        (companionTensor φ φ').hom ▷ (tensor C).map (E ×ₘ E') := by
  have hD := isOver_id D
  have hD' := isOver_id D'
  have cφ := isOver_companionArrow φ
  have cψ := isOver_companionArrow ψ
  have cφ' := isOver_companionArrow φ'
  have cψ' := isOver_companionArrow ψ'
  have hT := hD.tensorMap hD'
  have e : tensorMap (𝟙 D.as.1) (𝟙 D'.as.1) = 𝟙 ((tensor C).map (D ×ₘ D')).as.1 := by
    have key {A : Type u} [Category.{v} A] {x y : A} (i : x ≅ y) {f : y ⟶ y} (hf : f = 𝟙 y) :
        i.hom ≫ f ≫ i.inv = 𝟙 x := by simp [hf]
    exact key _ (id_tensorHom_id _ _)
  have hT' : IsOver (D := (tensor C).map (D ×ₘ D')) (E := (tensor C).map (D ×ₘ D')) (𝟙 _) (𝟙 _)
    (tensorMap (𝟙 D.as.1) (𝟙 D'.as.1)) := e ▸ isOver_id _
  have k₁ := (corresponds_companionTensor ψ ψ').whiskerLeft
    (hT'.composable (isOver_companionArrow (ψ ⊗ₘ ψ'))) (hT'.composable (isOver_tensorArrow ψ ψ'))
  have k₂ := corresponds_tensor_mapComp (hD.composable cψ) (hD'.composable cψ')
  have k₃ := (isSquare_companionSquare h).tensorClass (isSquare_companionSquare h')
  have k₄ := corresponds_tensor_mapComp (cφ.composable h) (cφ'.composable h')
  have r := (isSquare_companionSquare (h.tensorMap h')).comp
    ((corresponds_companionTensor φ φ').whiskerRight
      ((isOver_companionArrow (φ ⊗ₘ φ')).composable (h.tensorMap h'))
      ((isOver_tensorArrow φ φ').composable (h.tensorMap h')))
  have l := k₁.comp ((k₂.symm k₂.source k₂.target).comp (k₃.comp k₄))
  refine Eq.trans ?_ ((l.congr (mapH_congr e rfl _ _) rfl ?_).unique r)
  · rfl
  · exact map₂_exchange (tensor C) (D ×ₘ D')

/-- A tensor product of 1-morphisms that isomorphisms `φ` and `ψ` of 0-cells give. -/
def liftTensor {φ : a.cell ⟶ a'.cell} {ψ : b.cell ⟶ b'.cell} {H : a ⟶ a'} {H' : b ⟶ b'}
    (u : companionHom φ ≅ H) (v : companionHom ψ ≅ H') :
    (companionHom (φ ⊗ₘ ψ) : (tensor C).obj (a, b) ⟶ (tensor C).obj (a', b')) ≅
      (tensor C).map (H ×ₘ H') :=
  companionTensor φ ψ ≪≫ (tensor C).map₂Iso (Iso.prod u v)

/-- Tensor products of squares. -/
theorem Fits.tensorNat {D : a ⟶ b} {E : a' ⟶ b'} {D' : c ⟶ d} {E' : c' ⟶ d'} {φ : a.cell ⟶ a'.cell}
    {ψ : b.cell ⟶ b'.cell} {φ' : c.cell ⟶ c'.cell} {ψ' : d.cell ⟶ d'.cell} {i : D.as.1 ⟶ E.as.1}
    {j : D'.as.1 ⟶ E'.as.1} {H : a ⟶ a'} {H' : b ⟶ b'} {L : c ⟶ c'} {L' : d ⟶ d'}
    {u : companionHom φ ≅ H} {v : companionHom ψ ≅ H'} {h : IsOver φ ψ i} {s : D ≫ H' ≅ H ≫ E}
    (hs : Fits u v h s) {u' : companionHom φ' ≅ L} {v' : companionHom ψ' ≅ L'}
    {h' : IsOver φ' ψ' j} {t : D' ≫ L' ≅ L ≫ E'} (ht : Fits u' v' h' t) :
    Fits (liftTensor u u') (liftTensor v v') (h.tensorMap h')
      ((tensorAssociator C).tensorNat s t) := by
  let σ : (D ×ₘ D') ≫ (H' ×ₘ L') ⟶ (H ×ₘ L) ≫ (E ×ₘ E') := s.hom ×ₘ t.hom
  let τ : (D ×ₘ D') ≫ (companionHom ψ ×ₘ companionHom ψ') ⟶
      (companionHom φ ×ₘ companionHom φ') ≫ (E ×ₘ E') :=
    (companionSquare h).hom ×ₘ (companionSquare h').hom
  have key := map₂_square (tensor C) (f := D ×ₘ D') (f' := E ×ₘ E') (s := σ) (t := τ)
    (v := v.hom ×ₘ v'.hom) (w := u.hom ×ₘ u'.hom) (Prod.ext hs ht)
  refine (congrArg (· ≫ _) (Bicategory.whiskerLeft_comp _ _ _)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) key).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (companionSquare_tensor h h')).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Bicategory.comp_whiskerRight _ _ _).symm))))))

end StatementNotions.HomotopyTwoCategory
