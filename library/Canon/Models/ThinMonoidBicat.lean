import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ThinMonoidBicat

/-- Objects of the thin model on a type `A`: the elements of `A`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
-/
@[ext] structure ThinPt (A : Type) : Type where
  /-- The element of `A`. -/
  val : A

/-- 1-cells of the thin model: equalities of objects.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
-/
structure ThinArr {A : Type} (a b : ThinPt A) : Type where
  /-- The equality of source and target. -/
  eq : a = b

/-- One 2-cell between any two 1-cells of the thin model.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
-/
scoped instance instCategoryThinArr {A : Type} (a b : ThinPt A) : Category.{0} (ThinArr a b) where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The invertible 2-cell between any two 1-cells of the thin model.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
-/
def tIso {A : Type} {a b : ThinPt A} (f g : ThinArr a b) : f ≅ g :=
  ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- The thin bicategory on a type `A`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
-/
scoped instance instBicategoryThinPt {A : Type} : Bicategory.{0, 0} (ThinPt A) where
  Hom := ThinArr
  id _ := ⟨rfl⟩
  comp f g := ⟨f.eq.trans g.eq⟩
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := tIso _ _
  leftUnitor _ := tIso _ _
  rightUnitor _ := tIso _ _

/-- Any two parallel 2-cells of the thin model are equal.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
-/
theorem cell_eq {A : Type} {a b : ThinPt A} {f g : a ⟶ b} (x y : f ⟶ g) : x = y := rfl

/-- The pseudofunctor of thin models induced by a map of objects.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
-/
def tMap {A A' : Type} (φ : A → A') : ThinPt A ⥤ᵖ ThinPt A' where
  obj a := ⟨φ a.val⟩
  map f := ⟨by rw [f.eq]⟩
  map₂ _ := PUnit.unit
  mapId _ := tIso _ _
  mapComp _ _ := tIso _ _

/-- The pseudofunctor `ThinPt A × ThinPt A ⥤ᵖ ThinPt A'` induced by a binary map.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
-/
def tProdMap {A A' : Type} (φ : A → A → A') : ThinPt A × ThinPt A ⥤ᵖ ThinPt A' where
  obj x := ⟨φ x.1.val x.2.val⟩
  map f := ⟨by rw [f.1.eq, f.2.eq]⟩
  map₂ _ := PUnit.unit
  mapId _ := tIso _ _
  mapComp _ _ := tIso _ _

/-- The strong transformation between pseudofunctors into a thin model that agree on objects.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
-/
def tTrans {X : Type*} [Bicategory X] {A : Type} {F G : X ⥤ᵖ ThinPt A}
    (hc : ∀ a, F.obj a = G.obj a) : F ⟶ G where
  app a := ⟨hc a⟩
  naturality _ := tIso _ _

/-- The equivalence between pseudofunctors into a thin model that agree on objects.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
-/
def tEquiv {X : Type*} [Bicategory X] {A : Type} (F G : X ⥤ᵖ ThinPt A)
    (hc : ∀ a, F.obj a = G.obj a) : Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := tTrans hc) (g := tTrans fun a => (hc a).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => tIso _ _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => tIso _ _) fun _ => rfl)

/-- An equivalence `e` makes its two ends equivalent objects (`Bicategory.Equivalent`).
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
-/
theorem equivalent_of_equivalence {B : Type u} [Bicategory.{w, v} B] {a b : B}
    (e : Bicategory.Equivalence a b) : Bicategory.Equivalent B a b :=
  ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

/-- The thin monoidal bicategory of an additive monoid `A`: tensor `+`, unit `0`, all structure
2-cells trivial.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
-/
def tM (A : Type) [AddMonoid A] : MonoidalBicategory (ThinPt A) where
  toTensorAssociator := ⟨tProdMap (· + ·), tEquiv _ _ fun _ => ThinPt.ext (add_assoc _ _ _)⟩
  pentagonator := ⟨fun _ _ _ _ => tIso _ _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := ⟨⟨0⟩, tEquiv _ _ fun _ => ThinPt.ext (zero_add _),
    tEquiv _ _ fun _ => ThinPt.ext (add_zero _)⟩
  twoUnitors := ⟨fun _ _ => tIso _ _, fun _ _ => rfl, fun _ _ => tIso _ _,
    fun _ _ => rfl, fun _ _ => tIso _ _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The monoidal homomorphism of thin models induced by an additive map `φ : A →+ A'`: the
2-functor `tMap φ`, the comparisons `φ a + φ b = φ (a + b)` and `0 = φ 0` as 1-cells, and the
axioms (HTA1), (HTA2), which hold because parallel 2-cells are equal.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
-/
def tHom {A A' : Type} [AddMonoid A] [AddMonoid A'] (φ : A →+ A') :
    MonoidalHomomorphism (tM A) (tM A') where
  toPseudofunctor := tMap φ
  χ := tEquiv _ _ fun x => ThinPt.ext (φ.map_add x.1.val x.2.val).symm
  ι := Bicategory.Equivalence.mkOfAdjointifyCounit (f := ⟨ThinPt.ext φ.map_zero.symm⟩)
    (g := ⟨ThinPt.ext φ.map_zero⟩) (tIso _ _) (tIso _ _)
  ω _ _ _ := tIso _ _
  ω_naturality _ _ _ := rfl
  γ _ := tIso _ _
  γ_naturality _ := rfl
  δ _ := tIso _ _
  δ_naturality _ := rfl
  hta1 _ _ _ _ := cell_eq _ _
  hta2 _ _ := cell_eq _ _

end ThinMonoidBicat
