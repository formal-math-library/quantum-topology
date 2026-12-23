/-
An adjunction of 1-morphisms of finite tensor categories whose unit takes the unit object
to a projective object presents its right member as a retract of the acting category.
-/
import Canon.Lemmas.TensorCat.Dual.ModuleRetract
import Canon.Lemmas.TensorCat.Dual.UnitProjective
import Canon.Lemmas.TensorCat.RightExactLinear

/-!
# The right member of an adjunction with a projective unit value is a module retract

Let `A` and `E` be finite tensor categories and let `L ⊣ M` be an adjunction, in the
3-category of finite tensor categories, between a 1-morphism `L` from `A` to `E` and a
1-morphism `M` from `E` to `A`, with unit from the identity bimodule category of `A` to the
composite `GF` of `L` and `M` and counit from the composite `FG` of `M` and `L` to the
identity bimodule category of `E`. Let `ω` be the value of the unit at the unit object of
`A`.

If `ω` is a projective object of `GF`, it is a retract of an object `l ⊠ p`. The zigzag on `M`
sends an object `g` of `M` to `g ⊠ ω`, a retract of `g ⊠ (l ⊠ p)`, which goes through the
associator to `(g ⊠ l) ⊠ p` and then to the action on `p` of the value of the counit at
`g ⊠ l`. As the zigzag is isomorphic to the identity of `M`, the object `g` is a retract of
`counit (g ⊠ l) ⊙ₗ p`. All the maps are natural in `g` and commute with the left actions of
`E`, so that `M` is a retract of the acting category `E` in the sense of
`TensorCat.LeftModuleRetract`, through the functor `g ↦ counit (g ⊠ l)`, which is right
exact (`TensorCat.FinBimodCat.Adjunction.exists_leftModuleRetract`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w

variable {k : Type w} [Field k]

namespace FinBimodCat

section Zigzag

variable {A E : FinTensorCat.{w, w, w + 1} k} {L : FinBimodCat k A E} {M : FinBimodCat k E A}
  {GF : FinBimodCat k A A} {FG : FinBimodCat k E E} {X Y : FinBimodCat k E A}
  (cGF : Composite L M GF) (cFG : Composite M L FG) (cX : Composite M GF X)
  (cY : Composite FG M Y) (h₁ : M ⟶ X) (a : Y ⟶ X) (a' : X ⟶ Y) (h₂ : Y ⟶ M)

/-- The zigzag `g ↦ h₂ (a' (g ⊠ y))` on `M` is functorial in the object `y` of `GF`. -/
private def zigMap {y y' : GF.carrier} (t : y ⟶ y') (g : M.carrier) :
    h₂.toFunctor.obj (a'.toFunctor.obj ((cX.functor.functor.obj g).obj y)) ⟶
      h₂.toFunctor.obj (a'.toFunctor.obj ((cX.functor.functor.obj g).obj y')) :=
  h₂.toFunctor.map (a'.toFunctor.map ((cX.functor.functor.obj g).map t))

/-- The zigzag `g ↦ h₂ (a' (g ⊠ y))` on `M` is functorial in `g`. -/
private def zigFun (y : GF.carrier) {g g' : M.carrier} (f : g ⟶ g') :
    h₂.toFunctor.obj (a'.toFunctor.obj ((cX.functor.functor.obj g).obj y)) ⟶
      h₂.toFunctor.obj (a'.toFunctor.obj ((cX.functor.functor.obj g').obj y)) :=
  h₂.toFunctor.map (a'.toFunctor.map ((cX.functor.functor.map f).app y))

/-- The lineator of the zigzag `g ↦ h₂ (a' (g ⊠ y))`. -/
private def zigLineator (y : GF.carrier) (x : E.carrier) (g : M.carrier) :
    h₂.toFunctor.obj (a'.toFunctor.obj ((cX.functor.functor.obj (x ⊙ₗ g)).obj y)) ⟶
      x ⊙ₗ h₂.toFunctor.obj (a'.toFunctor.obj ((cX.functor.functor.obj g).obj y)) :=
  h₂.toFunctor.map (a'.toFunctor.map (δₗ (cX.functor.functor.flip.obj y) x g) ≫
    δₗ a'.toFunctor x ((cX.functor.functor.obj g).obj y)) ≫
      δₗ h₂.toFunctor x (a'.toFunctor.obj ((cX.functor.functor.obj g).obj y))

/-- The two functorialities of the zigzag, in the object `g` of `M` and in the object `y` of `GF`,
commute. -/
private theorem zigFun_zigMap {y y' : GF.carrier} (t : y ⟶ y') {g g' : M.carrier}
    (f : g ⟶ g') :
    zigFun cX a' h₂ y f ≫ zigMap cX a' h₂ t g' =
      zigMap cX a' h₂ t g ≫ zigFun cX a' h₂ y' f := by
  unfold zigFun zigMap
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    NatTrans.naturality]

/-- The functoriality of the zigzag in the object `y` of `GF` respects composition. -/
private theorem zigMap_comp {y y' y'' : GF.carrier} (t : y ⟶ y') (t' : y' ⟶ y'')
    (g : M.carrier) :
    zigMap cX a' h₂ t g ≫ zigMap cX a' h₂ t' g = zigMap cX a' h₂ (t ≫ t') g := by
  unfold zigMap
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]

/-- The functoriality of the zigzag in the object `y` of `GF` respects identities. -/
private theorem zigMap_id (y : GF.carrier) (g : M.carrier) :
    zigMap cX a' h₂ (𝟙 y) g = 𝟙 _ := by
  unfold zigMap
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]

/-- The lineator of the zigzag is natural in the object `y` of `GF`. -/
private theorem zigMap_zigLineator
    (hbX : cX.functor.IsBimoduleBalanced E.carrier A.carrier)
    {y y' : GF.carrier} (t : y ⟶ y') (x : E.carrier) (g : M.carrier) :
    zigMap cX a' h₂ t (x ⊙ₗ g) ≫ zigLineator cX a' h₂ y' x g =
      zigLineator cX a' h₂ y x g ≫ x ⊴ₗ zigMap cX a' h₂ t g := by
  have h := hbX.1 x g t
  unfold zigMap zigLineator
  have h₁ := δₗ_naturality_right a'.toFunctor x ((cX.functor.functor.obj g).map t)
  have h₂' := δₗ_naturality_right h₂.toFunctor x
    (a'.toFunctor.map ((cX.functor.functor.obj g).map t))
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h]
  simp only [Functor.map_comp, Category.assoc]
  rw [← h₂', ← Functor.map_comp_assoc h₂.toFunctor (a'.toFunctor.map (x ⊴ₗ _)), h₁,
    Functor.map_comp, Category.assoc]

/-- The zigzag at an object `ω` of `GF` with isomorphisms `h₁ (g ⊙ᵣ 𝟙) ≅ g ⊠ ω` is the
identity: `h₂ (a' (g ⊠ ω)) ≅ h₂ (a' (h₁ g)) ≅ g`. -/
private def zigUnitIso (ω : GF.carrier)
    (e₁ : ∀ g : M.carrier,
      h₁.toFunctor.obj (g ⊙ᵣ 𝟙_ A.carrier) ≅ (cX.functor.functor.obj g).obj ω)
    (φ : ∀ g : M.carrier, h₂.toFunctor.obj (a'.toFunctor.obj (h₁.toFunctor.obj g)) ≅ g)
    (g : M.carrier) :
    h₂.toFunctor.obj (a'.toFunctor.obj ((cX.functor.functor.obj g).obj ω)) ≅ g :=
  h₂.toFunctor.mapIso (a'.toFunctor.mapIso ((e₁ g).symm ≪≫ h₁.toFunctor.mapIso (ρᵣ g))) ≪≫ φ g

/-- The isomorphism `zigUnitIso` is natural in `g` when the isomorphisms `e₁` and `φ` are. -/
private theorem zigUnitIso_hom_naturality (ω : GF.carrier)
    (e₁ : ∀ g : M.carrier,
      h₁.toFunctor.obj (g ⊙ᵣ 𝟙_ A.carrier) ≅ (cX.functor.functor.obj g).obj ω)
    (φ : ∀ g : M.carrier, h₂.toFunctor.obj (a'.toFunctor.obj (h₁.toFunctor.obj g)) ≅ g)
    (he₁ : ∀ {g g' : M.carrier} (f : g ⟶ g'),
      h₁.toFunctor.map (f ⊵ᵣ 𝟙_ A.carrier) ≫ (e₁ g').hom =
        (e₁ g).hom ≫ (cX.functor.functor.map f).app ω)
    (hφ : ∀ {g g' : M.carrier} (f : g ⟶ g'),
      h₂.toFunctor.map (a'.toFunctor.map (h₁.toFunctor.map f)) ≫ (φ g').hom = (φ g).hom ≫ f)
    {g g' : M.carrier} (f : g ⟶ g') :
    zigFun cX a' h₂ ω f ≫ (zigUnitIso cX h₁ a' h₂ ω e₁ φ g').hom =
      (zigUnitIso cX h₁ a' h₂ ω e₁ φ g).hom ≫ f := by
  have k : (cX.functor.functor.map f).app ω ≫ (e₁ g').inv ≫ h₁.toFunctor.map (ρᵣ g').hom =
      ((e₁ g).inv ≫ h₁.toFunctor.map (ρᵣ g).hom) ≫ h₁.toFunctor.map f := by
    have k₁ : (cX.functor.functor.map f).app ω ≫ (e₁ g').inv =
        (e₁ g).inv ≫ h₁.toFunctor.map (f ⊵ᵣ 𝟙_ A.carrier) := by
      rw [Iso.comp_inv_eq, Category.assoc, he₁ f, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, k₁, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, ← MonoidalRightAction.actionUnitIso_hom_naturality]
  unfold zigFun zigUnitIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← hφ f, ← Functor.map_comp_assoc, ← Functor.map_comp, k, Functor.map_comp,
    Functor.map_comp, Category.assoc]

/-- The isomorphism `zigUnitIso` commutes with the lineators, that of the zigzag and the identity
one, when the isomorphisms `e₁` and `φ` commute with the lineators. -/
private theorem zigUnitIso_hom_linear (ω : GF.carrier)
    (e₁ : ∀ g : M.carrier,
      h₁.toFunctor.obj (g ⊙ᵣ 𝟙_ A.carrier) ≅ (cX.functor.functor.obj g).obj ω)
    (φ : ∀ g : M.carrier, h₂.toFunctor.obj (a'.toFunctor.obj (h₁.toFunctor.obj g)) ≅ g)
    (he₁ : ∀ (x : E.carrier) (g : M.carrier),
      h₁.toFunctor.map (BimoduleCategory.middleAssocIso x g (𝟙_ A.carrier)).hom ≫
          δₗ h₁.toFunctor x (g ⊙ᵣ 𝟙_ A.carrier) ≫ x ⊴ₗ (e₁ g).hom =
        (e₁ (x ⊙ₗ g)).hom ≫ δₗ (cX.functor.functor.flip.obj ω) x g)
    (hφ : ∀ (x : E.carrier) (g : M.carrier),
      h₂.toFunctor.map (a'.toFunctor.map (δₗ h₁.toFunctor x g) ≫
            δₗ a'.toFunctor x (h₁.toFunctor.obj g)) ≫
          δₗ h₂.toFunctor x (a'.toFunctor.obj (h₁.toFunctor.obj g)) ≫ x ⊴ₗ (φ g).hom =
        (φ (x ⊙ₗ g)).hom)
    (x : E.carrier) (g : M.carrier) :
    zigLineator cX a' h₂ ω x g ≫ x ⊴ₗ (zigUnitIso cX h₁ a' h₂ ω e₁ φ g).hom =
      (zigUnitIso cX h₁ a' h₂ ω e₁ φ (x ⊙ₗ g)).hom := by
  have k : δₗ (cX.functor.functor.flip.obj ω) x g ≫
        x ⊴ₗ ((e₁ g).inv ≫ h₁.toFunctor.map (ρᵣ g).hom) =
      ((e₁ (x ⊙ₗ g)).inv ≫ h₁.toFunctor.map (ρᵣ (x ⊙ₗ g)).hom) ≫ δₗ h₁.toFunctor x g := by
    have k₁ : δₗ (cX.functor.functor.flip.obj ω) x g =
        (e₁ (x ⊙ₗ g)).inv ≫
          h₁.toFunctor.map (BimoduleCategory.middleAssocIso x g (𝟙_ A.carrier)).hom ≫
            δₗ h₁.toFunctor x (g ⊙ᵣ 𝟙_ A.carrier) ≫ x ⊴ₗ (e₁ g).hom := by
      rw [Iso.eq_inv_comp, he₁]
    rw [k₁, ← BimoduleCategory.triangle_right x g, Functor.map_comp]
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
      MonoidalLeftAction.actionHomRight_hom_inv_assoc]
    rw [δₗ_naturality_right]
  have n₂ := δₗ_naturality_right h₂.toFunctor x
    (a'.toFunctor.map ((e₁ g).inv ≫ h₁.toFunctor.map (ρᵣ g).hom))
  have n₁ := δₗ_naturality_right a'.toFunctor x ((e₁ g).inv ≫ h₁.toFunctor.map (ρᵣ g).hom)
  unfold zigLineator zigUnitIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    MonoidalLeftAction.actionHomRight_comp]
  rw [← reassoc_of% n₂, ← Functor.map_comp_assoc, Category.assoc, ← n₁,
    ← Functor.map_comp_assoc, k, ← hφ x g]
  simp only [Functor.map_comp, Category.assoc]

/-- The zigzag at an object `l ⊠ p` of `GF` is the action on `p` of the value of the counit
`K`: `h₂ (a' (g ⊠ (l ⊠ p))) ≅ h₂ (a' (a ((g ⊠ l) ⊠ p))) ≅ h₂ ((g ⊠ l) ⊠ p) ≅ K (g ⊠ l) ⊙ₗ p`. -/
private def zigCounitIso (K : FG.carrier ⥤ E.carrier) (l : L.carrier) (p : M.carrier)
    (ea : ∀ g : M.carrier,
      a.toFunctor.obj ((cY.functor.functor.obj ((cFG.functor.functor.obj g).obj l)).obj p) ≅
        (cX.functor.functor.obj g).obj ((cGF.functor.functor.obj l).obj p))
    (ψ : ∀ y : Y.carrier, a'.toFunctor.obj (a.toFunctor.obj y) ≅ y)
    (e₂ : ∀ z : FG.carrier, h₂.toFunctor.obj ((cY.functor.functor.obj z).obj p) ≅ K.obj z ⊙ₗ p)
    (g : M.carrier) :
    h₂.toFunctor.obj (a'.toFunctor.obj
        ((cX.functor.functor.obj g).obj ((cGF.functor.functor.obj l).obj p))) ≅
      K.obj ((cFG.functor.functor.obj g).obj l) ⊙ₗ p :=
  h₂.toFunctor.mapIso (a'.toFunctor.mapIso (ea g).symm ≪≫
    ψ ((cY.functor.functor.obj ((cFG.functor.functor.obj g).obj l)).obj p)) ≪≫
      e₂ ((cFG.functor.functor.obj g).obj l)

/-- The isomorphism `zigCounitIso` is natural in `g` when the isomorphisms `ea`, `ψ` and `e₂` are
natural. -/
private theorem zigCounitIso_hom_naturality (K : FG.carrier ⥤ E.carrier) (l : L.carrier)
    (p : M.carrier)
    (ea : ∀ g : M.carrier,
      a.toFunctor.obj ((cY.functor.functor.obj ((cFG.functor.functor.obj g).obj l)).obj p) ≅
        (cX.functor.functor.obj g).obj ((cGF.functor.functor.obj l).obj p))
    (ψ : ∀ y : Y.carrier, a'.toFunctor.obj (a.toFunctor.obj y) ≅ y)
    (e₂ : ∀ z : FG.carrier, h₂.toFunctor.obj ((cY.functor.functor.obj z).obj p) ≅ K.obj z ⊙ₗ p)
    (hea : ∀ {g g' : M.carrier} (f : g ⟶ g'),
      a.toFunctor.map ((cY.functor.functor.map ((cFG.functor.functor.map f).app l)).app p) ≫
          (ea g').hom =
        (ea g).hom ≫ (cX.functor.functor.map f).app ((cGF.functor.functor.obj l).obj p))
    (hψ : ∀ {y y' : Y.carrier} (v : y ⟶ y'),
      a'.toFunctor.map (a.toFunctor.map v) ≫ (ψ y').hom = (ψ y).hom ≫ v)
    (he₂ : ∀ {z z' : FG.carrier} (v : z ⟶ z'),
      h₂.toFunctor.map ((cY.functor.functor.map v).app p) ≫ (e₂ z').hom =
        (e₂ z).hom ≫ K.map v ⊵ₗ p)
    {g g' : M.carrier} (f : g ⟶ g') :
    zigFun cX a' h₂ ((cGF.functor.functor.obj l).obj p) f ≫
        (zigCounitIso cGF cFG cX cY a a' h₂ K l p ea ψ e₂ g').hom =
      (zigCounitIso cGF cFG cX cY a a' h₂ K l p ea ψ e₂ g).hom ≫
        K.map ((cFG.functor.functor.map f).app l) ⊵ₗ p := by
  have k₁ : (cX.functor.functor.map f).app ((cGF.functor.functor.obj l).obj p) ≫ (ea g').inv =
      (ea g).inv ≫ a.toFunctor.map
        ((cY.functor.functor.map ((cFG.functor.functor.map f).app l)).app p) := by
    rw [Iso.comp_inv_eq, Category.assoc, hea f, Iso.inv_hom_id_assoc]
  have k₂ : a'.toFunctor.map
        ((cX.functor.functor.map f).app ((cGF.functor.functor.obj l).obj p)) ≫
        a'.toFunctor.map (ea g').inv ≫
          (ψ ((cY.functor.functor.obj ((cFG.functor.functor.obj g').obj l)).obj p)).hom =
      (a'.toFunctor.map (ea g).inv ≫
        (ψ ((cY.functor.functor.obj ((cFG.functor.functor.obj g).obj l)).obj p)).hom) ≫
          (cY.functor.functor.map ((cFG.functor.functor.map f).app l)).app p := by
    rw [← Functor.map_comp_assoc, k₁, Functor.map_comp, Category.assoc, hψ, Category.assoc]
  unfold zigFun zigCounitIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← he₂, ← Functor.map_comp_assoc h₂.toFunctor, ← Functor.map_comp_assoc h₂.toFunctor, k₂]

/-- The isomorphism `zigCounitIso` commutes with the lineators, that of the zigzag and that of `g
↦ K (g ⊠ l) ⊙ₗ p`, when the isomorphisms `ea`, `ψ` and `e₂` are natural and commute with the
lineators. -/
private theorem zigCounitIso_hom_linear (K : FG.carrier ⥤ E.carrier) [K.LeftLinear E.carrier]
    (l : L.carrier) (p : M.carrier)
    (ea : ∀ g : M.carrier,
      a.toFunctor.obj ((cY.functor.functor.obj ((cFG.functor.functor.obj g).obj l)).obj p) ≅
        (cX.functor.functor.obj g).obj ((cGF.functor.functor.obj l).obj p))
    (ψ : ∀ y : Y.carrier, a'.toFunctor.obj (a.toFunctor.obj y) ≅ y)
    (e₂ : ∀ z : FG.carrier, h₂.toFunctor.obj ((cY.functor.functor.obj z).obj p) ≅ K.obj z ⊙ₗ p)
    (hea : ∀ (x : E.carrier) (g : M.carrier),
      a.toFunctor.map
            ((cY.functor.functor.map (δₗ (cFG.functor.functor.flip.obj l) x g)).app p ≫
              δₗ (cY.functor.functor.flip.obj p) x ((cFG.functor.functor.obj g).obj l)) ≫
          δₗ a.toFunctor x
              ((cY.functor.functor.obj ((cFG.functor.functor.obj g).obj l)).obj p) ≫
            x ⊴ₗ (ea g).hom =
        (ea (x ⊙ₗ g)).hom ≫
          δₗ (cX.functor.functor.flip.obj ((cGF.functor.functor.obj l).obj p)) x g)
    (hψ : ∀ {y y' : Y.carrier} (v : y ⟶ y'),
      a'.toFunctor.map (a.toFunctor.map v) ≫ (ψ y').hom = (ψ y).hom ≫ v)
    (hψ' : ∀ (x : E.carrier) (y : Y.carrier),
      a'.toFunctor.map (δₗ a.toFunctor x y) ≫ δₗ a'.toFunctor x (a.toFunctor.obj y) ≫
          x ⊴ₗ (ψ y).hom =
        (ψ (x ⊙ₗ y)).hom)
    (he₂ : ∀ {z z' : FG.carrier} (v : z ⟶ z'),
      h₂.toFunctor.map ((cY.functor.functor.map v).app p) ≫ (e₂ z').hom =
        (e₂ z).hom ≫ K.map v ⊵ₗ p)
    (he₂' : ∀ (x : E.carrier) (z : FG.carrier),
      h₂.toFunctor.map (δₗ (cY.functor.functor.flip.obj p) x z) ≫
          δₗ h₂.toFunctor x ((cY.functor.functor.obj z).obj p) ≫ x ⊴ₗ (e₂ z).hom =
        (e₂ (x ⊙ₗ z)).hom ≫ δₗ K x z ⊵ₗ p ≫ (αₗ x (K.obj z) p).hom)
    (x : E.carrier) (g : M.carrier) :
    zigLineator cX a' h₂ ((cGF.functor.functor.obj l).obj p) x g ≫
        x ⊴ₗ (zigCounitIso cGF cFG cX cY a a' h₂ K l p ea ψ e₂ g).hom =
      (zigCounitIso cGF cFG cX cY a a' h₂ K l p ea ψ e₂ (x ⊙ₗ g)).hom ≫
        (K.map (δₗ (cFG.functor.functor.flip.obj l) x g) ≫
          δₗ K x ((cFG.functor.functor.obj g).obj l)) ⊵ₗ p ≫
          (αₗ x (K.obj ((cFG.functor.functor.obj g).obj l)) p).hom := by
  have k₁ : δₗ (cX.functor.functor.flip.obj ((cGF.functor.functor.obj l).obj p)) x g ≫
        x ⊴ₗ (ea g).inv =
      (ea (x ⊙ₗ g)).inv ≫ a.toFunctor.map
          ((cY.functor.functor.map (δₗ (cFG.functor.functor.flip.obj l) x g)).app p ≫
            δₗ (cY.functor.functor.flip.obj p) x ((cFG.functor.functor.obj g).obj l)) ≫
        δₗ a.toFunctor x
          ((cY.functor.functor.obj ((cFG.functor.functor.obj g).obj l)).obj p) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hea x g]
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]
  have k : (a'.toFunctor.map
          (δₗ (cX.functor.functor.flip.obj ((cGF.functor.functor.obj l).obj p)) x g) ≫
        δₗ a'.toFunctor x ((cX.functor.functor.obj g).obj ((cGF.functor.functor.obj l).obj p))) ≫
        x ⊴ₗ (a'.toFunctor.map (ea g).inv ≫
          (ψ ((cY.functor.functor.obj ((cFG.functor.functor.obj g).obj l)).obj p)).hom) =
      (a'.toFunctor.map (ea (x ⊙ₗ g)).inv ≫
        (ψ ((cY.functor.functor.obj ((cFG.functor.functor.obj (x ⊙ₗ g)).obj l)).obj p)).hom) ≫
          (cY.functor.functor.map (δₗ (cFG.functor.functor.flip.obj l) x g)).app p ≫
            δₗ (cY.functor.functor.flip.obj p) x ((cFG.functor.functor.obj g).obj l) := by
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      ← reassoc_of% δₗ_naturality_right a'.toFunctor x (ea g).inv, ← Functor.map_comp_assoc, k₁]
    simp only [Functor.map_comp, Category.assoc]
    rw [hψ' x, hψ, reassoc_of% hψ]
  have n₂ := δₗ_naturality_right h₂.toFunctor x (a'.toFunctor.map (ea g).inv ≫
    (ψ ((cY.functor.functor.obj ((cFG.functor.functor.obj g).obj l)).obj p)).hom)
  unfold zigLineator zigCounitIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.comp_actionHomLeft]
  rw [← reassoc_of% n₂, ← Functor.map_comp_assoc, k]
  simp only [Functor.map_comp, Category.assoc]
  have he₂v : h₂.toFunctor.map
        ((cY.functor.functor.map (δₗ (cFG.functor.functor.flip.obj l) x g)).app p) ≫
        (e₂ (x ⊙ₗ (cFG.functor.functor.obj g).obj l)).hom =
      (e₂ ((cFG.functor.functor.obj (x ⊙ₗ g)).obj l)).hom ≫
        K.map (δₗ (cFG.functor.functor.flip.obj l) x g) ⊵ₗ p :=
    he₂ _
  rw [he₂' x, reassoc_of% he₂v]

end Zigzag

section Retract

variable {A E : FinTensorCat.{w, w, w + 1} k} {L : FinBimodCat k A E} {M : FinBimodCat k E A}

/-- The component at an object of an isomorphism of 2-morphisms. -/
private def appIso {P Q : FinBimodCat k E A} {F G : P ⟶ Q} (φ : F ≅ G) (g : P.carrier) :
    F.toFunctor.obj g ≅ G.toFunctor.obj g where
  hom := φ.hom.1.app g
  inv := φ.inv.1.app g
  hom_inv_id := congrArg (fun t => t.1.app g) φ.hom_inv_id
  inv_hom_id := congrArg (fun t => t.1.app g) φ.inv_hom_id

/-- Let `L ⊣ M` be an adjunction between a 1-morphism `L` from `A` to `E` and a 1-morphism
`M` from `E` to `A`. If the value of the unit at the unit object of `A` is a projective
object of the composite of `L` and `M`, then `M` is a retract of the acting category `E`:
there are a right exact functor from `M` to `E` that commutes with the left actions of `E`,
an object `p` of `M`, and a retraction of the identity of `M` onto the functor
`g ↦ functor g ⊙ₗ p` by natural transformations that commute with the actions. -/
theorem Adjunction.exists_leftModuleRetract (adj : Adjunction L M)
    (hω : Projective (adj.unit.toFunctor.obj (𝟙_ A.carrier))) :
    ∃ R : LeftModuleRetract E.carrier M.carrier, IsRightExactLinear k R.functor := by
  obtain ⟨X, Y, cX, cY, h₁, a, a', h₂, ⟨e₁, he₁⟩, ⟨-, -, -, hbX, ea, hea⟩, -, ⟨ψ⟩, ⟨e₂, he₂⟩,
    ⟨φ⟩⟩ := adj.right_zigzag
  obtain ⟨l, p, π, -, hπ⟩ := adj.compGF.exists_epi_projective
    (adj.unit.toFunctor.obj (𝟙_ A.carrier))
  let ω : adj.GF.carrier := adj.unit.toFunctor.obj (𝟙_ A.carrier)
  let s : ω ⟶ (adj.compGF.functor.functor.obj l).obj p := Projective.factorThru (𝟙 ω) π
  have hs : s ≫ π = 𝟙 ω := Projective.factorThru_comp _ _
  let K : adj.FG.carrier ⥤ E.carrier := adj.counit.toFunctor
  let _ : K.LeftLinear E.carrier := adj.counit.leftLinear
  let e₁' : ∀ g : M.carrier,
      h₁.toFunctor.obj (g ⊙ᵣ 𝟙_ A.carrier) ≅ (cX.functor.functor.obj g).obj ω :=
    fun g => e₁ g (𝟙_ A.carrier)
  let φ' : ∀ g : M.carrier, h₂.toFunctor.obj (a'.toFunctor.obj (h₁.toFunctor.obj g)) ≅ g :=
    fun g => appIso φ g
  let ea' : ∀ g : M.carrier,
      a.toFunctor.obj
          ((cY.functor.functor.obj ((adj.compFG.functor.functor.obj g).obj l)).obj p) ≅
        (cX.functor.functor.obj g).obj ((adj.compGF.functor.functor.obj l).obj p) :=
    fun g => ea g l p
  let ψ' : ∀ y : Y.carrier, a'.toFunctor.obj (a.toFunctor.obj y) ≅ y := fun y => appIso ψ y
  let e₂' : ∀ z : adj.FG.carrier,
      h₂.toFunctor.obj ((cY.functor.functor.obj z).obj p) ≅ K.obj z ⊙ₗ p :=
    fun z => e₂ z p
  have c1 : ∀ {g g' : M.carrier} (f : g ⟶ g'),
      h₁.toFunctor.map (f ⊵ᵣ 𝟙_ A.carrier) ≫ (e₁' g').hom =
        (e₁' g).hom ≫ (cX.functor.functor.map f).app ω := by
    intro g g' f
    have h := he₁.1 f (𝟙 (𝟙_ A.carrier))
    have e1 : ((Composite.rightUnit M).functor.functor.obj g').map (𝟙 (𝟙_ A.carrier)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    have e2 : adj.unit.toFunctor.map (𝟙 (𝟙_ A.carrier)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    rw [e1, e2, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at h
    exact h
  have c2 : ∀ {g g' : M.carrier} (f : g ⟶ g'),
      h₂.toFunctor.map (a'.toFunctor.map (h₁.toFunctor.map f)) ≫ (φ' g').hom =
        (φ' g).hom ≫ f :=
    fun f => φ.hom.1.naturality f
  have c3 : ∀ (x : E.carrier) (g : M.carrier),
      h₁.toFunctor.map (BimoduleCategory.middleAssocIso x g (𝟙_ A.carrier)).hom ≫
          δₗ h₁.toFunctor x (g ⊙ᵣ 𝟙_ A.carrier) ≫ x ⊴ₗ (e₁' g).hom =
        (e₁' (x ⊙ₗ g)).hom ≫ δₗ (cX.functor.functor.flip.obj ω) x g := by
    intro x g
    have h := he₁.2.2.1 x g (𝟙_ A.carrier)
    have e1 : (cX.functor.functor.map (δₗ (𝟙 M : M ⟶ M).toFunctor x g)).app
        (adj.unit.toFunctor.obj (𝟙_ A.carrier)) = 𝟙 _ :=
      congrArg (fun t => t.app (adj.unit.toFunctor.obj (𝟙_ A.carrier)))
        (cX.functor.functor.map_id (x ⊙ₗ g))
    rw [e1] at h
    exact h.trans (congrArg (CategoryStruct.comp _) (Category.id_comp _))
  have c4 : ∀ (x : E.carrier) (g : M.carrier),
      h₂.toFunctor.map (a'.toFunctor.map (δₗ h₁.toFunctor x g) ≫
            δₗ a'.toFunctor x (h₁.toFunctor.obj g)) ≫
          δₗ h₂.toFunctor x (a'.toFunctor.obj (h₁.toFunctor.obj g)) ≫ x ⊴ₗ (φ' g).hom =
        (φ' (x ⊙ₗ g)).hom := by
    intro x g
    refine Eq.trans ?_ ((φ.hom.2.1 x g).trans (Category.comp_id _))
    rw [Functor.map_comp, Category.assoc]
    change _ = (h₂.toFunctor.map (a'.toFunctor.map (δₗ h₁.toFunctor x g)) ≫
      h₂.toFunctor.map (δₗ a'.toFunctor x (h₁.toFunctor.obj g)) ≫
        δₗ h₂.toFunctor x (a'.toFunctor.obj (h₁.toFunctor.obj g))) ≫ x ⊴ₗ (φ' g).hom
    simp only [Category.assoc]
  have c5 : ∀ {g g' : M.carrier} (f : g ⟶ g'),
      a.toFunctor.map
            ((cY.functor.functor.map ((adj.compFG.functor.functor.map f).app l)).app p) ≫
          (ea' g').hom =
        (ea' g).hom ≫
          (cX.functor.functor.map f).app ((adj.compGF.functor.functor.obj l).obj p) := by
    intro g g' f
    have h := hea.1 f (𝟙 l) (𝟙 p)
    have e1 : (adj.compFG.functor.functor.obj g').map (𝟙 l) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    have e2 : (cY.functor.functor.obj ((adj.compFG.functor.functor.obj g').obj l)).map (𝟙 p) =
        𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    have e3 : (adj.compGF.functor.functor.map (𝟙 l)).app p ≫
        (adj.compGF.functor.functor.obj l).map (𝟙 p) = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.comp_id]
    rw [e1, e2, e3, Category.comp_id, Category.comp_id, CategoryTheory.Functor.map_id,
      Category.comp_id] at h
    exact h
  have c6 : ∀ {y y' : Y.carrier} (v : y ⟶ y'),
      a'.toFunctor.map (a.toFunctor.map v) ≫ (ψ' y').hom = (ψ' y).hom ≫ v :=
    fun v => ψ.hom.1.naturality v
  have c7 : ∀ {z z' : adj.FG.carrier} (v : z ⟶ z'),
      h₂.toFunctor.map ((cY.functor.functor.map v).app p) ≫ (e₂' z').hom =
        (e₂' z).hom ≫ K.map v ⊵ₗ p := by
    intro z z' v
    have h := he₂.1 v (𝟙 p)
    have e1 : (cY.functor.functor.obj z').map (𝟙 p) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    have e2 : ((Composite.leftUnit M).functor.functor.obj (adj.counit.toFunctor.obj z')).map
        ((𝟙 M : M ⟶ M).toFunctor.map (𝟙 p)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    rw [e1, e2, Category.comp_id, Category.comp_id] at h
    exact h
  have c8 : ∀ (x : E.carrier) (g : M.carrier),
      a.toFunctor.map
            ((cY.functor.functor.map (δₗ (adj.compFG.functor.functor.flip.obj l) x g)).app p ≫
              δₗ (cY.functor.functor.flip.obj p) x
                ((adj.compFG.functor.functor.obj g).obj l)) ≫
          δₗ a.toFunctor x
              ((cY.functor.functor.obj ((adj.compFG.functor.functor.obj g).obj l)).obj p) ≫
            x ⊴ₗ (ea' g).hom =
        (ea' (x ⊙ₗ g)).hom ≫
          δₗ (cX.functor.functor.flip.obj ((adj.compGF.functor.functor.obj l).obj p)) x g :=
    fun x g => hea.2.2.2.1 x g l p
  have c9 : ∀ (x : E.carrier) (y : Y.carrier),
      a'.toFunctor.map (δₗ a.toFunctor x y) ≫ δₗ a'.toFunctor x (a.toFunctor.obj y) ≫
          x ⊴ₗ (ψ' y).hom =
        (ψ' (x ⊙ₗ y)).hom := by
    intro x y
    refine Eq.trans ?_ ((ψ.hom.2.1 x y).trans (Category.comp_id _))
    change _ = (a'.toFunctor.map (δₗ a.toFunctor x y) ≫
      δₗ a'.toFunctor x (a.toFunctor.obj y)) ≫ x ⊴ₗ (ψ' y).hom
    simp only [Category.assoc]
  have c10 : ∀ (x : E.carrier) (z : adj.FG.carrier),
      h₂.toFunctor.map (δₗ (cY.functor.functor.flip.obj p) x z) ≫
          δₗ h₂.toFunctor x ((cY.functor.functor.obj z).obj p) ≫ x ⊴ₗ (e₂' z).hom =
        (e₂' (x ⊙ₗ z)).hom ≫ δₗ K x z ⊵ₗ p ≫ (αₗ x (K.obj z) p).hom :=
    fun x z => he₂.2.2.1 x z p
  let lp : adj.GF.carrier := (adj.compGF.functor.functor.obj l).obj p
  let i₁ := zigUnitIso cX h₁ a' h₂ ω e₁' φ'
  let i₂ := zigCounitIso adj.compGF adj.compFG cX cY a a' h₂ K l p ea' ψ' e₂'
  have n₁ : ∀ {g g' : M.carrier} (f : g ⟶ g'),
      zigFun cX a' h₂ ω f ≫ (i₁ g').hom = (i₁ g).hom ≫ f :=
    zigUnitIso_hom_naturality cX h₁ a' h₂ ω e₁' φ' c1 c2
  have n₁' : ∀ {g g' : M.carrier} (f : g ⟶ g'),
      f ≫ (i₁ g').inv = (i₁ g).inv ≫ zigFun cX a' h₂ ω f := by
    intro g g' f
    rw [Iso.comp_inv_eq, Category.assoc, n₁ f, Iso.inv_hom_id_assoc]
  have l₁ : ∀ (x : E.carrier) (g : M.carrier),
      zigLineator cX a' h₂ ω x g ≫ x ⊴ₗ (i₁ g).hom = (i₁ (x ⊙ₗ g)).hom :=
    zigUnitIso_hom_linear cX h₁ a' h₂ ω e₁' φ' c3 c4
  have l₁' : ∀ (x : E.carrier) (g : M.carrier),
      (i₁ (x ⊙ₗ g)).inv ≫ zigLineator cX a' h₂ ω x g = x ⊴ₗ (i₁ g).inv := by
    intro x g
    rw [Iso.inv_comp_eq, ← l₁ x g, Category.assoc,
      MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]
  have n₂ : ∀ {g g' : M.carrier} (f : g ⟶ g'),
      zigFun cX a' h₂ lp f ≫ (i₂ g').hom =
        (i₂ g).hom ≫ K.map ((adj.compFG.functor.functor.map f).app l) ⊵ₗ p :=
    zigCounitIso_hom_naturality adj.compGF adj.compFG cX cY a a' h₂ K l p ea' ψ' e₂' c5 c6 c7
  have n₂' : ∀ {g g' : M.carrier} (f : g ⟶ g'),
      K.map ((adj.compFG.functor.functor.map f).app l) ⊵ₗ p ≫ (i₂ g').inv =
        (i₂ g).inv ≫ zigFun cX a' h₂ lp f := by
    intro g g' f
    rw [Iso.comp_inv_eq, Category.assoc, n₂ f, Iso.inv_hom_id_assoc]
  have l₂ : ∀ (x : E.carrier) (g : M.carrier),
      zigLineator cX a' h₂ lp x g ≫ x ⊴ₗ (i₂ g).hom =
        (i₂ (x ⊙ₗ g)).hom ≫
          (K.map (δₗ (adj.compFG.functor.functor.flip.obj l) x g) ≫
            δₗ K x ((adj.compFG.functor.functor.obj g).obj l)) ⊵ₗ p ≫
            (αₗ x (K.obj ((adj.compFG.functor.functor.obj g).obj l)) p).hom :=
    zigCounitIso_hom_linear adj.compGF adj.compFG cX cY a a' h₂ K l p ea' ψ' e₂' c8 c6 c9 c7
      c10
  have l₂' : ∀ (x : E.carrier) (g : M.carrier),
      (K.map (δₗ (adj.compFG.functor.functor.flip.obj l) x g) ≫
            δₗ K x ((adj.compFG.functor.functor.obj g).obj l)) ⊵ₗ p ≫
          (αₗ x (K.obj ((adj.compFG.functor.functor.obj g).obj l)) p).hom ≫
            x ⊴ₗ (i₂ g).inv =
        (i₂ (x ⊙ₗ g)).inv ≫ zigLineator cX a' h₂ lp x g := by
    intro x g
    rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Category.assoc (i₂ (x ⊙ₗ g)).hom,
      ← l₂ x g, Category.assoc, MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]
  let _ : (adj.compFG.functor.functor.flip.obj l ⋙ K).LeftLinear E.carrier :=
    leftLinearComp (adj.compFG.functor.functor.flip.obj l) K
  refine ⟨{ functor := adj.compFG.functor.functor.flip.obj l ⋙ K
            point := p
            incl := fun g => (i₁ g).inv ≫ zigMap cX a' h₂ s g ≫ (i₂ g).hom
            retr := fun g => (i₂ g).inv ≫ zigMap cX a' h₂ π g ≫ (i₁ g).hom
            incl_naturality := ?_
            retr_naturality := ?_
            incl_retr := ?_
            incl_linear := ?_
            retr_linear := ?_ }, ?_⟩
  · intro g g' f
    rw [reassoc_of% n₁' f, reassoc_of% zigFun_zigMap cX a' h₂ s f, n₂ f]
    simp only [Category.assoc]
    rfl
  · intro g g' f
    change K.map ((adj.compFG.functor.functor.map f).app l) ⊵ₗ p ≫ _ = _
    rw [reassoc_of% n₂' f, reassoc_of% zigFun_zigMap cX a' h₂ π f, n₁ f]
    simp only [Category.assoc]
  · intro g
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% zigMap_comp cX a' h₂ s π g, hs, zigMap_id, Category.id_comp,
      Iso.inv_hom_id]
  · intro x g
    change ((i₁ (x ⊙ₗ g)).inv ≫ zigMap cX a' h₂ s (x ⊙ₗ g) ≫ (i₂ (x ⊙ₗ g)).hom) ≫
      (K.map (δₗ (adj.compFG.functor.functor.flip.obj l) x g) ≫
        δₗ K x ((adj.compFG.functor.functor.obj g).obj l)) ⊵ₗ p ≫
        (αₗ x (K.obj ((adj.compFG.functor.functor.obj g).obj l)) p).hom = _
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [← l₂ x g, reassoc_of% zigMap_zigLineator cX a' h₂ hbX s x g, reassoc_of% l₁' x g]
  · intro x g
    change (K.map (δₗ (adj.compFG.functor.functor.flip.obj l) x g) ≫
        δₗ K x ((adj.compFG.functor.functor.obj g).obj l)) ⊵ₗ p ≫
        (αₗ x (K.obj ((adj.compFG.functor.functor.obj g).obj l)) p).hom ≫
          x ⊴ₗ ((i₂ g).inv ≫ zigMap cX a' h₂ π g ≫ (i₁ g).hom) = _
    simp only [MonoidalLeftAction.actionHomRight_comp]
    rw [reassoc_of% l₂' x g, ← reassoc_of% zigMap_zigLineator cX a' h₂ hbX π x g, l₁ x g]
  · exact (adj.compFG.functor.isRightExactBilinear.2 l).comp adj.counit.isRightExactLinear

end Retract

end FinBimodCat

end TensorCat
