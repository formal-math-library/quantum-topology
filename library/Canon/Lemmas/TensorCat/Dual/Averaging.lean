/-
Averaging a transformation of balanced functors over a monoidal category with an averaging
datum.
-/
import Canon.Lemmas.TensorCat.Dual.CenterCoend
import Canon.Lemmas.TensorCat.Dual.CompositeExtension
import Canon.TensorCat.BalancedCategory

/-!
# Averaging transformations of balanced functors

Let `𝒞` be a monoidal category with an averaging datum `D` (`TensorCat.AveragingDatum`): the
coend `A = ∫^Z Z' ⊗ Z` with its half-braiding, its counit `ε : A ⟶ 𝟙` and a section `s` of the
counit in the Drinfeld centre.

* Let `𝒞` act on `N` from the left and let `Φ`, `Γ` be functors on `N`. A family of morphisms
  `t c n : Φ (c ⊙ₗ n) ⟶ Γ (c ⊙ₗ n)`, natural in `c` and `n` (`TensorCat.ActionFamily`), has an
  average `t.avg D n : Φ n ⟶ Γ n`: insert `A` by the section `s`, and on the part `Z' ⊗ Z` of
  `A` apply `t Z'` and evaluate. The average of the family of a natural transformation is that
  transformation (`ActionFamily.avg_ofNatTrans`), and, because `s` is central, the average of
  the family shifted by an object `U` is the average at `U ⊙ₗ n` (`ActionFamily.avg_shift`).
* For balanced functors `F`, `G` on `M × N` and a natural transformation `ψ` of the underlying
  functors, the morphisms "move `c` to the first variable, apply `ψ`, move `c` back" form such
  a family for each object `m`, and their averages are a balanced transformation
  (`TensorCat.BalancedFunctor.averageHom`). So a transformation of the underlying functors that
  lifts a balanced transformation through a balanced one can be replaced by a balanced lift
  (`TensorCat.AveragingDatum.exists_balanced_lift`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Pivotal

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u v₁ u₁ v₂ u₂

section Universal

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]

/-- Universality of a cowedge after a functor passes to an isomorphic functor. -/
theorem DinaturalCoend.IsUniversalFor.of_iso {D : DinaturalCoend 𝒞} {L : Type u₂}
    [Category.{v₂} L] {G G' : 𝒞 ⥤ L} (h : D.IsUniversalFor G) (e : G ≅ G') :
    D.IsUniversalFor G' := by
  intro T φ hφ Z Z' _
  have key := h T (fun W W' _ => e.hom.app (W' ⊗ W) ≫ φ W W')
    (fun Z₁ Z₁' W W' _ _ f => by
      rw [← Category.assoc, e.hom.naturality, Category.assoc, hφ, ← Category.assoc,
        ← e.hom.naturality, Category.assoc]) Z Z'
  have hG : ∀ {X Y : 𝒞} (f : X ⟶ Y), G'.map f = e.inv.app X ≫ G.map f ≫ e.hom.app Y :=
    fun f => by rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
  rw [hG (D.ι Z Z'), hG D.π]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [key, Iso.inv_hom_id_app_assoc]

end Universal

section Insert

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]

/-- Insert a coevaluation of `U` on the left of `Z'`. -/
def coendInsert (U U' Z' : 𝒞) [ExactPairing U U'] : Z' ⟶ U ⊗ (U' ⊗ Z') :=
  (λ_ Z').inv ≫ η_ U U' ▷ Z' ≫ (α_ U U' Z').hom

/-- The morphism `coendPushRight` is the insertion `coendInsert` of a coevaluation of `U` on the
left of `Z'`, tensored with `Z ⊗ U`, up to associativity isomorphisms. -/
theorem coendPushRight_eq_coendInsert (U U' Z' Z : 𝒞) [ExactPairing U U'] :
    coendPushRight U U' Z' Z =
      (α_ Z' Z U).hom ≫ coendInsert U U' Z' ▷ (Z ⊗ U) ≫ (α_ U (U' ⊗ Z') (Z ⊗ U)).hom := by
  dsimp only [coendPushRight, coendInsert]
  monoidal

/-- Inserting a coevaluation of `U` on the left of `Z'` and then evaluating `Z ⊗ U` against `U' ⊗
Z'` is evaluating `Z` against `Z'`, by the zigzag identity of `U`. -/
theorem coendInsert_evaluation (U U' Z Z' : 𝒞) [ExactPairing U U'] [ExactPairing Z Z'] :
    coendInsert U U' Z' ▷ (Z ⊗ U) ≫ (α_ U (U' ⊗ Z') (Z ⊗ U)).hom ≫
        U ◁ ε_ (Z ⊗ U) (U' ⊗ Z') ≫ (ρ_ U).hom =
      (α_ Z' Z U).inv ≫ ε_ Z Z' ▷ U ≫ (λ_ U).hom := by
  dsimp only [coendInsert]
  rw [ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ ((Z' ⊗ Z) ⊗ U) ≫ (U ⊗ U') ◁ (ε_ Z Z' ▷ U)) ⊗≫ U ◁ ε_ U U' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ 𝒞 ◁ (ε_ Z Z' ▷ U) ≫ η_ U U' ▷ (𝟙_ 𝒞 ⊗ U)) ⊗≫ U ◁ ε_ U U' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ ε_ Z Z' ▷ U ⊗≫ (η_ U U' ▷ U ⊗≫ U ◁ ε_ U U') ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

variable {N : Type u₁} [Category.{v₁} N] [MonoidalLeftAction 𝒞 N]

/-- The pentagon law of a left action, solved for the action of an associativity isomorphism. -/
@[reassoc]
theorem associator_actionHomLeft_comp (c₁ c₂ c₃ : 𝒞) (d : N) :
    (α_ c₁ c₂ c₃).hom ⊵ₗ d ≫ (αₗ c₁ (c₂ ⊗ c₃) d).hom =
      (αₗ (c₁ ⊗ c₂) c₃ d).hom ≫ (αₗ c₁ c₂ (c₃ ⊙ₗ d)).hom ≫ c₁ ⊴ₗ (αₗ c₂ c₃ d).inv := by
  rw [← MonoidalLeftAction.associator_actionHom_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
    MonoidalLeftAction.actionHomRight_id, Category.comp_id]

/-- The action of `coendPushRight` on an object `n` is the action of `coendInsert` on `(Z ⊗ U) ⊙ₗ
n`, up to the associativity isomorphisms of the action. -/
theorem coendPushRight_actionHomLeft (U U' Z' Z : 𝒞) [ExactPairing U U'] (n : N) :
    coendPushRight U U' Z' Z ⊵ₗ n ≫ (αₗ U ((U' ⊗ Z') ⊗ (Z ⊗ U)) n).hom ≫
        U ⊴ₗ (αₗ (U' ⊗ Z') (Z ⊗ U) n).hom ≫ (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).inv =
      (α_ Z' Z U).hom ⊵ₗ n ≫ (αₗ Z' (Z ⊗ U) n).hom ≫
        coendInsert U U' Z' ⊵ₗ ((Z ⊗ U) ⊙ₗ n) := by
  rw [coendPushRight_eq_coendInsert, MonoidalLeftAction.comp_actionHomLeft,
    MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.whiskerRight_actionHomLeft]
  simp only [Category.assoc]
  rw [MonoidalLeftAction.associator_actionHom_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The acted form of `coendInsert_evaluation`: on an object of a left module category, inserting
a coevaluation of `U` and then evaluating `Z ⊗ U` against `U' ⊗ Z'` is evaluating `Z` against
`Z'`. -/
theorem coendInsert_actionHomLeft_evaluation (U U' Z Z' : 𝒞) [ExactPairing U U']
    [ExactPairing Z Z'] (n : N) :
    coendInsert U U' Z' ⊵ₗ ((Z ⊗ U) ⊙ₗ n) ≫ (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).hom ≫
        U ⊴ₗ ((αₗ (U' ⊗ Z') (Z ⊗ U) n).inv ≫ ε_ (Z ⊗ U) (U' ⊗ Z') ⊵ₗ n ≫ (λₗ n).hom) =
      Z' ⊴ₗ (αₗ Z U n).hom ≫ (αₗ Z' Z (U ⊙ₗ n)).inv ≫ ε_ Z Z' ⊵ₗ (U ⊙ₗ n) ≫
        (λₗ (U ⊙ₗ n)).hom := by
  have hL : (αₗ Z' (Z ⊗ U) n).hom ≫ coendInsert U U' Z' ⊵ₗ ((Z ⊗ U) ⊙ₗ n) ≫
      (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).hom ≫
        U ⊴ₗ ((αₗ (U' ⊗ Z') (Z ⊗ U) n).inv ≫ ε_ (Z ⊗ U) (U' ⊗ Z') ⊵ₗ n ≫ (λₗ n).hom) =
      (coendInsert U U' Z' ▷ (Z ⊗ U) ≫ (α_ U (U' ⊗ Z') (Z ⊗ U)).hom ≫
        U ◁ ε_ (Z ⊗ U) (U' ⊗ Z') ≫ (ρ_ U).hom) ⊵ₗ n := by
    rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.whiskerRight_actionHomLeft,
      MonoidalLeftAction.whiskerLeft_actionHomLeft, MonoidalLeftAction.rightUnitor_actionHom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [associator_actionHomLeft_comp_assoc, Iso.inv_hom_id_assoc]
  have hR : (αₗ Z' (Z ⊗ U) n).hom ≫ Z' ⊴ₗ (αₗ Z U n).hom ≫ (αₗ Z' Z (U ⊙ₗ n)).inv ≫
      ε_ Z Z' ⊵ₗ (U ⊙ₗ n) ≫ (λₗ (U ⊙ₗ n)).hom =
      ((α_ Z' Z U).inv ≫ ε_ Z Z' ▷ U ≫ (λ_ U).hom) ⊵ₗ n := by
    rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.whiskerRight_actionHomLeft, MonoidalLeftAction.leftUnitor_actionHom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← cancel_epi ((α_ Z' Z U).hom ⊵ₗ n), associator_actionHomLeft_comp_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.hom_inv_id,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, Iso.inv_hom_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [← cancel_epi (αₗ Z' (Z ⊗ U) n).hom, hL, hR, coendInsert_evaluation]

end Insert

section Family

variable (𝒞 : Type u) [Category.{v} 𝒞] [MonoidalCategory 𝒞]
variable {N : Type u₁} [Category.{v₁} N] [MonoidalLeftAction 𝒞 N]
variable {L : Type u₂} [Category.{v₂} L]

/-- A family of morphisms `Φ (c ⊙ₗ n) ⟶ Γ (c ⊙ₗ n)`, natural in the acting object `c` and in
the object `n`. -/
@[ext]
structure ActionFamily (Φ Γ : N ⥤ L) where
  /-- The morphisms of the family. -/
  app (c : 𝒞) (n : N) : Φ.obj (c ⊙ₗ n) ⟶ Γ.obj (c ⊙ₗ n)
  /-- Naturality in the acting object. -/
  naturality_left {c c' : 𝒞} (g : c ⟶ c') (n : N) :
    Φ.map (g ⊵ₗ n) ≫ app c' n = app c n ≫ Γ.map (g ⊵ₗ n)
  /-- Naturality in the object acted on. -/
  naturality_right (c : 𝒞) {n n' : N} (h : n ⟶ n') :
    Φ.map (c ⊴ₗ h) ≫ app c n' = app c n ≫ Γ.map (c ⊴ₗ h)

end Family

namespace ActionFamily

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
variable {N : Type u₁} [Category.{v₁} N] [MonoidalLeftAction 𝒞 N]
variable {L : Type u₂} [Category.{v₂} L]
variable {Φ Γ : N ⥤ L}

attribute [reassoc] naturality_left naturality_right

/-- The family of a natural transformation: its components at the objects `c ⊙ₗ n`. -/
@[simps]
def ofNatTrans (φ : Φ ⟶ Γ) : ActionFamily 𝒞 Φ Γ where
  app c n := φ.app (c ⊙ₗ n)
  naturality_left _ _ := φ.naturality _
  naturality_right _ _ _ _ := φ.naturality _

/-- A family followed by a natural transformation of the target. -/
@[simps]
def postcomp (t : ActionFamily 𝒞 Φ Γ) {Γ' : N ⥤ L} (b : Γ ⟶ Γ') : ActionFamily 𝒞 Φ Γ' where
  app c n := t.app c n ≫ b.app (c ⊙ₗ n)
  naturality_left g n := by
    rw [t.naturality_left_assoc, Category.assoc, b.naturality]
  naturality_right c _ _ h := by
    rw [t.naturality_right_assoc, Category.assoc, b.naturality]

/-- A family preceded by a natural transformation of the source. -/
@[simps]
def precomp (t : ActionFamily 𝒞 Φ Γ) {Φ' : N ⥤ L} (a : Φ' ⟶ Φ) : ActionFamily 𝒞 Φ' Γ where
  app c n := a.app (c ⊙ₗ n) ≫ t.app c n
  naturality_left g n := by
    rw [← Category.assoc, a.naturality, Category.assoc, t.naturality_left, Category.assoc]
  naturality_right c _ _ h := by
    rw [← Category.assoc, a.naturality, Category.assoc, t.naturality_right, Category.assoc]

/-- The family shifted by an object `U`: between the functors `Φ (U ⊙ₗ -)` and `Γ (U ⊙ₗ -)`,
the component at `d` is the component at `U ⊗ d`. -/
@[simps]
def shift (t : ActionFamily 𝒞 Φ Γ) (U : 𝒞) :
    ActionFamily 𝒞 (MonoidalLeftAction.actionLeft N U ⋙ Φ)
      (MonoidalLeftAction.actionLeft N U ⋙ Γ) where
  app d n := Φ.map (αₗ U d n).inv ≫ t.app (U ⊗ d) n ≫ Γ.map (αₗ U d n).hom
  naturality_left {d d'} g n := by
    have h1 : U ⊴ₗ (g ⊵ₗ n) ≫ (αₗ U d' n).inv = (αₗ U d n).inv ≫ (U ◁ g) ⊵ₗ n := by
      rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
    have h2 : (U ◁ g) ⊵ₗ n ≫ (αₗ U d' n).hom = (αₗ U d n).hom ≫ U ⊴ₗ (g ⊵ₗ n) := by
      rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    change Φ.map (U ⊴ₗ (g ⊵ₗ n)) ≫ Φ.map (αₗ U d' n).inv ≫ t.app (U ⊗ d') n ≫
        Γ.map (αₗ U d' n).hom =
      (Φ.map (αₗ U d n).inv ≫ t.app (U ⊗ d) n ≫ Γ.map (αₗ U d n).hom) ≫
        Γ.map (U ⊴ₗ (g ⊵ₗ n))
    rw [← Category.assoc, ← Φ.map_comp, h1, Φ.map_comp, Category.assoc,
      t.naturality_left_assoc, ← Γ.map_comp, h2, Γ.map_comp, Category.assoc, Category.assoc]
  naturality_right d {n n'} h := by
    have h1 : U ⊴ₗ (d ⊴ₗ h) ≫ (αₗ U d n').inv = (αₗ U d n).inv ≫ (U ⊗ d) ⊴ₗ h := by
      rw [MonoidalLeftAction.tensor_actionHomRight, Iso.inv_hom_id_assoc]
    have h2 : (U ⊗ d) ⊴ₗ h ≫ (αₗ U d n').hom = (αₗ U d n).hom ≫ U ⊴ₗ (d ⊴ₗ h) := by
      rw [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    change Φ.map (U ⊴ₗ (d ⊴ₗ h)) ≫ Φ.map (αₗ U d n').inv ≫ t.app (U ⊗ d) n' ≫
        Γ.map (αₗ U d n').hom =
      (Φ.map (αₗ U d n).inv ≫ t.app (U ⊗ d) n ≫ Γ.map (αₗ U d n).hom) ≫
        Γ.map (U ⊴ₗ (d ⊴ₗ h))
    rw [← Category.assoc, ← Φ.map_comp, h1, Φ.map_comp, Category.assoc,
      t.naturality_right_assoc, ← Γ.map_comp, h2, Γ.map_comp, Category.assoc, Category.assoc]

section Average

variable (t : ActionFamily 𝒞 Φ Γ)

/-- The morphism `Φ ((Z' ⊗ Z) ⊙ₗ n) ⟶ Γ n` attached to an object `Z` with a right dual `Z'`:
apply the component of the family at `Z'` to `Z ⊙ₗ n`, and evaluate. -/
def conj (Z Z' : 𝒞) [ExactPairing Z Z'] (n : N) : Φ.obj ((Z' ⊗ Z) ⊙ₗ n) ⟶ Γ.obj n :=
  Φ.map (αₗ Z' Z n).hom ≫ t.app Z' (Z ⊙ₗ n) ≫
    Γ.map ((αₗ Z' Z n).inv ≫ ε_ Z Z' ⊵ₗ n ≫ (λₗ n).hom)

/-- The morphisms `conj` are dinatural in `Z`. -/
theorem conj_dinatural (Z Z' W W' : 𝒞) [ExactPairing Z Z'] [ExactPairing W W'] (f : Z ⟶ W)
    (n : N) :
    Φ.map ((rightMate Z Z' W W' f ▷ Z) ⊵ₗ n) ≫ t.conj Z Z' n =
      Φ.map ((W' ◁ f) ⊵ₗ n) ≫ t.conj W W' n := by
  have hL : (rightMate Z Z' W W' f ▷ Z) ⊵ₗ n ≫ (αₗ Z' Z n).hom =
      (αₗ W' Z n).hom ≫ rightMate Z Z' W W' f ⊵ₗ (Z ⊙ₗ n) := by
    rw [MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hL' : rightMate Z Z' W W' f ⊵ₗ (Z ⊙ₗ n) ≫ (αₗ Z' Z n).inv =
      (αₗ W' Z n).inv ≫ (rightMate Z Z' W W' f ▷ Z) ⊵ₗ n := by
    rw [MonoidalLeftAction.whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  have hR : (W' ◁ f) ⊵ₗ n ≫ (αₗ W' W n).hom = (αₗ W' Z n).hom ≫ W' ⊴ₗ (f ⊵ₗ n) := by
    rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hR' : W' ⊴ₗ (f ⊵ₗ n) ≫ (αₗ W' W n).inv = (αₗ W' Z n).inv ≫ (W' ◁ f) ⊵ₗ n := by
    rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  have hε : (rightMate Z Z' W W' f ▷ Z) ⊵ₗ n ≫ ε_ Z Z' ⊵ₗ n =
      (W' ◁ f) ⊵ₗ n ≫ ε_ W W' ⊵ₗ n := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
      rightMate_evaluation]
  calc Φ.map ((rightMate Z Z' W W' f ▷ Z) ⊵ₗ n) ≫ t.conj Z Z' n
      = Φ.map (αₗ W' Z n).hom ≫ t.app W' (Z ⊙ₗ n) ≫
          Γ.map ((αₗ W' Z n).inv ≫ (rightMate Z Z' W W' f ▷ Z) ⊵ₗ n ≫ ε_ Z Z' ⊵ₗ n ≫
            (λₗ n).hom) := by
        rw [conj, ← Category.assoc, ← Φ.map_comp, hL, Φ.map_comp, Category.assoc,
          t.naturality_left_assoc, ← Γ.map_comp, ← Category.assoc (_ ⊵ₗ _), hL',
          Category.assoc]
    _ = Φ.map (αₗ W' Z n).hom ≫ t.app W' (Z ⊙ₗ n) ≫
          Γ.map ((αₗ W' Z n).inv ≫ (W' ◁ f) ⊵ₗ n ≫ ε_ W W' ⊵ₗ n ≫ (λₗ n).hom) := by
        rw [← Category.assoc (_ ⊵ₗ n) (ε_ Z Z' ⊵ₗ n), hε, Category.assoc]
    _ = _ := by
        symm
        rw [conj, ← Category.assoc, ← Φ.map_comp, hR, Φ.map_comp, Category.assoc,
          t.naturality_right_assoc, ← Γ.map_comp, ← Category.assoc (_ ⊴ₗ _), hR',
          Category.assoc]

/-- The morphisms `conj` are natural in `n`. -/
theorem conj_naturality (Z Z' : 𝒞) [ExactPairing Z Z'] {n n' : N} (h : n ⟶ n') :
    Φ.map ((Z' ⊗ Z) ⊴ₗ h) ≫ t.conj Z Z' n' = t.conj Z Z' n ≫ Γ.map h := by
  have h1 : (Z' ⊗ Z) ⊴ₗ h ≫ (αₗ Z' Z n').hom = (αₗ Z' Z n).hom ≫ Z' ⊴ₗ (Z ⊴ₗ h) := by
    rw [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have h2 : Z' ⊴ₗ (Z ⊴ₗ h) ≫ (αₗ Z' Z n').inv ≫ ε_ Z Z' ⊵ₗ n' ≫ (λₗ n').hom =
      ((αₗ Z' Z n).inv ≫ ε_ Z Z' ⊵ₗ n ≫ (λₗ n).hom) ≫ h := by
    have h3 : Z' ⊴ₗ (Z ⊴ₗ h) ≫ (αₗ Z' Z n').inv = (αₗ Z' Z n).inv ≫ (Z' ⊗ Z) ⊴ₗ h := by
      rw [MonoidalLeftAction.tensor_actionHomRight, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, h3, Category.assoc, Category.assoc, Category.assoc,
      MonoidalLeftAction.actionUnitIso_hom_naturality,
      MonoidalLeftAction.action_exchange_assoc]
  rw [conj, conj, ← Category.assoc, ← Φ.map_comp, h1, Φ.map_comp, Category.assoc,
    t.naturality_right_assoc, ← Γ.map_comp, h2, Γ.map_comp, Category.assoc, Category.assoc]

/-- The morphism `conj` of `Z` at `U ⊙ₗ n` is the morphism `conj` of `Z ⊗ U` for the shifted
family, after inserting a coevaluation of `U`. -/
theorem conj_shift (U U' Z Z' : 𝒞) [ExactPairing U U'] [ExactPairing Z Z'] (n : N) :
    Φ.map (αₗ (Z' ⊗ Z) U n).hom ≫ t.conj Z Z' (U ⊙ₗ n) =
      Φ.map (coendPushRight U U' Z' Z ⊵ₗ n ≫ (αₗ U ((U' ⊗ Z') ⊗ (Z ⊗ U)) n).hom) ≫
        (t.shift U).conj (Z ⊗ U) (U' ⊗ Z') n := by
  have hA : (αₗ (Z' ⊗ Z) U n).hom ≫ (αₗ Z' Z (U ⊙ₗ n)).hom =
      ((α_ Z' Z U).hom ⊵ₗ n ≫ (αₗ Z' (Z ⊗ U) n).hom) ≫ Z' ⊴ₗ (αₗ Z U n).hom := by
    rw [Category.assoc, MonoidalLeftAction.associator_actionHom]
  have hB := coendPushRight_actionHomLeft U U' Z' Z n
  have hC := coendInsert_actionHomLeft_evaluation U U' Z Z' n
  calc Φ.map (αₗ (Z' ⊗ Z) U n).hom ≫ t.conj Z Z' (U ⊙ₗ n)
      = Φ.map ((α_ Z' Z U).hom ⊵ₗ n ≫ (αₗ Z' (Z ⊗ U) n).hom) ≫ t.app Z' ((Z ⊗ U) ⊙ₗ n) ≫
          Γ.map (Z' ⊴ₗ (αₗ Z U n).hom ≫ (αₗ Z' Z (U ⊙ₗ n)).inv ≫ ε_ Z Z' ⊵ₗ (U ⊙ₗ n) ≫
            (λₗ (U ⊙ₗ n)).hom) := by
        rw [conj, ← Category.assoc, ← Φ.map_comp, hA, Φ.map_comp, Category.assoc,
          t.naturality_right_assoc, ← Γ.map_comp]
    _ = Φ.map ((α_ Z' Z U).hom ⊵ₗ n ≫ (αₗ Z' (Z ⊗ U) n).hom) ≫ t.app Z' ((Z ⊗ U) ⊙ₗ n) ≫
          Γ.map (coendInsert U U' Z' ⊵ₗ ((Z ⊗ U) ⊙ₗ n) ≫
            (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).hom ≫
              U ⊴ₗ ((αₗ (U' ⊗ Z') (Z ⊗ U) n).inv ≫ ε_ (Z ⊗ U) (U' ⊗ Z') ⊵ₗ n ≫
                (λₗ n).hom)) := by
        rw [hC]
    _ = _ := by
        symm
        change Φ.map (coendPushRight U U' Z' Z ⊵ₗ n ≫ (αₗ U ((U' ⊗ Z') ⊗ (Z ⊗ U)) n).hom) ≫
          Φ.map (U ⊴ₗ (αₗ (U' ⊗ Z') (Z ⊗ U) n).hom) ≫
            (Φ.map (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).inv ≫
              t.app (U ⊗ (U' ⊗ Z')) ((Z ⊗ U) ⊙ₗ n) ≫
                Γ.map (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).hom) ≫
              Γ.map (U ⊴ₗ ((αₗ (U' ⊗ Z') (Z ⊗ U) n).inv ≫ ε_ (Z ⊗ U) (U' ⊗ Z') ⊵ₗ n ≫
                (λₗ n).hom)) = _
        have hΦ : Φ.map (coendPushRight U U' Z' Z ⊵ₗ n ≫ (αₗ U ((U' ⊗ Z') ⊗ (Z ⊗ U)) n).hom) ≫
            Φ.map (U ⊴ₗ (αₗ (U' ⊗ Z') (Z ⊗ U) n).hom) ≫
              Φ.map (αₗ U (U' ⊗ Z') ((Z ⊗ U) ⊙ₗ n)).inv =
            Φ.map ((α_ Z' Z U).hom ⊵ₗ n ≫ (αₗ Z' (Z ⊗ U) n).hom) ≫
              Φ.map (coendInsert U U' Z' ⊵ₗ ((Z ⊗ U) ⊙ₗ n)) := by
          rw [← Φ.map_comp, ← Φ.map_comp, ← Φ.map_comp]
          congr 1
          simpa only [Category.assoc] using hB
        simp only [Category.assoc]
        rw [reassoc_of% hΦ, t.naturality_left_assoc, ← Γ.map_comp, ← Γ.map_comp]

variable (D : AveragingDatum 𝒞)

/-- The morphism `Φ (A ⊙ₗ n) ⟶ Γ n` out of the coend `A`, given on the part `gen' ⊗ gen`. -/
def theta (n : N) : Φ.obj (D.pt ⊙ₗ n) ⟶ Γ.obj n :=
  Φ.map (D.π ⊵ₗ n) ≫ t.conj D.gen D.gen' n

/-- On the part `Z' ⊗ Z` of the coend, the morphism `theta` is the morphism `conj`, provided
the coend is universal after the functor `X ↦ Φ (X ⊙ₗ n)`. -/
theorem ι_theta {n : N} (hΦ : D.IsUniversalFor (MonoidalLeftAction.actionRight 𝒞 n ⋙ Φ))
    (Z Z' : 𝒞) [ExactPairing Z Z'] :
    Φ.map (D.ι Z Z' ⊵ₗ n) ≫ t.theta D n = t.conj Z Z' n :=
  hΦ (Γ.obj n) (fun W W' _ => t.conj W W' n)
    (fun Z₁ Z₁' W W' _ _ f => t.conj_dinatural Z₁ Z₁' W W' f n) Z Z'

/-- The morphisms `theta` are natural in `n`. -/
theorem theta_naturality {n n' : N} (h : n ⟶ n') :
    Φ.map (D.pt ⊴ₗ h) ≫ t.theta D n' = t.theta D n ≫ Γ.map h := by
  rw [theta, theta, ← Category.assoc, ← Φ.map_comp, MonoidalLeftAction.action_exchange,
    Φ.map_comp, Category.assoc, t.conj_naturality, Category.assoc]

/-- The average of a family: insert the coend by the central section, and apply `theta`. -/
def avg (n : N) : Φ.obj n ⟶ Γ.obj n :=
  Φ.map ((λₗ n).inv ≫ D.s ⊵ₗ n) ≫ t.theta D n

/-- The average of a family is natural in `n`. -/
theorem avg_naturality {n n' : N} (h : n ⟶ n') :
    Φ.map h ≫ t.avg D n' = t.avg D n ≫ Γ.map h := by
  have h1 : h ≫ (λₗ n').inv ≫ D.s ⊵ₗ n' = ((λₗ n).inv ≫ D.s ⊵ₗ n) ≫ D.pt ⊴ₗ h := by
    rw [Category.assoc, ← MonoidalLeftAction.action_exchange,
      ← MonoidalLeftAction.actionUnitIso_inv_naturality_assoc]
  rw [avg, avg, ← Category.assoc, ← Φ.map_comp, h1, Φ.map_comp, Category.assoc,
    t.theta_naturality, Category.assoc]

/-- Averaging commutes with composition with a natural transformation of the target. -/
theorem avg_postcomp {Γ' : N ⥤ L} (b : Γ ⟶ Γ') (n : N) :
    (t.postcomp b).avg D n = t.avg D n ≫ b.app n := by
  simp only [avg, theta, conj, postcomp_app, Category.assoc, NatTrans.naturality]

/-- Averaging commutes with composition with a natural transformation of the source. -/
theorem avg_precomp {Φ' : N ⥤ L} (a : Φ' ⟶ Φ) (n : N) :
    (t.precomp a).avg D n = a.app n ≫ t.avg D n := by
  simp only [avg, theta, conj, precomp_app, Category.assoc, NatTrans.naturality_assoc]

/-- The average of the family of a natural transformation is that transformation. -/
theorem avg_ofNatTrans (φ : Φ ⟶ Γ) (n : N) :
    (ofNatTrans (𝒞 := 𝒞) φ).avg D n = φ.app n := by
  have h1 : D.π ≫ ε_ D.gen D.gen' = D.ε := by
    rw [← D.ι_ε D.gen D.gen', D.π_ι_assoc]
  have h2 : (λₗ n).inv ≫ D.s ⊵ₗ n ≫ D.π ⊵ₗ n ≫ (αₗ D.gen' D.gen n).hom ≫
      (αₗ D.gen' D.gen n).inv ≫ ε_ D.gen D.gen' ⊵ₗ n ≫ (λₗ n).hom = 𝟙 n := by
    rw [Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, Category.assoc, h1, D.s_ε,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.inv_hom_id]
  simp only [avg, theta, conj, ofNatTrans_app]
  rw [← φ.naturality, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc]
  simp only [Category.assoc]
  rw [h2, Φ.map_id, Category.id_comp]

/-- The average of the family shifted by `U` is the average of the family at `U ⊙ₗ n`: the
section of the counit is central. -/
theorem avg_shift (U U' : 𝒞) [ExactPairing U U'] (n : N)
    (hΦ : D.IsUniversalFor (MonoidalLeftAction.actionRight 𝒞 (U ⊙ₗ n) ⋙ Φ))
    (hΦU : D.IsUniversalFor
      (MonoidalLeftAction.actionRight 𝒞 n ⋙ MonoidalLeftAction.actionLeft N U ⋙ Φ)) :
    (t.shift U).avg D n = t.avg D (U ⊙ₗ n) := by
  have key : Φ.map (αₗ D.pt U n).hom ≫ t.theta D (U ⊙ₗ n) =
      Φ.map ((D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom) ≫ (t.shift U).theta D n := by
    apply D.map_hom_ext (tensorRight U ⋙ MonoidalLeftAction.actionRight 𝒞 n ⋙ Φ)
    change Φ.map ((D.ι D.gen D.gen' ▷ U) ⊵ₗ n) ≫ Φ.map (αₗ D.pt U n).hom ≫
        t.theta D (U ⊙ₗ n) =
      Φ.map ((D.ι D.gen D.gen' ▷ U) ⊵ₗ n) ≫
        Φ.map ((D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom) ≫ (t.shift U).theta D n
    have h1 : (D.ι D.gen D.gen' ▷ U) ⊵ₗ n ≫ (αₗ D.pt U n).hom =
        (αₗ (D.gen' ⊗ D.gen) U n).hom ≫ D.ι D.gen D.gen' ⊵ₗ (U ⊙ₗ n) := by
      rw [MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    have h2 : (D.ι D.gen D.gen' ▷ U) ⊵ₗ n ≫ (D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom =
        (coendPushRight U U' D.gen' D.gen ⊵ₗ n ≫
          (αₗ U ((U' ⊗ D.gen') ⊗ (D.gen ⊗ U)) n).hom) ≫
            U ⊴ₗ (D.ι (D.gen ⊗ U) (U' ⊗ D.gen') ⊵ₗ n) := by
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, D.ι_β U U' D.gen D.gen',
        MonoidalLeftAction.comp_actionHomLeft_assoc,
        MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h3 : Φ.map (U ⊴ₗ (D.ι (D.gen ⊗ U) (U' ⊗ D.gen') ⊵ₗ n)) ≫ (t.shift U).theta D n =
        (t.shift U).conj (D.gen ⊗ U) (U' ⊗ D.gen') n :=
      (t.shift U).ι_theta D hΦU (D.gen ⊗ U) (U' ⊗ D.gen')
    have h2' : Φ.map ((D.ι D.gen D.gen' ▷ U) ⊵ₗ n) ≫
        Φ.map ((D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom) =
        Φ.map (coendPushRight U U' D.gen' D.gen ⊵ₗ n ≫
          (αₗ U ((U' ⊗ D.gen') ⊗ (D.gen ⊗ U)) n).hom) ≫
            Φ.map (U ⊴ₗ (D.ι (D.gen ⊗ U) (U' ⊗ D.gen') ⊵ₗ n)) := by
      rw [← Φ.map_comp, ← Φ.map_comp, h2]
    have e1 : Φ.map ((D.ι D.gen D.gen' ▷ U) ⊵ₗ n) ≫ Φ.map (αₗ D.pt U n).hom ≫
        t.theta D (U ⊙ₗ n) =
        Φ.map (αₗ (D.gen' ⊗ D.gen) U n).hom ≫ t.conj D.gen D.gen' (U ⊙ₗ n) := by
      rw [← Φ.map_comp_assoc, h1, Φ.map_comp_assoc, t.ι_theta D hΦ]
    have e3 : Φ.map ((D.ι D.gen D.gen' ▷ U) ⊵ₗ n) ≫
        Φ.map ((D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom) ≫ (t.shift U).theta D n =
        Φ.map (coendPushRight U U' D.gen' D.gen ⊵ₗ n ≫
          (αₗ U ((U' ⊗ D.gen') ⊗ (D.gen ⊗ U)) n).hom) ≫
            (t.shift U).conj (D.gen ⊗ U) (U' ⊗ D.gen') n :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun x => x ≫ (t.shift U).theta D n) h2').trans
          ((Category.assoc _ _ _).trans
            (congrArg (fun x => Φ.map (coendPushRight U U' D.gen' D.gen ⊵ₗ n ≫
              (αₗ U ((U' ⊗ D.gen') ⊗ (D.gen ⊗ U)) n).hom) ≫ x) h3)))
    exact e1.trans ((t.conj_shift U U' D.gen D.gen' n).trans e3.symm)
  have h4 : (λₗ (U ⊙ₗ n)).inv ≫ D.s ⊵ₗ (U ⊙ₗ n) =
      ((λ_ U).inv ≫ D.s ▷ U) ⊵ₗ n ≫ (αₗ D.pt U n).hom := by
    have hu : (λ_ U).inv ⊵ₗ n ≫ (αₗ (𝟙_ 𝒞) U n).hom = (λₗ (U ⊙ₗ n)).inv := by
      rw [← cancel_epi ((λ_ U).hom ⊵ₗ n), MonoidalLeftAction.hom_inv_actionHomLeft_assoc,
        MonoidalLeftAction.leftUnitor_actionHom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% hu]
  have h5 : ((ρ_ U).inv ≫ U ◁ D.s) ⊵ₗ n ≫ (αₗ U D.pt n).hom =
      U ⊴ₗ ((λₗ n).inv ≫ D.s ⊵ₗ n) := by
    have hu : (ρ_ U).inv ⊵ₗ n ≫ (αₗ U (𝟙_ 𝒞) n).hom = U ⊴ₗ (λₗ n).inv := by
      rw [← cancel_epi ((ρ_ U).hom ⊵ₗ n), MonoidalLeftAction.hom_inv_actionHomLeft_assoc,
        MonoidalLeftAction.rightUnitor_actionHom, Category.assoc,
        ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.whiskerLeft_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% hu, MonoidalLeftAction.actionHomRight_comp]
  have h6 : ((λ_ U).inv ≫ D.s ▷ U) ≫ (D.β.β U).hom = (ρ_ U).inv ≫ U ◁ D.s := by
    rw [Category.assoc, D.s_β, Iso.inv_hom_id_assoc]
  have e1 : t.avg D (U ⊙ₗ n) = Φ.map (((λ_ U).inv ≫ D.s ▷ U) ⊵ₗ n) ≫
      Φ.map ((D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom) ≫ (t.shift U).theta D n := by
    rw [avg, h4, Φ.map_comp_assoc]
    exact congrArg (fun x => Φ.map (((λ_ U).inv ≫ D.s ▷ U) ⊵ₗ n) ≫ x) key
  have e2 : Φ.map (((λ_ U).inv ≫ D.s ▷ U) ⊵ₗ n) ≫
      Φ.map ((D.β.β U).hom ⊵ₗ n ≫ (αₗ U D.pt n).hom) =
      Φ.map (U ⊴ₗ ((λₗ n).inv ≫ D.s ⊵ₗ n)) := by
    rw [← Φ.map_comp, ← MonoidalLeftAction.comp_actionHomLeft_assoc, h6, h5]
  exact (e1.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (fun x => x ≫ (t.shift U).theta D n) e2))).symm

end Average

end ActionFamily

namespace BalancedFunctor

variable {k : Type w} [Field k] {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction 𝒞 M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction 𝒞 N]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The balancing at `(m, U)` as a natural isomorphism of functors of the second variable. -/
def balancingNatIso (F : BalancedFunctor k 𝒞 M N L) (m : M) (U : 𝒞) :
    F.functor.obj (m ⊙ᵣ U) ≅ MonoidalLeftAction.actionLeft N U ⋙ F.functor.obj m :=
  NatIso.ofComponents (fun n => F.balancing m U n)
    (fun h => F.balancing_naturality_right m U h)

variable {F G H : BalancedFunctor k 𝒞 M N L}

/-- The family attached to a natural transformation `ψ` of the underlying functors of two
balanced functors and an object `m`: move the acting object to the first variable, apply `ψ`,
and move it back. -/
def transport (ψ : F.functor ⟶ G.functor) (m : M) :
    ActionFamily 𝒞 (F.functor.obj m) (G.functor.obj m) where
  app c n := (F.balancing m c n).inv ≫ (ψ.app (m ⊙ᵣ c)).app n ≫ (G.balancing m c n).hom
  naturality_left {c c'} g n := by
    have h1 : (F.functor.obj m).map (g ⊵ₗ n) ≫ (F.balancing m c' n).inv =
        (F.balancing m c n).inv ≫ (F.functor.map (m ⊴ᵣ g)).app n := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (F.balancing_naturality_middle m g n).symm
    have h2 : (F.functor.map (m ⊴ᵣ g)).app n ≫ (ψ.app (m ⊙ᵣ c')).app n =
        (ψ.app (m ⊙ᵣ c)).app n ≫ (G.functor.map (m ⊴ᵣ g)).app n := by
      rw [← NatTrans.comp_app, ψ.naturality, NatTrans.comp_app]
    rw [reassoc_of% h1, reassoc_of% h2, G.balancing_naturality_middle]
    simp only [Category.assoc]
  naturality_right c {n n'} h := by
    have h1 : (F.functor.obj m).map (c ⊴ₗ h) ≫ (F.balancing m c n').inv =
        (F.balancing m c n).inv ≫ (F.functor.obj (m ⊙ᵣ c)).map h := by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (F.balancing_naturality_right m c h).symm
    rw [reassoc_of% h1, NatTrans.naturality_assoc, G.balancing_naturality_right]
    simp only [Category.assoc]

/-- The family `transport ψ m` at `c` and `n`: the inverse of the balancing of `F`, then `ψ` at `m
⊙ᵣ c`, then the balancing of `G`. -/
theorem transport_app (ψ : F.functor ⟶ G.functor) (m : M) (c : 𝒞) (n : N) :
    (transport ψ m).app c n =
      (F.balancing m c n).inv ≫ (ψ.app (m ⊙ᵣ c)).app n ≫ (G.balancing m c n).hom := rfl

/-- The families of `ψ` at `m` and `m'` are intertwined by a morphism `m ⟶ m'`. -/
theorem transport_naturality (ψ : F.functor ⟶ G.functor) {m m' : M} (f : m ⟶ m') :
    (transport ψ m').precomp (F.functor.map f) = (transport ψ m).postcomp (G.functor.map f) := by
  ext c n
  have h1 : (F.functor.map f).app (c ⊙ₗ n) ≫ (F.balancing m' c n).inv =
      (F.balancing m c n).inv ≫ (F.functor.map (f ⊵ᵣ c)).app n := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (F.balancing_naturality_left f c n).symm
  have h2 : (F.functor.map (f ⊵ᵣ c)).app n ≫ (ψ.app (m' ⊙ᵣ c)).app n =
      (ψ.app (m ⊙ᵣ c)).app n ≫ (G.functor.map (f ⊵ᵣ c)).app n := by
    rw [← NatTrans.comp_app, ψ.naturality, NatTrans.comp_app]
  simp only [ActionFamily.precomp_app, ActionFamily.postcomp_app, transport_app, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, G.balancing_naturality_left]

/-- The family of a composite with a balanced transformation. -/
theorem transport_comp (ψ : F.functor ⟶ G.functor) (θ : G ⟶ H) (m : M) :
    transport (ψ ≫ θ.natTrans) m = (transport ψ m).postcomp (θ.natTrans.app m) := by
  ext c n
  simp only [ActionFamily.postcomp_app, transport_app, Category.assoc, NatTrans.comp_app]
  rw [θ.comm]

/-- The family of a balanced transformation is the family of its components. -/
theorem transport_natTrans (φ : F ⟶ G) (m : M) :
    transport φ.natTrans m = ActionFamily.ofNatTrans (φ.natTrans.app m) := by
  ext c n
  simp only [ActionFamily.ofNatTrans_app, transport_app]
  rw [← φ.comm, Iso.inv_hom_id_assoc]

/-- The family of `ψ` at `m ⊙ᵣ U` is the family at `m` shifted by `U`, up to the balancings
at `(m, U)`. -/
theorem transport_rightAction (ψ : F.functor ⟶ G.functor) (m : M) (U : 𝒞) :
    transport ψ (m ⊙ᵣ U) =
      (((transport ψ m).shift U).precomp (F.balancingNatIso m U).hom).postcomp
        (G.balancingNatIso m U).inv := by
  ext c n
  have hF : (F.balancing (m ⊙ᵣ U) c n).inv = (F.balancing m U (c ⊙ₗ n)).hom ≫
      (F.functor.obj m).map (αₗ U c n).inv ≫ (F.balancing m (U ⊗ c) n).inv ≫
        (F.functor.map (αᵣ m U c).hom).app n := by
    rw [← cancel_mono ((F.balancing (m ⊙ᵣ U) c n).hom ≫ (F.balancing m U (c ⊙ₗ n)).hom)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [F.pentagon, Iso.inv_hom_id_assoc, ← (F.functor.obj m).map_comp, Iso.inv_hom_id,
      (F.functor.obj m).map_id, Category.comp_id]
  have hG : (G.balancing (m ⊙ᵣ U) c n).hom = (G.functor.map (αᵣ m U c).inv).app n ≫
      (G.balancing m (U ⊗ c) n).hom ≫ (G.functor.obj m).map (αₗ U c n).hom ≫
        (G.balancing m U (c ⊙ₗ n)).inv := by
    rw [← cancel_mono (G.balancing m U (c ⊙ₗ n)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact G.balancing_comp_balancing m U c n
  have hψ : (F.functor.map (αᵣ m U c).hom).app n ≫ (ψ.app ((m ⊙ᵣ U) ⊙ᵣ c)).app n ≫
      (G.functor.map (αᵣ m U c).inv).app n = (ψ.app (m ⊙ᵣ (U ⊗ c))).app n := by
    rw [← NatTrans.comp_app_assoc, ψ.naturality, NatTrans.comp_app_assoc, ← NatTrans.comp_app,
      ← G.functor.map_comp, Iso.hom_inv_id, G.functor.map_id, NatTrans.id_app, Category.comp_id]
  change (F.balancing (m ⊙ᵣ U) c n).inv ≫ (ψ.app ((m ⊙ᵣ U) ⊙ᵣ c)).app n ≫
      (G.balancing (m ⊙ᵣ U) c n).hom =
    ((F.balancing m U (c ⊙ₗ n)).hom ≫ ((F.functor.obj m).map (αₗ U c n).inv ≫
      ((F.balancing m (U ⊗ c) n).inv ≫ (ψ.app (m ⊙ᵣ (U ⊗ c))).app n ≫
        (G.balancing m (U ⊗ c) n).hom) ≫ (G.functor.obj m).map (αₗ U c n).hom)) ≫
      (G.balancing m U (c ⊙ₗ n)).inv
  rw [hF, hG]
  simp only [Category.assoc]
  rw [reassoc_of% hψ]

variable (D : AveragingDatum 𝒞)

/-- The average of a natural transformation of the underlying functors of two balanced
functors: at `(m, n)`, the average of the family "move the acting object to the first variable,
apply the transformation, move it back". -/
def averageNatTrans (ψ : F.functor ⟶ G.functor) : F.functor ⟶ G.functor where
  app m :=
    { app := fun n => (transport ψ m).avg D n
      naturality := fun _ _ h => (transport ψ m).avg_naturality D h }
  naturality m m' f := by
    ext n
    change (F.functor.map f).app n ≫ (transport ψ m').avg D n =
      (transport ψ m).avg D n ≫ (G.functor.map f).app n
    rw [← ActionFamily.avg_precomp, transport_naturality, ActionFamily.avg_postcomp]

/-- The component at `(m, n)` of the average of `ψ` is the average of the family `transport ψ m`
at `n`. -/
theorem averageNatTrans_app_app (ψ : F.functor ⟶ G.functor) (m : M) (n : N) :
    ((averageNatTrans D ψ).app m).app n = (transport ψ m).avg D n := rfl

/-- Averaging commutes with composition with a balanced transformation. -/
theorem averageNatTrans_comp (ψ : F.functor ⟶ G.functor) (θ : G ⟶ H) :
    averageNatTrans D (ψ ≫ θ.natTrans) = averageNatTrans D ψ ≫ θ.natTrans := by
  ext m n
  rw [NatTrans.comp_app, NatTrans.comp_app, averageNatTrans_app_app, averageNatTrans_app_app,
    transport_comp, ActionFamily.avg_postcomp]

/-- The average of a balanced transformation is that transformation. -/
theorem averageNatTrans_natTrans (φ : F ⟶ G) : averageNatTrans D φ.natTrans = φ.natTrans := by
  ext m n
  rw [averageNatTrans_app_app, transport_natTrans, ActionFamily.avg_ofNatTrans]

/-- The average of a natural transformation commutes with the balancings at an object with a
right dual, provided the coend of the averaging datum is universal after the functors
`X ↦ F (m, X ⊙ₗ n)`. -/
theorem averageNatTrans_comm (ψ : F.functor ⟶ G.functor)
    (hF : ∀ (m : M) (n : N),
      D.IsUniversalFor (MonoidalLeftAction.actionRight 𝒞 n ⋙ F.functor.obj m))
    (m : M) (U U' : 𝒞) [ExactPairing U U'] (n : N) :
    (F.balancing m U n).hom ≫ ((averageNatTrans D ψ).app m).app (U ⊙ₗ n) =
      ((averageNatTrans D ψ).app (m ⊙ᵣ U)).app n ≫ (G.balancing m U n).hom := by
  have hU : D.IsUniversalFor (MonoidalLeftAction.actionRight 𝒞 n ⋙
      MonoidalLeftAction.actionLeft N U ⋙ F.functor.obj m) :=
    (hF (m ⊙ᵣ U) n).of_iso
      (Functor.isoWhiskerLeft (MonoidalLeftAction.actionRight 𝒞 n) (F.balancingNatIso m U))
  have e : (transport ψ (m ⊙ᵣ U)).avg D n = (F.balancing m U n).hom ≫
      (transport ψ m).avg D (U ⊙ₗ n) ≫ (G.balancing m U n).inv := by
    rw [transport_rightAction, ActionFamily.avg_postcomp, ActionFamily.avg_precomp,
      ActionFamily.avg_shift _ D U U' n (hF m (U ⊙ₗ n)) hU]
    exact Category.assoc _ _ _
  rw [averageNatTrans_app_app, averageNatTrans_app_app, e, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The average of a natural transformation of the underlying functors, as a balanced
transformation. -/
def averageHom (hdual : ∀ U : 𝒞, ∃ U' : 𝒞, Nonempty (ExactPairing U U'))
    (hF : ∀ (m : M) (n : N),
      D.IsUniversalFor (MonoidalLeftAction.actionRight 𝒞 n ⋙ F.functor.obj m))
    (ψ : F.functor ⟶ G.functor) : F ⟶ G where
  natTrans := averageNatTrans D ψ
  comm m U n := by
    obtain ⟨U', ⟨_⟩⟩ := hdual U
    exact averageNatTrans_comm D ψ hF m U U' n

end BalancedFunctor

/-- **Averaging a lift.** Let `𝒞` have right duals and an averaging datum whose coend is
universal after the functors `X ↦ F (m, X ⊙ₗ n)`. If a balanced transformation `φ : F ⟶ H`
factors through a balanced transformation `θ : G ⟶ H` by a natural transformation of the
underlying functors, then it factors through `θ` by a balanced transformation. -/
theorem AveragingDatum.exists_balanced_lift {k : Type w} [Field k] {𝒞 : Type u}
    [Category.{v} 𝒞] [MonoidalCategory 𝒞] {M : Type u} [Category.{v} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction 𝒞 M] {N : Type u} [Category.{v} N] [Preadditive N]
    [Linear k N] [MonoidalLeftAction 𝒞 N] {L : Type u} [Category.{v} L] [Preadditive L]
    [Linear k L] (D : AveragingDatum 𝒞)
    (hdual : ∀ U : 𝒞, ∃ U' : 𝒞, Nonempty (ExactPairing U U'))
    {F G H : BalancedFunctor k 𝒞 M N L}
    (hF : ∀ (m : M) (n : N),
      D.IsUniversalFor (MonoidalLeftAction.actionRight 𝒞 n ⋙ F.functor.obj m))
    (θ : G ⟶ H) (φ : F ⟶ H) (ψ₀ : F.functor ⟶ G.functor)
    (h : ψ₀ ≫ θ.natTrans = φ.natTrans) : ∃ ψ : F ⟶ G, ψ ≫ θ = φ := by
  refine ⟨BalancedFunctor.averageHom D hdual hF ψ₀, ?_⟩
  apply BalancedFunctor.Hom.ext
  change BalancedFunctor.averageNatTrans D ψ₀ ≫ θ.natTrans = φ.natTrans
  rw [← BalancedFunctor.averageNatTrans_comp, h, BalancedFunctor.averageNatTrans_natTrans]

end TensorCat
