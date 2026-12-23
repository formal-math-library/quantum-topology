/-
A module category over a monoidal category is a bimodule category with the
finite-dimensional vector spaces acting on the other side.
-/
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced
import Canon.TensorCat.Bimodule

/-!
# Bimodule categories over vector spaces

Let `M` be a `k`-linear category on which the monoidal category `FGModuleCat k` of
finite-dimensional vector spaces acts from the right, by a functor right exact and linear in
each variable, and on which a monoidal category `A` acts from the left by right exact linear
functors. The two actions commute: there is exactly one family of isomorphisms
`(a ⊙ₗ m) ⊙ᵣ V ≅ a ⊙ₗ (m ⊙ᵣ V)`, natural in the vector space `V`, that is the comparison by
the unit isomorphisms of the right action at the one-dimensional space
(`TensorCat.vectMiddleRight`), and it makes `M` a bimodule category
(`TensorCat.vectBimoduleCategoryRight`). Each law is an equation between families natural in
a vector space, so it is enough to check it at the one-dimensional space.

The same holds with the two sides exchanged (`TensorCat.vectMiddleLeft`,
`TensorCat.vectBimoduleCategoryLeft`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

section Right

variable {k : Type w} [Field k]
variable {A : Type (w + 1)} [Category.{w} A] [MonoidalCategory A]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
variable [MonoidalLeftAction A M] [MonoidalRightAction (FGModuleCat.{w} k) M]
variable (hl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A M).obj a))
variable (hr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))

/-- The functor `V ↦ (a ⊙ₗ m) ⊙ᵣ V` on finite-dimensional vector spaces. -/
abbrev actThenVect (a : A) (m : M) : FGModuleCat.{w} k ⥤ M :=
  (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M).flip.obj (a ⊙ₗ m)

/-- The functor `V ↦ a ⊙ₗ (m ⊙ᵣ V)` on finite-dimensional vector spaces. -/
abbrev vectThenAct (a : A) (m : M) : FGModuleCat.{w} k ⥤ M :=
  (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙
    (MonoidalLeftAction.curriedAction A M).obj a

include hl hr in
/-- There is a natural isomorphism `(a ⊙ₗ m) ⊙ᵣ V ≅ a ⊙ₗ (m ⊙ᵣ V)` in the vector space `V`
that is the comparison by the unit isomorphisms of the right action at the one-dimensional
space. -/
theorem exists_vectMiddleRight (a : A) (m : M) :
    ∃ β : actThenVect (k := k) a m ≅ vectThenAct a m,
      β.hom.app (𝟙_ (FGModuleCat.{w} k)) =
        (ρᵣ[FGModuleCat.{w} k] (a ⊙ₗ m)).hom ≫ a ⊴ₗ (ρᵣ[FGModuleCat.{w} k] m).inv := by
  have h1 : IsRightExactLinear k (actThenVect (k := k) a m) := hr.2 _
  have h2 : IsRightExactLinear k (vectThenAct (k := k) a m) := (hr.2 m).comp (hl a)
  obtain ⟨θ, hθ⟩ := FiniteModules.exists_natTrans_app_unit h1 h2
    ((ρᵣ[FGModuleCat.{w} k] (a ⊙ₗ m)).hom ≫ a ⊴ₗ (ρᵣ[FGModuleCat.{w} k] m).inv)
  obtain ⟨θ', hθ'⟩ := FiniteModules.exists_natTrans_app_unit h2 h1
    (a ⊴ₗ (ρᵣ[FGModuleCat.{w} k] m).hom ≫ (ρᵣ[FGModuleCat.{w} k] (a ⊙ₗ m)).inv)
  refine ⟨⟨θ, θ', ?_, ?_⟩, hθ⟩
  · obtain ⟨hadd, -, hcolim⟩ := h1
    apply FiniteModules.natTrans_ext_of_app_ring (R := k)
    have e : ((ρᵣ[FGModuleCat.{w} k] (a ⊙ₗ m)).hom ≫ a ⊴ₗ (ρᵣ[FGModuleCat.{w} k] m).inv) ≫
        a ⊴ₗ (ρᵣ[FGModuleCat.{w} k] m).hom ≫ (ρᵣ[FGModuleCat.{w} k] (a ⊙ₗ m)).inv =
          𝟙 ((a ⊙ₗ m) ⊙ᵣ 𝟙_ (FGModuleCat.{w} k)) := by
      rw [Category.assoc, MonoidalLeftAction.actionHomRight_inv_hom_assoc, Iso.hom_inv_id]
    exact (congrArg₂ (fun x y => x ≫ y) hθ hθ').trans e
  · obtain ⟨hadd, -, hcolim⟩ := h2
    apply FiniteModules.natTrans_ext_of_app_ring (R := k)
    have e : (a ⊴ₗ (ρᵣ[FGModuleCat.{w} k] m).hom ≫ (ρᵣ[FGModuleCat.{w} k] (a ⊙ₗ m)).inv) ≫
        (ρᵣ[FGModuleCat.{w} k] (a ⊙ₗ m)).hom ≫ a ⊴ₗ (ρᵣ[FGModuleCat.{w} k] m).inv =
          𝟙 (a ⊙ₗ (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k))) := by
      rw [Category.assoc, Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_hom_inv]
    exact (congrArg₂ (fun x y => x ≫ y) hθ' hθ).trans e

/-- The isomorphism `(a ⊙ₗ m) ⊙ᵣ V ≅ a ⊙ₗ (m ⊙ᵣ V)` between the two actions on a category on
which a monoidal category acts from the left and the finite-dimensional vector spaces from
the right: the only one, natural in `V`, that is the comparison by unit isomorphisms at the
one-dimensional space. -/
noncomputable def vectMiddleRight (a : A) (m : M) (V : FGModuleCat.{w} k) :
    (a ⊙ₗ m) ⊙ᵣ V ≅ a ⊙ₗ (m ⊙ᵣ V) :=
  (exists_vectMiddleRight hl hr a m).choose.app V

/-- At the one-dimensional space the isomorphism `(a ⊙ₗ m) ⊙ᵣ V ≅ a ⊙ₗ (m ⊙ᵣ V)` is the
comparison by the unit isomorphisms of the right action. -/
theorem vectMiddleRight_unit (a : A) (m : M) :
    (vectMiddleRight hl hr a m (𝟙_ (FGModuleCat.{w} k))).hom =
      (ρᵣ[FGModuleCat.{w} k] (a ⊙ₗ m)).hom ≫ a ⊴ₗ (ρᵣ[FGModuleCat.{w} k] m).inv :=
  (exists_vectMiddleRight hl hr a m).choose_spec

/-- The isomorphism `(a ⊙ₗ m) ⊙ᵣ V ≅ a ⊙ₗ (m ⊙ᵣ V)` is natural in the vector space. -/
@[reassoc]
theorem vectMiddleRight_naturality (a : A) (m : M) {V V' : FGModuleCat.{w} k} (g : V ⟶ V') :
    (a ⊙ₗ m) ⊴ᵣ g ≫ (vectMiddleRight hl hr a m V').hom =
      (vectMiddleRight hl hr a m V).hom ≫ a ⊴ₗ (m ⊴ᵣ g) :=
  (exists_vectMiddleRight hl hr a m).choose.hom.naturality g

/-- The isomorphism `(a ⊙ₗ m) ⊙ᵣ V ≅ a ⊙ₗ (m ⊙ᵣ V)` is natural in the acting object `a`. -/
@[reassoc]
theorem vectMiddleRight_naturality_left {a a' : A} (f : a ⟶ a') (m : M)
    (V : FGModuleCat.{w} k) :
    (f ⊵ₗ m) ⊵ᵣ V ≫ (vectMiddleRight hl hr a' m V).hom =
      (vectMiddleRight hl hr a m V).hom ≫ f ⊵ₗ (m ⊙ᵣ V) := by
  refine FiniteModules.eq_of_naturality_of_unit (G := actThenVect (k := k) a m)
    (G' := vectThenAct a' m) (hr.2 _)
    (a := fun V => (f ⊵ₗ m) ⊵ᵣ V ≫ (vectMiddleRight hl hr a' m V).hom)
    (b := fun V => (vectMiddleRight hl hr a m V).hom ≫ f ⊵ₗ (m ⊙ᵣ V))
    (fun {V V'} g => ?_) (fun {V V'} g => ?_) ?_ V
  · change (a ⊙ₗ m) ⊴ᵣ g ≫ (f ⊵ₗ m) ⊵ᵣ V' ≫ (vectMiddleRight hl hr a' m V').hom =
      ((f ⊵ₗ m) ⊵ᵣ V ≫ (vectMiddleRight hl hr a' m V).hom) ≫ a' ⊴ₗ (m ⊴ᵣ g)
    rw [MonoidalRightAction.action_exchange_assoc, vectMiddleRight_naturality, Category.assoc]
  · change (a ⊙ₗ m) ⊴ᵣ g ≫ (vectMiddleRight hl hr a m V').hom ≫ f ⊵ₗ (m ⊙ᵣ V') =
      ((vectMiddleRight hl hr a m V).hom ≫ f ⊵ₗ (m ⊙ᵣ V)) ≫ a' ⊴ₗ (m ⊴ᵣ g)
    rw [vectMiddleRight_naturality_assoc, MonoidalLeftAction.action_exchange, Category.assoc]
  · change (f ⊵ₗ m) ⊵ᵣ 𝟙_ (FGModuleCat.{w} k) ≫
        (vectMiddleRight hl hr a' m (𝟙_ (FGModuleCat.{w} k))).hom =
      (vectMiddleRight hl hr a m (𝟙_ (FGModuleCat.{w} k))).hom ≫
        f ⊵ₗ (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k))
    rw [vectMiddleRight_unit, vectMiddleRight_unit,
      ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc, Category.assoc,
      MonoidalLeftAction.action_exchange]

/-- The isomorphism `(a ⊙ₗ m) ⊙ᵣ V ≅ a ⊙ₗ (m ⊙ᵣ V)` is natural in the object `m`. -/
@[reassoc]
theorem vectMiddleRight_naturality_middle (a : A) {m m' : M} (f : m ⟶ m')
    (V : FGModuleCat.{w} k) :
    (a ⊴ₗ f) ⊵ᵣ V ≫ (vectMiddleRight hl hr a m' V).hom =
      (vectMiddleRight hl hr a m V).hom ≫ a ⊴ₗ (f ⊵ᵣ V) := by
  refine FiniteModules.eq_of_naturality_of_unit (G := actThenVect (k := k) a m)
    (G' := vectThenAct a m') (hr.2 _)
    (a := fun V => (a ⊴ₗ f) ⊵ᵣ V ≫ (vectMiddleRight hl hr a m' V).hom)
    (b := fun V => (vectMiddleRight hl hr a m V).hom ≫ a ⊴ₗ (f ⊵ᵣ V))
    (fun {V V'} g => ?_) (fun {V V'} g => ?_) ?_ V
  · change (a ⊙ₗ m) ⊴ᵣ g ≫ (a ⊴ₗ f) ⊵ᵣ V' ≫ (vectMiddleRight hl hr a m' V').hom =
      ((a ⊴ₗ f) ⊵ᵣ V ≫ (vectMiddleRight hl hr a m' V).hom) ≫ a ⊴ₗ (m' ⊴ᵣ g)
    rw [MonoidalRightAction.action_exchange_assoc, vectMiddleRight_naturality, Category.assoc]
  · change (a ⊙ₗ m) ⊴ᵣ g ≫ (vectMiddleRight hl hr a m V').hom ≫ a ⊴ₗ (f ⊵ᵣ V') =
      ((vectMiddleRight hl hr a m V).hom ≫ a ⊴ₗ (f ⊵ᵣ V)) ≫ a ⊴ₗ (m' ⊴ᵣ g)
    rw [vectMiddleRight_naturality_assoc, ← MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.action_exchange, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
  · change (a ⊴ₗ f) ⊵ᵣ 𝟙_ (FGModuleCat.{w} k) ≫
        (vectMiddleRight hl hr a m' (𝟙_ (FGModuleCat.{w} k))).hom =
      (vectMiddleRight hl hr a m (𝟙_ (FGModuleCat.{w} k))).hom ≫
        a ⊴ₗ (f ⊵ᵣ 𝟙_ (FGModuleCat.{w} k))
    rw [vectMiddleRight_unit, vectMiddleRight_unit,
      ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc, Category.assoc,
      ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.actionUnitIso_inv_naturality]

/-- The isomorphism `(a ⊙ₗ m) ⊙ᵣ V ≅ a ⊙ₗ (m ⊙ᵣ V)` is compatible with the associator of the
left action. -/
theorem vectMiddleRight_pentagon_left (c c' : A) (m : M) (V : FGModuleCat.{w} k) :
    (αₗ c c' m).hom ⊵ᵣ V ≫ (vectMiddleRight hl hr c (c' ⊙ₗ m) V).hom ≫
        c ⊴ₗ (vectMiddleRight hl hr c' m V).hom =
      (vectMiddleRight hl hr (c ⊗ c') m V).hom ≫ (αₗ c c' (m ⊙ᵣ V)).hom := by
  refine FiniteModules.eq_of_naturality_of_unit (G := actThenVect (k := k) (c ⊗ c') m)
    (G' := vectThenAct c' m ⋙ (MonoidalLeftAction.curriedAction A M).obj c) (hr.2 _)
    (a := fun V => (αₗ c c' m).hom ⊵ᵣ V ≫ (vectMiddleRight hl hr c (c' ⊙ₗ m) V).hom ≫
        c ⊴ₗ (vectMiddleRight hl hr c' m V).hom)
    (b := fun V => (vectMiddleRight hl hr (c ⊗ c') m V).hom ≫ (αₗ c c' (m ⊙ᵣ V)).hom)
    (fun {V V'} g => ?_) (fun {V V'} g => ?_) ?_ V
  · change ((c ⊗ c') ⊙ₗ m) ⊴ᵣ g ≫ (αₗ c c' m).hom ⊵ᵣ V' ≫
        (vectMiddleRight hl hr c (c' ⊙ₗ m) V').hom ≫
          c ⊴ₗ (vectMiddleRight hl hr c' m V').hom =
      ((αₗ c c' m).hom ⊵ᵣ V ≫ (vectMiddleRight hl hr c (c' ⊙ₗ m) V).hom ≫
        c ⊴ₗ (vectMiddleRight hl hr c' m V).hom) ≫ c ⊴ₗ (c' ⊴ₗ (m ⊴ᵣ g))
    rw [MonoidalRightAction.action_exchange_assoc, vectMiddleRight_naturality_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, vectMiddleRight_naturality,
      MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
  · change ((c ⊗ c') ⊙ₗ m) ⊴ᵣ g ≫ (vectMiddleRight hl hr (c ⊗ c') m V').hom ≫
        (αₗ c c' (m ⊙ᵣ V')).hom =
      ((vectMiddleRight hl hr (c ⊗ c') m V).hom ≫ (αₗ c c' (m ⊙ᵣ V)).hom) ≫
        c ⊴ₗ (c' ⊴ₗ (m ⊴ᵣ g))
    rw [vectMiddleRight_naturality_assoc, MonoidalLeftAction.tensor_actionHomRight,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  · change (αₗ c c' m).hom ⊵ᵣ 𝟙_ (FGModuleCat.{w} k) ≫
        (vectMiddleRight hl hr c (c' ⊙ₗ m) (𝟙_ (FGModuleCat.{w} k))).hom ≫
          c ⊴ₗ (vectMiddleRight hl hr c' m (𝟙_ (FGModuleCat.{w} k))).hom =
      (vectMiddleRight hl hr (c ⊗ c') m (𝟙_ (FGModuleCat.{w} k))).hom ≫
        (αₗ c c' (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k))).hom
    rw [vectMiddleRight_unit, vectMiddleRight_unit, vectMiddleRight_unit, Category.assoc,
      ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc,
      MonoidalLeftAction.actionHomRight_comp,
      MonoidalLeftAction.actionHomRight_inv_hom_assoc, Category.assoc,
      MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

/-- The value of the associator of a right action at the unit object, by the unit law. -/
theorem actionAssocIso_hom_unit {D : Type*} [Category D] [MonoidalCategory D]
    {N : Type*} [Category N] [MonoidalRightAction D N] (n : N) (d : D) :
    (αᵣ n d (𝟙_ D)).hom = n ⊴ᵣ (ρ_ d).hom ≫ (ρᵣ (n ⊙ᵣ d)).inv := by
  rw [MonoidalRightAction.actionHom_rightUnitor, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The isomorphism `(a ⊙ₗ m) ⊙ᵣ V ≅ a ⊙ₗ (m ⊙ᵣ V)` is compatible with the associator of the
right action. -/
theorem vectMiddleRight_pentagon_right (c : A) (m : M) (V W : FGModuleCat.{w} k) :
    (vectMiddleRight hl hr c m (V ⊗ W)).hom ≫ c ⊴ₗ (αᵣ m V W).hom =
      (αᵣ (c ⊙ₗ m) V W).hom ≫ (vectMiddleRight hl hr c m V).hom ⊵ᵣ W ≫
        (vectMiddleRight hl hr c (m ⊙ᵣ V) W).hom := by
  refine FiniteModules.eq_of_naturality_of_unit
    (G := tensorLeft V ⋙ actThenVect (k := k) c m) (G' := vectThenAct c (m ⊙ᵣ V))
    (((isRightExactBilinear_curriedTensor_of_rigid k (FGModuleCat.{w} k)
      fgModuleCat_nonempty_rigidCategory).1 V).comp (hr.2 _))
    (a := fun W => (vectMiddleRight hl hr c m (V ⊗ W)).hom ≫ c ⊴ₗ (αᵣ m V W).hom)
    (b := fun W => (αᵣ (c ⊙ₗ m) V W).hom ≫ (vectMiddleRight hl hr c m V).hom ⊵ᵣ W ≫
        (vectMiddleRight hl hr c (m ⊙ᵣ V) W).hom)
    (fun {W W'} g => ?_) (fun {W W'} g => ?_) ?_ W
  · change (c ⊙ₗ m) ⊴ᵣ (V ◁ g) ≫ (vectMiddleRight hl hr c m (V ⊗ W')).hom ≫
        c ⊴ₗ (αᵣ m V W').hom =
      ((vectMiddleRight hl hr c m (V ⊗ W)).hom ≫ c ⊴ₗ (αᵣ m V W).hom) ≫
        c ⊴ₗ ((m ⊙ᵣ V) ⊴ᵣ g)
    rw [vectMiddleRight_naturality_assoc, ← MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
  · change (c ⊙ₗ m) ⊴ᵣ (V ◁ g) ≫ (αᵣ (c ⊙ₗ m) V W').hom ≫
        (vectMiddleRight hl hr c m V).hom ⊵ᵣ W' ≫
          (vectMiddleRight hl hr c (m ⊙ᵣ V) W').hom =
      ((αᵣ (c ⊙ₗ m) V W).hom ≫ (vectMiddleRight hl hr c m V).hom ⊵ᵣ W ≫
        (vectMiddleRight hl hr c (m ⊙ᵣ V) W).hom) ≫ c ⊴ₗ ((m ⊙ᵣ V) ⊴ᵣ g)
    rw [MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, MonoidalRightAction.action_exchange_assoc,
      vectMiddleRight_naturality]
    simp only [Category.assoc]
  · change (vectMiddleRight hl hr c m (V ⊗ 𝟙_ (FGModuleCat.{w} k))).hom ≫
        c ⊴ₗ (αᵣ m V (𝟙_ (FGModuleCat.{w} k))).hom =
      (αᵣ (c ⊙ₗ m) V (𝟙_ (FGModuleCat.{w} k))).hom ≫
        (vectMiddleRight hl hr c m V).hom ⊵ᵣ 𝟙_ (FGModuleCat.{w} k) ≫
          (vectMiddleRight hl hr c (m ⊙ᵣ V) (𝟙_ (FGModuleCat.{w} k))).hom
    rw [actionAssocIso_hom_unit, actionAssocIso_hom_unit, vectMiddleRight_unit,
      MonoidalLeftAction.actionHomRight_comp, ← vectMiddleRight_naturality_assoc,
      Category.assoc, ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc,
      Iso.inv_hom_id_assoc]

/-- The isomorphism `(a ⊙ₗ m) ⊙ᵣ V ≅ a ⊙ₗ (m ⊙ᵣ V)` is compatible with the unit isomorphism
of the left action. -/
theorem vectMiddleRight_triangle_left (m : M) (V : FGModuleCat.{w} k) :
    (vectMiddleRight hl hr (𝟙_ A) m V).hom ≫ (λₗ (m ⊙ᵣ V)).hom = (λₗ[A] m).hom ⊵ᵣ V := by
  refine FiniteModules.eq_of_naturality_of_unit (G := actThenVect (k := k) (𝟙_ A) m)
    (G' := (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m) (hr.2 _)
    (a := fun V => (vectMiddleRight hl hr (𝟙_ A) m V).hom ≫ (λₗ (m ⊙ᵣ V)).hom)
    (b := fun V => (λₗ[A] m).hom ⊵ᵣ V) (fun {V V'} g => ?_) (fun {V V'} g => ?_) ?_ V
  · change (𝟙_ A ⊙ₗ m) ⊴ᵣ g ≫ (vectMiddleRight hl hr (𝟙_ A) m V').hom ≫
        (λₗ (m ⊙ᵣ V')).hom =
      ((vectMiddleRight hl hr (𝟙_ A) m V).hom ≫ (λₗ (m ⊙ᵣ V)).hom) ≫ m ⊴ᵣ g
    rw [vectMiddleRight_naturality_assoc, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
      Category.assoc]
  · exact MonoidalRightAction.action_exchange _ _
  · change (vectMiddleRight hl hr (𝟙_ A) m (𝟙_ (FGModuleCat.{w} k))).hom ≫
        (λₗ (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} k))).hom = (λₗ[A] m).hom ⊵ᵣ 𝟙_ (FGModuleCat.{w} k)
    rw [vectMiddleRight_unit, Category.assoc,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality,
      MonoidalRightAction.unit_actionHomRight]

/-- The isomorphism `(a ⊙ₗ m) ⊙ᵣ V ≅ a ⊙ₗ (m ⊙ᵣ V)` is compatible with the unit isomorphism
of the right action. -/
theorem vectMiddleRight_triangle_right (c : A) (m : M) :
    (vectMiddleRight hl hr c m (𝟙_ (FGModuleCat.{w} k))).hom ≫
        c ⊴ₗ (ρᵣ[FGModuleCat.{w} k] m).hom = (ρᵣ[FGModuleCat.{w} k] (c ⊙ₗ m)).hom := by
  rw [vectMiddleRight_unit, Category.assoc, MonoidalLeftAction.actionHomRight_inv_hom,
    Category.comp_id]

/-- A category on which a monoidal category `A` acts from the left, by right exact linear
functors, and the finite-dimensional vector spaces from the right, by a functor right exact
and linear in each variable, is a bimodule category: the two actions commute by
`vectMiddleRight`. -/
@[reducible]
noncomputable def vectBimoduleCategoryRight :
    BimoduleCategory A (FGModuleCat.{w} k) M where
  middleAssocIso c m V := vectMiddleRight hl hr c m V
  middleAssocIso_hom_naturality {c c' m m' V V'} f g h := by
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, Category.assoc, vectMiddleRight_naturality,
      vectMiddleRight_naturality_middle_assoc, vectMiddleRight_naturality_left_assoc]
  pentagon_left c c' m V := vectMiddleRight_pentagon_left hl hr c c' m V
  pentagon_right c m V W := vectMiddleRight_pentagon_right hl hr c m V W
  triangle_left m V := vectMiddleRight_triangle_left hl hr m V
  triangle_right c m := vectMiddleRight_triangle_right hl hr c m

end Right

section Left

variable {k : Type w} [Field k]
variable {A : Type (w + 1)} [Category.{w} A] [MonoidalCategory A]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
variable [MonoidalLeftAction (FGModuleCat.{w} k) M] [MonoidalRightAction A M]
variable (hl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M))
variable (hr : ∀ a : A, IsRightExactLinear k ((MonoidalRightAction.curriedAction A M).obj a))

/-- The functor `V ↦ (V ⊙ₗ m) ⊙ᵣ a` on finite-dimensional vector spaces. -/
abbrev vectThenActRight (m : M) (a : A) : FGModuleCat.{w} k ⥤ M :=
  (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m ⋙
    (MonoidalRightAction.curriedAction A M).obj a

/-- The functor `V ↦ V ⊙ₗ (m ⊙ᵣ a)` on finite-dimensional vector spaces. -/
abbrev actRightThenVect (m : M) (a : A) : FGModuleCat.{w} k ⥤ M :=
  (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj (m ⊙ᵣ a)

include hl hr in
/-- There is a natural isomorphism `(V ⊙ₗ m) ⊙ᵣ a ≅ V ⊙ₗ (m ⊙ᵣ a)` in the vector space `V`
that is the comparison by the unit isomorphisms of the left action at the one-dimensional
space. -/
theorem exists_vectMiddleLeft (m : M) (a : A) :
    ∃ β : vectThenActRight (k := k) m a ≅ actRightThenVect m a,
      β.hom.app (𝟙_ (FGModuleCat.{w} k)) =
        (λₗ[FGModuleCat.{w} k] m).hom ⊵ᵣ a ≫ (λₗ[FGModuleCat.{w} k] (m ⊙ᵣ a)).inv := by
  have h1 : IsRightExactLinear k (vectThenActRight (k := k) m a) := (hl.2 m).comp (hr a)
  have h2 : IsRightExactLinear k (actRightThenVect (k := k) m a) := hl.2 _
  obtain ⟨θ, hθ⟩ := FiniteModules.exists_natTrans_app_unit h1 h2
    ((λₗ[FGModuleCat.{w} k] m).hom ⊵ᵣ a ≫ (λₗ[FGModuleCat.{w} k] (m ⊙ᵣ a)).inv)
  obtain ⟨θ', hθ'⟩ := FiniteModules.exists_natTrans_app_unit h2 h1
    ((λₗ[FGModuleCat.{w} k] (m ⊙ᵣ a)).hom ≫ (λₗ[FGModuleCat.{w} k] m).inv ⊵ᵣ a)
  refine ⟨⟨θ, θ', ?_, ?_⟩, hθ⟩
  · obtain ⟨hadd, -, hcolim⟩ := h1
    apply FiniteModules.natTrans_ext_of_app_ring (R := k)
    have e : ((λₗ[FGModuleCat.{w} k] m).hom ⊵ᵣ a ≫ (λₗ[FGModuleCat.{w} k] (m ⊙ᵣ a)).inv) ≫
        (λₗ[FGModuleCat.{w} k] (m ⊙ᵣ a)).hom ≫ (λₗ[FGModuleCat.{w} k] m).inv ⊵ᵣ a =
          𝟙 ((𝟙_ (FGModuleCat.{w} k) ⊙ₗ m) ⊙ᵣ a) := by
      rw [Category.assoc, Iso.inv_hom_id_assoc, MonoidalRightAction.hom_inv_actionHomLeft]
    exact (congrArg₂ (fun x y => x ≫ y) hθ hθ').trans e
  · obtain ⟨hadd, -, hcolim⟩ := h2
    apply FiniteModules.natTrans_ext_of_app_ring (R := k)
    have e : ((λₗ[FGModuleCat.{w} k] (m ⊙ᵣ a)).hom ≫ (λₗ[FGModuleCat.{w} k] m).inv ⊵ᵣ a) ≫
        (λₗ[FGModuleCat.{w} k] m).hom ⊵ᵣ a ≫ (λₗ[FGModuleCat.{w} k] (m ⊙ᵣ a)).inv =
          𝟙 (𝟙_ (FGModuleCat.{w} k) ⊙ₗ (m ⊙ᵣ a)) := by
      rw [Category.assoc, MonoidalRightAction.inv_hom_actionHomLeft_assoc, Iso.hom_inv_id]
    exact (congrArg₂ (fun x y => x ≫ y) hθ' hθ).trans e

/-- The isomorphism `(V ⊙ₗ m) ⊙ᵣ a ≅ V ⊙ₗ (m ⊙ᵣ a)` between the two actions on a category on
which the finite-dimensional vector spaces act from the left and a monoidal category from
the right: the only one, natural in `V`, that is the comparison by unit isomorphisms at the
one-dimensional space. -/
noncomputable def vectMiddleLeft (V : FGModuleCat.{w} k) (m : M) (a : A) :
    (V ⊙ₗ m) ⊙ᵣ a ≅ V ⊙ₗ (m ⊙ᵣ a) :=
  (exists_vectMiddleLeft hl hr m a).choose.app V

/-- At the one-dimensional space the isomorphism `(V ⊙ₗ m) ⊙ᵣ a ≅ V ⊙ₗ (m ⊙ᵣ a)` is the
comparison by the unit isomorphisms of the left action. -/
theorem vectMiddleLeft_unit (m : M) (a : A) :
    (vectMiddleLeft hl hr (𝟙_ (FGModuleCat.{w} k)) m a).hom =
      (λₗ[FGModuleCat.{w} k] m).hom ⊵ᵣ a ≫ (λₗ[FGModuleCat.{w} k] (m ⊙ᵣ a)).inv :=
  (exists_vectMiddleLeft hl hr m a).choose_spec

/-- The isomorphism `(V ⊙ₗ m) ⊙ᵣ a ≅ V ⊙ₗ (m ⊙ᵣ a)` is natural in the vector space. -/
@[reassoc]
theorem vectMiddleLeft_naturality {V V' : FGModuleCat.{w} k} (g : V ⟶ V') (m : M) (a : A) :
    (g ⊵ₗ m) ⊵ᵣ a ≫ (vectMiddleLeft hl hr V' m a).hom =
      (vectMiddleLeft hl hr V m a).hom ≫ g ⊵ₗ (m ⊙ᵣ a) :=
  (exists_vectMiddleLeft hl hr m a).choose.hom.naturality g

/-- The isomorphism `(V ⊙ₗ m) ⊙ᵣ a ≅ V ⊙ₗ (m ⊙ᵣ a)` is natural in the object `m`. -/
@[reassoc]
theorem vectMiddleLeft_naturality_middle (V : FGModuleCat.{w} k) {m m' : M} (f : m ⟶ m')
    (a : A) :
    (V ⊴ₗ f) ⊵ᵣ a ≫ (vectMiddleLeft hl hr V m' a).hom =
      (vectMiddleLeft hl hr V m a).hom ≫ V ⊴ₗ (f ⊵ᵣ a) := by
  refine FiniteModules.eq_of_naturality_of_unit (G := vectThenActRight (k := k) m a)
    (G' := actRightThenVect m' a) ((hl.2 m).comp (hr a))
    (a := fun V => (V ⊴ₗ f) ⊵ᵣ a ≫ (vectMiddleLeft hl hr V m' a).hom)
    (b := fun V => (vectMiddleLeft hl hr V m a).hom ≫ V ⊴ₗ (f ⊵ᵣ a))
    (fun {V V'} g => ?_) (fun {V V'} g => ?_) ?_ V
  · change (g ⊵ₗ m) ⊵ᵣ a ≫ (V' ⊴ₗ f) ⊵ᵣ a ≫ (vectMiddleLeft hl hr V' m' a).hom =
      ((V ⊴ₗ f) ⊵ᵣ a ≫ (vectMiddleLeft hl hr V m' a).hom) ≫ g ⊵ₗ (m' ⊙ᵣ a)
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, ← MonoidalLeftAction.action_exchange,
      MonoidalRightAction.comp_actionHomLeft_assoc, vectMiddleLeft_naturality, Category.assoc]
  · change (g ⊵ₗ m) ⊵ᵣ a ≫ (vectMiddleLeft hl hr V' m a).hom ≫ V' ⊴ₗ (f ⊵ᵣ a) =
      ((vectMiddleLeft hl hr V m a).hom ≫ V ⊴ₗ (f ⊵ᵣ a)) ≫ g ⊵ₗ (m' ⊙ᵣ a)
    rw [vectMiddleLeft_naturality_assoc, ← MonoidalLeftAction.action_exchange, Category.assoc]
  · change (𝟙_ (FGModuleCat.{w} k) ⊴ₗ f) ⊵ᵣ a ≫
        (vectMiddleLeft hl hr (𝟙_ (FGModuleCat.{w} k)) m' a).hom =
      (vectMiddleLeft hl hr (𝟙_ (FGModuleCat.{w} k)) m a).hom ≫
        𝟙_ (FGModuleCat.{w} k) ⊴ₗ (f ⊵ᵣ a)
    rw [vectMiddleLeft_unit, vectMiddleLeft_unit, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality,
      MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc,
      MonoidalLeftAction.actionUnitIso_inv_naturality]

/-- The isomorphism `(V ⊙ₗ m) ⊙ᵣ a ≅ V ⊙ₗ (m ⊙ᵣ a)` is natural in the acting object `a`. -/
@[reassoc]
theorem vectMiddleLeft_naturality_right (V : FGModuleCat.{w} k) (m : M) {a a' : A}
    (f : a ⟶ a') :
    (V ⊙ₗ m) ⊴ᵣ f ≫ (vectMiddleLeft hl hr V m a').hom =
      (vectMiddleLeft hl hr V m a).hom ≫ V ⊴ₗ (m ⊴ᵣ f) := by
  refine FiniteModules.eq_of_naturality_of_unit (G := vectThenActRight (k := k) m a)
    (G' := actRightThenVect m a') ((hl.2 m).comp (hr a))
    (a := fun V => (V ⊙ₗ m) ⊴ᵣ f ≫ (vectMiddleLeft hl hr V m a').hom)
    (b := fun V => (vectMiddleLeft hl hr V m a).hom ≫ V ⊴ₗ (m ⊴ᵣ f))
    (fun {V V'} g => ?_) (fun {V V'} g => ?_) ?_ V
  · change (g ⊵ₗ m) ⊵ᵣ a ≫ (V' ⊙ₗ m) ⊴ᵣ f ≫ (vectMiddleLeft hl hr V' m a').hom =
      ((V ⊙ₗ m) ⊴ᵣ f ≫ (vectMiddleLeft hl hr V m a').hom) ≫ g ⊵ₗ (m ⊙ᵣ a')
    rw [← MonoidalRightAction.action_exchange_assoc, vectMiddleLeft_naturality, Category.assoc]
  · change (g ⊵ₗ m) ⊵ᵣ a ≫ (vectMiddleLeft hl hr V' m a).hom ≫ V' ⊴ₗ (m ⊴ᵣ f) =
      ((vectMiddleLeft hl hr V m a).hom ≫ V ⊴ₗ (m ⊴ᵣ f)) ≫ g ⊵ₗ (m ⊙ᵣ a')
    rw [vectMiddleLeft_naturality_assoc, ← MonoidalLeftAction.action_exchange, Category.assoc]
  · change (𝟙_ (FGModuleCat.{w} k) ⊙ₗ m) ⊴ᵣ f ≫
        (vectMiddleLeft hl hr (𝟙_ (FGModuleCat.{w} k)) m a').hom =
      (vectMiddleLeft hl hr (𝟙_ (FGModuleCat.{w} k)) m a).hom ≫
        𝟙_ (FGModuleCat.{w} k) ⊴ₗ (m ⊴ᵣ f)
    rw [vectMiddleLeft_unit, vectMiddleLeft_unit, MonoidalRightAction.action_exchange_assoc,
      Category.assoc, MonoidalLeftAction.actionUnitIso_inv_naturality]

/-- The value of the associator of a left action at the unit object, by the unit law. -/
theorem actionAssocIso_hom_unit_left {D : Type*} [Category D] [MonoidalCategory D]
    {N : Type*} [Category N] [MonoidalLeftAction D N] (d : D) (n : N) :
    (αₗ (𝟙_ D) d n).hom = (λ_ d).hom ⊵ₗ n ≫ (λₗ (d ⊙ₗ n)).inv := by
  rw [MonoidalLeftAction.leftUnitor_actionHom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The isomorphism `(V ⊙ₗ m) ⊙ᵣ a ≅ V ⊙ₗ (m ⊙ᵣ a)` is compatible with the associator of the
left action. -/
theorem vectMiddleLeft_pentagon_left (V V' : FGModuleCat.{w} k) (m : M) (a : A) :
    (αₗ V V' m).hom ⊵ᵣ a ≫ (vectMiddleLeft hl hr V (V' ⊙ₗ m) a).hom ≫
        V ⊴ₗ (vectMiddleLeft hl hr V' m a).hom =
      (vectMiddleLeft hl hr (V ⊗ V') m a).hom ≫ (αₗ V V' (m ⊙ᵣ a)).hom := by
  refine FiniteModules.eq_of_naturality_of_unit
    (G := tensorRight V' ⋙ vectThenActRight (k := k) m a)
    (G' := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj
      (V' ⊙ₗ (m ⊙ᵣ a)))
    (((isRightExactBilinear_curriedTensor_of_rigid k (FGModuleCat.{w} k)
      fgModuleCat_nonempty_rigidCategory).2 V').comp ((hl.2 m).comp (hr a)))
    (a := fun V => (αₗ V V' m).hom ⊵ᵣ a ≫ (vectMiddleLeft hl hr V (V' ⊙ₗ m) a).hom ≫
        V ⊴ₗ (vectMiddleLeft hl hr V' m a).hom)
    (b := fun V => (vectMiddleLeft hl hr (V ⊗ V') m a).hom ≫ (αₗ V V' (m ⊙ᵣ a)).hom)
    (fun {V V₁} g => ?_) (fun {V V₁} g => ?_) ?_ V
  · change ((g ▷ V') ⊵ₗ m) ⊵ᵣ a ≫ (αₗ V₁ V' m).hom ⊵ᵣ a ≫
        (vectMiddleLeft hl hr V₁ (V' ⊙ₗ m) a).hom ≫
          V₁ ⊴ₗ (vectMiddleLeft hl hr V' m a).hom =
      ((αₗ V V' m).hom ⊵ᵣ a ≫ (vectMiddleLeft hl hr V (V' ⊙ₗ m) a).hom ≫
        V ⊴ₗ (vectMiddleLeft hl hr V' m a).hom) ≫ g ⊵ₗ (V' ⊙ₗ (m ⊙ᵣ a))
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc,
      MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, MonoidalRightAction.comp_actionHomLeft_assoc,
      vectMiddleLeft_naturality_assoc, ← MonoidalLeftAction.action_exchange]
    simp only [Category.assoc]
  · change ((g ▷ V') ⊵ₗ m) ⊵ᵣ a ≫ (vectMiddleLeft hl hr (V₁ ⊗ V') m a).hom ≫
        (αₗ V₁ V' (m ⊙ᵣ a)).hom =
      ((vectMiddleLeft hl hr (V ⊗ V') m a).hom ≫ (αₗ V V' (m ⊙ᵣ a)).hom) ≫
        g ⊵ₗ (V' ⊙ₗ (m ⊙ᵣ a))
    rw [vectMiddleLeft_naturality_assoc, MonoidalLeftAction.whiskerRight_actionHomLeft,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  · change (αₗ (𝟙_ (FGModuleCat.{w} k)) V' m).hom ⊵ᵣ a ≫
        (vectMiddleLeft hl hr (𝟙_ (FGModuleCat.{w} k)) (V' ⊙ₗ m) a).hom ≫
          𝟙_ (FGModuleCat.{w} k) ⊴ₗ (vectMiddleLeft hl hr V' m a).hom =
      (vectMiddleLeft hl hr (𝟙_ (FGModuleCat.{w} k) ⊗ V') m a).hom ≫
        (αₗ (𝟙_ (FGModuleCat.{w} k)) V' (m ⊙ᵣ a)).hom
    rw [actionAssocIso_hom_unit_left, actionAssocIso_hom_unit_left, vectMiddleLeft_unit,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
      MonoidalRightAction.inv_hom_actionHomLeft_assoc,
      MonoidalLeftAction.actionUnitIso_inv_naturality, ← vectMiddleLeft_naturality_assoc]

/-- The isomorphism `(V ⊙ₗ m) ⊙ᵣ a ≅ V ⊙ₗ (m ⊙ᵣ a)` is compatible with the associator of the
right action. -/
theorem vectMiddleLeft_pentagon_right (V : FGModuleCat.{w} k) (m : M) (a a' : A) :
    (vectMiddleLeft hl hr V m (a ⊗ a')).hom ≫ V ⊴ₗ (αᵣ m a a').hom =
      (αᵣ (V ⊙ₗ m) a a').hom ≫ (vectMiddleLeft hl hr V m a).hom ⊵ᵣ a' ≫
        (vectMiddleLeft hl hr V (m ⊙ᵣ a) a').hom := by
  refine FiniteModules.eq_of_naturality_of_unit
    (G := vectThenActRight (k := k) m (a ⊗ a'))
    (G' := actRightThenVect (m ⊙ᵣ a) a') ((hl.2 m).comp (hr _))
    (a := fun V => (vectMiddleLeft hl hr V m (a ⊗ a')).hom ≫ V ⊴ₗ (αᵣ m a a').hom)
    (b := fun V => (αᵣ (V ⊙ₗ m) a a').hom ≫ (vectMiddleLeft hl hr V m a).hom ⊵ᵣ a' ≫
        (vectMiddleLeft hl hr V (m ⊙ᵣ a) a').hom)
    (fun {V V₁} g => ?_) (fun {V V₁} g => ?_) ?_ V
  · change (g ⊵ₗ m) ⊵ᵣ (a ⊗ a') ≫ (vectMiddleLeft hl hr V₁ m (a ⊗ a')).hom ≫
        V₁ ⊴ₗ (αᵣ m a a').hom =
      ((vectMiddleLeft hl hr V m (a ⊗ a')).hom ≫ V ⊴ₗ (αᵣ m a a').hom) ≫
        g ⊵ₗ ((m ⊙ᵣ a) ⊙ᵣ a')
    rw [vectMiddleLeft_naturality_assoc, ← MonoidalLeftAction.action_exchange, Category.assoc]
  · change (g ⊵ₗ m) ⊵ᵣ (a ⊗ a') ≫ (αᵣ (V₁ ⊙ₗ m) a a').hom ≫
        (vectMiddleLeft hl hr V₁ m a).hom ⊵ᵣ a' ≫
          (vectMiddleLeft hl hr V₁ (m ⊙ᵣ a) a').hom =
      ((αᵣ (V ⊙ₗ m) a a').hom ≫ (vectMiddleLeft hl hr V m a).hom ⊵ᵣ a' ≫
        (vectMiddleLeft hl hr V (m ⊙ᵣ a) a').hom) ≫ g ⊵ₗ ((m ⊙ᵣ a) ⊙ᵣ a')
    rw [MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      vectMiddleLeft_naturality, MonoidalRightAction.comp_actionHomLeft_assoc,
      vectMiddleLeft_naturality]
    simp only [Category.assoc]
  · change (vectMiddleLeft hl hr (𝟙_ (FGModuleCat.{w} k)) m (a ⊗ a')).hom ≫
        𝟙_ (FGModuleCat.{w} k) ⊴ₗ (αᵣ m a a').hom =
      (αᵣ (𝟙_ (FGModuleCat.{w} k) ⊙ₗ m) a a').hom ≫
        (vectMiddleLeft hl hr (𝟙_ (FGModuleCat.{w} k)) m a).hom ⊵ᵣ a' ≫
          (vectMiddleLeft hl hr (𝟙_ (FGModuleCat.{w} k)) (m ⊙ᵣ a) a').hom
    rw [vectMiddleLeft_unit, vectMiddleLeft_unit, vectMiddleLeft_unit, Category.assoc,
      MonoidalLeftAction.actionUnitIso_inv_naturality,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      MonoidalRightAction.inv_hom_actionHomLeft_assoc,
      MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc]

/-- The isomorphism `(V ⊙ₗ m) ⊙ᵣ a ≅ V ⊙ₗ (m ⊙ᵣ a)` is compatible with the unit isomorphism
of the left action. -/
theorem vectMiddleLeft_triangle_left (m : M) (a : A) :
    (vectMiddleLeft hl hr (𝟙_ (FGModuleCat.{w} k)) m a).hom ≫
        (λₗ[FGModuleCat.{w} k] (m ⊙ᵣ a)).hom = (λₗ[FGModuleCat.{w} k] m).hom ⊵ᵣ a := by
  rw [vectMiddleLeft_unit, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The isomorphism `(V ⊙ₗ m) ⊙ᵣ a ≅ V ⊙ₗ (m ⊙ᵣ a)` is compatible with the unit isomorphism
of the right action. -/
theorem vectMiddleLeft_triangle_right (V : FGModuleCat.{w} k) (m : M) :
    (vectMiddleLeft hl hr V m (𝟙_ A)).hom ≫ V ⊴ₗ (ρᵣ[A] m).hom = (ρᵣ[A] (V ⊙ₗ m)).hom := by
  refine FiniteModules.eq_of_naturality_of_unit (G := vectThenActRight (k := k) m (𝟙_ A))
    (G' := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M).flip.obj m)
    ((hl.2 m).comp (hr _))
    (a := fun V => (vectMiddleLeft hl hr V m (𝟙_ A)).hom ≫ V ⊴ₗ (ρᵣ[A] m).hom)
    (b := fun V => (ρᵣ[A] (V ⊙ₗ m)).hom) (fun {V V₁} g => ?_) (fun {V V₁} g => ?_) ?_ V
  · change (g ⊵ₗ m) ⊵ᵣ 𝟙_ A ≫ (vectMiddleLeft hl hr V₁ m (𝟙_ A)).hom ≫
        V₁ ⊴ₗ (ρᵣ[A] m).hom =
      ((vectMiddleLeft hl hr V m (𝟙_ A)).hom ≫ V ⊴ₗ (ρᵣ[A] m).hom) ≫ g ⊵ₗ m
    rw [vectMiddleLeft_naturality_assoc, ← MonoidalLeftAction.action_exchange, Category.assoc]
  · exact (MonoidalRightAction.actionUnitIso_hom_naturality _).symm
  · change (vectMiddleLeft hl hr (𝟙_ (FGModuleCat.{w} k)) m (𝟙_ A)).hom ≫
        𝟙_ (FGModuleCat.{w} k) ⊴ₗ (ρᵣ[A] m).hom =
      (ρᵣ[A] (𝟙_ (FGModuleCat.{w} k) ⊙ₗ m)).hom
    rw [vectMiddleLeft_unit, Category.assoc, MonoidalLeftAction.actionUnitIso_inv_naturality,
      ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc, Iso.hom_inv_id,
      Category.comp_id]

/-- A category on which the finite-dimensional vector spaces act from the left, by a functor
right exact and linear in each variable, and a monoidal category `A` from the right, by
right exact linear functors, is a bimodule category: the two actions commute by
`vectMiddleLeft`. -/
@[reducible]
noncomputable def vectBimoduleCategoryLeft :
    BimoduleCategory (FGModuleCat.{w} k) A M where
  middleAssocIso V m a := vectMiddleLeft hl hr V m a
  middleAssocIso_hom_naturality {V V' m m' a a'} f g h := by
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
      MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, Category.assoc, vectMiddleLeft_naturality_right,
      vectMiddleLeft_naturality_middle_assoc, vectMiddleLeft_naturality_assoc]
  pentagon_left V V' m a := vectMiddleLeft_pentagon_left hl hr V V' m a
  pentagon_right V m a a' := vectMiddleLeft_pentagon_right hl hr V m a a'
  triangle_left m a := vectMiddleLeft_triangle_left hl hr m a
  triangle_right V m := vectMiddleLeft_triangle_right hl hr V m

end Left

end TensorCat
