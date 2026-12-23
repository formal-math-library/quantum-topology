/-
An adjunction of 1-morphisms of finite tensor categories whose unit takes the unit object
to a projective object has semisimple members.
-/
import Canon.Lemmas.TensorCat.Dual.RelativeComparison
import Canon.TensorCat.TC.Adjunction
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Adjunctions whose unit has a projective value

Let `A` and `E` be finite tensor categories and let `L ⊣ M` be an adjunction, in the
3-category of finite tensor categories, between a 1-morphism `L` from `A` to `E` and a
1-morphism `M` from `E` to `A`. The unit is a bimodule functor from the identity bimodule
category of `A` to the composite `GF` of `L` and `M`; let `ω` be its value at the unit
object of `A`.

If `ω` is a projective object of `GF`, then every object of `M` and every object of `L` is
projective (`TensorCat.FinBimodCat.Adjunction.projective_right`,
`TensorCat.FinBimodCat.Adjunction.projective_left`). Indeed `ω` is a quotient, hence a
retract, of an object `l ⊠ p` with `p` projective in `M`; the zigzag on `M` sends an object
`g` of `M` to `g ⊠ ω`, a retract of `g ⊠ (l ⊠ p)`, then through the associator to
`(g ⊠ l) ⊠ p`, then to the action on `p` of the value of the counit at `g ⊠ l`; this is a
projective object, because `E` is rigid, and `g` is a retract of it.

When `A` is the category of vector spaces, whose unit object is projective, `ω` is projective
as soon as the unit has a right adjoint that preserves epimorphisms, as is the case when the
unit is part of an infinite chain of adjunctions of 2-morphisms.

* `TensorCat.FinBimodCat.Composite.exists_epi_projective`,
  `TensorCat.FinBimodCat.Composite.exists_epi_projective_left`: every object of a composite
  is a quotient of an object `m ⊠ n` with `n` projective, or with `m` projective.
* `TensorCat.projective_rightActionObj`: for a right action of a rigid monoidal category,
  the objects `q ⊙ᵣ d` are projective when `q` is.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

section LeftAction

variable {B : Type*} [Category B] [MonoidalCategory B] {N : Type*} [Category N]
  [MonoidalLeftAction B N]

private theorem leftAction_comp_left {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (n : N) :
    (f ≫ g) ⊵ₗ n = (f ⊵ₗ n) ≫ (g ⊵ₗ n) := by
  have h := MonoidalLeftAction.actionHom_comp f g (𝟙 n) (𝟙 n)
  simp only [MonoidalLeftAction.actionHom_def, Category.comp_id,
    MonoidalLeftAction.actionHomRight_id] at h
  exact h

private theorem leftAction_comp_right (c : B) {l m n : N} (f : l ⟶ m) (g : m ⟶ n) :
    c ⊴ₗ (f ≫ g) = (c ⊴ₗ f) ≫ (c ⊴ₗ g) := by
  have h := MonoidalLeftAction.actionHom_comp (𝟙 c) (𝟙 c) f g
  simp only [MonoidalLeftAction.actionHom_def, Category.comp_id, Category.id_comp,
    MonoidalLeftAction.id_actionHomLeft] at h
  exact h

private theorem leftAction_exchange {a b : B} (f : a ⟶ b) {m n : N} (g : m ⟶ n) :
    (a ⊴ₗ g) ≫ (f ⊵ₗ n) = (f ⊵ₗ m) ≫ (b ⊴ₗ g) := by
  have h := MonoidalLeftAction.actionHom_comp (𝟙 a) f g (𝟙 n)
  simp only [MonoidalLeftAction.actionHom_def, Category.comp_id, Category.id_comp,
    MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.actionHomRight_id] at h
  exact h.symm

private theorem leftAction_assoc_naturality (a b : B) {m n : N} (f : m ⟶ n) :
    ((a ⊗ b) ⊴ₗ f) ≫ (αₗ a b n).hom = (αₗ a b m).hom ≫ (a ⊴ₗ (b ⊴ₗ f)) := by
  have h := MonoidalLeftAction.actionAssocIso_hom_naturality (𝟙 a) (𝟙 b) f
  simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_id,
    MonoidalLeftAction.actionHom_def, Category.id_comp,
    MonoidalLeftAction.id_actionHomLeft] at h
  exact h

private theorem leftAction_zigzag (z x : B) [ExactPairing z x] (m : N) :
    (x ⊴ₗ ((λₗ m : (𝟙_ B) ⊙ₗ m ≅ m).inv ≫ (ExactPairing.coevaluation z x ⊵ₗ m) ≫
        (αₗ z x m).hom)) ≫
      (αₗ x z (x ⊙ₗ m)).inv ≫ (ExactPairing.evaluation z x ⊵ₗ (x ⊙ₗ m)) ≫
        (λₗ (x ⊙ₗ m) : (𝟙_ B) ⊙ₗ (x ⊙ₗ m) ≅ x ⊙ₗ m).hom = 𝟙 (x ⊙ₗ m) := by
  have h0 : (x ◁ ExactPairing.coevaluation z x) ≫ (α_ x z x).inv ≫
      (ExactPairing.evaluation z x ▷ x) ≫ (λ_ x).hom = (ρ_ x).hom := by
    have h := congrArg (fun t => t ≫ (λ_ x).hom) (ExactPairing.coevaluation_evaluation z x)
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h
  have hA : ((α_ x z x).inv ⊵ₗ m) ≫ (αₗ (x ⊗ z) x m).hom ≫ (αₗ x z (x ⊙ₗ m)).hom =
      (αₗ x (z ⊗ x) m).hom ≫ (x ⊴ₗ (αₗ z x m).hom) := by
    rw [← MonoidalLeftAction.associator_actionHom, ← Category.assoc, ← leftAction_comp_left,
      Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  have hA' : (α_ x z x).inv ⊵ₗ m = (αₗ x (z ⊗ x) m).hom ≫ (x ⊴ₗ (αₗ z x m).hom) ≫
      (αₗ x z (x ⊙ₗ m)).inv ≫ (αₗ (x ⊗ z) x m).inv := by
    have h := congrArg (fun t => t ≫ (αₗ x z (x ⊙ₗ m)).inv ≫ (αₗ (x ⊗ z) x m).inv) hA
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h
  have h1 := congrArg (fun t : x ⊗ 𝟙_ B ⟶ x => t ⊵ₗ m) h0
  simp only [leftAction_comp_left, MonoidalLeftAction.whiskerLeft_actionHomLeft,
    MonoidalLeftAction.whiskerRight_actionHomLeft, MonoidalLeftAction.leftUnitor_actionHom,
    MonoidalLeftAction.rightUnitor_actionHom, hA', Category.assoc, Iso.inv_hom_id_assoc] at h1
  have h2 := (cancel_epi (αₗ x (𝟙_ B) m).hom).1 h1
  simp only [leftAction_comp_right, Category.assoc]
  rw [h2, ← leftAction_comp_right, Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_id]

private theorem leftAction_exists_unit_counit (z x : B) [ExactPairing z x] :
    ∃ (U : ∀ m : N, m ⟶ z ⊙ₗ (x ⊙ₗ m)) (V : ∀ m : N, x ⊙ₗ (z ⊙ₗ m) ⟶ m),
      (∀ (m n : N) (f : m ⟶ n), f ≫ U n = U m ≫ (z ⊴ₗ (x ⊴ₗ f))) ∧
      (∀ (m n : N) (f : m ⟶ n), (x ⊴ₗ (z ⊴ₗ f)) ≫ V n = V m ≫ f) ∧
      ∀ m : N, (x ⊴ₗ U m) ≫ V (x ⊙ₗ m) = 𝟙 (x ⊙ₗ m) := by
  refine ⟨fun m => (λₗ m : (𝟙_ B) ⊙ₗ m ≅ m).inv ≫ (ExactPairing.coevaluation z x ⊵ₗ m) ≫
      (αₗ z x m).hom,
    fun m => (αₗ x z m).inv ≫ (ExactPairing.evaluation z x ⊵ₗ m) ≫
      (λₗ m : (𝟙_ B) ⊙ₗ m ≅ m).hom, fun m n f => ?_, fun m n f => ?_,
    fun m => leftAction_zigzag z x m⟩
  · have e0 : (λₗ m : (𝟙_ B) ⊙ₗ m ≅ m).hom ≫ f =
        ((𝟙_ B) ⊴ₗ f) ≫ (λₗ n : (𝟙_ B) ⊙ₗ n ≅ n).hom :=
      MonoidalLeftAction.actionUnitIso_hom_naturality f
    have e1 : f ≫ (λₗ n : (𝟙_ B) ⊙ₗ n ≅ n).inv =
        (λₗ m : (𝟙_ B) ⊙ₗ m ≅ m).inv ≫ ((𝟙_ B) ⊴ₗ f) := by
      rw [Iso.eq_inv_comp, ← Category.assoc, e0, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    have e2 := leftAction_exchange (ExactPairing.coevaluation z x) f
    simp only [Category.assoc]
    rw [reassoc_of% e1, reassoc_of% e2, leftAction_assoc_naturality]
  · have e0 : (λₗ m : (𝟙_ B) ⊙ₗ m ≅ m).hom ≫ f =
        ((𝟙_ B) ⊴ₗ f) ≫ (λₗ n : (𝟙_ B) ⊙ₗ n ≅ n).hom :=
      MonoidalLeftAction.actionUnitIso_hom_naturality f
    have e1 : (x ⊴ₗ (z ⊴ₗ f)) ≫ (αₗ x z n).inv = (αₗ x z m).inv ≫ ((x ⊗ z) ⊴ₗ f) := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← leftAction_assoc_naturality, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have e2 := leftAction_exchange (ExactPairing.evaluation z x) f
    simp only [Category.assoc]
    rw [e0, reassoc_of% e1, reassoc_of% e2]

private theorem leftAction_epi [RigidCategory B] (x : B) {m n : N} (e : m ⟶ n) [Epi e] :
    Epi (x ⊴ₗ e) := by
  obtain ⟨U, V, hU, hV, h⟩ :=
    leftAction_exists_unit_counit (N := N) (HasLeftDual.leftDual x) x
  have key : ∀ (l : N) (g : x ⊙ₗ n ⟶ l),
      g = (x ⊴ₗ (U n ≫ (HasLeftDual.leftDual x ⊴ₗ g))) ≫ V l := fun l g => by
    rw [leftAction_comp_right, Category.assoc, hV, ← Category.assoc, h, Category.id_comp]
  constructor
  intro l g g' hg
  have hgg : U n ≫ (HasLeftDual.leftDual x ⊴ₗ g) = U n ≫ (HasLeftDual.leftDual x ⊴ₗ g') := by
    refine (cancel_epi e).1 ?_
    rw [← Category.assoc, ← Category.assoc, hU, Category.assoc, Category.assoc,
      ← leftAction_comp_right, ← leftAction_comp_right, hg]
  exact (key l g).trans ((congrArg (fun t => (x ⊴ₗ t) ≫ V l) hgg).trans (key l g').symm)

/-- In a category acted on from the left by a rigid monoidal category, the objects
`x ⊙ₗ q` are projective when `q` is. -/
private theorem projective_leftActionObj [RigidCategory B] (x : B) {q : N} [Projective q] :
    Projective (x ⊙ₗ q) := by
  obtain ⟨U, V, -, hV, h⟩ :=
    leftAction_exists_unit_counit (N := N) (HasLeftDual.leftDual x) x
  constructor
  intro m n f e he
  have := leftAction_epi (HasLeftDual.leftDual x) e
  refine ⟨(x ⊴ₗ (Projective.factorThru (U q ≫ (HasLeftDual.leftDual x ⊴ₗ f))
    (HasLeftDual.leftDual x ⊴ₗ e))) ≫ V m, ?_⟩
  rw [Category.assoc, ← hV _ _ e, ← Category.assoc, ← leftAction_comp_right,
    Projective.factorThru_comp, leftAction_comp_right, Category.assoc, hV, ← Category.assoc, h,
    Category.id_comp]

end LeftAction

section RightAction

open MonoidalOpposite

/-- In a category acted on from the right by a rigid monoidal category, the objects
`q ⊙ᵣ d` are projective when `q` is: a right action of `D` is a left action of the monoidal
opposite of `D`, which is rigid. -/
theorem projective_rightActionObj {D : Type*} [Category D] [MonoidalCategory D]
    [RigidCategory D] {M : Type*} [Category M] [MonoidalRightAction D M] (q : M)
    [Projective q] (d : D) : Projective (q ⊙ᵣ d) := by
  let _ := MonoidalLeftAction.monoidalOppositeLeftAction (C := D) (D := M)
  let e (X Y : D) [ExactPairing X Y] : ExactPairing (mop Y) (mop X) :=
    { coevaluation' := (ExactPairing.coevaluation X Y).mop
      evaluation' := (ExactPairing.evaluation X Y).mop
      coevaluation_evaluation' := by
        have h := congrArg Quiver.Hom.mop (ExactPairing.evaluation_coevaluation X Y)
        exact h
      evaluation_coevaluation' := by
        have h := congrArg Quiver.Hom.mop (ExactPairing.coevaluation_evaluation X Y)
        exact h }
  let _ : RightRigidCategory Dᴹᵒᵖ :=
    { rightDual := fun z =>
        { rightDual := mop (HasLeftDual.leftDual (unmop z))
          exact := e (HasLeftDual.leftDual (unmop z)) (unmop z) } }
  let _ : LeftRigidCategory Dᴹᵒᵖ :=
    { leftDual := fun z =>
        { leftDual := mop (HasRightDual.rightDual (unmop z))
          exact := e (unmop z) (HasRightDual.rightDual (unmop z)) } }
  let _ : RigidCategory Dᴹᵒᵖ := {}
  exact projective_leftActionObj (B := Dᴹᵒᵖ) (N := M) (q := q) (mop d)

end RightAction

namespace FinBimodCat

section Generation

variable {A B C : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C}

/-- Every object of a composite of two 1-morphisms is a quotient of an object `m ⊠ n` with
`n` projective. -/
theorem Composite.exists_epi_projective (c : Composite M N P) (p : P.carrier) :
    ∃ (m : M.carrier) (n : N.carrier) (π : (c.functor.functor.obj m).obj n ⟶ p),
      Projective n ∧ Epi π := by
  obtain ⟨m, n, π, hπ⟩ := c.isRelativeDeligneProduct.exists_epi B.rigid
    M.rightAction_bilinear N.leftAction_bilinear p
  have := N.isFiniteAbelian.enoughProjectives
  have hT : PreservesFiniteColimits (c.functor.functor.obj m) :=
    (c.functor.isRightExactBilinear.1 m).2.2
  have h1 : Epi ((c.functor.functor.obj m).map (Projective.π n)) := inferInstance
  exact ⟨m, Projective.over n, (c.functor.functor.obj m).map (Projective.π n) ≫ π,
    inferInstance, @epi_comp _ _ _ _ _ _ h1 _ hπ⟩

/-- Every object of a composite of two 1-morphisms is a quotient of an object `m ⊠ n` with
`m` projective. -/
theorem Composite.exists_epi_projective_left (c : Composite M N P) (p : P.carrier) :
    ∃ (m : M.carrier) (n : N.carrier) (π : (c.functor.functor.obj m).obj n ⟶ p),
      Projective m ∧ Epi π := by
  obtain ⟨m, n, π, hπ⟩ := c.isRelativeDeligneProduct.exists_epi B.rigid
    M.rightAction_bilinear N.leftAction_bilinear p
  have := M.isFiniteAbelian.enoughProjectives
  have hT : PreservesFiniteColimits (c.functor.functor.flip.obj n) :=
    (c.functor.isRightExactBilinear.2 n).2.2
  have h1 : Epi ((c.functor.functor.flip.obj n).map (Projective.π m)) := inferInstance
  exact ⟨Projective.over m, n, (c.functor.functor.map (Projective.π m)).app n ≫ π,
    inferInstance, @epi_comp _ _ _ _ _ _ h1 _ hπ⟩

end Generation

section UnitProjective

variable {A E : FinTensorCat.{w, w, w + 1} k} {L : FinBimodCat k A E} {M : FinBimodCat k E A}

/-- Let `L ⊣ M` be an adjunction between a 1-morphism `L` from `A` to `E` and a 1-morphism
`M` from `E` to `A`. If the value of the unit at the unit object of `A` is a projective
object of the composite of `L` and `M`, then every object of `M` is projective. -/
theorem Adjunction.projective_right (adj : Adjunction L M)
    (hω : Projective (adj.unit.toFunctor.obj (𝟙_ A.carrier)))
    (g : M.carrier) : Projective g := by
  obtain ⟨X, Y, cX, cY, h₁, a, a', h₂, ⟨e₁, -⟩, ⟨-, -, -, -, ea, -⟩, -, ⟨ψ⟩, ⟨e₂, -⟩, ⟨φ⟩⟩ :=
    adj.right_zigzag
  obtain ⟨hE⟩ := E.rigid
  obtain ⟨l, p, π, hp, hπ⟩ := adj.compGF.exists_epi_projective
    (adj.unit.toFunctor.obj (𝟙_ A.carrier))
  let s := Projective.factorThru
    (𝟙 (adj.unit.toFunctor.obj (𝟙_ A.carrier))) π
  have hs : s ≫ π = 𝟙 _ := Projective.factorThru_comp _ _
  let Ψ : adj.GF.carrier ⥤ M.carrier :=
    cX.functor.functor.obj g ⋙ a'.toFunctor ⋙ h₂.toFunctor
  let iφ : (h₁ ≫ a' ≫ h₂).toFunctor.obj g ≅ g :=
    { hom := φ.hom.1.app g
      inv := φ.inv.1.app g
      hom_inv_id := congrArg (fun t => t.1.app g) φ.hom_inv_id
      inv_hom_id := congrArg (fun t => t.1.app g) φ.inv_hom_id }
  let iψ : ∀ y : Y.carrier, (a ≫ a').toFunctor.obj y ≅ y := fun y =>
    { hom := ψ.hom.1.app y
      inv := ψ.inv.1.app y
      hom_inv_id := congrArg (fun t => t.1.app y) ψ.hom_inv_id
      inv_hom_id := congrArg (fun t => t.1.app y) ψ.inv_hom_id }
  let i₁ : Ψ.obj (adj.unit.toFunctor.obj (𝟙_ A.carrier)) ≅ g :=
    h₂.toFunctor.mapIso (a'.toFunctor.mapIso
      ((e₁ g (𝟙_ A.carrier)).symm ≪≫ h₁.toFunctor.mapIso (ρᵣ g))) ≪≫ iφ
  let x : E.carrier := adj.counit.toFunctor.obj ((adj.compFG.functor.functor.obj g).obj l)
  let i₂ : Ψ.obj ((adj.compGF.functor.functor.obj l).obj p) ≅ x ⊙ₗ p :=
    h₂.toFunctor.mapIso (a'.toFunctor.mapIso (ea g l p).symm ≪≫ iψ _) ≪≫ e₂ _ p
  have hx : Projective (x ⊙ₗ p) := projective_leftActionObj x
  exact Retract.projective
    { i := i₁.inv ≫ Ψ.map s ≫ i₂.hom
      r := i₂.inv ≫ Ψ.map π ≫ i₁.hom
      retract := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Ψ.map_comp_assoc, hs, Ψ.map_id, Category.id_comp, Iso.inv_hom_id] }

/-- Let `L ⊣ M` be an adjunction between a 1-morphism `L` from `A` to `E` and a 1-morphism
`M` from `E` to `A`. If the value of the unit at the unit object of `A` is a projective
object of the composite of `L` and `M`, then every object of `L` is projective. -/
theorem Adjunction.projective_left (adj : Adjunction L M)
    (hω : Projective (adj.unit.toFunctor.obj (𝟙_ A.carrier)))
    (f : L.carrier) : Projective f := by
  obtain ⟨X, Y, cX, cY, h₁, a, h₂, ⟨e₁, -⟩, ⟨-, -, -, -, ea, -⟩, ⟨e₂, -⟩, ⟨φ⟩⟩ :=
    adj.left_zigzag
  obtain ⟨hE⟩ := E.rigid
  obtain ⟨p, m, π, hp, hπ⟩ := adj.compGF.exists_epi_projective_left
    (adj.unit.toFunctor.obj (𝟙_ A.carrier))
  let s := Projective.factorThru
    (𝟙 (adj.unit.toFunctor.obj (𝟙_ A.carrier))) π
  have hs : s ≫ π = 𝟙 _ := Projective.factorThru_comp _ _
  let Ψ : adj.GF.carrier ⥤ L.carrier :=
    cX.functor.functor.flip.obj f ⋙ a.toFunctor ⋙ h₂.toFunctor
  let iφ : (h₁ ≫ a ≫ h₂).toFunctor.obj f ≅ f :=
    { hom := φ.hom.1.app f
      inv := φ.inv.1.app f
      hom_inv_id := congrArg (fun t => t.1.app f) φ.hom_inv_id
      inv_hom_id := congrArg (fun t => t.1.app f) φ.inv_hom_id }
  let i₁ : Ψ.obj (adj.unit.toFunctor.obj (𝟙_ A.carrier)) ≅ f :=
    h₂.toFunctor.mapIso (a.toFunctor.mapIso
      ((e₁ (𝟙_ A.carrier) f).symm ≪≫ h₁.toFunctor.mapIso (λₗ f))) ≪≫ iφ
  let x : E.carrier := adj.counit.toFunctor.obj ((adj.compFG.functor.functor.obj m).obj f)
  let i₂ : Ψ.obj ((adj.compGF.functor.functor.obj p).obj m) ≅ p ⊙ᵣ x :=
    h₂.toFunctor.mapIso (ea p m f) ≪≫ e₂ p _
  have hx : Projective (p ⊙ᵣ x) := projective_rightActionObj p x
  exact Retract.projective
    { i := i₁.inv ≫ Ψ.map s ≫ i₂.hom
      r := i₂.inv ≫ Ψ.map π ≫ i₁.hom
      retract := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Ψ.map_comp_assoc, hs, Ψ.map_id, Category.id_comp, Iso.inv_hom_id] }

end UnitProjective

end FinBimodCat

end TensorCat
