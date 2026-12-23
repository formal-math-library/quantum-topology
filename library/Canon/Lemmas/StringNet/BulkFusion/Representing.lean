/-
Excitations on the trivial wall come from objects of the centre.
-/
import Canon.Lemmas.Center.LaxHalfBraiding
import Canon.Lemmas.StringNet.BulkFusion.CenterExcitation
import Canon.Lemmas.StringNet.BulkFusion.Strips
import Canon.Lemmas.TensorCat.BoundaryStrip.FusionEquivalence

/-!
# Excitations on the trivial wall come from the centre

Over a finite semisimple rigid category an excitation `E` on the trivial wall is fixed by a
universal state `u` of `E R 1`: pulling strings around `u` from the left gives `E a b` as
`Hom(a, b ⊗ R)`, and pulling them from the right gives a half-braiding of `R`.

* `StringNet.BulkFusion.State`: a universal state.
* `StringNet.BulkFusion.State.bijective_mapLeft_left`: it gives all spaces of states.
* `StringNet.BulkFusion.State.halfBraiding`: the half-braiding it gives.
* `StringNet.BulkFusion.centerExcitationFunctor_essSurj`: every excitation comes from the centre.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat Opposite

noncomputable section

namespace StringNet.BulkFusion

attribute [local instance] twoSidedLeftAction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {E : BoundaryExcitation k (C × Cᴹᵒᵖ) C}

/-- Two strings from the left in a row are the string of the product. -/
theorem stripLeft_stripLeft (x x' a b : C) (e : E.obj a b) :
    stripLeft E x _ _ (stripLeft E x' a b e) = E.mapLeft _ (α_ x x' a).inv
      (E.mapRight _ (α_ x x' b).hom (stripLeft E (x ⊗ x') a b e)) := by
  rw [stripLeft_tensor, conj_conj, conj_id E _ _ (by simp) (by simp)]

variable (E) in
/-- A universal state of `E` with the unit label after the excitation. -/
structure State where
  /-- The label before the excitation. -/
  label : C
  /-- The state. -/
  state : E.obj label (𝟙_ C)
  bijective (a : C) :
    Function.Bijective fun g : a ⟶ label => E.mapLeft (𝟙_ C) g state

variable (S : State E)

/-- The universal state with a string pulled around it from the left. -/
def State.left (b : C) : E.obj (b ⊗ S.label) b :=
  E.mapRight _ (ρ_ b).hom (stripLeft E b S.label (𝟙_ C) S.state)

/-- The universal state with a string pulled around it from the right. -/
def State.right (b : C) : E.obj (S.label ⊗ b) b :=
  E.mapRight _ (λ_ b).hom (stripRight E b S.label (𝟙_ C) S.state)

theorem State.stripLeft_left (x b : C) :
    stripLeft E x _ _ (S.left b) = E.mapLeft _ (α_ x b S.label).inv (S.left (x ⊗ b)) := by
  rw [State.left, stripLeft_mapRight, stripLeft_stripLeft, E.mapRight_mapLeft, State.left,
    ← E.mapRight_comp]
  exact conj_congr E rfl (by monoidal) _

theorem State.left_natural {b b' : C} (f : b ⟶ b') :
    E.mapLeft b' (f ▷ S.label) (S.left b') = E.mapRight _ f (S.left b) := by
  rw [State.left, State.left, ← E.mapRight_mapLeft, ← stripLeft_slide, ← E.mapRight_comp,
    ← E.mapRight_comp]
  simp

theorem State.right_natural {b b' : C} (f : b ⟶ b') :
    E.mapLeft b' (S.label ◁ f) (S.right b') = E.mapRight _ f (S.right b) := by
  rw [State.right, State.right, ← E.mapRight_mapLeft, ← stripRight_slide, ← E.mapRight_comp,
    ← E.mapRight_comp]
  simp

theorem State.left_unit : S.left (𝟙_ C) = E.mapLeft _ (λ_ S.label).hom S.state := by
  rw [State.left, stripLeft_unit, E.mapRight_mapLeft, ← E.mapRight_comp, ← unitors_equal,
    Iso.inv_hom_id, E.mapRight_id]

theorem State.right_unit : S.right (𝟙_ C) = E.mapLeft _ (ρ_ S.label).hom S.state := by
  rw [State.right, stripRight_unit, E.mapRight_mapLeft, ← E.mapRight_comp, unitors_equal,
    Iso.inv_hom_id, E.mapRight_id]

section Bend

variable [RightRigidCategory C]

omit [Preadditive C] in
/-- Bending `g` down and up again gives it back. -/
theorem bend_unbend {a b R : C} (g : a ⟶ b ⊗ R) :
    ((λ_ a).inv ≫ η_ b bᘁ ▷ a ≫ (α_ b bᘁ a).hom) ≫
      b ◁ (bᘁ ◁ g ≫ (α_ bᘁ b R).inv ≫ ε_ b bᘁ ▷ R ≫ (λ_ R).hom) = g := by
  calc _ = 𝟙 _ ⊗≫ (η_ b bᘁ ▷ a ≫ (b ⊗ bᘁ) ◁ g) ⊗≫ b ◁ ε_ b bᘁ ▷ R ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ g ⊗≫ (η_ b bᘁ ▷ b ⊗≫ b ◁ ε_ b bᘁ) ▷ R ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The universal state carried by strings from the left gives every space of states. -/
theorem State.bijective_mapLeft_left (a b : C) :
    Function.Bijective fun g : a ⟶ b ⊗ S.label => E.mapLeft b g (S.left b) := by
  constructor
  · intro g g' h
    have key : ∀ g : a ⟶ b ⊗ S.label,
        E.mapRight _ (ε_ b bᘁ) (stripLeft E bᘁ a b (E.mapLeft b g (S.left b))) =
          E.mapLeft _ (bᘁ ◁ g ≫ (α_ bᘁ b S.label).inv ≫ ε_ b bᘁ ▷ S.label ≫ (λ_ S.label).hom)
            S.state := by
      intro g
      rw [stripLeft_mapLeft, S.stripLeft_left, E.mapRight_mapLeft, E.mapRight_mapLeft,
        ← S.left_natural, S.left_unit]
      simp only [E.mapLeft_comp]
    have h' := (S.bijective _).1 ((key g).symm.trans ((congrArg
      (fun t => E.mapRight _ (ε_ b bᘁ) (stripLeft E bᘁ a b t)) h).trans (key g')))
    rw [← bend_unbend g, ← bend_unbend g', h']
  · intro e
    obtain ⟨g, hg⟩ := (S.bijective _).2 (E.mapRight _ (ε_ b bᘁ) (stripLeft E bᘁ a b e))
    refine ⟨((λ_ a).inv ≫ η_ b bᘁ ▷ a ≫ (α_ b bᘁ a).hom) ≫ b ◁ g, ?_⟩
    dsimp only at hg ⊢
    rw [E.mapLeft_comp, State.left, ← E.mapRight_mapLeft, ← stripLeft_mapLeft, hg,
      stripLeft_mapRight, stripLeft_stripLeft, ← E.mapRight_comp]
    simp only [E.mapRight_mapLeft, ← E.mapRight_comp, ← E.mapLeft_comp]
    rw [show ((λ_ a).inv ≫ η_ b bᘁ ▷ a ≫ (α_ b bᘁ a).hom) ≫ (α_ b bᘁ a).inv =
      (λ_ a).inv ≫ η_ b bᘁ ▷ a by simp, E.mapLeft_comp, ← E.mapRight_mapLeft,
      ← stripLeft_slide, stripLeft_unit, ← E.mapRight_comp, E.mapRight_mapLeft,
      ← E.mapRight_comp, ← E.mapLeft_comp, ExactPairing.evaluation_coevaluation_assoc]
    simp [E.mapLeft_id, E.mapRight_id]

/-- The morphism that carries the state pulled from the left to the one pulled from the right. -/
def State.crossing (b : C) : S.label ⊗ b ⟶ b ⊗ S.label :=
  ((S.bijective_mapLeft_left _ b).2 (S.right b)).choose

theorem State.mapLeft_crossing (b : C) :
    E.mapLeft b (S.crossing b) (S.left b) = S.right b :=
  ((S.bijective_mapLeft_left _ b).2 (S.right b)).choose_spec

/-- A string from the right passes the state pulled from the left by the crossing. -/
theorem State.stripRight_left (y c : C) :
    stripRight E y _ _ (S.left c) =
      E.mapLeft _ ((α_ c S.label y).hom ≫ c ◁ S.crossing y ≫ (α_ c y S.label).inv)
        (S.left (c ⊗ y)) := by
  have h : stripRight E y S.label (𝟙_ C) S.state =
      E.mapRight _ (λ_ y).inv (E.mapLeft y (S.crossing y) (S.left y)) := by
    rw [S.mapLeft_crossing, State.right, ← E.mapRight_comp, Iso.hom_inv_id, E.mapRight_id]
  conv_lhs => rw [State.left, stripRight_mapRight, stripRight_stripLeft, h, stripLeft_mapRight,
    stripLeft_mapLeft, S.stripLeft_left]
  simp only [E.mapRight_mapLeft, ← E.mapRight_comp, ← E.mapLeft_comp]
  rw [show (c ◁ (λ_ y).inv ≫ (α_ c (𝟙_ C) y).inv) ≫ (ρ_ c).hom ▷ y = 𝟙 _ by monoidal,
    E.mapRight_id]

/-- The crossings form a lax half-braiding. -/
def State.laxHalfBraiding : LaxHalfBraiding S.label where
  β := S.crossing
  naturality {b b'} f := (S.bijective_mapLeft_left _ b').1 <| by
    dsimp only
    rw [E.mapLeft_comp, E.mapLeft_comp, S.mapLeft_crossing, S.right_natural, S.left_natural,
      ← E.mapRight_mapLeft, S.mapLeft_crossing]
  monoidal x y := (S.bijective_mapLeft_left _ _).1 <| by
    dsimp only
    rw [S.mapLeft_crossing]
    conv_lhs => rw [State.right, stripRight_tensor]
    have h : stripRight E x S.label (𝟙_ C) S.state =
        E.mapRight _ (λ_ x).inv (E.mapLeft x (S.crossing x) (S.left x)) := by
      rw [S.mapLeft_crossing, State.right, ← E.mapRight_comp, Iso.hom_inv_id, E.mapRight_id]
    rw [h, stripRight_mapRight, stripRight_mapLeft, S.stripRight_left]
    simp only [E.mapRight_mapLeft, ← E.mapRight_comp, ← E.mapLeft_comp]
    rw [show ((λ_ x).inv ▷ y ≫ (α_ (𝟙_ C) x y).hom) ≫ (λ_ (x ⊗ y)).hom = 𝟙 _ by monoidal,
      E.mapRight_id]
  unit := (S.bijective_mapLeft_left _ _).1 <| by
    dsimp only
    rw [S.mapLeft_crossing, S.left_unit, ← E.mapLeft_comp, S.right_unit]
    simp

end Bend

section Center

variable [RightRigidCategory C] [LeftRigidCategory C]

/-- The object of the centre of a universal state. -/
def State.centerObj : DrinfeldCenter C :=
  DrinfeldCenter.mk S.label S.laxHalfBraiding.toHalfBraiding

theorem State.mapLeft_passage (x y a b : C) (g : a ⟶ b ⊗ S.label) :
    E.mapLeft _ ((x ◁ g) ▷ y ≫ passage S.centerObj x y b) (S.left ((x ⊗ b) ⊗ y)) =
      pairStrip E x y a b (E.mapLeft b g (S.left b)) := by
  rw [pairStrip_eq, stripLeft_mapLeft, stripRight_mapLeft, S.stripLeft_left,
    stripRight_mapLeft, S.stripRight_left, ← E.mapLeft_comp, ← E.mapLeft_comp, Category.assoc]
  rfl

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C]

/-- The excitation of that object is the given one. -/
def State.iso : centerExcitation S.centerObj k ≅ E := by
  let e : ∀ a b, (a ⟶ b ⊗ S.label) ≃ₗ[k] E.obj a b := fun a b =>
    LinearEquiv.ofBijective ((E.mapLeft b).flip (S.left b)) (S.bijective_mapLeft_left a b)
  have hL : ∀ {a a' : C} (b : C) (f : a' ⟶ a) (g : a ⟶ b ⊗ S.label),
      e a' b (f ≫ g) = E.mapLeft b f (e a b g) := fun b f g => E.mapLeft_comp b f g _
  have hR : ∀ (a : C) {b b' : C} (f : b ⟶ b') (g : a ⟶ b ⊗ S.label),
      e a b' (g ≫ f ▷ S.label) = E.mapRight a f (e a b g) := fun a b b' f g => by
    change E.mapLeft b' (g ≫ f ▷ S.label) (S.left b') =
      E.mapRight a f (E.mapLeft b g (S.left b))
    rw [E.mapLeft_comp, S.left_natural, E.mapRight_mapLeft]
  have hS : ∀ (p : C × Cᴹᵒᵖ) (a b : C) (g : a ⟶ b ⊗ S.label),
      e _ _ ((centerExcitation S.centerObj k).strip p a b g) = E.strip p a b (e a b g) :=
    fun p a b g => S.mapLeft_passage p.1 p.2.unmop a b g
  exact
    { hom :=
        { app := fun a b => (e a b).toLinearMap
          mapLeft_app := fun b f g => hL b f g
          mapRight_app := fun a _ _ f g => hR a f g
          strip_app := hS }
      inv :=
        { app := fun a b => (e a b).symm.toLinearMap
          mapLeft_app := fun {a a'} b f z => (e a' b).symm_apply_eq.2
            ((congrArg (E.mapLeft b f) ((e a b).apply_symm_apply z).symm).trans
              (hL b f ((e a b).symm z)).symm)
          mapRight_app := fun a {b b'} f z => (e a b').symm_apply_eq.2
            ((congrArg (E.mapRight a f) ((e a b).apply_symm_apply z).symm).trans
              (hR a f ((e a b).symm z)).symm)
          strip_app := fun p a b z => (e _ _).symm_apply_eq.2
            ((congrArg (E.strip p a b) ((e a b).apply_symm_apply z).symm).trans
              (hS p a b ((e a b).symm z)).symm) }
      hom_inv_id := BoundaryExcitation.Hom.ext (funext₂ fun a b => LinearMap.ext fun g =>
        (e a b).symm_apply_apply g)
      inv_hom_id := BoundaryExcitation.Hom.ext (funext₂ fun a b => LinearMap.ext fun z =>
        (e a b).apply_symm_apply z) }

end Center

/-- Every excitation on the trivial wall has a universal state. -/
theorem nonempty_state [IsAlgClosed k] [IsFiniteAbelian k C] [IsSemisimple C]
    (E : BoundaryExcitation k (C × Cᴹᵒᵖ) C) : Nonempty (State E) := by
  obtain ⟨R, x, hx⟩ := BoundaryStrip.exists_representing k
    ((BoundaryStrip.excitationProfunctor E).obj (𝟙_ C))
    (fun {_ _} r f => ModuleCat.hom_ext ((E.mapLeft (𝟙_ C)).map_smul r f))
  exact ⟨⟨R, x, hx⟩⟩

variable (k C) in
/-- Every excitation on the trivial wall comes from the centre. -/
instance centerExcitationFunctor_essSurj [IsAlgClosed k] [IsFiniteAbelian k C] [IsSemisimple C]
    [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    (centerExcitationFunctor C k).EssSurj where
  mem_essImage E := by
    obtain ⟨S⟩ := nonempty_state E
    exact ⟨S.centerObj, ⟨S.iso⟩⟩

end StringNet.BulkFusion
