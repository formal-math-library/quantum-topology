/-
The transposed adjunctions of the internal Hom and of the internal co-Hom.
-/
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.Lemmas.TensorCat.Dual.CoHom
import Canon.Lemmas.TensorCat.Dual.HomPairing

/-!
# The transposed adjunctions of the internal Hom and the internal co-Hom

Let a monoidal category `A` act on the left on `M`, with a choice `ih` of internal Homs
`Hom(m₁, m)` in `A`, and let a monoidal category `B` act on the right on `M`, with a choice
`ch` of internal co-Homs `⟨m₁, m⟩` in `B`. When the acting objects have left duals, the
defining bijections of the internal Hom and of the internal co-Hom can be transposed:

* `TensorCat.ihomTransposeEquiv ih a a' m₁ m : (m₁ ⟶ a' ⊙ₗ m) ≃ (a ⟶ Hom(m₁, m))`, for a
  left dual `a'` of `a`. For the opposite category of `M`, on which `A` acts on the right
  through left duals, these are the bijections of an adjunction between `a ↦ a' ⊙ₗ m` and
  `m₁ ↦ Hom(m₁, m)`: they are natural in `m₁` (`ihomTransposeEquiv_comp`) and in `a`, for a
  morphism and its mate (`ihomTransposeEquiv_mate`). The counit is the transposed
  evaluation `TensorCat.pairingEv ih m₁ m H' : m₁ ⟶ H' ⊙ₗ m`, for a left dual `H'` of
  `Hom(m₁, m)`; it commutes with the right lineator of the internal Hom
  (`pairingEv_ihomRightLineator`). The unit of the internal Hom `Hom(m, m)` is matched with
  the unit constraint (`ihomTransposeEquiv_eq_unit`); for the left dual of the unit object
  chosen by a left rigid structure this is `ihomTransposeEquiv_leftDualUnitIso`, and
  `ihomTransposeEquiv_id_comp_ihomPre_unit` is the form met in the unit of the adjunction.
* `TensorCat.cohomTransposeEquiv ch b b' m' m₁ : (⟨m', m₁⟩ ⟶ b) ≃ (m₁ ⊙ᵣ b' ⟶ m')`, for a
  left dual `b'` of `b`. For the opposite category of `M`, on which `B` acts on the left
  through left duals, these are the bijections of an adjunction between `m' ↦ ⟨m', m₁⟩` and
  `b ↦ m₁ ⊙ᵣ b'`: they are natural in `m'` (`cohomTransposeEquiv_map`) and in `b`, for a
  morphism and its mate (`cohomTransposeEquiv_mate`). The unit is the transposed
  coevaluation `TensorCat.pairingCoev ch m₂ m K' : m ⊙ᵣ K' ⟶ m₂`, for a left dual `K'` of
  `⟨m₂, m⟩`.

Everything is stated in `M`, for arbitrary exact pairings; a mate of `f : c ⟶ a` is a
morphism `f' : a' ⟶ c'` of the duals with `c ◁ f' ≫ ε_ c' c = f ▷ a' ≫ ε_ a' a`.
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat

section Left

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction A M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)

open MonoidalLeftAction Ostrik

/-- The bijection between the morphisms `m₁ ⟶ a' ⊙ₗ m` and the morphisms `a ⟶ Hom(m₁, m)`,
for a left dual `a'` of `a`: a morphism `m₁ ⟶ a' ⊙ₗ m` corresponds to a morphism
`a ⊙ₗ m₁ ⟶ m`, and this to a morphism into the internal Hom. -/
def ihomTransposeEquiv (a a' : A) [ExactPairing a' a] (m₁ m : M) :
    (m₁ ⟶ a' ⊙ₗ m) ≃ (a ⟶ (ih m₁ m).obj) :=
  ((actionLeftAdjunction M a' a).homEquiv m₁ m).symm.trans ((ih m₁ m).homEquiv a)

/-- The morphism `a ⟶ Hom(m₁, m)` matched with `g : m₁ ⟶ a' ⊙ₗ m` is the one whose
evaluation is `g` acted on by `a`, followed by the counit `a ⊙ₗ a' ⊙ₗ m ⟶ m`. -/
theorem ihomTransposeEquiv_ev (a a' : A) [ExactPairing a' a] {m₁ m : M} (g : m₁ ⟶ a' ⊙ₗ m) :
    ihomTransposeEquiv ih a a' m₁ m g ⊵ₗ m₁ ≫ (ih m₁ m).ev =
      a ⊴ₗ g ≫ actionLeftCounit a a' m := by
  have h : ((actionLeftAdjunction M a' a).homEquiv m₁ m).symm g =
      a ⊴ₗ g ≫ actionLeftCounit a a' m :=
    Adjunction.homEquiv_counit (adj := actionLeftAdjunction M a' a) (X := m₁) (Y := m)
      (g := g)
  exact (InternalHom.homEquiv_actionHomLeft_comp_ev (ih m₁ m) _).trans h

/-- The morphism `m₁ ⟶ a' ⊙ₗ m` matched with `φ : a ⟶ Hom(m₁, m)` is the unit
`m₁ ⟶ a' ⊙ₗ a ⊙ₗ m₁` followed by the evaluation of `φ` acted on by `a'`. -/
theorem ihomTransposeEquiv_symm_apply (a a' : A) [ExactPairing a' a] {m₁ m : M}
    (φ : a ⟶ (ih m₁ m).obj) :
    (ihomTransposeEquiv ih a a' m₁ m).symm φ =
      ((λₗ m₁).inv ≫ η_ a' a ⊵ₗ m₁ ≫ (αₗ a' a m₁).hom) ≫ a' ⊴ₗ (φ ⊵ₗ m₁ ≫ (ih m₁ m).ev) := by
  change (actionLeftAdjunction M a' a).homEquiv m₁ m (((ih m₁ m).homEquiv a).symm φ) = _
  rw [InternalHom.homEquiv_symm_apply]
  rfl

/-- The bijection `ihomTransposeEquiv` is natural in the first variable of the internal
Hom. -/
theorem ihomTransposeEquiv_comp (a a' : A) [ExactPairing a' a] {m₁ m₁' m : M} (h : m₁' ⟶ m₁)
    (g : m₁ ⟶ a' ⊙ₗ m) :
    ihomTransposeEquiv ih a a' m₁' m (h ≫ g) =
      ihomTransposeEquiv ih a a' m₁ m g ≫ ihomPre ih h m := by
  apply (ih m₁' m).hom_ext_ev
  rw [ihomTransposeEquiv_ev, comp_actionHomLeft, Category.assoc, ihomPre_ev,
    ← action_exchange_assoc, ihomTransposeEquiv_ev, actionHomRight_comp, Category.assoc]

/-- The bijections `ihomTransposeEquiv` for two objects and their duals are intertwined by a
morphism `f : c ⟶ a` and a morphism `f' : a' ⟶ c'` of the duals that is its mate. -/
theorem ihomTransposeEquiv_mate {a a' c c' : A} [ExactPairing a' a] [ExactPairing c' c]
    (f : c ⟶ a) (f' : a' ⟶ c') (hf : c ◁ f' ≫ ε_ c' c = f ▷ a' ≫ ε_ a' a) {m₁ m : M}
    (g : m₁ ⟶ a' ⊙ₗ m) :
    ihomTransposeEquiv ih c c' m₁ m (g ≫ f' ⊵ₗ m) =
      f ≫ ihomTransposeEquiv ih a a' m₁ m g := by
  apply (ih m₁ m).hom_ext_ev
  rw [ihomTransposeEquiv_ev, comp_actionHomLeft, Category.assoc, ihomTransposeEquiv_ev,
    actionHomRight_comp, Category.assoc, ← actionLeftCounit_mate f f' hf,
    action_exchange_assoc]

/-- The transpose `m₁ ⟶ H' ⊙ₗ m` of the evaluation `Hom(m₁, m) ⊙ₗ m₁ ⟶ m` of the internal
Hom, for a left dual `H'` of `Hom(m₁, m)`. -/
def pairingEv (m₁ m : M) (H' : A) [ExactPairing H' (ih m₁ m).obj] : m₁ ⟶ H' ⊙ₗ m :=
  ((λₗ m₁).inv ≫ η_ H' (ih m₁ m).obj ⊵ₗ m₁ ≫ (αₗ H' (ih m₁ m).obj m₁).hom) ≫
    H' ⊴ₗ (ih m₁ m).ev

/-- The transposed evaluation is matched with the identity of the internal Hom. -/
theorem ihomTransposeEquiv_symm_id (m₁ m : M) (H' : A) [ExactPairing H' (ih m₁ m).obj] :
    (ihomTransposeEquiv ih (ih m₁ m).obj H' m₁ m).symm (𝟙 _) = pairingEv ih m₁ m H' := by
  rw [ihomTransposeEquiv_symm_apply, id_actionHomLeft, Category.id_comp]
  rfl

/-- The transposed evaluation is matched with the identity of the internal Hom. -/
theorem ihomTransposeEquiv_pairingEv (m₁ m : M) (H' : A) [ExactPairing H' (ih m₁ m).obj] :
    ihomTransposeEquiv ih (ih m₁ m).obj H' m₁ m (pairingEv ih m₁ m H') = 𝟙 _ := by
  rw [← ihomTransposeEquiv_symm_id, Equiv.apply_symm_apply]

/-- A morphism `h : m ⟶ u' ⊙ₗ m`, for a left dual `u'` of the unit object, that is carried to
the unit constraint by the counit, is matched with the unit of the internal Hom. -/
theorem ihomTransposeEquiv_eq_unit (u' : A) [ExactPairing u' (𝟙_ A)] (m : M)
    (h : m ⟶ u' ⊙ₗ m) (hh : 𝟙_ A ⊴ₗ h ≫ actionLeftCounit (𝟙_ A) u' m = (λₗ m).hom) :
    ihomTransposeEquiv ih (𝟙_ A) u' m m h = (ih m m).unit := by
  apply (ih m m).hom_ext_ev
  rw [ihomTransposeEquiv_ev, hh, InternalHom.unit_ev]

/-- The transposed evaluation followed by the counit is the evaluation. -/
theorem actionHomRight_pairingEv_comp_actionLeftCounit (m₁ m : M) (H' : A)
    [ExactPairing H' (ih m₁ m).obj] :
    (ih m₁ m).obj ⊴ₗ pairingEv ih m₁ m H' ≫ actionLeftCounit (ih m₁ m).obj H' m =
      (ih m₁ m).ev := by
  have h := ihomTransposeEquiv_ev ih (ih m₁ m).obj H' (pairingEv ih m₁ m H')
  rw [ihomTransposeEquiv_pairingEv, id_actionHomLeft, Category.id_comp] at h
  exact h.symm

/-- The transposed evaluations commute with the right lineator of the internal Hom: for a
left dual `a'` of `a`, the transposed evaluation of `Hom(a' ⊙ₗ m₁, m)` is that of
`Hom(m₁, m)` acted on by `a'`, followed by the mate `ρ'` of an inverse `ρ` of the right
lineator `Hom(m₁, m) ⊗ a ⟶ Hom(a' ⊙ₗ m₁, m)`. -/
theorem pairingEv_ihomRightLineator (a a' : A) [ExactPairing a' a] (m₁ m : M) (H' G' : A)
    [ExactPairing H' (ih m₁ m).obj] [ExactPairing G' (ih (a' ⊙ₗ m₁) m).obj]
    (ρ : (ih (a' ⊙ₗ m₁) m).obj ⟶ (ih m₁ m).obj ⊗ a)
    (hρ : ρ ≫ ihomRightLineator ih a a' m₁ m = 𝟙 _) (ρ' : a' ⊗ H' ⟶ G')
    (hρ' : (ih (a' ⊙ₗ m₁) m).obj ◁ ρ' ≫ ε_ G' (ih (a' ⊙ₗ m₁) m).obj =
      ρ ▷ (a' ⊗ H') ≫ ε_ (a' ⊗ H') ((ih m₁ m).obj ⊗ a)) :
    pairingEv ih (a' ⊙ₗ m₁) m G' =
      a' ⊴ₗ pairingEv ih m₁ m H' ≫ (αₗ a' H' m).inv ≫ ρ' ⊵ₗ m := by
  have key : ihomTransposeEquiv ih ((ih m₁ m).obj ⊗ a) (a' ⊗ H') (a' ⊙ₗ m₁) m
      (a' ⊴ₗ pairingEv ih m₁ m H' ≫ (αₗ a' H' m).inv) = ihomRightLineator ih a a' m₁ m := by
    apply (ih (a' ⊙ₗ m₁) m).hom_ext_ev
    rw [ihomTransposeEquiv_ev, ihomRightLineator_ev, actionHomRight_comp, Category.assoc,
      actionLeftCounit_tensor, tensor_actionHomRight, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, actionLeftCounit_naturality,
      actionHomRight_comp, Category.assoc, actionHomRight_pairingEv_comp_actionLeftCounit]
  apply (ihomTransposeEquiv ih (ih (a' ⊙ₗ m₁) m).obj G' (a' ⊙ₗ m₁) m).injective
  rw [ihomTransposeEquiv_pairingEv, ← Category.assoc, ihomTransposeEquiv_mate ih ρ ρ' hρ',
    key, hρ]

section LeftRigid

variable [LeftRigidCategory A]

/-- For the chosen left dual of the unit object, the unit constraint of the action followed by
the comparison of the unit object with its dual is matched with the unit of the internal
Hom. -/
theorem ihomTransposeEquiv_leftDualUnitIso (m : M) :
    @ihomTransposeEquiv A _ _ M _ _ ih (𝟙_ A) _
        (@HasLeftDual.exact A _ _ _ (LeftRigidCategory.leftDual _)) m m
        ((λₗ m).inv ≫ (leftDualUnitIso A).inv ⊵ₗ m) = (ih m m).unit := by
  have h := @ihomTransposeEquiv_mate A _ _ M _ _ ih (𝟙_ A) (𝟙_ A) (𝟙_ A) _ exactPairingUnit
    (@HasLeftDual.exact A _ _ _ (LeftRigidCategory.leftDual _)) (𝟙 _) (leftDualUnitIso A).inv
    areMates_leftDualUnitIso_inv m m (λₗ m).inv
  rw [h, Category.id_comp]
  exact ihomTransposeEquiv_eq_unit ih (𝟙_ A) m _ (actionLeftCounit_unit m)

/-- The morphism `𝟙 ⟶ Hom(ᘁ𝟙 ⊙ₗ m, m)` matched with the identity, followed by the morphism
induced by the unit constraint of the action and the comparison of the unit object with its
dual, is the unit of the internal Hom. -/
theorem ihomTransposeEquiv_id_comp_ihomPre_unit (m : M) :
    @ihomTransposeEquiv A _ _ M _ _ ih (𝟙_ A) _
        (@HasLeftDual.exact A _ _ _ (LeftRigidCategory.leftDual _)) _ m (𝟙 _) ≫
        ihomPre ih ((λₗ m).inv ≫ (leftDualUnitIso A).inv ⊵ₗ m) m = (ih m m).unit := by
  rw [← ihomTransposeEquiv_comp, Category.comp_id]
  exact ihomTransposeEquiv_leftDualUnitIso ih m

end LeftRigid

end Left

section Right

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M] (ch : ∀ m₁ m : M, CoHom B m₁ m)

open MonoidalRightAction

/-- The bijection between the morphisms `⟨m', m₁⟩ ⟶ b` and the morphisms `m₁ ⊙ᵣ b' ⟶ m'`,
for a left dual `b'` of `b`: a morphism out of the internal co-Hom corresponds to a morphism
`m₁ ⟶ m' ⊙ᵣ b`, and this to a morphism `m₁ ⊙ᵣ b' ⟶ m'`. -/
def cohomTransposeEquiv (b b' : B) [ExactPairing b' b] (m' m₁ : M) :
    ((ch m' m₁).obj ⟶ b) ≃ (m₁ ⊙ᵣ b' ⟶ m') :=
  ((ch m' m₁).homEquiv b).symm.trans (actionRightHomEquiv b b' m₁ m').symm

/-- The morphism `m₁ ⊙ᵣ b' ⟶ m'` matched with `φ : ⟨m', m₁⟩ ⟶ b` is the coevaluation followed
by `φ`, acted on by `b'`, followed by the counit `(m' ⊙ᵣ b) ⊙ᵣ b' ⟶ m'`. -/
theorem cohomTransposeEquiv_apply (b b' : B) [ExactPairing b' b] {m' m₁ : M}
    (φ : (ch m' m₁).obj ⟶ b) :
    cohomTransposeEquiv ch b b' m' m₁ φ =
      ((ch m' m₁).coev ≫ m' ⊴ᵣ φ) ⊵ᵣ b' ≫ actionRightCounit b b' m' := by
  change (actionRightHomEquiv b b' m₁ m').symm (((ch m' m₁).homEquiv b).symm φ) = _
  rw [actionRightHomEquiv_symm_apply, CoHom.homEquiv_symm_apply]

/-- The bijection `cohomTransposeEquiv` is natural in the first variable of the internal
co-Hom. -/
theorem cohomTransposeEquiv_map (b b' : B) [ExactPairing b' b] {m' m'' : M} (h : m' ⟶ m'')
    (m₁ : M) (φ : (ch m' m₁).obj ⟶ b) :
    cohomTransposeEquiv ch b b' m'' m₁ (CoHom.map ch h (𝟙 m₁) ≫ φ) =
      cohomTransposeEquiv ch b b' m' m₁ φ ≫ h := by
  rw [cohomTransposeEquiv_apply, cohomTransposeEquiv_apply, actionHomRight_comp,
    CoHom.coev_map_id_right_assoc, ← action_exchange, comp_actionHomLeft,
    comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc,
    actionRightCounit_naturality, Category.assoc, Category.assoc]

/-- The bijections `cohomTransposeEquiv` for two objects and their duals are intertwined by a
morphism `g : b ⟶ c` and a morphism `g' : c' ⟶ b'` of the duals that is its mate. -/
theorem cohomTransposeEquiv_mate {b b' c c' : B} [ExactPairing b' b] [ExactPairing c' c]
    (g : b ⟶ c) (g' : c' ⟶ b') (hg : b ◁ g' ≫ ε_ b' b = g ▷ c' ≫ ε_ c' c) {m' m₁ : M}
    (φ : (ch m' m₁).obj ⟶ b) :
    cohomTransposeEquiv ch c c' m' m₁ (φ ≫ g) =
      m₁ ⊴ᵣ g' ≫ cohomTransposeEquiv ch b b' m' m₁ φ := by
  rw [cohomTransposeEquiv_apply, cohomTransposeEquiv_apply, actionHomRight_comp,
    ← Category.assoc, comp_actionHomLeft, Category.assoc, actionRightCounit_mate g g' hg,
    action_exchange_assoc]

/-- The transpose `m ⊙ᵣ K' ⟶ m₂` of the coevaluation `m ⟶ m₂ ⊙ᵣ ⟨m₂, m⟩` of the internal
co-Hom, for a left dual `K'` of `⟨m₂, m⟩`. -/
def pairingCoev (m₂ m : M) (K' : B) [ExactPairing K' (ch m₂ m).obj] : m ⊙ᵣ K' ⟶ m₂ :=
  (ch m₂ m).coev ⊵ᵣ K' ≫ actionRightCounit (ch m₂ m).obj K' m₂

/-- The transposed coevaluation is matched with the identity of the internal co-Hom. -/
theorem cohomTransposeEquiv_id (m₂ m : M) (K' : B) [ExactPairing K' (ch m₂ m).obj] :
    cohomTransposeEquiv ch (ch m₂ m).obj K' m₂ m (𝟙 _) = pairingCoev ch m₂ m K' := by
  rw [cohomTransposeEquiv_apply, actionHomRight_id, Category.comp_id]
  rfl

end Right

end TensorCat
