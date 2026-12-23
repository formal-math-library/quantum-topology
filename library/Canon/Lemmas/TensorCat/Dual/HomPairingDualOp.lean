/-
The internal Hom pairing of a bimodule category with its dual opposite.
-/
import Canon.Lemmas.TensorCat.Dual.DualOpBimodule
import Canon.Lemmas.TensorCat.Dual.HomPairing
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.Finite.Opposite
import Canon.Lemmas.TensorCat.LaxLineator
import Canon.TensorCat.BimoduleBalanced

/-!
# The internal Hom pairing with the dual opposite

Let `M` be a bimodule category, with a rigid monoidal category `A` acting on the left and a
left rigid monoidal category `B` acting on the right, and let `ih` be a choice of internal
Homs `Hom(m₁, m)` in `A`. The opposite category `Mᵒᵖ` is a bimodule category with `B` acting
on the left and `A` on the right, by left duals (`TensorCat.dualOpBimoduleCategory`). This
file makes the internal Hom a pairing of `M` with `Mᵒᵖ` with values in `A`:

* `TensorCat.Ostrik.homPairing ih h`: the functor `(m, op m₁) ↦ Hom(m₁, m)` is balanced over
  `B`, with balancing `Hom(m₁, m ⊙ᵣ b) ≅ Hom(m₁ ⊙ᵣ ᘁb, m)`;
* `TensorCat.Ostrik.homPairingLeftLinear`, `TensorCat.Ostrik.homPairingRightLinear`: it is
  left linear in `m`, by `a ⊗ Hom(m₁, m) ≅ Hom(m₁, a ⊙ₗ m)`, and right linear in `op m₁`, by
  `Hom(m₁, m) ⊗ a ≅ Hom(ᘁa ⊙ₗ m₁, m)`;
* `TensorCat.Ostrik.homPairing_isBimoduleBalanced`: these structures are compatible;
* `TensorCat.Ostrik.homPairingAdjunction`: for every `m₁` the functor `m ↦ Hom(m₁, m)` is
  right adjoint to `a ↦ a ⊙ₗ m₁`, with counit the evaluation.

The first part states the laws in `M`, for the chosen left duals `ᘁb` of Mathlib: the laws
for arbitrary exact pairings of `Canon.Lemmas.TensorCat.Dual.HomPairing` are specialised, and
the left dual of a tensor product or of the unit object is compared with the tensor product
of the left duals or with the unit object.
-/

universe w v u

open CategoryTheory MonoidalCategory Opposite

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat.Ostrik

section Rigid

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [BimoduleCategory A B M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)

section Balancing

variable [LeftRigidCategory B]

/-- The balancing of the internal Hom for the chosen left duals is natural in the three
variables. -/
theorem ihomBalancing_leftDual_naturality {m m' : M} (f : m ⟶ m') {c c' : B} (g : c ⟶ c')
    {m₁ m₁' : M} (h : m₁' ⟶ m₁) :
    ihomMap (ih m₁) (f ⊵ᵣ c ≫ m' ⊴ᵣ g) ≫ ihomPre ih h (m' ⊙ᵣ c') ≫
        ihomBalancing ih c' (ᘁc' : B) m₁' m' =
      ihomBalancing ih c (ᘁc : B) m₁ m ≫ ihomMap (ih (m₁ ⊙ᵣ (ᘁc : B))) f ≫
        ihomPre ih (h ⊵ᵣ (ᘁc' : B) ≫ m₁ ⊴ᵣ (ᘁg)) m' := by
  rw [ihomMap_comp, Category.assoc, ihomBalancing_ihomPre,
    ihomBalancing_mate_assoc ih g (ᘁg) (leftAdjointMate_comp_evaluation g),
    ihomBalancing_ihomMap_assoc, ihomPre_comp]

/-- The balancing of the internal Hom for the chosen left duals is compatible with the
associators: the left dual of a tensor product is compared with the tensor product of the
left duals. -/
theorem ihomBalancing_leftDual_tensor (c c' : B) (m₁ m : M) :
    ihomMap (ih m₁) (αᵣ m c c').hom ≫ ihomBalancing ih c' (ᘁc' : B) m₁ (m ⊙ᵣ c) ≫
        ihomBalancing ih c (ᘁc : B) (m₁ ⊙ᵣ (ᘁc' : B)) m =
      ihomBalancing ih (c ⊗ c') (ᘁ(c ⊗ c') : B) m₁ m ≫
        ihomPre ih ((αᵣ m₁ (ᘁc' : B) (ᘁc : B)).inv ≫ m₁ ⊴ᵣ (leftDualTensorIso c c').inv) m := by
  rw [ihomPre_comp, ← reassoc_of% (ihomBalancing_mate ih (𝟙 (c ⊗ c'))
      (leftDualTensorIso c c').inv (areMates_leftDualTensorIso_inv c c') m₁ m),
    MonoidalRightAction.actionHomRight_id, ihomMap_id, Category.id_comp]
  exact ihomBalancing_tensor ih c (ᘁc : B) c' (ᘁc' : B) m₁ m

/-- The balancing of the internal Hom for the chosen left dual of the unit object is induced
by the right unitors. -/
theorem ihomBalancing_leftDual_unit (m₁ m : M) :
    @ihomBalancing A B M _ _ _ _ _ _ _ _ ih (𝟙_ B) _
        (@HasLeftDual.exact B _ _ _ (LeftRigidCategory.leftDual _)) m₁ m ≫
        ihomPre ih ((ρᵣ m₁).inv ≫ m₁ ⊴ᵣ (leftDualUnitIso B).inv) m =
      ihomMap (ih m₁) (ρᵣ m).hom := by
  rw [ihomPre_comp, ← reassoc_of% (ihomBalancing_mate ih (𝟙 (𝟙_ B)) (leftDualUnitIso B).inv
      areMates_leftDualUnitIso_inv m₁ m),
    MonoidalRightAction.actionHomRight_id, ihomMap_id, Category.id_comp]
  exact ihomBalancing_unit ih m₁ m

end Balancing

section RightLineator

variable [LeftRigidCategory A]

/-- The right lineator of the internal Hom for the chosen left duals is natural in the
acting object. -/
theorem ihomRightLineator_leftDual_naturality (m₁ m : M) {a a' : A} (g : a ⟶ a') :
    (ih m₁ m).obj ◁ g ≫ ihomRightLineator ih a' (ᘁa' : A) m₁ m =
      ihomRightLineator ih a (ᘁa : A) m₁ m ≫ ihomPre ih ((ᘁg) ⊵ₗ m₁) m :=
  ihomRightLineator_mate ih g (ᘁg) (leftAdjointMate_comp_evaluation g) m₁ m

/-- The right lineator of the internal Hom for the chosen left duals is compatible with the
associators: the left dual of a tensor product is compared with the tensor product of the
left duals. -/
theorem ihomRightLineator_leftDual_tensor (a c : A) (m₁ m : M) :
    ihomRightLineator ih (a ⊗ c) (ᘁ(a ⊗ c) : A) m₁ m ≫
        ihomPre ih ((αₗ (ᘁc : A) (ᘁa : A) m₁).inv ≫ (leftDualTensorIso a c).inv ⊵ₗ m₁) m =
      (α_ (ih m₁ m).obj a c).inv ≫ ihomRightLineator ih a (ᘁa : A) m₁ m ▷ c ≫
        ihomRightLineator ih c (ᘁc : A) ((ᘁa : A) ⊙ₗ m₁) m := by
  rw [ihomPre_comp, ← reassoc_of% (ihomRightLineator_mate ih (𝟙 (a ⊗ c))
      (leftDualTensorIso a c).inv (areMates_leftDualTensorIso_inv a c) m₁ m),
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact ihomRightLineator_tensor ih a (ᘁa : A) c (ᘁc : A) m₁ m

/-- The right lineator of the internal Hom for the chosen left dual of the unit object is
the right unitor. -/
theorem ihomRightLineator_leftDual_unit (m₁ m : M) :
    @ihomRightLineator A _ _ M _ _ ih (𝟙_ A) _
        (@HasLeftDual.exact A _ _ _ (LeftRigidCategory.leftDual _)) m₁ m ≫
        ihomPre ih ((λₗ m₁).inv ≫ (leftDualUnitIso A).inv ⊵ₗ m₁) m =
      (ρ_ (ih m₁ m).obj).hom := by
  rw [ihomPre_comp, ← reassoc_of% (ihomRightLineator_mate ih (𝟙 (𝟙_ A)) (leftDualUnitIso A).inv
      areMates_leftDualUnitIso_inv m₁ m),
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact ihomRightLineator_unit ih m₁ m

end RightLineator

section Isos

/-- The lineator of the internal Hom functor at an object with a right dual, as an
isomorphism. -/
noncomputable def ihomLeftLineatorIso [RightRigidCategory A] {m₁ : M}
    (ih₁ : ∀ m : M, InternalHom A m₁ m) (X : A) (m : M) :
    X ⊗ (ih₁ m).obj ≅ (ih₁ (X ⊙ₗ m)).obj :=
  @asIso _ _ _ _ (tau ih₁ X m) (isIso_tau ih₁ X (Xᘁ) m)

/-- The right lineator of the internal Hom for the chosen left dual, as an isomorphism. -/
noncomputable def ihomRightLineatorIso [LeftRigidCategory A] (a : A) (m₁ m : M) :
    (ih m₁ m).obj ⊗ a ≅ (ih ((ᘁa : A) ⊙ₗ m₁) m).obj :=
  @asIso _ _ _ _ (ihomRightLineator ih a (ᘁa : A) m₁ m)
    (isIso_ihomRightLineator ih a (ᘁa : A) m₁ m)

/-- The balancing of the internal Hom for the chosen left dual, as an isomorphism. -/
noncomputable def ihomBalancingIso [LeftRigidCategory B] (b : B) (m₁ m : M) :
    (ih m₁ (m ⊙ᵣ b)).obj ≅ (ih (m₁ ⊙ᵣ (ᘁb : B)) m).obj :=
  @asIso _ _ _ _ (ihomBalancing ih b (ᘁb : B) m₁ m) (isIso_ihomBalancing ih b (ᘁb : B) m₁ m)

/-- The evaluation of the internal Hom after the inverse of the left lineator. -/
theorem ihomLeftLineatorIso_inv_ev [RightRigidCategory A] {m₁ : M}
    (ih₁ : ∀ m : M, InternalHom A m₁ m) (X : A) (m : M) :
    (ihomLeftLineatorIso ih₁ X m).inv ⊵ₗ m₁ ≫ (αₗ X (ih₁ m).obj m₁).hom ≫ X ⊴ₗ (ih₁ m).ev =
      (ih₁ (X ⊙ₗ m)).ev := by
  have h : (ihomLeftLineatorIso ih₁ X m).hom ⊵ₗ m₁ ≫ (ih₁ (X ⊙ₗ m)).ev =
      (αₗ X (ih₁ m).obj m₁).hom ≫ X ⊴ₗ (ih₁ m).ev := tau_ev ih₁ X m
  rw [← h, ← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.inv_hom_id,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

variable [RigidCategory A] [LeftRigidCategory B]

/-- The inverse of the left lineator of the internal Hom is natural in the first variable of
the internal Hom. -/
theorem ihomLeftLineatorIso_inv_ihomPre (X : A) {m₁ m₁' : M} (h : m₁' ⟶ m₁) (m : M) :
    ihomPre ih h (X ⊙ₗ m) ≫ (ihomLeftLineatorIso (ih m₁') X m).inv =
      (ihomLeftLineatorIso (ih m₁) X m).inv ≫ X ◁ ihomPre ih h m := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (tau_ihomPre ih X h m).symm

/-- The inverse of the right lineator of the internal Hom is natural in the second variable
of the internal Hom. -/
theorem ihomRightLineatorIso_inv_ihomMap (c : A) (m₁ : M) {m m' : M} (f : m ⟶ m') :
    ihomMap (ih ((ᘁc : A) ⊙ₗ m₁)) f ≫ (ihomRightLineatorIso ih c m₁ m').inv =
      (ihomRightLineatorIso ih c m₁ m).inv ≫ ihomMap (ih m₁) f ▷ c := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (ihomRightLineator_ihomMap ih c (ᘁc : A) m₁ f).symm

/-- The inverses of the left and of the right lineator of the internal Hom commute, up to the
associator. -/
theorem ihomLeftLineatorIso_inv_ihomRightLineatorIso_inv (X c : A) (m₁ m : M) :
    (ihomLeftLineatorIso (ih ((ᘁc : A) ⊙ₗ m₁)) X m).inv ≫ X ◁ (ihomRightLineatorIso ih c m₁ m).inv =
      (ihomRightLineatorIso ih c m₁ (X ⊙ₗ m)).inv ≫ (ihomLeftLineatorIso (ih m₁) X m).inv ▷ c ≫
        (α_ X (ih m₁ m).obj c).hom := by
  have h : whiskerLeftIso X (ihomRightLineatorIso ih c m₁ m) ≪≫
      ihomLeftLineatorIso (ih ((ᘁc : A) ⊙ₗ m₁)) X m =
      (α_ X (ih m₁ m).obj c).symm ≪≫ whiskerRightIso (ihomLeftLineatorIso (ih m₁) X m) c ≪≫
        ihomRightLineatorIso ih c m₁ (X ⊙ₗ m) :=
    Iso.ext (tau_ihomRightLineator ih X c (ᘁc : A) m₁ m).symm
  simpa using congrArg Iso.inv h

/-- The inverse of the left lineator and the balancing of the internal Hom commute, up to the
middle associator. -/
theorem ihomBalancingIso_hom_ihomLeftLineatorIso_inv (X : A) (b : B) (m₁ m : M) :
    (ihomBalancingIso ih b m₁ (X ⊙ₗ m)).hom ≫
        (ihomLeftLineatorIso (ih (m₁ ⊙ᵣ (ᘁb : B))) X m).inv =
      ihomMap (ih m₁) (BimoduleCategory.middleAssocIso X m b).hom ≫
        (ihomLeftLineatorIso (ih m₁) X (m ⊙ᵣ b)).inv ≫ X ◁ (ihomBalancingIso ih b m₁ m).hom := by
  have key : X ◁ (ihomBalancingIso ih b m₁ m).hom ≫
      (ihomLeftLineatorIso (ih (m₁ ⊙ᵣ (ᘁb : B))) X m).hom =
      (ihomLeftLineatorIso (ih m₁) X (m ⊙ᵣ b)).hom ≫
        ihomMap (ih m₁) (BimoduleCategory.middleAssocIso X m b).inv ≫
          (ihomBalancingIso ih b m₁ (X ⊙ₗ m)).hom :=
    tau_ihomBalancing ih X b (ᘁb : B) m₁ m
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, key, Iso.inv_hom_id_assoc,
    ← Category.assoc, ← ihomMap_comp, Iso.hom_inv_id, ihomMap_id, Category.id_comp]

/-- The inverse of the right lineator and the balancing of the internal Hom commute, up to
the middle associator. -/
theorem ihomBalancingIso_hom_ihomRightLineatorIso_inv (b : B) (c : A) (m₁ m : M) :
    (ihomBalancingIso ih b ((ᘁc : A) ⊙ₗ m₁) m).hom ≫
        ihomPre ih (BimoduleCategory.middleAssocIso (ᘁc : A) m₁ (ᘁb : B)).inv m ≫
          (ihomRightLineatorIso ih c (m₁ ⊙ᵣ (ᘁb : B)) m).inv =
      (ihomRightLineatorIso ih c m₁ (m ⊙ᵣ b)).inv ≫ (ihomBalancingIso ih b m₁ m).hom ▷ c := by
  have key : (ihomBalancingIso ih b m₁ m).hom ▷ c ≫
      (ihomRightLineatorIso ih c (m₁ ⊙ᵣ (ᘁb : B)) m).hom ≫
        ihomPre ih (BimoduleCategory.middleAssocIso (ᘁc : A) m₁ (ᘁb : B)).hom m =
      (ihomRightLineatorIso ih c m₁ (m ⊙ᵣ b)).hom ≫
        (ihomBalancingIso ih b ((ᘁc : A) ⊙ₗ m₁) m).hom :=
    ihomRightLineator_ihomBalancing ih b (ᘁb : B) c (ᘁc : A) m₁ m
  rw [Iso.eq_inv_comp, ← reassoc_of% key,
    ← Category.assoc (ihomPre ih (BimoduleCategory.middleAssocIso (ᘁc : A) m₁ (ᘁb : B)).hom m),
    ← ihomPre_comp, Iso.inv_hom_id, ihomPre_id, Category.id_comp, Iso.hom_inv_id,
    Category.comp_id]

end Isos

end Rigid

section Pairing

attribute [local instance] opLinear dualOpLeftAction dualOpRightAction dualOpBimoduleCategory

variable {k : Type w} [Field k] {A B M : Type u} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [RigidCategory A] [Category.{v} B] [MonoidalCategory B]
  [LeftRigidCategory B] [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [MonoidalRightAction B M] [BimoduleCategory A B M] (ih : ∀ m₁ m : M, InternalHom A m₁ m)
  (h : IsRightExactBilinear k (ihomFunctor ih))

/-- The internal Hom pairing `(m, op m₁) ↦ Hom(m₁, m)` of a bimodule category `M` with its dual
opposite, as a balanced functor over the category `B` acting on the right of `M`; it is
assumed right exact linear in each variable. Its balancing at `(m, b, op m₁)` is the
isomorphism `Hom(m₁, m ⊙ᵣ b) ≅ Hom(m₁ ⊙ᵣ ᘁb, m)`. -/
noncomputable def homPairing : BalancedFunctor k B M Mᵒᵖ A where
  functor := ihomFunctor ih
  isRightExactBilinear := h
  balancing m b n := ihomBalancingIso ih b n.unop m
  balancing_naturality {m m' c c' n n'} f g h := by
    rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def]
    exact ihomBalancing_leftDual_naturality ih f g h.unop
  pentagon m c c' n := ihomBalancing_leftDual_tensor ih c c' n.unop m
  triangle m n := ihomBalancing_leftDual_unit ih n.unop m

/-- The internal Hom pairing is left linear in its covariant variable: the lineator
`a ⊗ Hom(m₁, m) ≅ Hom(m₁, a ⊙ₗ m)` is the lineator of the internal Hom functor. -/
@[reducible]
noncomputable def homPairingLeftLinear (n : Mᵒᵖ) :
    ((homPairing (B := B) ih h).functor.flip.obj n).LeftLinear A :=
  leftLinearOfLaxLineator _ (fun a m => ihomLeftLineatorIso (ih n.unop) a m)
    (fun f m => tau_naturality_left (ih n.unop) f m)
    (fun a _ _ f => tau_naturality_right (ih n.unop) a f)
    (fun a a' m => tau_associativity (ih n.unop) a a' m)
    (fun m => tau_unitality (ih n.unop) m)

/-- The internal Hom pairing is right linear in its contravariant variable: the lineator
`Hom(m₁, m) ⊗ a ≅ Hom(ᘁa ⊙ₗ m₁, m)` is the right lineator of the internal Hom. -/
@[reducible]
noncomputable def homPairingRightLinear (m : M) :
    ((homPairing (B := B) ih h).functor.obj m).RightLinear A :=
  rightLinearOfLaxLineator _ (fun n a => ihomRightLineatorIso ih a n.unop m)
    (fun n _ _ f => ihomRightLineator_leftDual_naturality ih n.unop m f)
    (fun f a => ihomRightLineator_ihomPre ih a (ᘁa : A) f.unop m)
    (fun n a c => ihomRightLineator_leftDual_tensor ih a c n.unop m)
    (fun n => (ihomRightLineator_leftDual_unit ih n.unop m).symm)

/-- The two linear structures of the internal Hom pairing are compatible with each other and
with the balancing. -/
theorem homPairing_isBimoduleBalanced :
    letI := homPairingLeftLinear (B := B) ih h
    letI := homPairingRightLinear (B := B) ih h
    (homPairing (B := B) ih h).IsBimoduleBalanced A A := by
  refine ⟨fun a m {n n'} g => ?_, fun {m m'} f n c => ?_, fun a m n c => ?_,
    fun a m β n => ?_, fun m β n c => ?_⟩
  · exact ihomLeftLineatorIso_inv_ihomPre ih a g.unop m
  · exact ihomRightLineatorIso_inv_ihomMap ih c n.unop f
  · exact ihomLeftLineatorIso_inv_ihomRightLineatorIso_inv ih a c n.unop m
  · exact ihomBalancingIso_hom_ihomLeftLineatorIso_inv ih a β n.unop m
  · exact ihomBalancingIso_hom_ihomRightLineatorIso_inv ih β c n.unop m

/-- For every object `op m₁` of the dual opposite, the functor `m ↦ Hom(m₁, m)` of the
internal Hom pairing is right adjoint to `a ↦ a ⊙ₗ m₁`. -/
noncomputable def homPairingAdjunction (n : Mᵒᵖ) :
    (MonoidalLeftAction.curriedAction A M).flip.obj n.unop ⊣
      (homPairing (B := B) ih h).functor.flip.obj n :=
  ihomAdjunction (ih n.unop)

end Pairing

end TensorCat.Ostrik