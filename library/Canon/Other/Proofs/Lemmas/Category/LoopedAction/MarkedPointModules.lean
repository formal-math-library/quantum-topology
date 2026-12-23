import Canon.Other.Proofs.Lemmas.Category.Monad.AlgebraAction
import Canon.Other.Proofs.Lemmas.Category.EndomorphismMomentMap
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Monad.Limits

/-!
# Modules over a moment map in a braided module category

For a family of maps out of the pairs of dualizable objects into an algebra `B`, such as a moment
map, the modules over `B` in a braided module category on which each pair acts by letting its object
loop once and contracting. They are reflective among all modules and closed under colimits.

See more: Ben-Zvi, Brochier, Jordan, *Quantum character varieties and braided module categories*,
Section 5.

## Main definitions

* `Canon.loopModules`: the modules on which the pairs act by the loop.
* `Canon.loopModuleQuotient`: the largest such quotient of a module.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction ExactPairing

noncomputable section

namespace Canon

universe v u u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M] [BraidedModuleCategory A M]

open BraidedModuleCategory (loop)

omit [BraidedCategory A] in
/-- The pairs of isomorphic objects are isomorphic compatibly with every family dinatural in
them. -/
theorem rightAdjointMate_isIso {V W : A} [HasRightDual V] [HasRightDual W] (f : V ⟶ W) [IsIso f] :
    IsIso (fᘁ) :=
  ⟨(inv f)ᘁ, by rw [← comp_rightAdjointMate, IsIso.inv_hom_id, rightAdjointMate_id],
    by rw [← comp_rightAdjointMate, IsIso.hom_inv_id, rightAdjointMate_id]⟩

/-- The contracted loop is natural in the object around which it goes. -/
theorem loopContraction_natural (V : A) [HasRightDual V] {N N' : M} (g : N ⟶ N') :
    ((Vᘁ : A) ⊗ V) ⊴ₗ g ≫ loopContraction N' V = loopContraction N V ≫ g := by
  have h := BraidedModuleCategory.loop_naturality_right V g
  simp only [loopContraction, whiskeredLoop, Category.assoc, tensor_actionHomRight,
    Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc]
  rw [h]
  simp only [actionHomRight_comp, Category.assoc, actionUnitIso_hom_naturality]
  rw [← action_exchange_assoc]
  simp

variable {B : Mon A} (c : CoendCowedge A) (μ : c.pt ⟶ B.X)

variable (M) in
/-- The modules on which the pair of each dualizable `V` acts by letting `V` loop once and
contracting it with its dual. -/
def loopModules : ObjectProperty (actionMonad B M).Algebra := fun X ↦
  ∀ (V : A) [HasRightDual V],
    (c.ι V ≫ μ) ⊵ₗ X.A ≫ moduleAct X = loopContraction X.A V

variable {c μ}

/-- The condition at one object gives it at every isomorphic one. -/
theorem loopModules_of_iso {X : (actionMonad B M).Algebra} {V W : A} [HasRightDual V]
    [HasRightDual W] (f : V ≅ W)
    (h : (c.ι W ≫ μ) ⊵ₗ X.A ≫ moduleAct X = loopContraction X.A W) :
    (c.ι V ≫ μ) ⊵ₗ X.A ≫ moduleAct X = loopContraction X.A V := by
  have := rightAdjointMate_isIso f.hom
  rw [← cancel_epi ((f.homᘁ ▷ V) ⊵ₗ X.A), ← loopContraction_dinatural, ← h,
    ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc]
  simp only [← Category.assoc, ← c.dinatural f.hom]

variable (c μ)

section Quotient

variable {ι : Type v} (V : ι → A) [∀ i, HasRightDual (V i)]
  [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]

instance actionMonad_preservesColimits :
    PreservesColimitsOfSize.{v, v} (actionMonad B M : M ⥤ M) :=
  inferInstanceAs (PreservesColimitsOfSize.{v, v} (actionLeft M B.X))

instance actionMonad_hasColimits : HasColimitsOfSize.{v, v} (actionMonad B M).Algebra :=
  hasColimits_of_hasColimits_createsColimits (actionMonad B M).forget

variable (X : (actionMonad B M).Algebra)

/-- The pairs acting on a module. -/
abbrev pairsAct : M := ∐ fun i ↦ ((V i)ᘁ ⊗ V i : A) ⊙ₗ X.A

/-- The pairs act through the moment map. -/
def pairsTop : (actionMonad B M).free.obj (pairsAct V X) ⟶ X :=
  ((actionMonad B M).adj.homEquiv _ X).symm
    (Sigma.desc fun i ↦ (c.ι (V i) ≫ μ) ⊵ₗ X.A ≫ moduleAct X)

/-- The pairs loop and are contracted. -/
def pairsBottom : (actionMonad B M).free.obj (pairsAct V X) ⟶ X :=
  ((actionMonad B M).adj.homEquiv _ X).symm (Sigma.desc fun i ↦ loopContraction X.A (V i))

/-- The largest quotient of a module on which the pairs of the family act by the loop. -/
def loopModuleQuotient : (actionMonad B M).Algebra :=
  coequalizer (pairsTop c μ V X) (pairsBottom V X)

/-- The projection to the quotient. -/
def loopModuleπ : X ⟶ loopModuleQuotient c μ V X :=
  coequalizer.π _ _

variable {c μ V X}

omit [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)] in
/-- The two actions of the pairs agree after a map of modules exactly when they agree on each
pair. -/
theorem pairs_comp_eq_iff {Y : (actionMonad B M).Algebra} (g : X ⟶ Y) :
    pairsTop c μ V X ≫ g = pairsBottom V X ≫ g ↔
      ∀ i, (c.ι (V i) ≫ μ) ⊵ₗ X.A ≫ moduleAct X ≫ g.f =
        loopContraction X.A (V i) ≫ g.f := by
  rw [← ((actionMonad B M).adj.homEquiv _ Y).apply_eq_iff_eq, pairsTop, pairsBottom,
    Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change (Sigma.desc (fun i ↦ (c.ι (V i) ≫ μ) ⊵ₗ X.A ≫ moduleAct X) : pairsAct V X ⟶ X.A) ≫ g.f =
    (Sigma.desc (fun i ↦ loopContraction X.A (V i)) : pairsAct V X ⟶ X.A) ≫ g.f ↔ _
  refine ⟨fun h i ↦ ?_, fun h ↦ Sigma.hom_ext _ _ fun i ↦ ?_⟩
  · simpa only [Sigma.ι_desc_assoc, Category.assoc] using
      congrArg (Sigma.ι (fun i ↦ ((V i)ᘁ ⊗ V i : A) ⊙ₗ X.A) i ≫ ·) h
  · simpa only [Sigma.ι_desc_assoc, Category.assoc] using h i

omit [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)] in
/-- A map to a module on which the pairs act by the loop equalises the two actions. -/
theorem pairs_comp_eq {Y : (actionMonad B M).Algebra} (hY : loopModules M c μ Y) (g : X ⟶ Y) :
    pairsTop c μ V X ≫ g = pairsBottom V X ≫ g :=
  (pairs_comp_eq_iff g).2 fun i ↦ by
    rw [← moduleAct_comm g, ← action_exchange_assoc, hY (V i), loopContraction_natural]

/-- When the family meets every dualizable object, the quotient is one on which all pairs act by
the loop. -/
theorem loopModules_quotient (hV : ∀ (W : A) [HasRightDual W], ∃ i, Nonempty (W ≅ V i)) :
    loopModules M c μ (loopModuleQuotient c μ V X) := fun W _ ↦ by
  obtain ⟨i, ⟨f⟩⟩ := hV W
  refine loopModules_of_iso f ?_
  have : PreservesColimitsOfSize.{0, 0} (actionLeft M ((V i)ᘁ ⊗ V i : A)) :=
    preservesSmallestColimits_of_preservesColimits _
  have : HasColimitsOfSize.{0, 0} M := hasSmallestColimitsOfHasColimits M
  have : PreservesColimitsOfShape WalkingSpan (actionMonad B M).forget :=
    inferInstance
  have : Epi (loopModuleπ c μ V X) := inferInstanceAs (Epi (coequalizer.π _ _))
  have : Epi ((actionMonad B M).forget.map (loopModuleπ c μ V X)) := inferInstance
  have : Epi (((V i)ᘁ ⊗ V i : A) ⊴ₗ (loopModuleπ c μ V X).f) :=
    inferInstanceAs (Epi ((actionLeft M ((V i)ᘁ ⊗ V i : A)).map
      ((actionMonad B M).forget.map (loopModuleπ c μ V X))))
  have hπ := (pairs_comp_eq_iff (loopModuleπ c μ V X)).1 (coequalizer.condition _ _) i
  rw [← cancel_epi (((V i)ᘁ ⊗ V i : A) ⊴ₗ (loopModuleπ c μ V X).f),
    loopContraction_natural, action_exchange_assoc]
  rw [moduleAct_comm]
  exact hπ

variable (c μ V X) in
/-- Maps out of the quotient are the maps out of the module, for targets on which the pairs act
by the loop. -/
def loopModuleHomEquiv {Y : (actionMonad B M).Algebra} (hY : loopModules M c μ Y) :
    (loopModuleQuotient c μ V X ⟶ Y) ≃ (X ⟶ Y) where
  toFun h := loopModuleπ c μ V X ≫ h
  invFun h := coequalizer.desc h (pairs_comp_eq hY h)
  left_inv _ := coequalizer.hom_ext (coequalizer.π_desc _ _)
  right_inv _ := coequalizer.π_desc _ _

end Quotient

/-- The modules on which the pairs act by the loop are closed under colimits. -/
instance loopModules_isClosedUnderColimits [HasColimitsOfSize.{v, v} M]
    [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)] (J : Type v) [SmallCategory J] :
    (loopModules M c μ).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := fun Y ⟨p⟩ V _ ↦ by
    refine (isColimitOfPreserves ((actionMonad B M).forget ⋙ actionLeft M ((Vᘁ : A) ⊗ V))
      p.isColimit).hom_ext fun j ↦ ?_
    let f : p.diag.obj j ⟶ Y := p.ι.app j
    change ((Vᘁ : A) ⊗ V) ⊴ₗ f.f ≫ _ = ((Vᘁ : A) ⊗ V) ⊴ₗ f.f ≫ _
    rw [loopContraction_natural, action_exchange_assoc, moduleAct_comm f]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f.f) (p.prop_diag_obj j V))

end Canon

end
