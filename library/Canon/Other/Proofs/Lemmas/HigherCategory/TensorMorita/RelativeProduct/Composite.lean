import Canon.Other.Proofs.HigherCategory.TensorMorita.BundledComposite
import Canon.Other.Proofs.Lemmas.Category.Action.Transport
import Canon.Other.Proofs.Lemmas.Category.ProjectiveGenerator.Exactness
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Actions
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Extension

/-!
# The outer actions on a relative Deligne product

For an `A`-`C`-bimodule category `M` and a `C`-`E`-bimodule category `N`, the outer actions on
balanced pairs extend along the universal balanced functor, so that the relative tensor product
of `M` and `N` over `C` is a composite of bimodule categories.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Theorem 2.2.17.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped ModuleCat

namespace Canon

universe w v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

namespace BalancedPair

attribute [local instance] leftAction rightAction MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [Field k]
  {A : Type u₄} [Category.{v₄} A] [Abelian A] [Linear k A] [MonoidalCategory A]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [IsFiniteCategory k C] [RigidCategory C]
  {E : Type u₅} [Category.{v₅} E] [Abelian E] [Linear k E] [MonoidalCategory E]
  {M : Type u₂} [Category.{v₂} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction C M] [BimoduleCategory k A C M]
  [IsLocallyFinite k M]
  {N : Type u₃} [Category.{v₃} N] [Abelian N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction E N] [BimoduleCategory k C E N]
  [IsLocallyFinite k N]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]

omit [IsFiniteCategory k C] [RigidCategory C] [IsLocallyFinite k M] [IsLocallyFinite k N]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms] in
/-- The balancing and the outer left action commute up to the middle isomorphism. -/
theorem actFstMap_balanceHom (a : A) (m : M) (c : C) (n : N) :
    actFstMap a (balanceHom k m c n) =
      (fstIso (BimoduleCategory.middle k a m c).symm n).hom ≫ balanceHom k (a ⊙ₗ m) c n := by
  rw [balanceHom, balanceHom, actFstMap_homMk, fstIso_hom, pair_comp_homMk]
  simp

omit [IsFiniteCategory k C] [RigidCategory C] [IsLocallyFinite k M] [IsLocallyFinite k N]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms] in
/-- The balancing and the outer right action commute up to the middle isomorphism. -/
theorem actSndMap_balanceHom (e : E) (m : M) (c : C) (n : N) :
    actSndMap e (balanceHom k m c n) =
      balanceHom k m c (n ⊙ᵣ e) ≫ (sndIso m (BimoduleCategory.middle k c n e).symm).hom := by
  rw [balanceHom, balanceHom, actSndMap_homMk, sndIso_hom, homMk_comp_pair]
  simp

variable (x : BalancedPair k C M N) [Projective x.fst] [Projective x.snd]
  (hU : ∀ m : M, ∃ (n : ℕ) (s : Fin n → (x.fst ⟶ m)), ∀ {Z : M} (f g : m ⟶ Z),
    (∀ i, s i ≫ f = s i ≫ g) → f = g)
  (hV : ∀ y : N, ∃ (n : ℕ) (s : Fin n → (x.snd ⟶ y)), ∀ {Z : N} (f g : y ⟶ Z),
    (∀ i, s i ≫ f = s i ≫ g) → f = g)

include hU hV in
/-- Right exact linear endofunctors of the relative tensor product restrict uniquely to balanced
pairs. -/
theorem restrictsUniquely_toModules :
    RestrictsUniquely (toModules x)
      (rightExactLinearFunctors k (M := FGModuleCat.{w} (EndAlgebra x))) where
  id_mem := ⟨inferInstance, inferInstance, inferInstance⟩
  comp_mem hF hG := hF.comp hG
  bijective hF hG := bijective_whiskerLeft_toModules x hU hV hF hG

include hU hV in
/-- The translations of the outer left action extend to the relative tensor product. -/
theorem nonempty_actionExtension_left :
    Nonempty (ActionExtension (toModules x)
      (rightExactLinearFunctors k (M := FGModuleCat.{w} (EndAlgebra x))) A) := by
  have key : ∀ a : A, ∃ G : FGModuleCat.{w} (EndAlgebra x) ⥤ FGModuleCat.{w} (EndAlgebra x),
      IsRightExactLinear k G ∧ Nonempty (toModules x ⋙ G ≅
        MonoidalLeftAction.actionLeft (BalancedPair k C M N) a ⋙ toModules x) := by
    intro a
    let F := MonoidalLeftAction.actionLeft (BalancedPair k C M N) a
    have : F.Additive := ⟨fun {y z f g} ↦ map_add (actFstMap a) f g⟩
    have : F.Linear k := ⟨fun {y z} f r ↦ map_smul (actFstMap a) r f⟩
    refine exists_toModules_comp_iso x hU hV (F ⋙ toModules x) (fun m ↦ ?_) fun n ↦ ?_
    · refine IsRightExactLinear.of_iso
        (F := (pairing k C M N).obj (a ⊙ₗ m) ⋙ toModules x)
        (NatIso.ofComponents (fun n ↦ Iso.refl _) fun g ↦ ?_)
        ((toModulesBalanced x).rightExactLinear_left (a ⊙ₗ m))
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine congrArg (toModules x).map ?_
      exact ((actFstMap_pair (x := ⟨m, _⟩) (y := ⟨m, _⟩) a (𝟙 m) g).trans (by
        rw [MonoidalLeftAction.actionHomRight_id]; rfl)).symm
    · refine IsRightExactLinear.of_iso
        (F := MonoidalLeftAction.actionLeft M a ⋙ (pairing k C M N).flip.obj n ⋙ toModules x)
        (NatIso.ofComponents (fun m ↦ Iso.refl _) fun f ↦ ?_)
        ((BimoduleCategory.left_actionLeft (k := k) (D := C) (M := M) a).comp
          ((toModulesBalanced x).rightExactLinear_right n))
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (toModules x).map
        (actFstMap_pair (x := ⟨_, n⟩) (y := ⟨_, n⟩) a f (𝟙 n)).symm
  choose G hG hθ using key
  exact ⟨{ functor := G, mem := hG, iso := fun a y ↦ (hθ a).some.app y,
           iso_naturality := fun a _ _ f ↦ (hθ a).some.hom.naturality f }⟩

include hU hV in
/-- The translations of the outer right action extend to the relative tensor product. -/
theorem nonempty_actionExtension_right :
    Nonempty (ActionExtension (toModules x)
      (rightExactLinearFunctors k (M := FGModuleCat.{w} (EndAlgebra x))) Eᴹᵒᵖ) := by
  have key : ∀ e : Eᴹᵒᵖ, ∃ G : FGModuleCat.{w} (EndAlgebra x) ⥤ FGModuleCat.{w} (EndAlgebra x),
      IsRightExactLinear k G ∧ Nonempty (toModules x ⋙ G ≅
        MonoidalLeftAction.actionLeft (BalancedPair k C M N) e ⋙ toModules x) := by
    intro e
    let F := MonoidalLeftAction.actionLeft (BalancedPair k C M N) e
    have : F.Additive := ⟨fun {y z f g} ↦ map_add (actSndMap e.unmop) f g⟩
    have : F.Linear k := ⟨fun {y z} f r ↦ map_smul (actSndMap e.unmop) r f⟩
    refine exists_toModules_comp_iso x hU hV (F ⋙ toModules x) (fun m ↦ ?_) fun n ↦ ?_
    · refine IsRightExactLinear.of_iso
        (F := MonoidalRightAction.actionRight N e.unmop ⋙ (pairing k C M N).obj m ⋙ toModules x)
        (NatIso.ofComponents (fun n ↦ Iso.refl _) fun g ↦ ?_)
        ((BimoduleCategory.right_actionRight (k := k) (C := C) (M := N) e.unmop).comp
          ((toModulesBalanced x).rightExactLinear_left m))
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (toModules x).map
        (actSndMap_pair (x := ⟨m, _⟩) (y := ⟨m, _⟩) e.unmop (𝟙 m) g).symm
    · refine IsRightExactLinear.of_iso
        (F := (pairing k C M N).flip.obj (n ⊙ᵣ e.unmop) ⋙ toModules x)
        (NatIso.ofComponents (fun m ↦ Iso.refl _) fun f ↦ ?_)
        ((toModulesBalanced x).rightExactLinear_right (n ⊙ᵣ e.unmop))
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine congrArg (toModules x).map ?_
      exact ((actSndMap_pair (x := ⟨_, n⟩) (y := ⟨_, n⟩) e.unmop f (𝟙 n)).trans (by
        rw [MonoidalRightAction.id_actionHomLeft]; rfl)).symm
  choose G hG hθ using key
  exact ⟨{ functor := G, mem := hG, iso := fun e y ↦ (hθ e).some.app y,
           iso_naturality := fun e _ _ f ↦ (hθ e).some.hom.naturality f }⟩

/-- The two outer actions on balanced pairs commute strictly. -/
noncomputable def outerComm (a : A) (b : Eᴹᵒᵖ) (y : BalancedPair k C M N) :
    b ⊙ₗ a ⊙ₗ y ≅ a ⊙ₗ b ⊙ₗ y :=
  Iso.refl _

omit [IsFiniteCategory k C] [RigidCategory C] [IsLocallyFinite k M] [IsLocallyFinite k N]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).Additive]
  [∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms] in
theorem outerComm_naturality (a : A) (b : Eᴹᵒᵖ) ⦃y z : BalancedPair k C M N⦄ (f : y ⟶ z) :
    b ⊴ₗ a ⊴ₗ f ≫ (outerComm a b z).hom = (outerComm a b y).hom ≫ a ⊴ₗ b ⊴ₗ f :=
  (Category.comp_id _).trans ((actSndMap_actFstMap a b.unmop f).trans (Category.id_comp _).symm)

section Transport

variable {x} (h : RestrictsUniquely (toModules x)
    (rightExactLinearFunctors k (M := FGModuleCat.{w} (EndAlgebra x))))
  (L : ActionExtension (toModules x)
    (rightExactLinearFunctors k (M := FGModuleCat.{w} (EndAlgebra x))) A)
  (R : ActionExtension (toModules x)
    (rightExactLinearFunctors k (M := FGModuleCat.{w} (EndAlgebra x))) Eᴹᵒᵖ)

/-- The outer right action on the relative tensor product. -/
@[instance_reducible]
noncomputable def transportRightAction :
    MonoidalRightAction E (FGModuleCat.{w} (EndAlgebra x)) :=
  letI := R.toAction h
  MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction E _

/-- The outer actions on the relative tensor product form a bimodule category. -/
@[instance_reducible]
noncomputable def transportBimodule :
    letI := L.toAction h
    letI := transportRightAction h R
    BimoduleCategory k A E (FGModuleCat.{w} (EndAlgebra x)) :=
  letI := L.toAction h
  letI := transportRightAction h R
  { left_actionLeft := L.mem
    left_actionRight := isRightExactLinear_flip_obj_of_generator
      (MonoidalLeftAction.curriedAction A _) L.mem (generator_jointly_epi x)
      (IsRightExactLinear.of_iso
        (NatIso.ofComponents (fun a ↦ (L.iso a x).symm) fun φ ↦ by
          refine Eq.trans ?_ (congrArg ((L.iso _ x).inv ≫ ·) (L.actMap_app h φ x).symm)
          exact (Iso.inv_hom_id_assoc _ _).symm)
        ((BimoduleCategory.left_actionRight (k := k) (C := A) (D := C) x.fst).comp
          ((toModulesBalanced x).rightExactLinear_right x.snd)))
    right_actionRight := fun e ↦ R.mem (.mop e)
    right_actionLeft := isRightExactLinear_flip_obj_of_generator
      (MonoidalRightAction.curriedAction E _) (fun e ↦ R.mem (.mop e)) (generator_jointly_epi x)
      (IsRightExactLinear.of_iso
        (NatIso.ofComponents (fun e ↦ (R.iso (.mop e) x).symm) fun ψ ↦ by
          refine Eq.trans ?_ (congrArg ((R.iso _ x).inv ≫ ·) (R.actMap_app h ψ.mop x).symm)
          exact (Iso.inv_hom_id_assoc _ _).symm)
        ((BimoduleCategory.right_actionLeft (k := k) (C := C) (D := E) x.snd).comp
          ((toModulesBalanced x).rightExactLinear_left x.fst)))
    middle := fun a Z e ↦ (L.commIso h R outerComm outerComm_naturality a (.mop e)).app Z
    middle_naturality_left := fun φ Z e ↦
      L.commIso_naturality_left h R outerComm outerComm_naturality φ (.mop e) (fun y ↦
        (Category.comp_id _).trans ((actSndMap_pair (x := actFst _ y) (y := actFst _ y) e
          (φ ⊵ₗ y.fst) (𝟙 y.snd)).trans (by
            rw [MonoidalRightAction.id_actionHomLeft]
            exact (Category.id_comp _).symm))) Z
    middle_naturality := fun a _ _ g e ↦
      (L.commIso h R outerComm outerComm_naturality a (.mop e)).hom.naturality g
    middle_naturality_right := fun a Z _ _ ψ ↦
      L.commIso_naturality_right h R outerComm outerComm_naturality a ψ.mop (fun y ↦
        (Category.comp_id _).trans (((actFstMap_pair (x := actSnd y _) (y := actSnd y _) a
          (𝟙 y.fst) (y.snd ⊴ᵣ ψ)).trans (by
            rw [MonoidalLeftAction.actionHomRight_id]
            rfl)).symm.trans (Category.id_comp _).symm)) Z
    pentagon_left := fun a a' Z e ↦
      L.commIso_pentagon_left h R outerComm outerComm_naturality a a' (.mop e) (fun y ↦
        (Category.id_comp _).trans ((((actSndMap_pair (x := actFst _ y)
          (y := actFst _ (actFst _ y)) e
          (αₗ a a' y.fst).hom (𝟙 y.snd)).trans (by
            rw [MonoidalRightAction.id_actionHomLeft]
            rfl))).symm.trans (by simp [outerComm]; rfl))) Z
    pentagon_right := fun a Z e e' ↦
      L.commIso_pentagon_right h R outerComm outerComm_naturality a (.mop e') (.mop e) (fun y ↦
        (Category.id_comp _).trans (((actFstMap_pair (x := actSnd y _)
          (y := actSnd (actSnd y _) _) a (𝟙 y.fst) (αᵣ y.snd e e').hom).trans (by
            rw [MonoidalLeftAction.actionHomRight_id])).trans (by simp [outerComm]; rfl))) Z
    triangle_left := fun Z e ↦
      L.commIso_triangle_left h R outerComm outerComm_naturality (.mop e) (fun y ↦
        (Category.id_comp _).trans ((actSndMap_pair (x := actFst _ y) (y := y) e
          (λₗ y.fst).hom (𝟙 y.snd)).trans (by
            rw [MonoidalRightAction.id_actionHomLeft]
            rfl)).symm) Z
    triangle_right := fun a Z ↦
      L.commIso_triangle_right h R outerComm outerComm_naturality a (fun y ↦
        (Category.id_comp _).trans ((actFstMap_pair (x := actSnd y _) (y := y) a
          (𝟙 y.fst) (ρᵣ y.snd).hom).trans (by
            rw [MonoidalLeftAction.actionHomRight_id]
            rfl))) Z }

omit [RigidCategory C] [Projective x.snd] in
theorem iso_pair_left (a : A) {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    (L.functor a).map ((toModules x).map
        (pair f g : (⟨m, n⟩ : BalancedPair k C M N) ⟶ ⟨m', n'⟩)) ≫ (L.iso a ⟨m', n'⟩).hom =
      (L.iso a ⟨m, n⟩).hom ≫ (toModules x).map
        (pair (a ⊴ₗ f) g : (⟨a ⊙ₗ m, n⟩ : BalancedPair k C M N) ⟶ ⟨a ⊙ₗ m', n'⟩) :=
  (L.iso_naturality a _).trans (congrArg (fun p ↦ (L.iso a ⟨m, n⟩).hom ≫ (toModules x).map p)
    (actFstMap_pair (x := ⟨m, n⟩) (y := ⟨m', n'⟩) a f g))

omit [RigidCategory C] [Projective x.snd] in
theorem iso_pair_right (e : E) {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    (R.functor (.mop e)).map ((toModules x).map
        (pair f g : (⟨m, n⟩ : BalancedPair k C M N) ⟶ ⟨m', n'⟩)) ≫
          (R.iso (.mop e) ⟨m', n'⟩).hom =
      (R.iso (.mop e) ⟨m, n⟩).hom ≫ (toModules x).map
        (pair f (g ⊵ᵣ e) : (⟨m, n ⊙ᵣ e⟩ : BalancedPair k C M N) ⟶ ⟨m', n' ⊙ᵣ e⟩) :=
  (R.iso_naturality (.mop e) _).trans
    (congrArg (fun p ↦ (R.iso (.mop e) ⟨m, n⟩).hom ≫ (toModules x).map p)
      (actSndMap_pair (x := ⟨m, n⟩) (y := ⟨m', n'⟩) e f g))

omit [RigidCategory C] [Projective x.snd] in
theorem iso_balance_left (a : A) (m : M) (c : C) (n : N) :
    (L.functor a).map ((toModules x).map (balanceHom k m c n)) ≫
        (L.iso a (⟨m, c ⊙ₗ n⟩ : BalancedPair k C M N)).hom =
      (L.iso a (⟨m ⊙ᵣ c, n⟩ : BalancedPair k C M N)).hom ≫
        (toModules x).map (fstIso (BimoduleCategory.middle k a m c).symm n).hom ≫
          (toModules x).map (balanceHom k (a ⊙ₗ m) c n) :=
  (L.iso_naturality a _).trans (congrArg (_ ≫ ·)
    ((congrArg (toModules x).map (actFstMap_balanceHom a m c n)).trans
      ((toModules x).map_comp _ _)))

omit [RigidCategory C] [Projective x.snd] in
theorem iso_balance_right (e : E) (m : M) (c : C) (n : N) :
    (R.functor (.mop e)).map ((toModules x).map (balanceHom k m c n)) ≫
        (R.iso (.mop e) (⟨m, c ⊙ₗ n⟩ : BalancedPair k C M N)).hom =
      (R.iso (.mop e) (⟨m ⊙ᵣ c, n⟩ : BalancedPair k C M N)).hom ≫
        (toModules x).map (balanceHom k m c (n ⊙ᵣ e)) ≫
          (toModules x).map (sndIso m (BimoduleCategory.middle k c n e).symm).hom :=
  (R.iso_naturality (.mop e) _).trans (congrArg (_ ≫ ·)
    ((congrArg (toModules x).map (actSndMap_balanceHom e m c n)).trans
      ((toModules x).map_comp _ _)))

/-- The universal balanced functor respects the outer actions. -/
noncomputable def transportBalanced :
    letI := L.toAction h
    letI := transportRightAction h R
    letI := transportBimodule h L R
    BimoduleBalancedFunctor k A C E M N (FGModuleCat.{w} (EndAlgebra x)) := by
  letI := L.toAction h
  letI := transportRightAction h R
  letI := transportBimodule h L R
  refine
    { toBalancedFunctor := toModulesBalanced x
      leftIso := fun a m n ↦ L.iso a ⟨m, n⟩
      rightIso := fun m n e ↦ R.iso (.mop e) ⟨m, n⟩
      leftIso_naturality_left := fun φ m n ↦
        L.actMap_app_comp h φ ⟨m, n⟩
      leftIso_naturality_middle := fun a m m' g n ↦ iso_pair_left L a g (𝟙 n)
      leftIso_naturality_right := fun a m n n' g ↦
        (iso_pair_left L a (𝟙 m) g).trans (by rw [MonoidalLeftAction.actionHomRight_id]; rfl)
      rightIso_naturality_left := fun {m m'} g n e ↦
        (iso_pair_right R e g (𝟙 n)).trans (by rw [MonoidalRightAction.id_actionHomLeft]; rfl)
      rightIso_naturality_middle := fun m n n' g e ↦ iso_pair_right R e (𝟙 m) g
      rightIso_naturality_right := fun m n _ _ ψ ↦
        R.actMap_app_comp h ψ.mop ⟨m, n⟩
      leftIso_assoc := fun a a' m n ↦
        (L.actAssoc_hom_app_comp h a a' ⟨m, n⟩).symm
      leftIso_unit := fun m n ↦ (L.actUnit_hom_app h ⟨m, n⟩).symm
      rightIso_assoc := fun m n e e' ↦
        (R.actAssoc_hom_app_comp h (.mop e') (.mop e) ⟨m, n⟩).symm
      rightIso_unit := fun m n ↦ (R.actUnit_hom_app h ⟨m, n⟩).symm
      leftIso_balance := fun a m c n ↦ iso_balance_left L a m c n
      rightIso_balance := fun m c n e ↦ iso_balance_right R e m c n
      leftIso_rightIso := fun a m n e ↦
        ((L.commIso_hom_app_comp h R outerComm outerComm_naturality a (.mop e) ⟨m, n⟩).trans
          (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((toModules x).map_id _)).trans
            (Category.comp_id _)))).symm }

end Transport

include hU hV in
/-- The relative tensor product carries outer actions that make it a composite of bimodule
categories. -/
theorem exists_isBimoduleComposite_toModules :
    ∃ (_ : MonoidalLeftAction A (FGModuleCat.{w} (EndAlgebra x)))
      (_ : MonoidalRightAction E (FGModuleCat.{w} (EndAlgebra x)))
      (_ : BimoduleCategory k A E (FGModuleCat.{w} (EndAlgebra x))),
      IsBimoduleComposite k A C E M N (FGModuleCat.{w} (EndAlgebra x)) := by
  have h := restrictsUniquely_toModules x hU hV
  obtain ⟨L⟩ := nonempty_actionExtension_left (A := A) x hU hV
  obtain ⟨R⟩ := nonempty_actionExtension_right (E := E) x hU hV
  exact ⟨L.toAction h, transportRightAction h R, transportBimodule h L R,
    transportBalanced h L R, isRelativeTensor_toModulesBalanced x hU hV⟩

end BalancedPair

/-- Bimodule categories whose underlying categories are finite have a composite over a finite
rigid category, and it is again finite. -/
theorem exists_isBimoduleComposite (k : Type w) [Field k]
    (A : Type u₄) [Category.{v₄} A] [Abelian A] [Linear k A] [MonoidalCategory A]
    (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [IsFiniteCategory k C]
    (E : Type u₅) [Category.{v₅} E] [Abelian E] [Linear k E] [MonoidalCategory E]
    (M : Type u₂) [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalLeftAction A M]
    [MonoidalRightAction C M] [BimoduleCategory k A C M] [IsFiniteCategory k M]
    (N : Type u₃) [Category.{v₃} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [MonoidalRightAction E N] [BimoduleCategory k C E N] [IsFiniteCategory k N] :
    ∃ P : FiniteBimoduleCat.{w, w, w + 1} k A E,
      IsBimoduleComposite k A C E M N P.carrier := by
  have : ∀ m : M, (MonoidalRightAction.actionLeft C m).Additive := fun m ↦
    (BimoduleCategory.right_actionLeft (k := k) (C := A) m).additive
  have : ∀ m : M, (MonoidalRightAction.actionLeft C m).PreservesEpimorphisms := fun m ↦ by
    have := (BimoduleCategory.right_actionLeft (k := k) (C := A) (D := C) m).preservesFiniteColimits
    exact preservesEpimorphisms_of_preservesColimitsOfShape _
  have : ∀ c : C, (MonoidalRightAction.actionRight M c).Additive := fun c ↦
    (BimoduleCategory.right_actionRight (k := k) (C := A) c).additive
  have : ∀ c : C, (MonoidalRightAction.actionRight M c).Linear k := fun c ↦
    (BimoduleCategory.right_actionRight (k := k) (C := A) c).linear
  have : ∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive := fun c ↦
    (BimoduleCategory.left_actionLeft (k := k) (D := E) c).additive
  have : ∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k := fun c ↦
    (BimoduleCategory.left_actionLeft (k := k) (D := E) c).linear
  obtain ⟨U, hU, hU'⟩ := exists_projective_generator k M
  obtain ⟨V, hV, hV'⟩ := exists_projective_generator k N
  let x : BalancedPair k C M N := ⟨U, V⟩
  have : Projective x.fst := hU
  have : Projective x.snd := hV
  obtain ⟨_, _, _, h⟩ := BalancedPair.exists_isBimoduleComposite_toModules (A := A) (E := E)
    x hU' hV'
  have := FiniteAlgebraModules.isFiniteCategory k (BalancedPair.EndAlgebra x)
  exact ⟨{ carrier := FGModuleCat.{w} (BalancedPair.EndAlgebra x) }, h⟩

/-- Composable finite bimodule categories between finite tensor categories have a composite. -/
theorem FiniteBimoduleCat.exists_isComposite {k : Type w} [Field k]
    {A C E : FiniteTensorCat.{w, w, w + 1} k}
    (M : FiniteBimoduleCat.{w, w, w + 1} k A.carrier C.carrier)
    (N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier) :
    ∃ P : FiniteBimoduleCat.{w, w, w + 1} k A.carrier E.carrier, M.IsComposite N P :=
  Canon.exists_isBimoduleComposite k A.carrier C.carrier E.carrier M.carrier N.carrier

end Canon
