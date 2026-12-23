import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleComposite.Restriction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Actions

/-!
# The outer actions on a balanced Deligne–Kelly product

For an `A`-`C`-bimodule category `M` and a `C`-`E`-bimodule category `N` with cocontinuous
actions, the outer actions pass to a balanced Deligne–Kelly product of `M` and `N` over `C`,
cocontinuously in each variable, and its balanced functor respects them.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u u₁ u₂ u₃ u₄ u₅

namespace BalancedFunctor.IsBalancedDeligneKellyProduct

attribute [local instance] BalancedPair.leftAction BalancedPair.rightAction
  MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k]
  {A : Type u₄} [Category.{v} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {E : Type u₅} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction C M] [BimoduleCategory k A C M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction E N] [BimoduleCategory k C E N]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {B : BalancedFunctor k C M N P} (h : B.IsBalancedDeligneKellyProduct)
  (hMl : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M a))
  (hMl' : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight A m))
  (hNr : ∀ e : E, IsCocontinuousLinear k (MonoidalRightAction.actionRight N e))
  (hNr' : ∀ n : N, IsCocontinuousLinear k (MonoidalRightAction.actionLeft E n))

include h hMl in
/-- The translations of the outer left action extend to the product. -/
theorem nonempty_actionExtension_left :
    Nonempty (ActionExtension (BalancedPair.extend B) (cocontinuousLinearFunctors k P P) A) := by
  have key : ∀ a : A, ∃ G : P ⥤ P, IsCocontinuousLinear k G ∧
      Nonempty (BalancedPair.extend B ⋙ G ≅
        MonoidalLeftAction.actionLeft (BalancedPair k C M N) a ⋙ BalancedPair.extend B) := by
    intro a
    let F := MonoidalLeftAction.actionLeft (BalancedPair k C M N) a
    have : F.Additive := ⟨fun {y z f g} ↦ map_add (BalancedPair.actFstMap a) f g⟩
    have : F.Linear k := ⟨fun {y z} f r ↦ map_smul (BalancedPair.actFstMap a) r f⟩
    refine h.exists_extend_comp_iso (F ⋙ BalancedPair.extend B) (fun m ↦ ?_) (fun n ↦ ?_) ?_
    · refine IsCocontinuousLinear.of_iso (F := B.toFunctor.obj (a ⊙ₗ m))
        (e := NatIso.ofComponents (fun n ↦ Iso.refl _) fun g ↦ ?_)
        (h := h.isCocontinuousBilinear.cocontinuousLinear_left _)
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine Eq.trans ?_ (congrArg (BalancedPair.extendMap B _ _)
        (BalancedPair.actFstMap_pair (x := ⟨m, _⟩) (y := ⟨m, _⟩) a (𝟙 m) g)).symm
      erw [BalancedPair.extendMap_pair]
      simp
    · refine IsCocontinuousLinear.of_iso
        (F := MonoidalLeftAction.actionLeft M a ⋙ B.toFunctor.flip.obj n)
        (e := NatIso.ofComponents (fun m ↦ Iso.refl _) fun f ↦ ?_)
        (h := (hMl a).comp (h.isCocontinuousBilinear.cocontinuousLinear_right n))
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine Eq.trans ?_ (congrArg (BalancedPair.extendMap B _ _)
        (BalancedPair.actFstMap_pair (x := ⟨_, n⟩) (y := ⟨_, n⟩) a f (𝟙 n))).symm
      erw [BalancedPair.extendMap_pair]
      simp
      rfl
    · intro m c n
      change IsIso (BalancedPair.extendMap B _ _
        (BalancedPair.actFstMap a (BalancedPair.balanceHom k m c n)))
      rw [BalancedPair.balanceHom, BalancedPair.actFstMap_homMk]
      erw [BalancedPair.extendMap_homMk]
      infer_instance
  choose G hG hθ using key
  exact ⟨{ functor := G, mem := hG, iso := fun a y ↦ (hθ a).some.app y,
           iso_naturality := fun a _ _ f ↦ (hθ a).some.hom.naturality f }⟩

include h hNr in
/-- The translations of the outer right action extend to the product. -/
theorem nonempty_actionExtension_right :
    Nonempty (ActionExtension (BalancedPair.extend B) (cocontinuousLinearFunctors k P P) Eᴹᵒᵖ) := by
  have key : ∀ e : Eᴹᵒᵖ, ∃ G : P ⥤ P, IsCocontinuousLinear k G ∧
      Nonempty (BalancedPair.extend B ⋙ G ≅
        MonoidalLeftAction.actionLeft (BalancedPair k C M N) e ⋙ BalancedPair.extend B) := by
    intro e
    let F := MonoidalLeftAction.actionLeft (BalancedPair k C M N) e
    have : F.Additive := ⟨fun {y z f g} ↦ map_add (BalancedPair.actSndMap e.unmop) f g⟩
    have : F.Linear k := ⟨fun {y z} f r ↦ map_smul (BalancedPair.actSndMap e.unmop) r f⟩
    refine h.exists_extend_comp_iso (F ⋙ BalancedPair.extend B) (fun m ↦ ?_) (fun n ↦ ?_) ?_
    · refine IsCocontinuousLinear.of_iso
        (F := MonoidalRightAction.actionRight N e.unmop ⋙ B.toFunctor.obj m)
        (e := NatIso.ofComponents (fun n ↦ Iso.refl _) fun g ↦ ?_)
        (h := (hNr e.unmop).comp (h.isCocontinuousBilinear.cocontinuousLinear_left m))
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine Eq.trans ?_ (congrArg (BalancedPair.extendMap B _ _)
        (BalancedPair.actSndMap_pair (x := ⟨m, _⟩) (y := ⟨m, _⟩) e.unmop (𝟙 m) g)).symm
      erw [BalancedPair.extendMap_pair]
      simp
      rfl
    · refine IsCocontinuousLinear.of_iso (F := B.toFunctor.flip.obj (n ⊙ᵣ e.unmop))
        (e := NatIso.ofComponents (fun m ↦ Iso.refl _) fun f ↦ ?_)
        (h := h.isCocontinuousBilinear.cocontinuousLinear_right _)
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine Eq.trans ?_ (congrArg (BalancedPair.extendMap B _ _)
        (BalancedPair.actSndMap_pair (x := ⟨_, n⟩) (y := ⟨_, n⟩) e.unmop f (𝟙 n))).symm
      erw [BalancedPair.extendMap_pair]
      simp
    · intro m c n
      change IsIso (BalancedPair.extendMap B _ _
        (BalancedPair.actSndMap e.unmop (BalancedPair.balanceHom k m c n)))
      rw [BalancedPair.balanceHom, BalancedPair.actSndMap_homMk]
      erw [BalancedPair.extendMap_homMk]
      infer_instance
  choose G hG hθ using key
  exact ⟨{ functor := G, mem := hG, iso := fun e y ↦ (hθ e).some.app y,
           iso_naturality := fun e _ _ f ↦ (hθ e).some.hom.naturality f }⟩

/-- The two outer actions on balanced pairs commute strictly. -/
noncomputable def outerComm (a : A) (b : Eᴹᵒᵖ) (y : BalancedPair k C M N) :
    b ⊙ₗ a ⊙ₗ y ≅ a ⊙ₗ b ⊙ₗ y :=
  Iso.refl _

theorem outerComm_naturality (a : A) (b : Eᴹᵒᵖ) ⦃y z : BalancedPair k C M N⦄ (f : y ⟶ z) :
    b ⊴ₗ a ⊴ₗ f ≫ (outerComm a b z).hom = (outerComm a b y).hom ≫ a ⊴ₗ b ⊴ₗ f :=
  (Category.comp_id _).trans ((BalancedPair.actSndMap_actFstMap a b.unmop f).trans
    (Category.id_comp _).symm)

variable (L : ActionExtension (BalancedPair.extend B) (cocontinuousLinearFunctors k P P) A)
  (R : ActionExtension (BalancedPair.extend B) (cocontinuousLinearFunctors k P P) Eᴹᵒᵖ)

/-- The outer right action on the product. -/
@[instance_reducible]
noncomputable def outerRightAction : MonoidalRightAction E P :=
  letI := R.toAction h.restrictsUniquely
  MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction E _

include hMl' in
/-- Acting on a fixed object of the product from the left is cocontinuous linear. -/
theorem isCocontinuousLinear_outer_actionRight (p : P) :
    letI := L.toAction h.restrictsUniquely
    IsCocontinuousLinear k (MonoidalLeftAction.actionRight A p) := by
  let _ := L.toAction h.restrictsUniquely
  refine h.isCocontinuousLinear_flip_obj (MonoidalLeftAction.curriedAction A P) L.mem
    (fun m n ↦ ?_) p
  refine IsCocontinuousLinear.of_iso
    (F := MonoidalLeftAction.actionRight A m ⋙ B.toFunctor.flip.obj n)
    (e := NatIso.ofComponents (fun a ↦ (L.iso a ⟨m, n⟩).symm) fun {a a'} φ ↦ ?_)
    (h := (hMl' m).comp (h.isCocontinuousBilinear.cocontinuousLinear_right n))
  refine Eq.trans ?_ (congrArg ((L.iso _ (⟨m, n⟩ : BalancedPair k C M N)).inv ≫ ·)
    (L.actMap_app h.restrictsUniquely φ ⟨m, n⟩)).symm
  refine Eq.trans ?_ (Iso.inv_hom_id_assoc _ _).symm
  refine congrArg (· ≫ _) (Eq.trans ?_ (BalancedPair.extendMap_pair B
    (x := BalancedPair.actFst a ⟨m, n⟩) (y := BalancedPair.actFst a' ⟨m, n⟩) (φ ⊵ₗ m) (𝟙 n)).symm)
  simp
  rfl

include hNr' in
/-- Acting on a fixed object of the product from the right is cocontinuous linear. -/
theorem isCocontinuousLinear_outer_actionLeft (p : P) :
    letI := h.outerRightAction R
    IsCocontinuousLinear k (MonoidalRightAction.actionLeft E p) := by
  let _ := h.outerRightAction R
  refine h.isCocontinuousLinear_flip_obj (MonoidalRightAction.curriedAction E P)
    (fun e ↦ R.mem (.mop e)) (fun m n ↦ ?_) p
  refine IsCocontinuousLinear.of_iso
    (F := MonoidalRightAction.actionLeft E n ⋙ B.toFunctor.obj m)
    (e := NatIso.ofComponents (fun e ↦ (R.iso (.mop e) ⟨m, n⟩).symm) fun {e e'} ψ ↦ ?_)
    (h := (hNr' n).comp (h.isCocontinuousBilinear.cocontinuousLinear_left m))
  refine Eq.trans ?_ (congrArg ((R.iso _ (⟨m, n⟩ : BalancedPair k C M N)).inv ≫ ·)
    (R.actMap_app h.restrictsUniquely ψ.mop ⟨m, n⟩)).symm
  refine Eq.trans ?_ (Iso.inv_hom_id_assoc _ _).symm
  refine congrArg (· ≫ _) (Eq.trans ?_ (BalancedPair.extendMap_pair B
    (x := BalancedPair.actSnd ⟨m, n⟩ e) (y := BalancedPair.actSnd ⟨m, n⟩ e') (𝟙 m) (n ⊴ᵣ ψ)).symm)
  simp
  rfl

/-- The outer actions on the product form a bimodule category. -/
@[instance_reducible]
noncomputable def outerBimodule :
    letI := L.toAction h.restrictsUniquely
    letI := h.outerRightAction R
    BimoduleCategory k A E P :=
  letI := L.toAction h.restrictsUniquely
  letI := h.outerRightAction R
  have hR := h.restrictsUniquely
  { left_actionLeft := fun a ↦ (L.mem a).isRightExactLinear k
    left_actionRight := fun p ↦
      (h.isCocontinuousLinear_outer_actionRight hMl' L p).isRightExactLinear k
    right_actionRight := fun e ↦ (R.mem (.mop e)).isRightExactLinear k
    right_actionLeft := fun p ↦
      (h.isCocontinuousLinear_outer_actionLeft hNr' R p).isRightExactLinear k
    middle := fun a Z e ↦ (L.commIso hR R outerComm outerComm_naturality a (.mop e)).app Z
    middle_naturality_left := fun φ Z e ↦
      L.commIso_naturality_left hR R outerComm outerComm_naturality φ (.mop e) (fun y ↦
        (Category.comp_id _).trans ((BalancedPair.actSndMap_pair (x := BalancedPair.actFst _ y)
          (y := BalancedPair.actFst _ y) e (φ ⊵ₗ y.fst) (𝟙 y.snd)).trans (by
            rw [MonoidalRightAction.id_actionHomLeft]
            exact (Category.id_comp _).symm))) Z
    middle_naturality := fun a _ _ g e ↦
      (L.commIso hR R outerComm outerComm_naturality a (.mop e)).hom.naturality g
    middle_naturality_right := fun a Z _ _ ψ ↦
      L.commIso_naturality_right hR R outerComm outerComm_naturality a ψ.mop (fun y ↦
        (Category.comp_id _).trans (((BalancedPair.actFstMap_pair (x := BalancedPair.actSnd y _)
          (y := BalancedPair.actSnd y _) a (𝟙 y.fst) (y.snd ⊴ᵣ ψ)).trans (by
            rw [MonoidalLeftAction.actionHomRight_id]
            rfl)).symm.trans (Category.id_comp _).symm)) Z
    pentagon_left := fun a a' Z e ↦
      L.commIso_pentagon_left hR R outerComm outerComm_naturality a a' (.mop e) (fun y ↦
        (Category.id_comp _).trans ((((BalancedPair.actSndMap_pair (x := BalancedPair.actFst _ y)
          (y := BalancedPair.actFst _ (BalancedPair.actFst _ y)) e
          (αₗ a a' y.fst).hom (𝟙 y.snd)).trans (by
            rw [MonoidalRightAction.id_actionHomLeft]
            rfl))).symm.trans (by simp [outerComm]; rfl))) Z
    pentagon_right := fun a Z e e' ↦
      L.commIso_pentagon_right hR R outerComm outerComm_naturality a (.mop e') (.mop e) (fun y ↦
        (Category.id_comp _).trans (((BalancedPair.actFstMap_pair (x := BalancedPair.actSnd y _)
          (y := BalancedPair.actSnd (BalancedPair.actSnd y _) _) a (𝟙 y.fst)
            (αᵣ y.snd e e').hom).trans (by
            rw [MonoidalLeftAction.actionHomRight_id])).trans (by simp [outerComm]; rfl))) Z
    triangle_left := fun Z e ↦
      L.commIso_triangle_left hR R outerComm outerComm_naturality (.mop e) (fun y ↦
        (Category.id_comp _).trans ((BalancedPair.actSndMap_pair (x := BalancedPair.actFst _ y)
          (y := y) e (λₗ y.fst).hom (𝟙 y.snd)).trans (by
            rw [MonoidalRightAction.id_actionHomLeft]
            rfl)).symm) Z
    triangle_right := fun a Z ↦
      L.commIso_triangle_right hR R outerComm outerComm_naturality a (fun y ↦
        (Category.id_comp _).trans ((BalancedPair.actFstMap_pair (x := BalancedPair.actSnd y _)
          (y := y) a (𝟙 y.fst) (ρᵣ y.snd).hom).trans (by
            rw [MonoidalLeftAction.actionHomRight_id]
            rfl))) Z }

theorem iso_pair_left (a : A) {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    (L.functor a).map ((B.toFunctor.map f).app n ≫ (B.toFunctor.obj m').map g) ≫
        (L.iso a ⟨m', n'⟩).hom =
      (L.iso a ⟨m, n⟩).hom ≫
        (B.toFunctor.map (a ⊴ₗ f)).app n ≫ (B.toFunctor.obj (a ⊙ₗ m')).map g := by
  have e := L.iso_naturality a (BalancedPair.pair f g : (⟨m, n⟩ : BalancedPair k C M N) ⟶ ⟨m', n'⟩)
  rw [← BalancedPair.extendMap_pair B (x := ⟨m, n⟩) (y := ⟨m', n'⟩) f g]
  refine e.trans (congrArg (_ ≫ ·) ?_)
  exact (congrArg (BalancedPair.extendMap B _ _) (BalancedPair.actFstMap_pair
    (x := ⟨m, n⟩) (y := ⟨m', n'⟩) a f g)).trans (BalancedPair.extendMap_pair B _ _)

theorem iso_pair_right (e : E) {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    (R.functor (.mop e)).map ((B.toFunctor.map f).app n ≫ (B.toFunctor.obj m').map g) ≫
        (R.iso (.mop e) ⟨m', n'⟩).hom =
      (R.iso (.mop e) ⟨m, n⟩).hom ≫
        (B.toFunctor.map f).app (n ⊙ᵣ e) ≫ (B.toFunctor.obj m').map (g ⊵ᵣ e) := by
  have h := R.iso_naturality (.mop e)
    (BalancedPair.pair f g : (⟨m, n⟩ : BalancedPair k C M N) ⟶ ⟨m', n'⟩)
  rw [← BalancedPair.extendMap_pair B (x := ⟨m, n⟩) (y := ⟨m', n'⟩) f g]
  refine h.trans (congrArg (_ ≫ ·) ?_)
  exact (congrArg (BalancedPair.extendMap B _ _) (BalancedPair.actSndMap_pair
    (x := ⟨m, n⟩) (y := ⟨m', n'⟩) e f g)).trans (BalancedPair.extendMap_pair B _ _)

theorem iso_balance_left (a : A) (m : M) (c : C) (n : N) :
    (L.functor a).map (B.balance m c n).hom ≫ (L.iso a ⟨m, c ⊙ₗ n⟩).hom =
      (L.iso a ⟨m ⊙ᵣ c, n⟩).hom ≫
        (B.toFunctor.map (BimoduleCategory.middle k a m c).inv).app n ≫
          (B.balance (a ⊙ₗ m) c n).hom := by
  rw [← extendMap_balanceHom (B := B) m c n]
  refine (L.iso_naturality a (BalancedPair.balanceHom k m c n)).trans (congrArg (_ ≫ ·) ?_)
  exact (congrArg (BalancedPair.extendMap B _ _) (BalancedPair.actFstMap_homMk a c _ _)).trans
    ((BalancedPair.extendMap_homMk B c _ _).trans (by simp; rfl))

theorem iso_balance_right (e : E) (m : M) (c : C) (n : N) :
    (R.functor (.mop e)).map (B.balance m c n).hom ≫ (R.iso (.mop e) ⟨m, c ⊙ₗ n⟩).hom =
      (R.iso (.mop e) ⟨m ⊙ᵣ c, n⟩).hom ≫ (B.balance m c (n ⊙ᵣ e)).hom ≫
        (B.toFunctor.obj m).map (BimoduleCategory.middle k c n e).inv := by
  rw [← extendMap_balanceHom (B := B) m c n]
  refine (R.iso_naturality (.mop e) (BalancedPair.balanceHom k m c n)).trans (congrArg (_ ≫ ·) ?_)
  exact (congrArg (BalancedPair.extendMap B _ _) (BalancedPair.actSndMap_homMk e c _ _)).trans
    ((BalancedPair.extendMap_homMk B c _ _).trans (by simp; rfl))

/-- The balanced functor of the product respects the outer actions. -/
noncomputable def outerBalanced :
    letI := L.toAction h.restrictsUniquely
    letI := h.outerRightAction R
    letI := h.outerBimodule hMl' hNr' L R
    BimoduleBalancedFunctor k A C E M N P := by
  letI := L.toAction h.restrictsUniquely
  letI := h.outerRightAction R
  letI := h.outerBimodule hMl' hNr' L R
  refine
    { toBalancedFunctor := B
      leftIso := fun a m n ↦ L.iso a ⟨m, n⟩
      rightIso := fun m n e ↦ R.iso (.mop e) ⟨m, n⟩
      leftIso_naturality_left := fun φ m n ↦ ?_
      leftIso_naturality_middle := fun a m m' g n ↦ ?_
      leftIso_naturality_right := fun a m n n' g ↦ ?_
      rightIso_naturality_left := fun {m m'} g n e ↦ ?_
      rightIso_naturality_middle := fun m n n' g e ↦ ?_
      rightIso_naturality_right := fun m n _ _ ψ ↦ ?_
      leftIso_assoc := fun a a' m n ↦ ?_
      leftIso_unit := fun m n ↦ ?_
      rightIso_assoc := fun m n e e' ↦ ?_
      rightIso_unit := fun m n ↦ ?_
      leftIso_balance := fun a m c n ↦ iso_balance_left L a m c n
      rightIso_balance := fun m c n e ↦ iso_balance_right R e m c n
      leftIso_rightIso := fun a m n e ↦ ?_ }
  · refine (L.actMap_app_comp h.restrictsUniquely φ ⟨m, n⟩).trans
      (congrArg (_ ≫ ·) ((BalancedPair.extendMap_pair B _ _).trans ?_))
    exact (congrArg (_ ≫ ·) ((B.toFunctor.obj _).map_id _)).trans (Category.comp_id _)
  · have e := iso_pair_left L a g (𝟙 n)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at e
    erw [Category.comp_id] at e
    exact e
  · have e := iso_pair_left L a (𝟙 m) g
    simp only [MonoidalLeftAction.actionHomRight_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp] at e
    erw [Category.id_comp] at e
    exact e
  · have e' := iso_pair_right R e g (𝟙 n)
    simp only [MonoidalRightAction.id_actionHomLeft, CategoryTheory.Functor.map_id,
      Category.comp_id] at e'
    erw [Category.comp_id] at e'
    exact e'
  · have e' := iso_pair_right R e (𝟙 m) g
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at e'
    erw [Category.id_comp] at e'
    exact e'
  · refine (R.actMap_app_comp h.restrictsUniquely ψ.mop ⟨m, n⟩).trans
      (congrArg (_ ≫ ·) ((BalancedPair.extendMap_pair B _ _).trans ?_))
    exact (congrArg (fun t ↦ NatTrans.app t _ ≫ _) (B.toFunctor.map_id _)).trans
      (Category.id_comp _)
  · refine ((L.actAssoc_hom_app_comp h.restrictsUniquely a a' ⟨m, n⟩).trans
      (congrArg (_ ≫ ·) ((BalancedPair.extendMap_pair B _ _).trans ?_))).symm
    exact (congrArg (_ ≫ ·) ((B.toFunctor.obj _).map_id _)).trans (Category.comp_id _)
  · refine ((L.actUnit_hom_app h.restrictsUniquely ⟨m, n⟩).trans
      (congrArg (_ ≫ ·) ((BalancedPair.extendMap_pair B _ _).trans ?_))).symm
    exact (congrArg (_ ≫ ·) ((B.toFunctor.obj _).map_id _)).trans (Category.comp_id _)
  · refine ((R.actAssoc_hom_app_comp h.restrictsUniquely (.mop e') (.mop e) ⟨m, n⟩).trans
      (congrArg (_ ≫ ·) ((BalancedPair.extendMap_pair B _ _).trans ?_))).symm
    exact (congrArg (fun t ↦ NatTrans.app t _ ≫ _) (B.toFunctor.map_id _)).trans
      (Category.id_comp _)
  · refine ((R.actUnit_hom_app h.restrictsUniquely ⟨m, n⟩).trans
      (congrArg (_ ≫ ·) ((BalancedPair.extendMap_pair B _ _).trans ?_))).symm
    exact (congrArg (fun t ↦ NatTrans.app t _ ≫ _) (B.toFunctor.map_id _)).trans
      (Category.id_comp _)
  · exact ((L.commIso_hom_app_comp h.restrictsUniquely R outerComm outerComm_naturality a (.mop e)
      ⟨m, n⟩).trans (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
        ((BalancedPair.extend B).map_id _)).trans (Category.comp_id _)))).symm

end BalancedFunctor.IsBalancedDeligneKellyProduct

end Canon
