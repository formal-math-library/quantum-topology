import Canon.Other.Proofs.HigherCategory.BraidedMorita.HorizontalComposition
import Canon.Other.Proofs.Lemmas.Category.Action.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.Crossing
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair.Componentwise

/-!
# Componentwise actions of pairs for a horizontal composite

For centred bimodules `M` from `C₁` to `D₁` and `N` from `C₂` to `D₂`, pairs in `C₁ × C₂` and
pairs in `D₁ × D₂` act componentwise on balanced pairs over the middle braided category: one side
commutes with the balancing through a middle isomorphism, the other through a half-braiding.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

section

variable {k : Type w} [CommRing k] {A : Type u₄} [Category.{v₄} A] [MonoidalCategory A]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

private theorem forget_δ (F : A ⥤ DrinfeldCenter C) [F.Monoidal] (a a' : A) :
    δ (F ⋙ DrinfeldCenter.forget C) a a' = (δ F a a').f :=
  Category.comp_id _

private theorem forget_η (F : A ⥤ DrinfeldCenter C) [F.Monoidal] :
    η (F ⋙ DrinfeldCenter.forget C) = (η F).f :=
  Category.comp_id _

variable [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]

private theorem middle_inv_pentagon_left (c c' : C) (m : M) (d : D) :
    (BimoduleCategory.middle k (c ⊗ c') m d).inv ≫ (αₗ c c' m).hom ⊵ᵣ d =
      (αₗ c c' (m ⊙ᵣ d)).hom ≫ c ⊴ₗ (BimoduleCategory.middle k c' m d).inv ≫
        (BimoduleCategory.middle k c (c' ⊙ₗ m) d).inv := by
  rw [Iso.inv_comp_eq, reassoc_of% (BimoduleCategory.pentagon_left (k := k) c c' m d)]
  simp

private theorem middle_inv_pentagon_right (c : C) (m : M) (d d' : D) :
    (BimoduleCategory.middle k c m (d ⊗ d')).inv ≫ (αᵣ (c ⊙ₗ m) d d').hom =
      c ⊴ₗ (αᵣ m d d').hom ≫ (BimoduleCategory.middle k c (m ⊙ᵣ d) d').inv ≫
        (BimoduleCategory.middle k c m d).inv ⊵ᵣ d' := by
  rw [Iso.inv_comp_eq, reassoc_of% (BimoduleCategory.pentagon_right (k := k) c m d d')]
  simp

private theorem middle_inv_triangle_left (m : M) (d : D) :
    (BimoduleCategory.middle k (𝟙_ C) m d).inv ≫ (λₗ m).hom ⊵ᵣ d = (λₗ (m ⊙ᵣ d)).hom := by
  rw [Iso.inv_comp_eq, BimoduleCategory.triangle_left]

private theorem middle_inv_triangle_right (c : C) (m : M) :
    (BimoduleCategory.middle k c m (𝟙_ D)).inv ≫ (ρᵣ (c ⊙ₗ m)).hom = c ⊴ₗ (ρᵣ m).hom := by
  rw [Iso.inv_comp_eq, BimoduleCategory.triangle_right]

private theorem middle_inv_naturality_right (c : C) (m : M) {d d' : D} (f : d ⟶ d') :
    (BimoduleCategory.middle k c m d).inv ≫ (c ⊙ₗ m) ⊴ᵣ f =
      c ⊴ₗ (m ⊴ᵣ f) ≫ (BimoduleCategory.middle k c m d').inv := by
  rw [Iso.inv_comp_eq, reassoc_of% (BimoduleCategory.middle_naturality_right (k := k) c m f).symm]
  simp

private theorem middle_inv_naturality_left {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
    (BimoduleCategory.middle k c m d).inv ≫ (f ⊵ₗ m) ⊵ᵣ d =
      f ⊵ₗ (m ⊙ᵣ d) ≫ (BimoduleCategory.middle k c' m d).inv := by
  rw [Iso.inv_comp_eq, reassoc_of% (BimoduleCategory.middle_naturality_left (k := k) f m d).symm]
  simp

private theorem middle_cross (c : C) (m : M) {d d' : D} (β : d ⊗ d' ⟶ d' ⊗ d) :
    (BimoduleCategory.middle k c m d).inv ⊵ᵣ d' ≫
        ((αᵣ (c ⊙ₗ m) d d').inv ≫ (c ⊙ₗ m) ⊴ᵣ β ≫ (αᵣ (c ⊙ₗ m) d' d).hom) ≫
          (BimoduleCategory.middle k c m d').hom ⊵ᵣ d =
      (BimoduleCategory.middle k c (m ⊙ᵣ d) d').hom ≫
        c ⊴ₗ ((αᵣ m d d').inv ≫ m ⊴ᵣ β ≫ (αᵣ m d' d).hom) ≫
          (BimoduleCategory.middle k c (m ⊙ᵣ d') d).inv := by
  have h₁ := BimoduleCategory.pentagon_right (k := k) c m d d'
  have h₂ := middle_inv_pentagon_right (k := k) c m d' d
  have h₃ := BimoduleCategory.middle_naturality_right (k := k) c m β
  rw [← cancel_epi ((BimoduleCategory.middle k c m d).hom ⊵ᵣ d'),
    ← cancel_epi (αᵣ (c ⊙ₗ m) d d').hom]
  simp only [MonoidalRightAction.hom_inv_actionHomLeft_assoc,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% h₁]
  simp only [MonoidalLeftAction.actionHomRight_hom_inv_assoc]
  rw [← reassoc_of% h₃, ← cancel_mono ((BimoduleCategory.middle k c m d').inv ⊵ᵣ d)]
  simp only [Category.assoc, MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id]
  rw [← h₂, Iso.hom_inv_id_assoc]

private theorem cross_middle (m : M) (d : D) {c c' : C} (β : c ⊗ c' ⟶ c' ⊗ c) :
    c ⊴ₗ (BimoduleCategory.middle k c' m d).hom ≫
        ((αₗ c c' (m ⊙ᵣ d)).inv ≫ β ⊵ₗ (m ⊙ᵣ d) ≫ (αₗ c' c (m ⊙ᵣ d)).hom) ≫
          c' ⊴ₗ (BimoduleCategory.middle k c m d).inv =
      (BimoduleCategory.middle k c (c' ⊙ₗ m) d).inv ≫
        ((αₗ c c' m).inv ≫ β ⊵ₗ m ≫ (αₗ c' c m).hom) ⊵ᵣ d ≫
          (BimoduleCategory.middle k c' (c ⊙ₗ m) d).hom := by
  have h₁ := BimoduleCategory.pentagon_left (k := k) c c' m d
  have h₂ := middle_inv_pentagon_left (k := k) c' c m d
  have h₃ := middle_inv_naturality_left (k := k) β m d
  rw [← cancel_epi (BimoduleCategory.middle k c (c' ⊙ₗ m) d).hom,
    ← cancel_epi ((αₗ c c' m).hom ⊵ᵣ d)]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc, Iso.hom_inv_id_assoc,
    MonoidalRightAction.hom_inv_actionHomLeft_assoc]
  rw [← reassoc_of% h₁]
  simp only [Iso.hom_inv_id_assoc]
  rw [← cancel_epi (BimoduleCategory.middle k (c ⊗ c') m d).inv, Iso.inv_hom_id_assoc,
    reassoc_of% h₃, reassoc_of% h₂]
  simp

end

namespace CenteredBimodule

attribute [local instance] outerRightAction outerLeftAction fstLeftAction sndLeftAction
  fstRightAction sndRightAction MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃}
  (M : CenteredBimodule C₁ D₁) (N : CenteredBimodule C₂ D₂)

/-- Pairs in the sources act componentwise, crossing the middle category by the middle
isomorphism on the first half and by the half-braiding in `C₂` on the second. -/
noncomputable def sourcePairData :
    BalancedPair.ComponentwiseData (C₁.carrier × C₂.carrier) A₂.carrier M.carrier N.carrier where
  fstIso p m a := (BimoduleCategory.middle k p.1 m (D₁.rightFunctor.obj a)).symm
  sndIso a p n := centralLeftCross C₂.central.left a p.2 n
  fstIso_naturality_left {p p'} φ m a := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (BimoduleCategory.middle_naturality_left φ.1 m (D₁.rightFunctor.obj a)).symm
  fstIso_naturality_middle p {m m'} g a := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (BimoduleCategory.middle_naturality p.1 g (D₁.rightFunctor.obj a)).symm
  fstIso_naturality_right p m {a a'} ψ := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (BimoduleCategory.middle_naturality_right p.1 m (D₁.rightFunctor.map ψ)).symm
  fstIso_tensor_left p q m a := middle_inv_pentagon_left p.1 q.1 m (D₁.rightFunctor.obj a)
  fstIso_unit_left m a := middle_inv_triangle_left m (D₁.rightFunctor.obj a)
  fstIso_tensor_right p m a a' := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (middle_inv_naturality_right (k := k) p.1 m (δ D₁.rightFunctor a a')))).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (MonoidalLeftAction.actionHomRight_comp _ _ _)).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (middle_inv_pentagon_right p.1 m _ _)).trans (Category.assoc _ _ _).symm)
  fstIso_unit_right p m := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (middle_inv_naturality_right (k := k) p.1 m (η D₁.rightFunctor)))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (middle_inv_triangle_right p.1 m)).trans
      (MonoidalLeftAction.actionHomRight_comp _ _ _).symm)
  sndIso_naturality_left ψ p n := centralLeftCross_naturality_left C₂.central.left ψ p.2 n
  sndIso_naturality_middle a _ _ φ n :=
    centralLeftCross_naturality_middle C₂.central.left a φ.2 n
  sndIso_naturality_right a p _ _ h :=
    centralLeftCross_naturality_right C₂.central.left a p.2 h
  sndIso_tensor_left a p q n := centralLeftCross_tensor C₂.central.left a p.2 q.2 n
  sndIso_unit_left a n := centralLeftCross_unit C₂.central.left a n
  sndIso_tensor_right a a' p n := by
    have e : ∀ n : N.carrier, (αₗ a a' n).hom =
        (δ C₂.central.left a a').f ⊵ₗ n ≫
          (αₗ (C₂.central.left.obj a).1 (C₂.central.left.obj a').1 n).hom :=
      fun n ↦ congrArg (· ⊵ₗ n ≫ _) (forget_δ C₂.central.left a a')
    rw [e, e]
    exact centralLeftCross_tensorObj C₂.central.left a a' p.2 n
  sndIso_unit_right p n := by
    have e : ∀ n : N.carrier, (MonoidalLeftAction.actionUnitIso (C := A₂.carrier) n).hom =
        (η C₂.central.left).f ⊵ₗ n ≫ (λₗ n).hom :=
      fun n ↦ congrArg (· ⊵ₗ n ≫ _) (forget_η C₂.central.left)
    rw [e, e]
    exact centralLeftCross_unitObj C₂.central.left p.2 n

/-- Pairs in the targets act componentwise from the right, crossing the middle category by the
half-braiding in `D₁` on the first half and by the middle isomorphism on the second. -/
noncomputable def targetPairData :
    BalancedPair.ComponentwiseData (D₁.carrier × D₂.carrier)ᴹᵒᵖ A₂.carrier M.carrier
      N.carrier where
  fstIso q m a := centralRightCross D₁.central.right m a q.unmop.1
  sndIso a q n := (BimoduleCategory.middle k (C₂.leftFunctor.obj a) n q.unmop.2).symm
  fstIso_naturality_left φ m a :=
    centralRightCross_naturality_right D₁.central.right m a φ.unmop.1
  fstIso_naturality_middle q _ _ g a :=
    centralRightCross_naturality_left D₁.central.right g a q.unmop.1
  fstIso_naturality_right q m _ _ ψ :=
    centralRightCross_naturality_middle D₁.central.right m ψ q.unmop.1
  fstIso_tensor_left p q m a :=
    centralRightCross_tensor D₁.central.right m a q.unmop.1 p.unmop.1
  fstIso_unit_left m a := centralRightCross_unit D₁.central.right m a
  fstIso_tensor_right q m a a' := by
    have e : ∀ m : M.carrier, (αᵣ m a a').hom =
        m ⊴ᵣ (δ D₁.central.right a a').f ≫
          (αᵣ m (D₁.central.right.obj a).1 (D₁.central.right.obj a').1).hom :=
      fun m ↦ congrArg (m ⊴ᵣ · ≫ _) (forget_δ D₁.central.right a a')
    rw [e, e]
    exact centralRightCross_tensorObj D₁.central.right m a a' q.unmop.1
  fstIso_unit_right q m := by
    have e : ∀ m : M.carrier, (MonoidalRightAction.actionUnitIso (C := A₂.carrier) m).hom =
        m ⊴ᵣ (η D₁.central.right).f ≫ (ρᵣ m).hom :=
      fun m ↦ congrArg (m ⊴ᵣ · ≫ _) (forget_η D₁.central.right)
    rw [e, e]
    exact centralRightCross_unitObj D₁.central.right m q.unmop.1
  sndIso_naturality_left {a a'} ψ q n := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (BimoduleCategory.middle_naturality_left (C₂.leftFunctor.map ψ) n q.unmop.2).symm
  sndIso_naturality_middle a {q q'} φ n := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (BimoduleCategory.middle_naturality_right (C₂.leftFunctor.obj a) n φ.unmop.2).symm
  sndIso_naturality_right a q {n n'} g := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (BimoduleCategory.middle_naturality (C₂.leftFunctor.obj a) g q.unmop.2).symm
  sndIso_tensor_left a p q n :=
    middle_inv_pentagon_right (C₂.leftFunctor.obj a) n q.unmop.2 p.unmop.2
  sndIso_unit_left a n := middle_inv_triangle_right (C₂.leftFunctor.obj a) n
  sndIso_tensor_right a a' q n := by
    refine (congrArg (_ ≫ ·) (MonoidalRightAction.comp_actionHomLeft _ _ q.unmop.2)).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (middle_inv_naturality_left (k := k) (δ C₂.leftFunctor a a') n q.unmop.2))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (middle_inv_pentagon_left _ _ n q.unmop.2)).trans (Category.assoc _ _ _).symm)
  sndIso_unit_right q n := by
    refine (congrArg (_ ≫ ·) (MonoidalRightAction.comp_actionHomLeft _ _ q.unmop.2)).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (middle_inv_naturality_left (k := k) (η C₂.leftFunctor) n q.unmop.2))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (middle_inv_triangle_left n q.unmop.2))

/-- Middle isomorphisms commute with the two crossings on first halves. -/
theorem sourcePairData_targetPairData_fst (p : C₁.carrier × C₂.carrier)
    (q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ) (m : M.carrier) (a : A₂.carrier) :
    q ⊴ₗ ((sourcePairData M N).fstIso p m a).hom ≫
        ((targetPairData M N).fstIso q (p ⊙ₗ m) a).hom ≫
          (BimoduleCategory.middle k p.1 m q.unmop.1).hom ⊵ᵣ a =
      (BimoduleCategory.middle k p.1 (m ⊙ᵣ a) q.unmop.1).hom ≫
        p ⊴ₗ ((targetPairData M N).fstIso q m a).hom ≫
          ((sourcePairData M N).fstIso p (q ⊙ₗ m) a).hom :=
  middle_cross p.1 m ((D₁.central.right.obj a).2.β q.unmop.1).hom

/-- Middle isomorphisms commute with the two crossings on second halves. -/
theorem sourcePairData_targetPairData_snd (p : C₁.carrier × C₂.carrier)
    (q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ) (a : A₂.carrier) (n : N.carrier) :
    a ⊴ₗ (BimoduleCategory.middle k p.2 n q.unmop.2).hom ≫
        ((sourcePairData M N).sndIso a p (q ⊙ₗ n)).hom ≫
          p ⊴ₗ ((targetPairData M N).sndIso a q n).hom =
      ((targetPairData M N).sndIso a q (p ⊙ₗ n)).hom ≫
        q ⊴ₗ ((sourcePairData M N).sndIso a p n).hom ≫
          (BimoduleCategory.middle k p.2 (a ⊙ₗ n) q.unmop.2).hom :=
  cross_middle n q.unmop.2 ((C₂.central.left.obj a).2.β p.2).hom

end CenteredBimodule

end Canon
