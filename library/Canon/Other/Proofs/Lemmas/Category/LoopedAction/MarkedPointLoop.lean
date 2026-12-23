import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.CompactObjects
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.Contraction
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MarkedPointBalanced
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Loops at a marked point

When the pairs act on `G O` by the contracted loops on `O`, the loop of a looped action is, in the
category at a marked point, the loop of the braided module category: first at `O` by the swapped
pairing, then at every object acted on by the relations of the loops, and so everywhere.

See more: Ben-Zvi, Brochier, Jordan, *Quantum character varieties and braided module categories*,
Section 5.

## Main results

* `Canon.loopTensor_loop`: the balancing takes the loop of the action to that of the module.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonObj

noncomputable section

namespace Canon

universe v u u' vE uE

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M] [BraidedModuleCategory A M]
  {E : Type uE} [Category.{vE} E]

attribute [local instance] endofunctorMonoidalCategory

open RightActionEnd
open BraidedModuleCategory (loop)

/-- The loop beside an object is the loop round it between two inverse braidings. -/
theorem whiskeredLoop_eq_loop (m : M) (c a : A) :
    whiskeredLoop m c a = (β_ a c).inv ⊵ₗ m ≫ (αₗ a c m).hom ≫ (loop a (c ⊙ₗ m)).hom ≫
      (αₗ a c m).inv ≫ (β_ c a).inv ⊵ₗ m := by
  simp [whiskeredLoop, BraidedModuleCategory.loop_action]

variable {act : A ⥤ E ⥤ E} [act.Monoidal] {O : E} {G : E ⥤ A} (adj : act.flip.obj O ⊣ G)

omit [BraidedCategory A] in
theorem one_tau (x : A) :
    (λ_ x).inv ≫ RightActionEnd.one adj ▷ x ≫ tau adj O x = adj.unit.app x := by
  refine RightActionEnd.hom_ext adj ?_
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, tau_ev]
  rw [← δ_naturalityₗ_assoc, ← Functor.map_comp, RightActionEnd.one, transpose_ev]
  simp only [ev]
  refine Eq.trans ?_ (adj.left_triangle_components x).symm
  simp

omit [BraidedCategory A] [BraidedModuleCategory A M] in
/-- The generator of the free module on `m`. -/
def pureGenerator (m : M) : m ⟶ G.obj O ⊙ₗ m :=
  (λₗ[A] m).inv ≫ RightActionEnd.one adj ⊵ₗ m

omit [BraidedCategory A] [BraidedModuleCategory A M] in
/-- A map out of the free module is fixed on its generator. -/
theorem pureModule_hom_f {m : M} {Y : (actionMonad (algebra adj) M).Algebra}
    (g : pureModule adj M O m ⟶ Y) :
    g.f = G.obj O ⊴ₗ (pureGenerator adj m ≫ g.f) ≫ endAct adj Y := by
  suffices ∀ f : G.obj O ⊙ₗ m ⟶ Y.A, G.obj O ⊴ₗ f ≫ endAct adj Y =
      ((αₗ (G.obj O) (G.obj O) m).inv ≫ actOn adj O ⊵ₗ m) ≫ f →
      f = G.obj O ⊴ₗ (pureGenerator adj m ≫ f) ≫ endAct adj Y from this g.f (endAct_comm adj g)
  intro f hf
  have he : G.obj O ⊴ₗ pureGenerator adj m ≫ (αₗ (G.obj O) (G.obj O) m).inv ≫
      actOn adj O ⊵ₗ m = 𝟙 (G.obj O ⊙ₗ m) := by
    rw [← cancel_epi (G.obj O ⊴ₗ (λₗ[A] m).hom), ← cancel_epi (αₗ (G.obj O) (𝟙_ A) m).hom]
    simp only [pureGenerator, actionHomRight_comp, Category.assoc, actionHomRight_hom_inv_assoc,
      Category.comp_id]
    rw [← reassoc_of% (whiskerLeft_actionHomLeft (G.obj O) (RightActionEnd.one adj) m),
      ← comp_actionHomLeft, actOn_one]
    simp
  rw [actionHomRight_comp, Category.assoc, hf, Category.assoc, reassoc_of% he]

omit [BraidedCategory A] [BraidedModuleCategory A M] in
/-- Maps out of the free module agree if they agree on its generator. -/
theorem pureModule_hom_ext {m : M} {Y : (actionMonad (algebra adj) M).Algebra}
    {g g' : pureModule adj M O m ⟶ Y} (h : pureGenerator adj m ≫ g.f = pureGenerator adj m ≫ g'.f) :
    g = g' :=
  Monad.Algebra.Hom.ext ((pureModule_hom_f adj g).trans
    ((congrArg (fun t ↦ G.obj O ⊴ₗ t ≫ endAct adj Y) h).trans (pureModule_hom_f adj g').symm))

variable (c : CoendCowedge A) (μB : c.pt ⟶ (algebra adj).X) (hA : RightDualFamily.{v} A)
  [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)]
  [∀ P a, IsIso (tau adj P a)]

instance loopTensor_obj_preservesColimits (P : E) :
    PreservesColimitsOfSize.{v, v} ((loopTensor adj M c μB hA).obj P) := by
  have : PreservesColimitsOfSize.{v, v}
      ((pureModuleFunctor adj M).obj P ⋙ (actionMonad (algebra adj) M).forget) :=
    inferInstanceAs (PreservesColimitsOfSize.{v, v} (actionLeft M (G.obj P)))
  have : PreservesColimitsOfSize.{v, v} ((pureModuleFunctor adj M).obj P) :=
    preservesColimits_of_reflects_of_preserves _ (actionMonad (algebra adj) M).forget
  have : PreservesColimitsOfSize.{v, v} (loopReflect M c μB hA) :=
    (loopReflectAdjunction M c μB hA).leftAdjoint_preservesColimits
  exact inferInstanceAs (PreservesColimitsOfSize.{v, v}
    ((pureModuleFunctor adj M).obj P ⋙ loopReflect M c μB hA))

/-- A map between actions on `P` and a family of maps in the category at the marked point which
the balancing identifies. -/
def Corresponds (P : E) {x y : A} (f : (act.obj x).obj P ⟶ (act.obj y).obj P)
    (t : ∀ m : M, ((loopTensor adj M c μB hA).obj P).obj (x ⊙ₗ m) ⟶
      ((loopTensor adj M c μB hA).obj P).obj (y ⊙ₗ m)) : Prop :=
  ∀ m, t m ≫ (loopShift adj c μB hA P y m).hom =
    (loopShift adj c μB hA P x m).hom ≫ ((loopTensor adj M c μB hA).map f).app m

theorem corresponds_map (P : E) {x y : A} (h : x ⟶ y) :
    Corresponds adj c μB hA P ((act.map h).app P) fun m : M ↦
      ((loopTensor adj M c μB hA).obj P).map (h ⊵ₗ m) :=
  fun m ↦ loopShift_natural_middle adj c μB hA P h m

theorem Corresponds.comp {P : E} {x y z : A} {f : (act.obj x).obj P ⟶ (act.obj y).obj P}
    {f' : (act.obj y).obj P ⟶ (act.obj z).obj P} {t t'}
    (h : Corresponds adj c μB hA P (M := M) f t) (h' : Corresponds adj c μB hA P f' t') :
    Corresponds adj c μB hA P (f ≫ f') fun m ↦ t m ≫ t' m := fun m ↦ by
  rw [Category.assoc, h' m, ← Category.assoc, h m, Functor.map_comp, NatTrans.comp_app,
    Category.assoc]

theorem Corresponds.followed {P : E} {x y : A} {f : (act.obj x).obj P ⟶ (act.obj y).obj P} {t}
    (h : Corresponds adj c μB hA P (M := M) f t) (z : A) :
    Corresponds adj c μB hA P (LoopedAction.followed act P z f) fun m ↦
      ((loopTensor adj M c μB hA).obj P).map (αₗ x z m).hom ≫ t (z ⊙ₗ m) ≫
        ((loopTensor adj M c μB hA).obj P).map (αₗ y z m).inv := fun m ↦ by
  simp only [Category.assoc, ← loopShift_tensor]
  rw [reassoc_of% (h (z ⊙ₗ m)), loopShift_natural_left_assoc]
  simp only [LoopedAction.followed, Functor.map_comp, NatTrans.comp_app]
  have hx : (loopShift adj c μB hA P (x ⊗ z) m).hom =
      ((loopTensor adj M c μB hA).obj P).map (αₗ x z m).hom ≫
        (loopShift adj c μB hA P x (z ⊙ₗ m)).hom ≫
        (loopShift adj c μB hA ((act.obj x).obj P) z m).hom ≫
        ((loopTensor adj M c μB hA).map ((Functor.LaxMonoidal.μ act x z).app P)).app m := by
    rw [loopShift_tensor, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [hx]
  simp only [Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
  simp

variable (L : LoopedAction act)
  (hμ : ∀ (V : A) [HasRightDual V], c.ι V ≫ μB = transpose adj (L.contraction O V))

include hμ in
omit [HasColimitsOfSize.{v, v} M] [∀ X : A, PreservesColimitsOfSize.{v, v} (actionLeft M X)] in
/-- Into a module on which the pairs act by the loop, the contracted loop of the action at `O` is
that of the module. -/
theorem pureModule_contraction (V : A) [HasRightDual V] (m : M)
    {Y : (actionMonad (algebra adj) M).Algebra} (hY : loopModules M c μB Y)
    (g : pureModule adj M O m ⟶ Y) :
    ((pureModuleFunctor adj M).obj O).map (loopContraction m V) ≫ g =
      (pureShift adj O ((Vᘁ : A) ⊗ V) m).hom ≫
        ((pureModuleFunctor adj M).map (L.contraction O V)).app m ≫ g := by
  refine pureModule_hom_ext adj ?_
  let x : (Vᘁ : A) ⊗ V ⟶ G.obj O := c.ι V ≫ μB
  change pureGenerator adj (((Vᘁ : A) ⊗ V) ⊙ₗ m) ≫ G.obj O ⊴ₗ loopContraction m V ≫ g.f =
    pureGenerator adj (((Vᘁ : A) ⊗ V) ⊙ₗ m) ≫
      ((αₗ (G.obj O) ((Vᘁ : A) ⊗ V) m).inv ≫ tau adj O ((Vᘁ : A) ⊗ V) ⊵ₗ m) ≫
        G.map (L.contraction O V) ⊵ₗ m ≫ g.f
  have hx : pureGenerator adj (((Vᘁ : A) ⊗ V) ⊙ₗ m) ≫
      ((αₗ (G.obj O) ((Vᘁ : A) ⊗ V) m).inv ≫ tau adj O ((Vᘁ : A) ⊗ V) ⊵ₗ m) ≫
        G.map (L.contraction O V) ⊵ₗ m = x ⊵ₗ m := by
    rw [show x = _ from hμ V, RightActionEnd.transpose, Adjunction.homEquiv_unit, ← one_tau adj]
    simp only [pureGenerator, comp_actionHomLeft, Category.assoc]
    rw [← cancel_epi (λₗ[A] (((Vᘁ : A) ⊗ V) ⊙ₗ m)).hom,
      ← cancel_epi (αₗ (𝟙_ A) ((Vᘁ : A) ⊗ V) m).hom]
    simp only [Iso.hom_inv_id_assoc]
    rw [← reassoc_of% (whiskerRight_actionHomLeft ((Vᘁ : A) ⊗ V) (RightActionEnd.one adj) m),
      ← leftUnitor_actionHom_assoc, hom_inv_actionHomLeft_assoc]
  have hY' : x ⊵ₗ Y.A ≫ endAct adj Y = loopContraction Y.A V := hY V
  have hgen : x ⊵ₗ m ≫ g.f = loopContraction m V ≫ pureGenerator adj m ≫ g.f :=
    calc x ⊵ₗ m ≫ g.f = x ⊵ₗ m ≫ G.obj O ⊴ₗ (pureGenerator adj m ≫ g.f) ≫ endAct adj Y := by
          conv_lhs => rw [pureModule_hom_f adj g]
      _ = ((Vᘁ : A) ⊗ V) ⊴ₗ (pureGenerator adj m ≫ g.f) ≫ x ⊵ₗ Y.A ≫ endAct adj Y :=
          (action_exchange_assoc x _ _).symm
      _ = _ := by rw [hY', loopContraction_natural]
  let f : G.obj O ⊙ₗ m ⟶ Y.A := g.f
  replace hgen : x ⊵ₗ m ≫ f = loopContraction m V ≫ pureGenerator adj m ≫ f := hgen
  rw [Category.assoc] at hx
  change pureGenerator adj (((Vᘁ : A) ⊗ V) ⊙ₗ m) ≫ G.obj O ⊴ₗ loopContraction m V ≫ f =
    pureGenerator adj (((Vᘁ : A) ⊗ V) ⊙ₗ m) ≫
      ((αₗ (G.obj O) ((Vᘁ : A) ⊗ V) m).inv ≫ tau adj O ((Vᘁ : A) ⊗ V) ⊵ₗ m) ≫
        G.map (L.contraction O V) ⊵ₗ m ≫ f
  rw [Category.assoc, reassoc_of% hx, hgen]
  simp only [pureGenerator, Category.assoc]
  rw [← action_exchange_assoc, actionUnitIso_inv_naturality_assoc]

include hμ in
/-- At `O` a pair which acts, loops and is contracted is the contracted loop of the module. -/
theorem loopTensor_contraction (V : A) [HasRightDual V] (m : M) :
    ((loopTensor adj M c μB hA).obj O).map (loopContraction m V) =
      (loopShift adj c μB hA O ((Vᘁ : A) ⊗ V) m).hom ≫
        ((loopTensor adj M c μB hA).map (L.contraction O V)).app m := by
  let R := loopReflect M c μB hA
  let h := loopReflectAdjunction M c μB hA
  change R.map (((pureModuleFunctor adj M).obj O).map (loopContraction m V)) =
    R.map (pureShift adj O ((Vᘁ : A) ⊗ V) m).hom ≫
      R.map (((pureModuleFunctor adj M).map (L.contraction O V)).app m)
  refine Eq.trans ?_ (R.map_comp _ _)
  refine (h.homEquiv _ _).injective ?_
  rw [h.homEquiv_unit, h.homEquiv_unit]
  erw [h.unit_naturality, h.unit_naturality]
  exact (pureModule_contraction adj c μB L hμ V m (R.obj _).property _).trans
    (Category.assoc _ _ _).symm

include hμ in
/-- At `O` the balancing takes the loop of an object with a right dual to the loop of the
module. -/
theorem loopTensor_loop_dualizable (V : A) [HasRightDual V] (m : M) :
    ((loopTensor adj M c μB hA).obj O).map (loop V m).hom ≫ (loopShift adj c μB hA O V m).hom =
      (loopShift adj c μB hA O V m).hom ≫
        ((loopTensor adj M c μB hA).map ((L.loop V).hom.app O)).app m := by
  let K := (loopTensor adj M c μB hA).obj O
  let T : ∀ n : M, K.obj (V ⊙ₗ n) ⟶ K.obj (V ⊙ₗ n) := fun n ↦
    (loopShift adj c μB hA O V n).hom ≫
      ((loopTensor adj M c μB hA).map ((L.loop V).hom.app O)).app n ≫
      (loopShift adj c μB hA O V n).inv
  have hT : Corresponds adj c μB hA O (M := M) ((L.loop V).hom.app O) T := fun n ↦ by simp [T]
  have hw := ((((corresponds_map adj c μB hA O (β_ V (Vᘁ : A)).inv).comp adj c μB hA
    (hT.followed adj c μB hA (Vᘁ : A))).comp adj c μB hA
    (corresponds_map adj c μB hA O (β_ (Vᘁ : A) V).inv)).comp adj c μB hA
    (corresponds_map adj c μB hA O (ε_ V (Vᘁ : A))))
  -- the contracted loops agree, so the loops do after the swapped pairing
  have hC : ∀ n : M, T ((Vᘁ : A) ⊙ₗ n) ≫ K.map ((αₗ V (Vᘁ : A) n).inv ≫
      ((β_ (Vᘁ : A) V).inv ≫ ε_ V (Vᘁ : A)) ⊵ₗ n ≫ (λₗ[A] n).hom) =
        K.map ((loop V ((Vᘁ : A) ⊙ₗ n)).hom ≫ (αₗ V (Vᘁ : A) n).inv ≫
          ((β_ (Vᘁ : A) V).inv ≫ ε_ V (Vᘁ : A)) ⊵ₗ n ≫ (λₗ[A] n).hom) := fun n ↦ by
    have h := loopTensor_contraction adj c μB hA L hμ V n
    rw [L.contraction_eq, L.whiskeredLoop_eq] at h
    have hl : ((β_ V (Vᘁ : A)).inv ⊵ₗ n ≫ (αₗ V (Vᘁ : A) n).hom) ≫
        (loop V ((Vᘁ : A) ⊙ₗ n)).hom ≫ (αₗ V (Vᘁ : A) n).inv ≫
        ((β_ (Vᘁ : A) V).inv ≫ ε_ V (Vᘁ : A)) ⊵ₗ n ≫ (λₗ[A] n).hom =
          loopContraction n V := by
      simp [loopContraction, whiskeredLoop_eq_loop]
    have hn := hw n
    have hu : _ = K.map (λₗ[A] n).hom := loopShift_unit adj c μB hA O n
    rw [← cancel_epi (K.map ((β_ V (Vᘁ : A)).inv ⊵ₗ n ≫ (αₗ V (Vᘁ : A) n).hom)),
      ← K.map_comp _ ((loop V ((Vᘁ : A) ⊙ₗ n)).hom ≫ _), hl, h]
    simp only [K.map_comp, comp_actionHomLeft, Category.assoc, ← hu]
    simp only [Category.assoc] at hn
    rw [reassoc_of% hn]
    simp [LoopedAction.followed]
  -- the swapped pairing has a copairing
  let p := @BraidedCategory.exactPairing_swap A _ _ (reverseBraiding A) V (Vᘁ : A) _
  let e := (αₗ V (Vᘁ : A) (V ⊙ₗ m)).inv ≫
    ((β_ (Vᘁ : A) V).inv ≫ ε_ V (Vᘁ : A)) ⊵ₗ (V ⊙ₗ m) ≫ (λₗ[A] (V ⊙ₗ m)).hom
  let u := (λₗ[A] m).inv ≫ (η_ V (Vᘁ : A) ≫ (β_ V (Vᘁ : A)).hom) ⊵ₗ m ≫ (αₗ (Vᘁ : A) V m).hom
  have hzz : V ◁ (η_ V (Vᘁ : A) ≫ (β_ V (Vᘁ : A)).hom) ≫ (α_ V (Vᘁ : A) V).inv ≫
      ((β_ (Vᘁ : A) V).inv ≫ ε_ V (Vᘁ : A)) ▷ V = (ρ_ V).hom ≫ (λ_ V).inv :=
    @ExactPairing.coevaluation_evaluation A _ _ (Vᘁ : A) V p
  have he : V ⊴ₗ u ≫ e = 𝟙 (V ⊙ₗ m) := by
    rw [← cancel_epi (V ⊴ₗ (λₗ[A] m).hom), ← cancel_epi (αₗ V (𝟙_ A) m).hom,
      ← rightUnitor_actionHom_assoc]
    have hα : V ⊴ₗ (αₗ (Vᘁ : A) V m).hom ≫ (αₗ V (Vᘁ : A) (V ⊙ₗ m)).inv ≫
        (αₗ (V ⊗ (Vᘁ : A)) V m).inv =
          (αₗ V ((Vᘁ : A) ⊗ V) m).inv ≫ (α_ V (Vᘁ : A) V).inv ⊵ₗ m := by
      rw [← cancel_epi (αₗ V ((Vᘁ : A) ⊗ V) m).hom,
        ← cancel_epi ((α_ V (Vᘁ : A) V).hom ⊵ₗ m), associator_actionHom_assoc]
      simp [← comp_actionHomLeft]
    have := congrArg (fun t ↦ t ⊵ₗ m ≫ (αₗ (𝟙_ A) V m).hom ≫ (λₗ[A] (V ⊙ₗ m)).hom) hzz
    simp [← leftUnitor_actionHom, u, e, actionHomRight_comp, reassoc_of% hα] at this ⊢
    exact this
  have hnat : T m ≫ K.map (V ⊴ₗ u) = K.map (V ⊴ₗ u) ≫ T ((Vᘁ : A) ⊙ₗ (V ⊙ₗ m)) := by
    have hr := loopShift_natural_right adj c μB hA O V u
    rw [← cancel_mono (loopShift adj c μB hA O V ((Vᘁ : A) ⊙ₗ (V ⊙ₗ m))).hom]
    simp [T, K, hr, reassoc_of% hr]
  have : T m = K.map (loop V m).hom := by
    calc T m = T m ≫ K.map (V ⊴ₗ u ≫ e) := by rw [he, K.map_id, Category.comp_id]
      _ = K.map (V ⊴ₗ u) ≫ K.map ((loop V ((Vᘁ : A) ⊙ₗ (V ⊙ₗ m))).hom ≫ e) := by
          rw [K.map_comp, reassoc_of% hnat, hC]
      _ = _ := by
          rw [← K.map_comp, ← Category.assoc, BraidedModuleCategory.loop_naturality_right,
            Category.assoc, he, Category.comp_id]
  rw [← this]
  exact hT m

section All

variable [IsFinitelyAccessibleCategory.{v} A]
  [∀ m : M, PreservesColimitsOfSize.{v, v} (actionRight A m)]
  (hdual : ∀ V : A, IsFinitelyPresentable.{v} V → Nonempty (HasRightDual V))

include hμ hdual in
/-- At `O` the balancing takes every loop to the loop of the module. -/
theorem loopTensor_loop_base (a : A) (m : M) :
    ((loopTensor adj M c μB hA).obj O).map (loop a m).hom ≫ (loopShift adj c μB hA O a m).hom =
      (loopShift adj c μB hA O a m).hom ≫
        ((loopTensor adj M c μB hA).map ((L.loop a).hom.app O)).app m := by
  let F := actionRight A m ⋙ (loopTensor adj M c μB hA).obj O
  let F' := act.flip.obj O ⋙ (loopTensor adj M c μB hA).flip.obj m
  have h₁ : ∀ {a b : A} (f : a ⟶ b),
      ((loopTensor adj M c μB hA).obj O).map (f ⊵ₗ m) ≫
        ((loopTensor adj M c μB hA).obj O).map (loop b m).hom ≫
          (loopShift adj c μB hA O b m).hom =
      (((loopTensor adj M c μB hA).obj O).map (loop a m).hom ≫
        (loopShift adj c μB hA O a m).hom) ≫
          ((loopTensor adj M c μB hA).map ((act.map f).app O)).app m := fun f ↦ by
    rw [← Functor.map_comp_assoc, BraidedModuleCategory.loop_naturality_left,
      Functor.map_comp_assoc, loopShift_natural_middle, Category.assoc]
  have h₂ : ∀ {a b : A} (f : a ⟶ b),
      ((loopTensor adj M c μB hA).obj O).map (f ⊵ₗ m) ≫
        (loopShift adj c μB hA O b m).hom ≫
          ((loopTensor adj M c μB hA).map ((L.loop b).hom.app O)).app m =
      ((loopShift adj c μB hA O a m).hom ≫
          ((loopTensor adj M c μB hA).map ((L.loop a).hom.app O)).app m) ≫
        ((loopTensor adj M c μB hA).map ((act.map f).app O)).app m := fun f ↦ by
    rw [loopShift_natural_middle_assoc, Category.assoc, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, ← NatTrans.comp_app,
      L.naturality, NatTrans.comp_app]
  let l : F ⟶ F' :=
    { app := fun a ↦ ((loopTensor adj M c μB hA).obj O).map (loop a m).hom ≫
        (loopShift adj c μB hA O a m).hom
      naturality := fun _ _ f ↦ h₁ f }
  let r : F ⟶ F' :=
    { app := fun a ↦ (loopShift adj c μB hA O a m).hom ≫
        ((loopTensor adj M c μB hA).map ((L.loop a).hom.app O)).app m
      naturality := fun _ _ f ↦ h₂ f }
  exact NatTrans.congr_app (natTrans_ext_of_isFinitelyPresentable (α := l) (β := r)
    fun V hV ↦ by
      obtain ⟨_⟩ := hdual V hV
      exact loopTensor_loop_dualizable adj c μB hA L hμ V m) a

include hμ hdual in
/-- The balancing takes the loops of the action to those of the module. -/
theorem loopTensor_loop (P : E) (a : A) (m : M) :
    ((loopTensor adj M c μB hA).obj P).map (loop a m).hom ≫ (loopShift adj c μB hA P a m).hom =
      (loopShift adj c μB hA P a m).hom ≫
        ((loopTensor adj M c μB hA).map ((L.loop a).hom.app P)).app m := by
  let K := loopTensor adj M c μB hA
  -- on an object acted on, by the relations of the loops
  have hact : ∀ z : A, (K.obj ((act.obj z).obj O)).map (loop a m).hom ≫
      (loopShift adj c μB hA ((act.obj z).obj O) a m).hom =
        (loopShift adj c μB hA ((act.obj z).obj O) a m).hom ≫
          (K.map ((L.loop a).hom.app ((act.obj z).obj O))).app m := fun z ↦ by
    have hT : Corresponds adj c μB hA O (M := M) ((L.loop a).hom.app O)
        fun n ↦ (K.obj O).map (loop a n).hom :=
      loopTensor_loop_base adj c μB hA L hμ hdual a
    have hw := ((corresponds_map adj c μB hA O (β_ a z).inv).comp adj c μB hA
      (hT.followed adj c μB hA z)).comp adj c μB hA (corresponds_map adj c μB hA O (β_ z a).inv)
    have hn : (K.obj O).map (whiskeredLoop m z a) ≫ (loopShift adj c μB hA O (z ⊗ a) m).hom =
        (loopShift adj c μB hA O (z ⊗ a) m).hom ≫ (K.map (L.whiskeredLoop O z a)).app m := by
      rw [whiskeredLoop_eq_loop, L.whiskeredLoop_eq]
      simpa [K] using hw m
    have ht := loopShift_tensor adj c μB hA O z a m
    rw [← cancel_epi (loopShift adj c μB hA O z (a ⊙ₗ m)).hom,
      ← loopShift_natural_right_assoc,
      ← cancel_mono ((K.map ((Functor.LaxMonoidal.μ act z a).app O)).app m)]
    simp only [K] at hn ⊢
    simp only [Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp]
    rw [ht, ← Functor.map_comp_assoc]
    rw [show z ⊴ₗ (loop a m).hom ≫ (αₗ z a m).inv = (αₗ z a m).inv ≫ whiskeredLoop m z a by
      simp [whiskeredLoop], Functor.map_comp_assoc, hn,
      show (L.loop a).hom.app ((act.obj z).obj O) ≫ (Functor.LaxMonoidal.μ act z a).app O =
        (Functor.LaxMonoidal.μ act z a).app O ≫ L.whiskeredLoop O z a by
          simp [LoopedAction.whiskeredLoop, LoopedAction.beside],
      Functor.map_comp, NatTrans.comp_app, reassoc_of% ht]
  -- the evaluation is a split epimorphism after `G`
  have : IsSplitEpi (G.map (ev adj P)) :=
    ⟨⟨adj.unit.app (G.obj P), adj.right_triangle_components P⟩⟩
  have : Epi ((K.map (ev adj P)).app (a ⊙ₗ m)) := by
    have h : Epi ((actionMonad (algebra adj) M).forget.map
        (((pureModuleFunctor adj M).map (ev adj P)).app (a ⊙ₗ m))) :=
      inferInstanceAs (Epi (((curriedAction A M).map (G.map (ev adj P))).app (a ⊙ₗ m)))
    have := (actionMonad (algebra adj) M).forget.epi_of_epi_map h
    have := (loopReflectAdjunction M c μB hA).isLeftAdjoint
    exact inferInstanceAs (Epi ((loopReflect M c μB hA).map
      (((pureModuleFunctor adj M).map (ev adj P)).app (a ⊙ₗ m))))
  rw [← cancel_epi ((K.map (ev adj P)).app (a ⊙ₗ m))]
  have h₁ := (K.map (ev adj P)).naturality (loop a m).hom
  have h₂ := loopShift_natural_left adj c μB hA (ev adj P) a m
  rw [← reassoc_of% h₁, h₂, reassoc_of% (hact _), reassoc_of% h₂, ← NatTrans.comp_app,
    ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, L.loop_natural]

end All

end Canon

end
