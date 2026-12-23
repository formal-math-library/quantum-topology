import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Lemmas.Links3.Proofs.TensorMorita.Bimodule
import Canon.Published3.TensorCat.BimoduleBalancedFunctor

/-!
# Balanced functors of bimodule categories

The balanced functors of bimodule categories in the proofs on the Morita theory of tensor categories
are the official ones, over a field and for categories in the same universes.

## Main result

* `Published3.Links.BimoduleBalanced.equiv`: the correspondence, which keeps the functors, the
  balancings and the isomorphisms for the outer actions.
-/

universe w v u

namespace Published3.Links.BimoduleBalanced

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.LeftLinear Functor.RightLinear

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BM : Canon.BimoduleCategory k C D M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BN : Canon.BimoduleCategory k D E N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BP : Canon.BimoduleCategory k C E P]

section

variable (F : Canon.BimoduleBalancedFunctor k C D E M N P)

/-- The isomorphisms for the outer left action, as a linear structure on the functor `F (-, n)`. -/
@[reducible]
def leftLinear (n : N) : (F.toFunctor.flip.obj n).LeftLinear C :=
  TensorCat.leftLinearOfLineator (F.toFunctor.flip.obj n) (fun c m => (F.leftIso c m n).symm)
    (fun f m => (CommSq.vert_inv ⟨F.leftIso_naturality_left f m n⟩).w)
    (fun c _ _ g => (CommSq.vert_inv ⟨F.leftIso_naturality_middle c g n⟩).w)
    (fun c c' m => by
      change (F.leftIso (c ⊗ c') m n).inv ≫ (αₗ c c' ((F.toFunctor.obj m).obj n)).hom =
        (F.toFunctor.map (αₗ c c' m).hom).app n ≫ (F.leftIso c (c' ⊙ₗ m) n).inv ≫
          c ⊴ₗ (F.leftIso c' m n).inv
      rw [Iso.inv_comp_eq, reassoc_of% (F.leftIso_assoc c c' m n), Iso.hom_inv_id_assoc]
      simp)
    fun m => (Iso.inv_comp_eq _).2 (F.leftIso_unit m n).symm

/-- The isomorphisms for the outer right action, as a linear structure on the functor `F (m, -)`. -/
@[reducible]
def rightLinear (m : M) : (F.toFunctor.obj m).RightLinear E :=
  TensorCat.rightLinearOfLineator (F.toFunctor.obj m) (fun n e => (F.rightIso m n e).symm)
    (fun n _ _ f => (CommSq.vert_inv ⟨F.rightIso_naturality_right m n f⟩).w)
    (fun g e => (CommSq.vert_inv ⟨F.rightIso_naturality_middle m g e⟩).w)
    (fun n e e' => by
      change (F.rightIso m n (e ⊗ e')).inv ≫ (αᵣ ((F.toFunctor.obj m).obj n) e e').hom =
        (F.toFunctor.obj m).map (αᵣ n e e').hom ≫ (F.rightIso m (n ⊙ᵣ e) e').inv ≫
          (F.rightIso m n e).inv ⊵ᵣ e'
      rw [Iso.inv_comp_eq, reassoc_of% (F.rightIso_assoc m n e e'), Iso.hom_inv_id_assoc]
      simp)
    fun n => (Iso.inv_comp_eq _).2 (F.rightIso_unit m n).symm

end

/-- **Balanced functors of bimodule categories** in the proofs are the official ones, with the same
functors, balancings and isomorphisms for the outer actions. -/
def equiv : Canon.BimoduleBalancedFunctor k C D E M N P ≃
    letI := (bimoduleCategoryEquiv BM).1
    letI := (bimoduleCategoryEquiv BN).1
    letI := (bimoduleCategoryEquiv BP).1
    BimoduleBalancedFunctor k C D E M N P :=
  letI := (bimoduleCategoryEquiv BM).1
  letI := (bimoduleCategoryEquiv BN).1
  letI := (bimoduleCategoryEquiv BP).1
  { toFun F :=
      { toBalancedFunctor := .ofOther F.toBalancedFunctor
        leftLinear := leftLinear F
        rightLinear := rightLinear F
        isBimoduleBalanced := by
          refine ⟨fun c m _ _ h => (CommSq.vert_inv ⟨F.leftIso_naturality_right c m h⟩).w,
            fun g n e => (CommSq.vert_inv ⟨F.rightIso_naturality_left g n e⟩).w,
            fun c m n e => ?_, fun c m d n => ?_, fun m d n e => (Category.assoc _ _ _).symm.trans
              (CommSq.vert_inv ⟨F.rightIso_balance m d n e⟩).w⟩
          · change (F.leftIso c m (n ⊙ᵣ e)).inv ≫ c ⊴ₗ (F.rightIso m n e).inv =
              (F.rightIso (c ⊙ₗ m) n e).inv ≫ (F.leftIso c m n).inv ⊵ᵣ e ≫
                (BP.middle c ((F.toFunctor.obj m).obj n) e).hom
            rw [Iso.eq_inv_comp, ← cancel_epi ((F.leftIso c m n).hom ⊵ᵣ e),
              reassoc_of% (F.leftIso_rightIso c m n e)]
            simp
          · change (F.balance (c ⊙ₗ m) d n).hom ≫ (F.leftIso c m (d ⊙ₗ n)).inv =
              ((F.toFunctor.mapIso (BM.middle c m d)).app n).hom ≫ (F.leftIso c (m ⊙ᵣ d) n).inv ≫
                c ⊴ₗ (F.balance m d n).hom
            rw [← Iso.inv_comp_eq, ← Category.assoc]
            exact (CommSq.vert_inv ⟨F.leftIso_balance c m d n⟩).w }
    invFun F :=
      { toBalancedFunctor := F.toBalancedFunctor.toOther
        leftIso c m n := μₗIso (F.functor.flip.obj n) c m
        rightIso m n e := μᵣIso (F.functor.obj m) n e
        leftIso_naturality_left f m n := μₗ_naturality_left (F.functor.flip.obj n) f m
        leftIso_naturality_middle c _ _ g n := μₗ_naturality_right (F.functor.flip.obj n) c g
        leftIso_naturality_right c m n n' h := (CommSq.vert_inv
          (g := (μₗIso (F.functor.flip.obj n) c m).symm)
          (h := (μₗIso (F.functor.flip.obj n') c m).symm) ⟨F.isBimoduleBalanced.1 c m h⟩).w
        rightIso_naturality_left {m m'} g n e := (CommSq.vert_inv
          (g := (μᵣIso (F.functor.obj m) n e).symm) (h := (μᵣIso (F.functor.obj m') n e).symm)
          ⟨F.isBimoduleBalanced.2.1 g n e⟩).w
        rightIso_naturality_middle m _ _ h e := μᵣ_naturality_left (F.functor.obj m) h e
        rightIso_naturality_right m n _ _ f := μᵣ_naturality_right (F.functor.obj m) n f
        leftIso_assoc c c' m n := μₗ_associativity (F.functor.flip.obj n) c c' m
        leftIso_unit m n := (μₗ_unitality (F.functor.flip.obj n) m).symm
        rightIso_assoc m n e e' := μᵣ_associativity (F.functor.obj m) n e e'
        rightIso_unit m n := (μᵣ_unitality (F.functor.obj m) n).symm
        leftIso_balance c m d n := (CommSq.vert_inv
          (g := (μₗIso (F.functor.flip.obj n) c (m ⊙ᵣ d)).symm)
          (h := (μₗIso (F.functor.flip.obj (d ⊙ₗ n)) c m).symm)
          ⟨(Category.assoc _ _ _).trans ((Iso.inv_comp_eq ((F.functor.mapIso
            (BM.middle c m d)).app n)).2 (F.isBimoduleBalanced.2.2.2.1 c m d n))⟩).w
        rightIso_balance m d n e := (CommSq.vert_inv
          (g := (μᵣIso (F.functor.obj (m ⊙ᵣ d)) n e).symm)
          (h := (μᵣIso (F.functor.obj m) (d ⊙ₗ n) e).symm)
          ⟨(Category.assoc _ _ _).trans (F.isBimoduleBalanced.2.2.2.2 m d n e)⟩).w
        leftIso_rightIso c m n e := by
          let G := (MonoidalRightAction.actionRight P e).mapIso
            (μₗIso (F.functor.flip.obj n) c m) ≪≫ μᵣIso (F.functor.obj (c ⊙ₗ m)) n e
          let H := (MonoidalLeftAction.actionLeft P c).mapIso (μᵣIso (F.functor.obj m) n e) ≪≫
            μₗIso (F.functor.flip.obj (n ⊙ᵣ e)) c m
          have h : H.inv = G.inv ≫ (BP.middle c ((F.functor.obj m).obj n) e).hom :=
            (F.isBimoduleBalanced.2.2.1 c m n e).trans (Category.assoc _ _ _).symm
          exact (Iso.comp_inv_eq H).1 ((Iso.eq_inv_comp G).1 h) }
    left_inv _ := rfl
    right_inv _ := rfl }

end Published3.Links.BimoduleBalanced
