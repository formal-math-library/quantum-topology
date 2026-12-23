/-
The actions that a relative tensor product inherits from its factors are unique.
-/
import Canon.Lemmas.PrTensor.InheritedLeftAction
import Canon.Lemmas.PrTensor.InheritedRightAction
import Canon.Lemmas.TensorCat.LineatorExt

/-!
# Uniqueness of the inherited actions

Let `U : M × N → Q` be a balanced functor that is universal for functors to `Q`, and let `C` act on `N`
from the right. An action of `C` on `Q` for which `U` is a module functor in the second variable is the
inherited one, up to one isomorphism of module categories that is compatible with the lineators: the
identity functor of `Q`, with lineators that are determined at the objects `U (m, n)`. In the same way
for left actions on `M`.

* `PrTensor.IsUniversalFor.existsUnique_rightLinear`
* `PrTensor.IsUniversalFor.existsUnique_leftLinear`
-/

namespace PrTensor.IsUniversalFor

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe u

variable {k : Type u} [Field k] {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  {U : TensorCat.BalancedFunctor k B M N Q} (hU : IsUniversalFor U Q)

section Right

variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [MonoidalRightAction C N]
  [TensorCat.BimoduleCategory B C N]
  (hN : ∀ c : C, IsCocontinuousLinear k (MonoidalRightAction.actionRight N c))

/-- A right action of `C` on `Q` by cocontinuous linear functors, for which `U` is a module functor in
the second variable, is the induced one, by exactly one right linear structure on the identity functor
that respects the lineators of `U`. -/
theorem existsUnique_rightLinear [act : MonoidalRightAction C Q]
    (hQ : ∀ c : C, IsCocontinuousLinear k (MonoidalRightAction.actionRight Q c))
    [∀ m : M, Functor.RightLinear (U.functor.obj m) C]
    (hnat : ∀ {m m' : M} (f : m ⟶ m') (n : N) (c : C),
      (U.functor.map f).app (n ⊙ᵣ c) ≫ δᵣ (U.functor.obj m') n c =
        δᵣ (U.functor.obj m) n c ≫ (U.functor.map f).app n ⊵ᵣ c)
    (hbal : ∀ (m : M) (b : B) (n : N) (c : C),
      (U.balancing m b (n ⊙ᵣ c)).hom ≫
          (U.functor.obj m).map (TensorCat.BimoduleCategory.middleAssocIso b n c).inv ≫
            δᵣ (U.functor.obj m) (b ⊙ₗ n) c =
        δᵣ (U.functor.obj (m ⊙ᵣ b)) n c ≫ (U.balancing m b n).hom ⊵ᵣ c) :
    ∃! T : @Functor.RightLinear Q Q _ _ (𝟭 Q) C _ _ (hU.rightAction hN) act,
      ∀ (m : M) (n : N) (c : C),
        @δᵣ Q Q _ _ (𝟭 Q) C _ _ (hU.rightAction hN) act T.toOplaxRightLinear
            ((U.functor.obj m).obj n) c =
          (hU.rightIso hN c m n).hom ≫ δᵣ (U.functor.obj m) n c := by
  let R := hU.rightFunctor hN
  have hR : ∀ c : C, IsCocontinuousLinear k (R.obj c) := hU.isCocontinuousLinear_rightFunctor hN
  choose θ hθ using fun c : C => (hU.existsUnique_natIso (hR c) (hQ c)
      (fun m n => hU.rightIso hN c m n ≪≫ (Functor.RightLinear.μᵣIso (U.functor.obj m) n c).symm)
      (fun m n n' g => by
        change (R.obj c).map ((U.functor.obj m).map g) ≫ (hU.rightIso hN c m n').hom ≫
          δᵣ (U.functor.obj m) n' c =
            ((hU.rightIso hN c m n).hom ≫ δᵣ (U.functor.obj m) n c) ≫ (U.functor.obj m).map g ⊵ᵣ c
        rw [rightFunctor_map_snd]
        simp)
      (fun m m' f n => by
        change (R.obj c).map ((U.functor.map f).app n) ≫ (hU.rightIso hN c m' n).hom ≫
          δᵣ (U.functor.obj m') n c =
            ((hU.rightIso hN c m n).hom ≫ δᵣ (U.functor.obj m) n c) ≫ (U.functor.map f).app n ⊵ᵣ c
        rw [rightFunctor_map_fst]
        simp [hnat])
      fun m b n => by
        change (R.obj c).map (U.balancing m b n).hom ≫ (hU.rightIso hN c m (b ⊙ₗ n)).hom ≫
          δᵣ (U.functor.obj m) (b ⊙ₗ n) c =
            ((hU.rightIso hN c (m ⊙ᵣ b) n).hom ≫ δᵣ (U.functor.obj (m ⊙ᵣ b)) n c) ≫
              (U.balancing m b n).hom ⊵ᵣ c
        rw [rightFunctor_map_balancing]
        simp [hbal]).exists
  let t : ∀ (q : Q) (c : C), (R.obj c).obj q ≅ q ⊙ᵣ c := fun q c => (θ c).app q
  have ht : ∀ (m : M) (n : N) (c : C), (t ((U.functor.obj m).obj n) c).hom =
      (hU.rightIso hN c m n).hom ≫ δᵣ (U.functor.obj m) n c := fun m n c => hθ c m n
  have tn : ∀ {q q' : Q} (f : q ⟶ q') (c : C),
      (R.obj c).map f ≫ (t q' c).hom = (t q c).hom ≫ f ⊵ᵣ c := fun f c => (θ c).hom.naturality f
  have h₁ : ∀ (q : Q) {c c' : C} (f : c ⟶ c'),
      (R.map f).app q ≫ (t q c').hom = (t q c).hom ≫ q ⊴ᵣ f := fun q c c' f => by
    refine congrArg (fun t => t.app q) (hU.natTrans_ext (hR c) (hQ c')
      (R.map f ≫ (θ c').hom) ((θ c).hom ≫ (MonoidalRightAction.curriedAction C Q).map f)
      fun m n => ?_)
    change (R.map f).app ((U.functor.obj m).obj n) ≫ (t ((U.functor.obj m).obj n) c').hom =
      (t ((U.functor.obj m).obj n) c).hom ≫ (U.functor.obj m).obj n ⊴ᵣ f
    rw [ht, ht, rightFunctor_map_app]
    simp
  have h₂ : ∀ (q : Q) (c c' : C), (t q (c ⊗ c')).hom ≫ (αᵣ q c c').hom =
      (hU.existsUnique_rightAssociator hN c c').choose.hom.app q ≫
        (t ((R.obj c).obj q) c').hom ≫ (t q c).hom ⊵ᵣ c' := fun q c c' => by
    let α : MonoidalRightAction.actionRight Q (c ⊗ c') ⟶
        MonoidalRightAction.actionRight Q c ⋙ MonoidalRightAction.actionRight Q c' :=
      { app := fun q => (αᵣ q c c').hom
        naturality := fun q q' f => by
          change f ⊵ᵣ (c ⊗ c') ≫ (αᵣ q' c c').hom = (αᵣ q c c').hom ≫ (f ⊵ᵣ c) ⊵ᵣ c'
          simp }
    refine congrArg (fun t => t.app q) (hU.natTrans_ext (hR _) ((hQ c).comp k (hQ c'))
      ((θ (c ⊗ c')).hom ≫ α) ((hU.existsUnique_rightAssociator hN c c').choose.hom ≫
        Functor.whiskerLeft (R.obj c) (θ c').hom ≫
          Functor.whiskerRight (θ c).hom (MonoidalRightAction.actionRight Q c')) fun m n => ?_)
    change (t ((U.functor.obj m).obj n) (c ⊗ c')).hom ≫ (αᵣ ((U.functor.obj m).obj n) c c').hom =
      (hU.existsUnique_rightAssociator hN c c').choose.hom.app ((U.functor.obj m).obj n) ≫
        (t ((R.obj c).obj ((U.functor.obj m).obj n)) c').hom ≫
          (t ((U.functor.obj m).obj n) c).hom ⊵ᵣ c'
    rw [ht, ht, rightAssociator_hom_app]
    simp only [Category.assoc]
    rw [reassoc_of% tn, ht]
    simp
  have h₃ : ∀ q : Q, (t q (𝟙_ C)).hom ≫ (ρᵣ q).hom =
      (hU.existsUnique_rightUnitor hN).choose.hom.app q := fun q => by
    refine congrArg (fun t => t.app q) (hU.natTrans_ext (hR _) (isCocontinuousLinear_id k)
      ((θ (𝟙_ C)).hom ≫ (MonoidalRightAction.actionUnitNatIso C Q).hom)
      (hU.existsUnique_rightUnitor hN).choose.hom fun m n => ?_)
    change (t ((U.functor.obj m).obj n) (𝟙_ C)).hom ≫ (ρᵣ ((U.functor.obj m).obj n)).hom =
      (hU.existsUnique_rightUnitor hN).choose.hom.app ((U.functor.obj m).obj n)
    rw [ht, rightUnitor_hom_app]
    simp
  refine ⟨@TensorCat.rightLinearOfLineator C _ _ Q Q _ _ (hU.rightAction hN) act (𝟭 Q) t
    (fun q _ _ f => h₁ q f) (fun f c => tn f c) h₂ h₃, fun m n c => ht m n c, fun T hT => ?_⟩
  refine @TensorCat.rightLinear_ext C _ _ Q Q _ _ (hU.rightAction hN) act (𝟭 Q) _ _ fun q c => ?_
  let τ : R.obj c ⟶ MonoidalRightAction.actionRight Q c :=
    { app := fun q => @δᵣ Q Q _ _ (𝟭 Q) C _ _ (hU.rightAction hN) act T.toOplaxRightLinear q c
      naturality := fun _ _ f => @Functor.OplaxRightLinear.δᵣ_naturality_left Q Q _ _ (𝟭 Q) C _ _
        (hU.rightAction hN) act T.toOplaxRightLinear _ _ f c }
  exact congrArg (fun t => t.app q) (hU.natTrans_ext (hR c) (hQ c) τ (θ c).hom
    fun m n => (hT m n c).trans (ht m n c).symm)

end Right

section Left

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [MonoidalLeftAction A M]
  [TensorCat.BimoduleCategory A B M]
  (hM : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M a))

/-- A left action of `A` on `Q` by cocontinuous linear functors, for which `U` is a module functor in
the first variable, is the induced one, by exactly one left linear structure on the identity functor
that respects the lineators of `U`. -/
theorem existsUnique_leftLinear [act : MonoidalLeftAction A Q]
    (hQ : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft Q a))
    [∀ n : N, Functor.LeftLinear (U.functor.flip.obj n) A]
    (hnat : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (U.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (U.functor.flip.obj n') a m =
        δₗ (U.functor.flip.obj n) a m ≫ a ⊴ₗ (U.functor.obj m).map g)
    (hbal : ∀ (a : A) (m : M) (b : B) (n : N),
      (U.balancing (a ⊙ₗ m) b n).hom ≫ δₗ (U.functor.flip.obj (b ⊙ₗ n)) a m =
        (U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m b).hom).app n ≫
          δₗ (U.functor.flip.obj n) a (m ⊙ᵣ b) ≫ a ⊴ₗ (U.balancing m b n).hom) :
    ∃! T : @Functor.LeftLinear Q Q _ _ (𝟭 Q) A _ _ (hU.leftAction hM) act,
      ∀ (a : A) (m : M) (n : N),
        @δₗ Q Q _ _ (𝟭 Q) A _ _ (hU.leftAction hM) act T.toOplaxLeftLinear a
            ((U.functor.obj m).obj n) =
          (hU.leftIso hM a m n).hom ≫ δₗ (U.functor.flip.obj n) a m := by
  let L := hU.leftFunctor hM
  have hL : ∀ a : A, IsCocontinuousLinear k (L.obj a) := hU.isCocontinuousLinear_leftFunctor hM
  let l : ∀ (a : A) (m : M) (n : N),
      (U.functor.obj (a ⊙ₗ m)).obj n ≅ a ⊙ₗ (U.functor.obj m).obj n := fun a m n =>
    (Functor.LeftLinear.μₗIso (U.functor.flip.obj n) a m).symm
  have l₁ : ∀ {a a' : A} (f : a ⟶ a') (m : M) (n : N),
      (U.functor.map (f ⊵ₗ m)).app n ≫ (l a' m n).hom =
        (l a m n).hom ≫ f ⊵ₗ (U.functor.obj m).obj n := fun f m n =>
    Functor.OplaxLeftLinear.δₗ_naturality_left (U.functor.flip.obj n) f m
  have l₂ : ∀ (a : A) {m m' : M} (f : m ⟶ m') (n : N),
      (U.functor.map (a ⊴ₗ f)).app n ≫ (l a m' n).hom =
        (l a m n).hom ≫ a ⊴ₗ (U.functor.map f).app n := fun a _ _ f n =>
    Functor.OplaxLeftLinear.δₗ_naturality_right (U.functor.flip.obj n) a f
  have l₃ : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (U.functor.obj (a ⊙ₗ m)).map g ≫ (l a m n').hom =
        (l a m n).hom ≫ a ⊴ₗ (U.functor.obj m).map g := fun a m _ _ g => hnat a m g
  have l₄ : ∀ (a a' : A) (m : M) (n : N),
      (l (a ⊗ a') m n).hom ≫ (αₗ a a' ((U.functor.obj m).obj n)).hom =
        (U.functor.map (αₗ a a' m).hom).app n ≫ (l a (a' ⊙ₗ m) n).hom ≫
          a ⊴ₗ (l a' m n).hom := fun a a' m n =>
    Functor.OplaxLeftLinear.δₗ_associativity (U.functor.flip.obj n) a a' m
  have l₅ : ∀ (m : M) (n : N), (l (𝟙_ A) m n).hom ≫ (λₗ[A] ((U.functor.obj m).obj n)).hom =
      (U.functor.map (λₗ[A] m).hom).app n := fun m n =>
    Functor.OplaxLeftLinear.δₗ_unitality_hom (U.functor.flip.obj n) m
  have l₆ : ∀ (a : A) (m : M) (b : B) (n : N),
      (U.functor.map (TensorCat.BimoduleCategory.middleAssocIso a m b).inv).app n ≫
          (U.balancing (a ⊙ₗ m) b n).hom ≫ (l a m (b ⊙ₗ n)).hom =
        (l a (m ⊙ᵣ b) n).hom ≫ a ⊴ₗ (U.balancing m b n).hom := fun a m b n => by
    refine (congrArg (_ ≫ ·) (hbal a m b n)).trans ?_
    rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl
  choose θ hθ using fun a : A => (hU.existsUnique_natIso (hL a) (hQ a)
      (fun m n => hU.leftIso hM a m n ≪≫ l a m n)
      (fun m n n' g => by
        change (L.obj a).map ((U.functor.obj m).map g) ≫ (hU.leftIso hM a m n').hom ≫
          (l a m n').hom =
            ((hU.leftIso hM a m n).hom ≫ (l a m n).hom) ≫ a ⊴ₗ (U.functor.obj m).map g
        rw [leftFunctor_map_snd]
        simp [l₃])
      (fun m m' f n => by
        change (L.obj a).map ((U.functor.map f).app n) ≫ (hU.leftIso hM a m' n).hom ≫
          (l a m' n).hom =
            ((hU.leftIso hM a m n).hom ≫ (l a m n).hom) ≫ a ⊴ₗ (U.functor.map f).app n
        rw [leftFunctor_map_fst]
        simp [l₂])
      fun m b n => by
        change (L.obj a).map (U.balancing m b n).hom ≫ (hU.leftIso hM a m (b ⊙ₗ n)).hom ≫
          (l a m (b ⊙ₗ n)).hom =
            ((hU.leftIso hM a (m ⊙ᵣ b) n).hom ≫ (l a (m ⊙ᵣ b) n).hom) ≫
              a ⊴ₗ (U.balancing m b n).hom
        rw [leftFunctor_map_balancing]
        simp [l₆]).exists
  let t : ∀ (a : A) (q : Q), (L.obj a).obj q ≅ a ⊙ₗ q := fun a q => (θ a).app q
  have ht : ∀ (a : A) (m : M) (n : N), (t a ((U.functor.obj m).obj n)).hom =
      (hU.leftIso hM a m n).hom ≫ (l a m n).hom := fun a m n => hθ a m n
  have tn : ∀ (a : A) {q q' : Q} (f : q ⟶ q'),
      (L.obj a).map f ≫ (t a q').hom = (t a q).hom ≫ a ⊴ₗ f := fun a _ _ f =>
    (θ a).hom.naturality f
  have h₁ : ∀ {a a' : A} (f : a ⟶ a') (q : Q),
      (L.map f).app q ≫ (t a' q).hom = (t a q).hom ≫ f ⊵ₗ q := fun {a a'} f q => by
    refine congrArg (fun t => t.app q) (hU.natTrans_ext (hL a) (hQ a')
      (L.map f ≫ (θ a').hom) ((θ a).hom ≫ (MonoidalLeftAction.curriedAction A Q).map f)
      fun m n => ?_)
    change (L.map f).app ((U.functor.obj m).obj n) ≫ (t a' ((U.functor.obj m).obj n)).hom =
      (t a ((U.functor.obj m).obj n)).hom ≫ f ⊵ₗ (U.functor.obj m).obj n
    rw [ht, ht, leftFunctor_map_app]
    simp [l₁]
  have h₂ : ∀ (a a' : A) (q : Q), (t (a ⊗ a') q).hom ≫ (αₗ a a' q).hom =
      (hU.existsUnique_leftAssociator hM a a').choose.hom.app q ≫
        (t a ((L.obj a').obj q)).hom ≫ a ⊴ₗ (t a' q).hom := fun a a' q => by
    let α : MonoidalLeftAction.actionLeft Q (a ⊗ a') ⟶
        MonoidalLeftAction.actionLeft Q a' ⋙ MonoidalLeftAction.actionLeft Q a :=
      { app := fun q => (αₗ a a' q).hom
        naturality := fun q q' f => by
          change (a ⊗ a') ⊴ₗ f ≫ (αₗ a a' q').hom = (αₗ a a' q).hom ≫ a ⊴ₗ (a' ⊴ₗ f)
          simp }
    refine congrArg (fun t => t.app q) (hU.natTrans_ext (hL _) ((hQ a').comp k (hQ a))
      ((θ (a ⊗ a')).hom ≫ α) ((hU.existsUnique_leftAssociator hM a a').choose.hom ≫
        Functor.whiskerLeft (L.obj a') (θ a).hom ≫
          Functor.whiskerRight (θ a').hom (MonoidalLeftAction.actionLeft Q a)) fun m n => ?_)
    change (t (a ⊗ a') ((U.functor.obj m).obj n)).hom ≫ (αₗ a a' ((U.functor.obj m).obj n)).hom =
      (hU.existsUnique_leftAssociator hM a a').choose.hom.app ((U.functor.obj m).obj n) ≫
        (t a ((L.obj a').obj ((U.functor.obj m).obj n))).hom ≫
          a ⊴ₗ (t a' ((U.functor.obj m).obj n)).hom
    rw [ht, ht, leftAssociator_hom_app]
    simp only [Category.assoc]
    rw [reassoc_of% tn, ht, l₄]
    simp
  have h₃ : ∀ q : Q, (t (𝟙_ A) q).hom ≫ (λₗ q).hom =
      (hU.existsUnique_leftUnitor hM).choose.hom.app q := fun q => by
    refine congrArg (fun t => t.app q) (hU.natTrans_ext (hL _) (isCocontinuousLinear_id k)
      ((θ (𝟙_ A)).hom ≫ (MonoidalLeftAction.actionUnitNatIso A Q).hom)
      (hU.existsUnique_leftUnitor hM).choose.hom fun m n => ?_)
    change (t (𝟙_ A) ((U.functor.obj m).obj n)).hom ≫ (λₗ ((U.functor.obj m).obj n)).hom =
      (hU.existsUnique_leftUnitor hM).choose.hom.app ((U.functor.obj m).obj n)
    rw [ht, leftUnitor_hom_app, Category.assoc, l₅]
  refine ⟨@TensorCat.leftLinearOfLineator A _ _ Q Q _ _ (hU.leftAction hM) act (𝟭 Q) t
    (fun f q => h₁ f q) (fun a _ _ f => tn a f) h₂ h₃, fun a m n => ht a m n, fun T hT => ?_⟩
  refine @TensorCat.leftLinear_ext A _ _ Q Q _ _ (hU.leftAction hM) act (𝟭 Q) _ _ fun a q => ?_
  let τ : L.obj a ⟶ MonoidalLeftAction.actionLeft Q a :=
    { app := fun q => @δₗ Q Q _ _ (𝟭 Q) A _ _ (hU.leftAction hM) act T.toOplaxLeftLinear a q
      naturality := fun _ _ f => @Functor.OplaxLeftLinear.δₗ_naturality_right Q Q _ _ (𝟭 Q) A _ _
        (hU.leftAction hM) act T.toOplaxLeftLinear a _ _ f }
  exact congrArg (fun t => t.app q) (hU.natTrans_ext (hL a) (hQ a) τ (θ a).hom
    fun m n => (hT a m n).trans (ht a m n).symm)

end Left

end PrTensor.IsUniversalFor
