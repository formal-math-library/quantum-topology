import Canon.Other.Proofs.FactorizationHomology.BoundaryAction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.TrivialCoefficients
import Canon.Other.Proofs.Lemmas.FactorizationHomology.EndomorphismAlgebra

/-!
# Modules acting at the marked interval

On the cocone of modules on a surface with a marked interval a module acts by tensoring with it.
-/

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace Canon.TrivialCoefficients

universe u

attribute [local instance] balancing

variable {k : Type u} [CommRing k] {S : Type} [TopologicalSpace S] {o : SurfaceOrientation S}
  (I : MarkedInterval o)

/-- Tensoring the tensor product of a tuple with a module in front. -/
def prependIso (r : ℕ) (a : ModuleCat.{u} k) (X : Fin r → ModuleCat.{u} k) :
    a ⊗ (TensorTuple.obj k).obj X ≅
      (TensorTuple.obj k).obj ((Fin.cons a X : Fin (r + 1) → ModuleCat.{u} k)) :=
  (TensorTuple.consIso X).app a

theorem prependIso_tmul {r : ℕ} {a : ModuleCat.{u} k} {X : Fin r → ModuleCat.{u} k} (v : a)
    (x : ∀ i, X i) :
    (prependIso r a X).hom.hom (v ⊗ₜ[k] PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (cons v x) :=
  TensorTuple.consHom_tmul X a v x

theorem tensor_hom_ext {r : ℕ} {a N : ModuleCat.{u} k} {X : Fin r → ModuleCat.{u} k}
    {f g : a ⊗ (TensorTuple.obj k).obj X ⟶ N}
    (h : ∀ (v : a) (x : ∀ i, X i), f.hom (v ⊗ₜ[k] PiTensorProduct.tprod k x) =
      g.hom (v ⊗ₜ[k] PiTensorProduct.tprod k x)) : f = g :=
  ModuleCat.hom_ext (TensorProduct.ext' fun v w =>
    LinearMap.congr_fun (f := f.hom ∘ₗ TensorProduct.mk k a _ v)
      (g := g.hom ∘ₗ TensorProduct.mk k a _ v)
      (PiTensorProduct.ext (MultilinearMap.ext (h v))) w)

/-- Maps out of a module acting on a tensor product agree when they agree on pure tensors. -/
theorem act_ext {r : ℕ} {e : DiscEmbeddings o r} {a : ModuleCat.{u} k}
    {X : Fin r → ModuleCat.{u} k} {N : ModuleCat.{u} k}
    {f g : ((curriedTensor (ModuleCat.{u} k)).obj a).obj
        (DiscValue.obj (tensorValue (k := k) o) e X) ≅ N}
    (h : ∀ (v : a) (x : ∀ i, X i), f.hom.hom (v ⊗ₜ[k] PiTensorProduct.tprod k x) =
      g.hom.hom (v ⊗ₜ[k] PiTensorProduct.tprod k x)) : f = g :=
  Iso.ext (tensor_hom_ext h)

/-- Tensoring in front, naturally in the tuple, the module and the discs. -/
def prependComparison (r : ℕ) :
    curriedTensor (ModuleCat.{u} k) ⋙
        Functor.whiskeringRight (Fin r → ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k) ⋙
        (Functor.whiskeringLeft _ _ _).obj (tensorValue (k := k) o r) ≅
      DiscTuple.prepend (ModuleCat.{u} k) r ⋙ Functor.whiskeringLeft _ _ (ModuleCat.{u} k) ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (FundamentalGroupoid.map (I.join r) ⋙ tensorValue (k := k) o (r + 1)) :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents
      (fun _ => NatIso.ofComponents (fun X => prependIso r a X)
        fun {X Y} f => tensor_hom_ext fun v x => by
          show (prependIso r a Y).hom.hom (v ⊗ₜ[k] ((TensorTuple.obj k).map f).hom
              (PiTensorProduct.tprod k x)) =
            ((TensorTuple.obj k).map (((DiscTuple.prepend (ModuleCat.{u} k) r).obj a).map f)).hom
              ((prependIso r a X).hom.hom (v ⊗ₜ[k] PiTensorProduct.tprod k x))
          rw [TensorTuple.map_tprod, prependIso_tmul, prependIso_tmul]
          refine Eq.trans ?_ (TensorTuple.map_tprod _ (cons v x)).symm
          exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl fun _ => rfl)))
      fun {_ _} _ => by
        ext X : 2
        exact tensor_hom_ext fun v x => rfl)
    fun {a b} f => by
      ext e X : 4
      refine tensor_hom_ext fun v x => ?_
      show (prependIso r b X).hom.hom (f.hom v ⊗ₜ[k] PiTensorProduct.tprod k x) =
        ((TensorTuple.obj k).map (((DiscTuple.prepend (ModuleCat.{u} k) r).map f).app X)).hom
          ((prependIso r a X).hom.hom (v ⊗ₜ[k] PiTensorProduct.tprod k x))
      rw [prependIso_tmul, prependIso_tmul]
      refine Eq.trans ?_ (TensorTuple.map_tprod _ (cons v x)).symm
      exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl fun _ => rfl))

theorem prependComparison_tmul {r : ℕ} (e : DiscEmbeddings o r) {a : ModuleCat.{u} k}
    {X : Fin r → ModuleCat.{u} k} (v : a) (x : ∀ i, X i) :
    ((((prependComparison I r).app a).app ⟨e⟩).app X).hom.hom
        (v ⊗ₜ[k] PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (cons v x) :=
  prependIso_tmul v x

/-- Tensoring on the cocone of modules, compared with putting the marked disc. -/
def tensorComparison : MarkedInterval.JoinCoconeIso I (tensorCocone (k := k) o)
    (curriedTensor (ModuleCat.{u} k)) where
  comparison := prependComparison I
  comparison_relabel τ e a X := act_ext fun v x => by
    obtain ⟨y, rfl⟩ := exists_comp τ x
    refine ((trans_apply (w := v ⊗ₜ[k] PiTensorProduct.tprod k y) ?_).trans
      (prependComparison_tmul I e v y)).trans (Eq.symm ?_)
    · exact congrArg (v ⊗ₜ[k] ·) (relabelAt_tprod _ τ e y fun _ => rfl)
    · exact (trans_apply (prependComparison_tmul I _ v _)).trans
        ((trans_apply (cast_tprod _ _ _ _)).trans
          (relabelAt_tprod _ _ _ (cons v y) (Fin.cases rfl fun _ => rfl)))
  comparison_fuse e a b c T := act_ext fun v x => by
    refine ((trans_apply ((congrArg (v ⊗ₜ[k] ·) (fuseAt_tprod _ e x)))).trans
      (prependComparison_tmul I e v _)).trans (Eq.symm ?_)
    refine (trans_apply (prependComparison_tmul I _ v x)).trans
      ((trans_apply (cast_tprod _ _ _ _)).trans
      ((trans_apply (relabelAt_tprod _ _ _ (cons (x 0) (cons (x 1) (cons v fun i => x i.succ.succ)))
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))).trans
      ((trans_apply (fuseAt_tprod _ _ _)).trans ((trans_apply (cast_tprod _ _ _ _)).trans
      ((relabelAt_tprod _ _ _ (cons v (cons (a := b ⊗ c) (x 0 ⊗ₜ[k] x 1) fun i => x i.succ.succ))
        (Fin.cases rfl (Fin.cases rfl fun _ => rfl))).trans ?_)))))
    exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
  comparison_unit e a X := act_ext fun v x => by
    refine ((trans_apply ((congrArg (v ⊗ₜ[k] ·) (unitAt_tprod _ e x)))).trans
      (prependComparison_tmul I e v _)).trans (Eq.symm ?_)
    refine (trans_apply (prependComparison_tmul I _ v x)).trans
      ((trans_apply (cast_tprod _ _ _ _)).trans
      ((trans_apply (unitAt_tprod _ _ _)).trans ((trans_apply (cast_tprod _ _ _ _)).trans
      ((relabelAt_tprod _ _ _ (cons v (cons (a := 𝟙_ (ModuleCat.{u} k)) (1 : k) x))
        (Fin.cases rfl (Fin.cases rfl fun _ => rfl))).trans ?_))))
    exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

/-- The value of an inverse at a value. -/
theorem iso_inv_apply {N N' : ModuleCat.{u} k} (f : N ≅ N') {v : N} {w : N'}
    (h : f.hom.hom v = w) : f.inv.hom w = v :=
  h ▸ f.toLinearEquiv.symm_apply_apply v

theorem transport_symm_tprod {r : ℕ} {e e' : DiscEmbeddings o r} (p : Path e e')
    {X : Fin r → ModuleCat.{u} k} (x : ∀ i, X i) :
    (DiscValue.transport (tensorValue (k := k) o) p X).symm.hom.hom (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k x :=
  rfl

theorem markedValue_tmul (a : ModuleCat.{u} k) (x : a) :
    ((tensorComparison I).markedValue a).hom.hom (x ⊗ₜ[k] distinguishedVector o) =
      PiTensorProduct.tprod k (cons x fun i : Fin 0 => i.elim0) :=
  (trans_apply (prependComparison_tmul I _ x _)).trans (cast_tprod _ _ _ _)

/-- For tensoring, acting twice keeps the order of the factors. -/
theorem tensorIso_tmul (a b : ModuleCat.{u} k) (x : a) (y : b) :
    ((tensorComparison I).tensorIso a b).hom.hom
        (y ⊗ₜ[k] (x ⊗ₜ[k] distinguishedVector o)) =
      (x ⊗ₜ[k] y) ⊗ₜ[k] distinguishedVector o := by
  refine (trans_apply (congrArg (y ⊗ₜ[k] ·) (markedValue_tmul I a x))).trans
    ((trans_apply (prependComparison_tmul I _ y _)).trans
    ((trans_apply (iso_inv_apply _ (relabelAt_tprod _ _ _
      (cons y (cons x fun i : Fin 0 => i.elim0)) fun _ => rfl))).trans
    ((trans_apply (cast_tprod _ _ _ _)).trans ((trans_apply (transport_symm_tprod _ _)).trans
    ((trans_apply (fuseAt_tprod _ _ _)).trans (iso_inv_apply _
      ((markedValue_tmul I _ _).trans ?_)))))))
  exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl fun i => i.elim0))

theorem unitAt_symm_tprod (e : DiscEmbeddings o 1) :
    (DiscValue.unitAt (V := tensorValue (k := k) o) (tensorUnit (k := k) o) e
        Fin.elim0).symm.hom.hom
      (PiTensorProduct.tprod k (cons (a := 𝟙_ (ModuleCat.{u} k)) (1 : k)
        fun i : Fin 0 => i.elim0)) =
      PiTensorProduct.tprod k fun i : Fin 0 => i.elim0 :=
  iso_inv_apply _ (unitAt_tprod o e _)

/-- The unit acts as multiplying the vector `1`. -/
theorem tensorUnitIso_tmul (r : k) :
    ((tensorComparison (k := k) I).unitIso).hom.hom (r ⊗ₜ[k] distinguishedVector o) =
      r • distinguishedVector o := by
  have h1 : ((tensorComparison (k := k) I).unitIso).hom.hom
      ((1 : k) ⊗ₜ[k] distinguishedVector o) = distinguishedVector o :=
    (trans_apply (markedValue_tmul I (𝟙_ (ModuleCat.{u} k)) (1 : k))).trans
      ((trans_apply (unitAt_symm_tprod I.disc)).trans
        ((cast_tprod _ _ _ _).trans
          (congrArg (PiTensorProduct.tprod k) (funext fun i => i.elim0))))
  have h : r ⊗ₜ[k] distinguishedVector (k := k) o =
      r • ((1 : k) ⊗ₜ[k] distinguishedVector o) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
  exact (congrArg _ h).trans ((map_smul _ r _).trans (congrArg (r • ·) h1))

/-- Acting twice beside discs keeps the order of the factors. -/
theorem tensorAssocIso_tmul {r : ℕ} (e : DiscEmbeddings o r) {a b : ModuleCat.{u} k}
    {X : Fin r → ModuleCat.{u} k} (v : a) (w : b) (x : ∀ i, X i) :
    ((tensorComparison I).assocIso e a b X).hom.hom
        (w ⊗ₜ[k] (v ⊗ₜ[k] PiTensorProduct.tprod k x)) =
      (v ⊗ₜ[k] w) ⊗ₜ[k] PiTensorProduct.tprod k x := by
  refine (trans_apply (congrArg (w ⊗ₜ[k] ·) (prependComparison_tmul I e v x))).trans ?_
  refine (trans_apply (prependComparison_tmul I _ w (cons v x))).trans ?_
  refine (trans_apply (iso_inv_apply _ (relabelAt_tprod _ (swapFirst r) _
    (cons w (cons v x)) fun _ => rfl))).trans ?_
  refine (trans_apply (w := PiTensorProduct.tprod k (cons v (cons w x))) ?_).trans ?_
  · exact (cast_tprod _ _ _ _).trans (congrArg (PiTensorProduct.tprod k)
      (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))
  refine (trans_apply (transport_symm_tprod _ (cons v (cons w x)))).trans ?_
  refine (trans_apply (w := PiTensorProduct.tprod k (cons (a := a ⊗ b) (v ⊗ₜ[k] w) x)) ?_).trans ?_
  · exact (fuseAt_tprod _ _ _).trans (congrArg (PiTensorProduct.tprod k) rfl)
  exact iso_inv_apply _ (prependComparison_tmul I e (a := a ⊗ b) (v ⊗ₜ[k] w) x)

/-- Maps out of two modules tensored with a tensor product of a tuple agree if they agree on pure
tensors. -/
theorem tensor_hom_ext₂ {r : ℕ} {a b N : ModuleCat.{u} k} {X : Fin r → ModuleCat.{u} k}
    {f g : b ⊗ (a ⊗ (TensorTuple.obj k).obj X) ⟶ N}
    (h : ∀ (w : b) (v : a) (x : ∀ i, X i),
      f.hom (w ⊗ₜ[k] (v ⊗ₜ[k] PiTensorProduct.tprod k x)) =
        g.hom (w ⊗ₜ[k] (v ⊗ₜ[k] PiTensorProduct.tprod k x))) : f = g :=
  ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun w => TensorProduct.ext
    (LinearMap.ext fun v => PiTensorProduct.ext (MultilinearMap.ext (h w v)))))

attribute [local instance] endofunctorMonoidalCategory

/-- Tensoring on the left is a module structure, two modules acting one after the other being the
first tensored with the second. -/
abbrev tensorMonoidal : (curriedTensor (ModuleCat.{u} k)).Monoidal :=
  Functor.Monoidal.transport
    (BraidedCategory.curriedBraidingNatIso (ModuleCat.{u} k)).symm

/-- The action by tensoring on the cocone of modules. -/
def tensorAction : I.BoundaryAction (tensorCocone (k := k) o) where
  act := curriedTensor (ModuleCat.{u} k)
  colinear :=
    { cocontinuousLinear_left := fun a =>
        { additive := inferInstanceAs (tensorLeft a).Additive
          linear := inferInstanceAs ((tensorLeft a).Linear k)
          preservesColimits := inferInstanceAs (PreservesColimitsOfSize.{u, u} (tensorLeft a)) }
      cocontinuousLinear_right := fun X =>
        { additive := inferInstanceAs (tensorRight X).Additive
          linear := inferInstanceAs ((tensorRight X).Linear k)
          preservesColimits :=
            haveI := (ihom.adjunction X).leftAdjoint_preservesColimits
            preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X) } }
  insertion := tensorComparison I
  monoidal := tensorMonoidal
  μ_value e a b X := tensor_hom_ext₂ fun w v x => (tensorAssocIso_tmul I e v w x).symm
  ε_distinguished := by
    refine (cancel_mono (tensorComparison I).unitIso.hom).1 ?_
    rw [Iso.inv_hom_id]
    refine ModuleCat.hom_ext (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_))
    obtain rfl : x = fun i => i.elim0 := funext fun i => i.elim0
    exact (tensorUnitIso_tmul I (1 : k)).trans (one_smul k _)

end Canon.TrivialCoefficients

end
