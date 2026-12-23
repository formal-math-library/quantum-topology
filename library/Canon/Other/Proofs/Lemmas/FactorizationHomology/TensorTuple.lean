import Canon.Other.Proofs.FactorizationHomology.Balanced
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# The tensor product of a tuple of modules

The tensor product of finitely many modules as a functor of the tuple, with its isomorphisms for
renumbering, merging the two first factors and putting the ground ring first.
-/

open CategoryTheory MonoidalCategory PiTensorProduct
open scoped TensorProduct

noncomputable section

namespace Canon.TensorTuple

universe u

variable (k : Type u) [CommRing k]

/-- The tensor product of the factors of a tuple of modules. -/
def obj {r : ℕ} : (Fin r → ModuleCat.{u} k) ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k (⨂[k] i, X i)
  map f := ModuleCat.ofHom (PiTensorProduct.map fun i => (f i).hom)
  map_id X := ModuleCat.hom_ext (PiTensorProduct.map_id (s := fun i => X i) (R := k))
  map_comp f g := ModuleCat.hom_ext
    (PiTensorProduct.map_comp (g := fun i => (g i).hom) (f := fun i => (f i).hom))

variable {k} {r : ℕ}

@[simp]
theorem map_tprod {X Y : Fin r → ModuleCat.{u} k} (f : X ⟶ Y) (x : ∀ i, X i) :
    ((obj k).map f).hom (tprod k x) = tprod k fun i => (f i).hom (x i) :=
  PiTensorProduct.map_tprod _ x

/-- Renumbering the factors. -/
def relabelIso (τ : Equiv.Perm (Fin r)) :
    DiscTuple.relabel (ModuleCat.{u} k) τ ⋙ obj k ≅ obj k :=
  NatIso.ofComponents
    (fun X => (PiTensorProduct.reindex k (fun i => X i) τ.symm).symm.toModuleIso)
    fun f => ModuleCat.hom_ext (PiTensorProduct.map_comp_reindex_symm (fun i => (f i).hom)
        τ.symm).symm

@[simp]
theorem relabelIso_inv_tprod (τ : Equiv.Perm (Fin r)) (X : Fin r → ModuleCat.{u} k)
    (x : ∀ i, X i) :
    ((relabelIso τ).inv.app X).hom (tprod k x) = tprod k fun i => x (τ i) :=
  PiTensorProduct.reindex_tprod τ.symm x

/-- The map which tensors the two first vectors. -/
def mergeHom (X : Fin (r + 2) → ModuleCat.{u} k) :
    (⨂[k] i, X i) →ₗ[k] ⨂[k] i, (DiscTuple.merge (ModuleCat.{u} k) r).obj X i :=
  lift (LinearMap.uncurryLeft
    ((multilinearCurryLeftEquiv k (fun i : Fin (r + 1) => X i.succ) _).symm.toLinearMap ∘ₗ
      (TensorProduct.mk k (X 0) (X 1)).compr₂
        (MultilinearMap.curryLeft
          (tprod k (s := fun i => ((DiscTuple.merge (ModuleCat.{u} k) r).obj X i : Type u))))))

@[simp]
theorem mergeHom_tprod (X : Fin (r + 2) → ModuleCat.{u} k) (x : ∀ i, X i) :
    mergeHom X (tprod k x) = tprod k (Fin.cons
      (α := fun i => ((DiscTuple.merge (ModuleCat.{u} k) r).obj X i : Type u))
      (x 0 ⊗ₜ[k] x 1) fun i => x i.succ.succ) :=
  lift.tprod _

/-- The inverse of tensoring the two first vectors. -/
def mergeInv (X : Fin (r + 2) → ModuleCat.{u} k) :
    (⨂[k] i, (DiscTuple.merge (ModuleCat.{u} k) r).obj X i) →ₗ[k] ⨂[k] i, X i :=
  lift (LinearMap.uncurryLeft (TensorProduct.lift
    ((multilinearCurryLeftEquiv k (fun i : Fin (r + 1) => X i.succ) _).toLinearMap ∘ₗ
      MultilinearMap.curryLeft (tprod k (s := fun i => (X i : Type u))))))

theorem mergeInv_tprod (X : Fin (r + 2) → ModuleCat.{u} k) (a : X 0) (b : X 1)
    (t : ∀ i : Fin r, X i.succ.succ) :
    mergeInv X (tprod k (Fin.cons
      (α := fun i => ((DiscTuple.merge (ModuleCat.{u} k) r).obj X i : Type u)) (a ⊗ₜ[k] b) t)) =
      tprod k (Fin.cons (α := fun i => (X i : Type u)) a
        (Fin.cons (α := fun i : Fin (r + 1) => (X i.succ : Type u)) b t)) := by
  refine (lift.tprod _).trans ?_
  rfl

theorem mergeHom_mergeInv_cons (X : Fin (r + 2) → ModuleCat.{u} k) (v : X 0 ⊗[k] X 1)
    (t : ∀ i : Fin r, X i.succ.succ) :
    mergeHom X (mergeInv X (tprod k (Fin.cons
      (α := fun i => ((DiscTuple.merge (ModuleCat.{u} k) r).obj X i : Type u)) v t))) =
      tprod k (Fin.cons
        (α := fun i => ((DiscTuple.merge (ModuleCat.{u} k) r).obj X i : Type u)) v t) := by
  induction v using TensorProduct.induction_on with
  | zero =>
    have h : PiTensorProduct.tprod k (Fin.cons
        (α := fun i => ((DiscTuple.merge (ModuleCat.{u} k) r).obj X i : Type u)) 0 t) = 0 :=
      (PiTensorProduct.tprod k).map_coord_zero 0 rfl
    exact (congrArg (fun z => mergeHom X (mergeInv X z)) h).trans
      ((congrArg _ (map_zero _)).trans ((map_zero _).trans h.symm))
  | tmul a b => exact (congrArg _ (mergeInv_tprod X a b t)).trans (mergeHom_tprod X _)
  | add v w hv hw =>
    have h := MultilinearMap.cons_add (PiTensorProduct.tprod k
      (s := fun i => ((DiscTuple.merge (ModuleCat.{u} k) r).obj X i : Type u))) t v w
    exact (congrArg (fun z => mergeHom X (mergeInv X z)) h).trans
      (((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).trans
        ((congrArg₂ (· + ·) hv hw).trans h.symm))

theorem mergeHom_comp_mergeInv (X : Fin (r + 2) → ModuleCat.{u} k) :
    mergeHom X ∘ₗ mergeInv X = LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
  obtain ⟨v, t, rfl⟩ : ∃ v t, Fin.cons
      (α := fun i => ((DiscTuple.merge (ModuleCat.{u} k) r).obj X i : Type u)) v t = m :=
    ⟨_, _, Fin.cons_self_tail m⟩
  exact mergeHom_mergeInv_cons X v t

theorem mergeInv_comp_mergeHom (X : Fin (r + 2) → ModuleCat.{u} k) :
    mergeInv X ∘ₗ mergeHom X = LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
  show mergeInv X (mergeHom X (tprod k m)) = tprod k m
  rw [mergeHom_tprod, mergeInv_tprod]
  exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

/-- Merging the two first factors. -/
def mergeIso : obj k ≅ DiscTuple.merge (ModuleCat.{u} k) r ⋙ obj k :=
  NatIso.ofComponents
    (fun X => (LinearEquiv.ofLinearMap (mergeHom X) (mergeInv X) (mergeHom_comp_mergeInv X)
      (mergeInv_comp_mergeHom X)).toModuleIso)
    fun {X Y} f => ModuleCat.hom_ext (PiTensorProduct.ext (MultilinearMap.ext fun m => by
      show mergeHom Y (((obj k).map f).hom (tprod k m)) =
        ((obj k).map ((DiscTuple.merge (ModuleCat.{u} k) r).map f)).hom (mergeHom X (tprod k m))
      rw [map_tprod, mergeHom_tprod, mergeHom_tprod, map_tprod]
      exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl fun _ => rfl))))

/-- The map which puts the scalar `1` first. -/
def addUnitHom (X : Fin r → ModuleCat.{u} k) :
    (⨂[k] i, X i) →ₗ[k] ⨂[k] i, (DiscTuple.addUnit (ModuleCat.{u} k) r).obj X i :=
  lift (MultilinearMap.curryLeft
    (tprod k (s := fun i => ((DiscTuple.addUnit (ModuleCat.{u} k) r).obj X i : Type u))) (1 : k))

/-- The inverse of putting the scalar `1` first. -/
def addUnitInv (X : Fin r → ModuleCat.{u} k) :
    (⨂[k] i, (DiscTuple.addUnit (ModuleCat.{u} k) r).obj X i) →ₗ[k] ⨂[k] i, X i :=
  lift (LinearMap.uncurryLeft (LinearMap.toSpanSingleton k _
      (tprod k (s := fun i => (X i : Type u)))))

@[simp]
theorem addUnitHom_tprod (X : Fin r → ModuleCat.{u} k) (x : ∀ i, X i) :
    addUnitHom X (tprod k x) = tprod k (Fin.cons
      (α := fun i => ((DiscTuple.addUnit (ModuleCat.{u} k) r).obj X i : Type u)) (1 : k) x) :=
  lift.tprod _

theorem addUnitInv_tprod (X : Fin r → ModuleCat.{u} k) (c : k) (x : ∀ i, X i) :
    addUnitInv X (tprod k (Fin.cons
      (α := fun i => ((DiscTuple.addUnit (ModuleCat.{u} k) r).obj X i : Type u)) c x)) =
      c • tprod k x := by
  refine (lift.tprod _).trans ?_
  rfl

theorem addUnitHom_addUnitInv_cons (X : Fin r → ModuleCat.{u} k) (c : k) (t : ∀ i, X i) :
    addUnitHom X (addUnitInv X (tprod k (Fin.cons
      (α := fun i => ((DiscTuple.addUnit (ModuleCat.{u} k) r).obj X i : Type u)) c t))) =
      tprod k (Fin.cons
        (α := fun i => ((DiscTuple.addUnit (ModuleCat.{u} k) r).obj X i : Type u)) c t) := by
  rw [addUnitInv_tprod, map_smul, addUnitHom_tprod]
  refine (MultilinearMap.cons_smul (PiTensorProduct.tprod k
    (s := fun i => ((DiscTuple.addUnit (ModuleCat.{u} k) r).obj X i : Type u))) t c
        (1 : k)).symm.trans ?_
  exact congrArg (fun z : k => PiTensorProduct.tprod k (Fin.cons
    (α := fun i => ((DiscTuple.addUnit (ModuleCat.{u} k) r).obj X i : Type u)) z t)) (mul_one c)

theorem addUnitHom_comp_addUnitInv (X : Fin r → ModuleCat.{u} k) :
    addUnitHom X ∘ₗ addUnitInv X = LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
  obtain ⟨c, t, rfl⟩ : ∃ c t, Fin.cons
      (α := fun i => ((DiscTuple.addUnit (ModuleCat.{u} k) r).obj X i : Type u)) c t = m :=
    ⟨_, _, Fin.cons_self_tail m⟩
  exact addUnitHom_addUnitInv_cons X c t

theorem addUnitInv_comp_addUnitHom (X : Fin r → ModuleCat.{u} k) :
    addUnitInv X ∘ₗ addUnitHom X = LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
  show addUnitInv X (addUnitHom X (tprod k m)) = tprod k m
  rw [addUnitHom_tprod, addUnitInv_tprod, one_smul]

/-- Putting the ground ring first. -/
def addUnitIso : obj k ≅ DiscTuple.addUnit (ModuleCat.{u} k) r ⋙ obj k :=
  NatIso.ofComponents
    (fun X => (LinearEquiv.ofLinearMap (addUnitHom X) (addUnitInv X) (addUnitHom_comp_addUnitInv X)
      (addUnitInv_comp_addUnitHom X)).toModuleIso)
    fun {X Y} f => ModuleCat.hom_ext (PiTensorProduct.ext (MultilinearMap.ext fun m => by
      show addUnitHom Y (((obj k).map f).hom (tprod k m)) =
        ((obj k).map ((DiscTuple.addUnit (ModuleCat.{u} k) r).map f)).hom (addUnitHom X (tprod k m))
      rw [map_tprod, addUnitHom_tprod, addUnitHom_tprod, map_tprod]
      exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl fun _ => rfl))))

section Variable

variable (T : Fin r → ModuleCat.{u} k)

/-- The tuples with a fixed tail, as a functor of the head. -/
def consFunctor : ModuleCat.{u} k ⥤ (Fin (r + 1) → ModuleCat.{u} k) where
  obj a := Fin.cons a T
  map {a b} f := fun i => Fin.cases f (fun j => 𝟙 (T j)) i
  map_id a := funext (Fin.cases rfl fun _ => rfl)
  map_comp f g := funext (Fin.cases rfl fun _ => (Category.id_comp _).symm)

/-- The tensor product of a head with the tensor product of the tail, into that of the tuple. -/
def consHom (a : ModuleCat.{u} k) :
    a ⊗[k] (⨂[k] i, T i) →ₗ[k] ⨂[k] i, (consFunctor T).obj a i :=
  TensorProduct.lift (PiTensorProduct.lift.toLinearMap ∘ₗ
    MultilinearMap.curryLeft (tprod k (s := fun i => ((consFunctor T).obj a i : Type u))))

/-- The inverse of tensoring a head to a tail. -/
def consInv (a : ModuleCat.{u} k) :
    (⨂[k] i, (consFunctor T).obj a i) →ₗ[k] a ⊗[k] (⨂[k] i, T i) :=
  lift (LinearMap.uncurryLeft
    (PiTensorProduct.lift.symm.toLinearMap ∘ₗ TensorProduct.mk k a (⨂[k] i, T i)))

theorem consHom_tmul (a : ModuleCat.{u} k) (v : a) (t : ∀ i, T i) :
    consHom T a (v ⊗ₜ[k] tprod k t) =
      tprod k (Fin.cons (α := fun i => ((consFunctor T).obj a i : Type u)) v t) :=
  (TensorProduct.lift.tmul _ _).trans (lift.tprod _)

theorem consInv_tprod (a : ModuleCat.{u} k) (v : a) (t : ∀ i, T i) :
    consInv T a (tprod k (Fin.cons (α := fun i => ((consFunctor T).obj a i : Type u)) v t)) =
      v ⊗ₜ[k] tprod k t := by
  refine (lift.tprod _).trans ?_
  rfl

theorem consHom_comp_consInv (a : ModuleCat.{u} k) : consHom T a ∘ₗ consInv T a = LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)
  obtain ⟨v, t, rfl⟩ : ∃ v t, Fin.cons
      (α := fun i => ((consFunctor T).obj a i : Type u)) v t = m :=
    ⟨_, _, Fin.cons_self_tail m⟩
  exact (congrArg (consHom T a) (consInv_tprod T a v t)).trans (consHom_tmul T a v t)

theorem consInv_comp_consHom (a : ModuleCat.{u} k) : consInv T a ∘ₗ consHom T a = LinearMap.id :=
  TensorProduct.ext' fun v w =>
    LinearMap.congr_fun (f := consInv T a ∘ₗ consHom T a ∘ₗ TensorProduct.mk k a _ v)
      (g := TensorProduct.mk k a _ v)
      (PiTensorProduct.ext (MultilinearMap.ext fun t =>
        (congrArg (consInv T a) (consHom_tmul T a v t)).trans (consInv_tprod T a v t))) w

/-- A tuple with a fixed tail has the tensor product of its head with that of the tail. -/
def consIso : tensorRight ((obj k).obj T) ≅ consFunctor T ⋙ obj k :=
  NatIso.ofComponents
    (fun a => (LinearEquiv.ofLinearMap (consHom T a) (consInv T a) (consHom_comp_consInv T a)
      (consInv_comp_consHom T a)).toModuleIso)
    fun {a b} f => ModuleCat.hom_ext (TensorProduct.ext' fun v w => by
      refine LinearMap.congr_fun (f := consHom T b ∘ₗ TensorProduct.mk k b _ (f.hom v))
        (g := ((obj k).map ((consFunctor T).map f)).hom ∘ₗ consHom T a ∘ₗ TensorProduct.mk k a _ v)
        (PiTensorProduct.ext (MultilinearMap.ext fun t => ?_)) w
      show consHom T b (f.hom v ⊗ₜ tprod k t) =
        ((obj k).map ((consFunctor T).map f)).hom (consHom T a (v ⊗ₜ tprod k t))
      rw [consHom_tmul, consHom_tmul, map_tprod]
      exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl fun _ => rfl)))

end Variable

end Canon.TensorTuple

end
