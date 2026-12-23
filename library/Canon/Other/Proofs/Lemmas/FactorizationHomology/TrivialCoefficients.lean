import Canon.Other.Proofs.Lemmas.FactorizationHomology.TensorTuple
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# The cocone of modules on a surface

For modules over a ring, balanced by the identity, the tensor product of the modules in the discs
is a cocone on every oriented surface, on which isotopies act trivially.
-/

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace Canon.TrivialCoefficients

universe u v

variable (k : Type u) [CommRing k]

/-- The identity as a balancing of modules. -/
abbrev balancing : BalancedBraided (ModuleCat.{u} k) where
  twist X := Iso.refl X
  twist_naturality f := (Category.comp_id f).trans (Category.id_comp f).symm
  twist_tensor X Y := by simp

attribute [local instance] balancing

variable {k} {M : Type v} [TopologicalSpace M] (o : SurfaceOrientation M)

/-- The tensor product of the modules in the discs, constant in the discs. -/
abbrev tensorValue (r : ℕ) :
    FundamentalGroupoid (DiscEmbeddings o r) ⥤ (Fin r → ModuleCat.{u} k) ⥤ ModuleCat.{u} k :=
  (Functor.const _).obj (TensorTuple.obj k)

/-- Renumbering the factors, over the discs. -/
abbrev tensorRelabel {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ tensorValue o r ⋙
      (Functor.whiskeringLeft _ _ _).obj (DiscTuple.relabel (ModuleCat.{u} k) τ) ≅
      tensorValue o r :=
  NatIso.ofComponents (fun _ => TensorTuple.relabelIso τ) fun _ => by
    ext X : 2; exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Merging the two first factors, over the discs. -/
abbrev tensorFuse (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ tensorValue (k := k) o (r + 2) ≅
      tensorValue o (r + 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj (DiscTuple.merge (ModuleCat.{u} k) r) :=
  NatIso.ofComponents (fun _ => TensorTuple.mergeIso) fun _ => by
    ext X : 2; exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Putting the ground ring first, over the discs. -/
abbrev tensorUnit (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ tensorValue (k := k) o r ≅
      tensorValue o (r + 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj (DiscTuple.addUnit (ModuleCat.{u} k) r) :=
  NatIso.ofComponents (fun _ => TensorTuple.addUnitIso) fun _ => by
    ext X : 2; exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem cast_tprod {r : ℕ} {e e' : DiscEmbeddings o r} {X X' : Fin r → ModuleCat.{u} k}
    (he : e = e') (hX : X = X') (x : ∀ i, X i) :
    (DiscValue.cast (tensorValue (k := k) o) he hX).hom.hom (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun i => (eqToHom (congrFun hX i)).hom (x i) := by
  subst he hX
  rfl

theorem transportMotion_tprod {r s : ℕ} (m : DiscMotion s r) (e : DiscEmbeddings o r)
    {x y : DiscEmbeddings o s} (hx : (m.config 0).precomp e = x) (hy : (m.config 1).precomp e = y)
    {X : Fin s → ModuleCat.{u} k} (v : ∀ i, X i) :
    (DiscValue.transportMotion (tensorValue (k := k) o) m e hx hy X).hom.hom
        (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k v :=
  rfl

theorem relabelAt_tprod {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r)
    {X : Fin r → ModuleCat.{u} k} {m : ∀ i, (X ∘ τ) i} (x : ∀ i, X i) (h : ∀ i, m i = x (τ i)) :
    (DiscValue.relabelAt (V := tensorValue (k := k) o)
      (tensorRelabel (k := k) o τ) e X).hom.hom (PiTensorProduct.tprod k m) =
      PiTensorProduct.tprod k x := by
  obtain rfl : m = fun i => x (τ i) := funext h
  exact (congrArg (fun z => ((TensorTuple.relabelIso τ).hom.app X).hom z)
    (TensorTuple.relabelIso_inv_tprod τ X x).symm).trans
    (((TensorTuple.relabelIso τ).app X).toLinearEquiv.apply_symm_apply _)

theorem fuseAt_tprod {r : ℕ} (e : DiscEmbeddings o (r + 1)) {X : Fin (r + 2) → ModuleCat.{u} k}
    (x : ∀ i, X i) :
    (DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) e X).hom.hom (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (Fin.cons
        (α := fun i => ((DiscTuple.merge (ModuleCat.{u} k) r).obj X i : Type u))
        (x 0 ⊗ₜ[k] x 1) fun i => x i.succ.succ) :=
  TensorTuple.mergeHom_tprod X x

theorem unitAt_tprod {r : ℕ} (e : DiscEmbeddings o (r + 1)) {X : Fin r → ModuleCat.{u} k}
    (x : ∀ i, X i) :
    (DiscValue.unitAt (V := tensorValue (k := k) o)
      (tensorUnit (k := k) o) e X).hom.hom (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (Fin.cons
        (α := fun i => ((DiscTuple.addUnit (ModuleCat.{u} k) r).obj X i : Type u)) (1 : k) x) :=
  TensorTuple.addUnitHom_tprod X x

theorem mapIso_tprod {r : ℕ} (e : DiscEmbeddings o r) {X X' : Fin r → ModuleCat.{u} k} (f : X ≅ X')
    (x : ∀ i, X i) :
    (DiscValue.mapIso (tensorValue (k := k) o) e f).hom.hom (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k fun i => (f.hom i).hom (x i) :=
  TensorTuple.map_tprod f.hom x

/-- Maps out of a tensor product of modules agree when they agree on pure tensors. -/
theorem iso_ext {r : ℕ} {e : DiscEmbeddings o r} {X : Fin r → ModuleCat.{u} k}
    {N : ModuleCat.{u} k} {f g : DiscValue.obj (tensorValue (k := k) o) e X ≅ N}
    (h : ∀ x : ∀ i, X i,
      f.hom.hom (PiTensorProduct.tprod k x) = g.hom.hom (PiTensorProduct.tprod k x)) : f = g :=
  Iso.ext (ModuleCat.hom_ext (PiTensorProduct.ext (MultilinearMap.ext h)))

theorem trans_apply {N P Q : ModuleCat.{u} k} {f : N ≅ P} {g : P ≅ Q} {v : N} {w : P}
    (h : f.hom.hom v = w) : (f ≪≫ g).hom.hom v = g.hom.hom w :=
  congrArg g.hom.hom h

/-- A tuple of vectors in a tuple of modules given by its first entry and the others. -/
abbrev cons {r : ℕ} {a : ModuleCat.{u} k} {T : Fin r → ModuleCat.{u} k} (v : a) (x : ∀ i, T i) :
    ∀ i, (Fin.cons a T : Fin (r + 1) → ModuleCat.{u} k) i :=
  Fin.cons (α := fun i => ((Fin.cons a T : Fin (r + 1) → ModuleCat.{u} k) i : Type u)) v x

theorem fuse_fuse {r : ℕ} (e : DiscEmbeddings o (r + 2)) (a b c d : ModuleCat.{u} k)
    (T : Fin r → ModuleCat.{u} k) :
    DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) _ (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T)))) ≪≫
      DiscValue.cast (tensorValue (k := k) o) rfl (DiscTuple.cons_swapOuter (a ⊗ b) c d T) ≪≫
      DiscValue.relabelAt (V := tensorValue (k := k) o)
      (tensorRelabel (k := k) o (swapOuter r)) _ _ ≪≫
      DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) e (Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T))) =
      DiscValue.cast (tensorValue (k := k) o) (DiscConfiguration.pair_pair e)
          (DiscTuple.cons_reverseFour a b c d T) ≪≫
      DiscValue.relabelAt (V := tensorValue (k := k) o)
      (tensorRelabel (k := k) o (reverseFour r)) _ _ ≪≫
      DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) _ _ ≪≫
      DiscValue.cast (tensorValue (k := k) o) rfl (DiscTuple.cons_swapOuter (d ⊗ c) b a T) ≪≫
      DiscValue.relabelAt (V := tensorValue (k := k) o)
      (tensorRelabel (k := k) o (swapOuter r)) _ _ ≪≫
      DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) _ _ ≪≫
      DiscValue.cast (tensorValue (k := k) o) rfl (DiscTuple.cons_swapFirst (a ⊗ b) (d ⊗ c) T) ≪≫
      DiscValue.relabelAt (V := tensorValue (k := k) o)
      (tensorRelabel (k := k) o (swapFirst r)) e _ := by
  refine iso_ext o fun x => ?_
  obtain ⟨va, vb, vc, vd, t, rfl⟩ : ∃ (va : a) (vb : b) (vc : c) (vd : d) (t : ∀ i, T i),
      cons va (cons vb (cons vc (cons vd t))) = x :=
    ⟨x 0, x 1, x 2, x 3, fun i => x i.succ.succ.succ.succ,
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))⟩
  refine ((trans_apply (fuseAt_tprod o _ _)).trans ((trans_apply (cast_tprod o _ _ _)).trans
    ((trans_apply (relabelAt_tprod o _ _ (cons vd (cons vc (cons (a := a ⊗ b) (va ⊗ₜ[k] vb) t)))
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))).trans
        (fuseAt_tprod o e _)))).trans (Eq.symm ?_)
  refine (trans_apply (cast_tprod o _ _ _)).trans ((trans_apply (relabelAt_tprod o _ _
    (cons vd (cons vc (cons vb (cons va t))))
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))).trans
    ((trans_apply (fuseAt_tprod o _ _)).trans ((trans_apply (cast_tprod o _ _ _)).trans
    ((trans_apply (relabelAt_tprod o _ _ (cons va (cons vb (cons (a := d ⊗ c) (vd ⊗ₜ[k] vc) t)))
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))).trans
    ((trans_apply (fuseAt_tprod o _ _)).trans ((trans_apply (cast_tprod o _ _ _)).trans
    ((relabelAt_tprod o _ e (cons (a := d ⊗ c) (vd ⊗ₜ[k] vc) (cons (a := a ⊗ b) (va ⊗ₜ[k] vb) t))
      (Fin.cases rfl (Fin.cases rfl fun _ => rfl))).trans ?_)))))))
  exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

theorem fuse_assoc_left {r : ℕ} (e : DiscEmbeddings o (r + 1)) {a b c : ModuleCat.{u} k}
    {T : Fin r → ModuleCat.{u} k} (va : a) (vb : b) (vc : c) (t : ∀ i, T i) :
    (DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) _ (Fin.cons a (Fin.cons b (Fin.cons c T))) ≪≫
      DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) e (Fin.cons (a ⊗ b) (Fin.cons c T)) ≪≫
      DiscValue.mapIso (tensorValue (k := k) o) e (DiscTuple.consIso (α_ a b c) T)).hom.hom
        (PiTensorProduct.tprod k (cons va (cons vb (cons vc t)))) =
      PiTensorProduct.tprod k (cons (a := a ⊗ b ⊗ c) (va ⊗ₜ[k] (vb ⊗ₜ[k] vc)) t) := by
  refine ((trans_apply (fuseAt_tprod o _ _)).trans
    ((trans_apply (w := PiTensorProduct.tprod k (cons (a := (a ⊗ b) ⊗ c)
        ((va ⊗ₜ[k] vb) ⊗ₜ[k] vc) t)) ?_).trans (mapIso_tprod o e _ _))).trans ?_
  · exact (fuseAt_tprod o e _).trans
      (congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl fun _ => rfl)))
  · exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases
      (ModuleCat.MonoidalCategory.associator_hom_apply va vb vc) fun _ => rfl))

theorem fuse_assoc_right {r : ℕ} (e : DiscEmbeddings o (r + 1)) {a b c : ModuleCat.{u} k}
    {T : Fin r → ModuleCat.{u} k} (va : a) (vb : b) (vc : c) (t : ∀ i, T i) :
    (DiscValue.transportMotion (tensorValue (k := k) o) (DiscMotion.assoc r) e
        (DiscMotion.assoc_zero e)
          (DiscMotion.assoc_one e) _ ≪≫
      DiscValue.cast (tensorValue (k := k) o) rfl (DiscTuple.cons_rotateThree a b c T) ≪≫
      DiscValue.relabelAt (V := tensorValue (k := k) o)
      (tensorRelabel (k := k) o (rotateThree r)) _ _ ≪≫
      DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) _ _ ≪≫
      DiscValue.cast (tensorValue (k := k) o) rfl (DiscTuple.cons_swapFirst (b ⊗ c) a T) ≪≫
      DiscValue.relabelAt (V := tensorValue (k := k) o)
      (tensorRelabel (k := k) o (swapFirst r)) _ _ ≪≫
      DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) e (Fin.cons a (Fin.cons (b ⊗ c) T))).hom.hom
        (PiTensorProduct.tprod k (cons va (cons vb (cons vc t)))) =
      PiTensorProduct.tprod k (cons (a := a ⊗ b ⊗ c) (va ⊗ₜ[k] (vb ⊗ₜ[k] vc)) t) := by
  refine (trans_apply (transportMotion_tprod o _ e _ _ _)).trans
    ((trans_apply (cast_tprod o _ _ _)).trans
    ((trans_apply (relabelAt_tprod o _ _ (cons vb (cons vc (cons va t)))
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))).trans
    ((trans_apply (fuseAt_tprod o _ _)).trans ((trans_apply (cast_tprod o _ _ _)).trans
    ((trans_apply (relabelAt_tprod o _ _ (cons va (cons (a := b ⊗ c) (vb ⊗ₜ[k] vc) t))
      (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))).trans
    ((fuseAt_tprod o e _).trans ?_))))))
  exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl fun _ => rfl))

theorem fuse_assoc {r : ℕ} (e : DiscEmbeddings o (r + 1)) (a b c : ModuleCat.{u} k)
    (T : Fin r → ModuleCat.{u} k) :
    DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) _ (Fin.cons a (Fin.cons b (Fin.cons c T))) ≪≫
      DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) e (Fin.cons (a ⊗ b) (Fin.cons c T)) ≪≫
      DiscValue.mapIso (tensorValue (k := k) o) e (DiscTuple.consIso (α_ a b c) T) =
      DiscValue.transportMotion (tensorValue (k := k) o) (DiscMotion.assoc r) e
          (DiscMotion.assoc_zero e)
          (DiscMotion.assoc_one e) _ ≪≫
      DiscValue.cast (tensorValue (k := k) o) rfl (DiscTuple.cons_rotateThree a b c T) ≪≫
      DiscValue.relabelAt (V := tensorValue (k := k) o)
      (tensorRelabel (k := k) o (rotateThree r)) _ _ ≪≫
      DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) _ _ ≪≫
      DiscValue.cast (tensorValue (k := k) o) rfl (DiscTuple.cons_swapFirst (b ⊗ c) a T) ≪≫
      DiscValue.relabelAt (V := tensorValue (k := k) o)
      (tensorRelabel (k := k) o (swapFirst r)) _ _ ≪≫
      DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) e (Fin.cons a (Fin.cons (b ⊗ c) T)) := by
  refine iso_ext o fun x => ?_
  obtain ⟨va, vb, vc, t, rfl⟩ : ∃ (va : a) (vb : b) (vc : c) (t : ∀ i, T i),
      cons va (cons vb (cons vc t)) = x :=
    ⟨x 0, x 1, x 2, fun i => x i.succ.succ.succ,
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))⟩
  exact (fuse_assoc_left o e va vb vc t).trans (fuse_assoc_right o e va vb vc t).symm

theorem fuse_braiding {r : ℕ} (e : DiscEmbeddings o (r + 1)) (a b : ModuleCat.{u} k)
    (T : Fin r → ModuleCat.{u} k) :
    DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) e (Fin.cons a (Fin.cons b T)) ≪≫
      DiscValue.mapIso (tensorValue (k := k) o) e (DiscTuple.consIso (β_ a b) T) =
      DiscValue.transportMotion (tensorValue (k := k) o) (DiscMotion.halfTurn r) e
          (DiscMotion.halfTurn_zero e)
          (DiscMotion.halfTurn_one e) _ ≪≫
      DiscValue.cast (tensorValue (k := k) o) rfl (DiscTuple.cons_swapFirst a b T) ≪≫
      DiscValue.relabelAt (V := tensorValue (k := k) o)
      (tensorRelabel (k := k) o (swapFirst r)) _ _ ≪≫
      DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) e (Fin.cons b (Fin.cons a T)) := by
  refine iso_ext o fun x => ?_
  obtain ⟨va, vb, t, rfl⟩ : ∃ (va : a) (vb : b) (t : ∀ i, T i), cons va (cons vb t) = x :=
    ⟨x 0, x 1, fun i => x i.succ.succ, funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))⟩
  refine ((trans_apply (fuseAt_tprod o e _)).trans (mapIso_tprod o e _ _)).trans (Eq.symm ?_)
  refine (trans_apply (transportMotion_tprod o _ e _ _ _)).trans
    ((trans_apply (cast_tprod o _ _ _)).trans
    ((trans_apply (relabelAt_tprod o _ _ (cons vb (cons va t))
      (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))).trans ((fuseAt_tprod o e _).trans ?_)))
  exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl fun _ => rfl))

theorem exists_comp {r : ℕ} (τ : Equiv.Perm (Fin r)) {X : Fin r → ModuleCat.{u} k}
    (x : ∀ i, (X ∘ τ) i) : ∃ y : ∀ i, X i, (fun i => y (τ i)) = x :=
  ⟨(Equiv.piCongrLeft' (fun j => (X j : Type u)) τ.symm).symm x,
    (Equiv.piCongrLeft' (fun j => (X j : Type u)) τ.symm).apply_symm_apply x⟩

theorem update_swap {r : ℕ} (X : Fin (r + 1) → ModuleCat.{u} k) (i : Fin (r + 1))
    (a : ModuleCat.{u} k) (j : Fin (r + 1)) :
    Function.update X i a j =
      (Fin.cons a fun l : Fin r => X (Equiv.swap 0 i l.succ) : Fin (r + 1) → ModuleCat.{u} k)
        (Equiv.swap 0 i j) := by
  rcases eq_or_ne j i with rfl | h
  · simp
  · rw [Function.update_of_ne h]
    obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 (show Equiv.swap 0 i j ≠ 0 from fun e => h
      ((Equiv.swap 0 i).injective (e.trans (Equiv.swap_apply_right 0 i).symm)))
    rw [← hl, Fin.cons_succ, hl, Equiv.swap_apply_self]

/-- Tuples differing at one place only are renumbered tuples with a fixed tail. -/
def updateIso {r : ℕ} (X : Fin (r + 1) → ModuleCat.{u} k) (i : Fin (r + 1)) :
    DiscTuple.update X i ≅ TensorTuple.consFunctor (fun l : Fin r => X (Equiv.swap 0 i l.succ)) ⋙
      DiscTuple.relabel (ModuleCat.{u} k) (Equiv.swap 0 i) :=
  NatIso.ofComponents (fun a => Pi.isoMk fun j => eqToIso (update_swap X i a j)) fun {a b} f => by
    funext j
    show (DiscTuple.update X i).map f j ≫ eqToHom (update_swap X i b j) =
      eqToHom (update_swap X i a j) ≫
        (TensorTuple.consFunctor _).map f (Equiv.swap 0 i j)
    generalize update_swap X i a j = e₁
    generalize update_swap X i b j = e₂
    revert e₁ e₂
    rcases eq_or_ne j i with rfl | h
    · have h0 := Equiv.swap_apply_right 0 j
      generalize hl : Equiv.swap 0 j j = l at h0
      subst h0
      intro e₁ e₂
      simp [DiscTuple.update, TensorTuple.consFunctor]
      exact congrArg (eqToHom e₁ ≫ ·) (Category.comp_id f)
    · obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 (show Equiv.swap 0 i j ≠ 0 from fun e => h
        ((Equiv.swap 0 i).injective (e.trans (Equiv.swap_apply_right 0 i).symm)))
      generalize hm : Equiv.swap 0 i j = m at hl
      subst hl
      intro e₁ e₂
      simp [DiscTuple.update, TensorTuple.consFunctor, h]
      exact (Category.comp_id (eqToHom e₁)).symm

/-- The tensor product in one variable is the tensor product with a fixed module. -/
def variableIso {r : ℕ} (X : Fin (r + 1) → ModuleCat.{u} k) (i : Fin (r + 1)) :
    DiscTuple.update X i ⋙ TensorTuple.obj k ≅
      tensorRight ((TensorTuple.obj k).obj fun l : Fin r => X (Equiv.swap 0 i l.succ)) :=
  Functor.isoWhiskerRight (updateIso X i) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (TensorTuple.relabelIso (Equiv.swap 0 i)) ≪≫
      (TensorTuple.consIso _).symm

theorem fuse_unit_right_tprod {r : ℕ} (e : DiscEmbeddings o (r + 1)) {a : ModuleCat.{u} k}
    {T : Fin r → ModuleCat.{u} k} (va : a) (t : ∀ i, T i) :
    (DiscValue.unitAt (V := tensorValue (k := k) o)
      (tensorUnit (k := k) o) _ (Fin.cons a T) ≪≫
      DiscValue.cast (tensorValue (k := k) o) rfl
          (DiscTuple.cons_swapFirst (𝟙_ (ModuleCat.{u} k)) a T) ≪≫
      DiscValue.relabelAt (V := tensorValue (k := k) o)
      (tensorRelabel (k := k) o (swapFirst r)) _ _ ≪≫
      DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) e (Fin.cons a (Fin.cons (𝟙_ (ModuleCat.{u} k)) T))).hom.hom
        (PiTensorProduct.tprod k (cons va t)) =
      PiTensorProduct.tprod k
        (cons (a := a ⊗ 𝟙_ (ModuleCat.{u} k)) (va ⊗ₜ[k] (1 : k)) t) := by
  refine (trans_apply (unitAt_tprod o _ _)).trans ((trans_apply (cast_tprod o _ _ _)).trans
    ((trans_apply (relabelAt_tprod o _ _ (cons va (cons (a := 𝟙_ (ModuleCat.{u} k)) (1 : k) t))
      (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))).trans ((fuseAt_tprod o e _).trans ?_)))
  exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl fun _ => rfl))

theorem fuse_unit_right {r : ℕ} (e : DiscEmbeddings o (r + 1)) (a : ModuleCat.{u} k)
    (T : Fin r → ModuleCat.{u} k) :
    DiscValue.unitAt (V := tensorValue (k := k) o)
      (tensorUnit (k := k) o) _ (Fin.cons a T) ≪≫
      DiscValue.cast (tensorValue (k := k) o) rfl
          (DiscTuple.cons_swapFirst (𝟙_ (ModuleCat.{u} k)) a T) ≪≫
      DiscValue.relabelAt (V := tensorValue (k := k) o)
      (tensorRelabel (k := k) o (swapFirst r)) _ _ ≪≫
      DiscValue.fuseAt (V := tensorValue (k := k) o)
      (tensorFuse (k := k) o) e (Fin.cons a (Fin.cons (𝟙_ (ModuleCat.{u} k)) T)) ≪≫
      DiscValue.mapIso (tensorValue (k := k) o) e (DiscTuple.consIso (ρ_ a) T) =
      DiscValue.transportMotion (tensorValue (k := k) o) (DiscMotion.grow r (-1) (by simp)) e
        (DiscMotion.grow_neg_one_zero e) (DiscMotion.grow_one (-1) (by simp) e) _ := by
  refine iso_ext o fun x => ?_
  obtain ⟨va, t, rfl⟩ : ∃ (va : a) (t : ∀ i, T i), cons va t = x :=
    ⟨x 0, fun i => x i.succ, funext (Fin.cases rfl fun _ => rfl)⟩
  refine (Eq.trans ?_ (transportMotion_tprod o _ e _ _ _).symm)
  refine (congrArg (DiscValue.mapIso (tensorValue (k := k) o) e
      (DiscTuple.consIso (ρ_ a) T)).hom.hom
    (fuse_unit_right_tprod o e va t)).trans ?_
  refine (mapIso_tprod o e _ _).trans ?_
  exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases (one_smul k va) fun _ => rfl))

/-- The tensor product of the modules in the discs, as a cocone. -/
def tensorCocone : DiscCocone k (ModuleCat.{u} k) (ModuleCat.{u} k) o where
  value := tensorValue o
  relabel := tensorRelabel o
  fuse := tensorFuse o
  unit := tensorUnit o
  preservesColimits {r} e X i := match r, i with
    | 0, i => i.elim0
    | _ + 1, i =>
      haveI := (ihom.adjunction
        ((TensorTuple.obj k).obj fun l => X (Equiv.swap 0 i l.succ))).leftAdjoint_preservesColimits
      haveI := preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight
        ((TensorTuple.obj k).obj fun l => X (Equiv.swap 0 i l.succ)))
      preservesColimits_of_natIso (variableIso X i).symm
  additive {r} e X i := match r, i with
    | 0, i => i.elim0
    | _ + 1, i => Functor.additive_of_iso (variableIso X i).symm
  linear {r} e X i := match r, i with
    | 0, i => i.elim0
    | _ + 1, i => Functor.linear_of_iso k (variableIso X i).symm
  relabel_one e X := iso_ext o fun x =>
    (relabelAt_tprod o 1 e (m := x) x fun _ => rfl).trans (cast_tprod o _ rfl x).symm
  relabel_mul τ τ' e X := iso_ext o fun x => by
    obtain ⟨y, rfl⟩ := exists_comp (τ * τ') x
    exact (relabelAt_tprod o _ e y fun _ => rfl).trans ((trans_apply (cast_tprod o _ rfl _)).trans
      ((trans_apply (relabelAt_tprod o τ' _ (fun i => y (τ i)) fun _ => rfl)).trans
        (relabelAt_tprod o τ e y fun _ => rfl))).symm
  fuse_relabel τ e X := iso_ext o fun x => by
    obtain ⟨y, rfl⟩ := exists_comp (fixFirst (fixFirst τ)) x
    refine ((trans_apply (relabelAt_tprod o _ _ y fun _ => rfl)).trans (fuseAt_tprod o e _)).trans
      (Eq.symm ?_)
    exact (trans_apply (cast_tprod o _ rfl _)).trans ((trans_apply (fuseAt_tprod o _ _)).trans
      ((trans_apply (cast_tprod o _ _ _)).trans
        (relabelAt_tprod o _ e _ (Fin.cases rfl fun _ => rfl))))
  unit_relabel τ e X := iso_ext o fun x => by
    obtain ⟨y, rfl⟩ := exists_comp τ x
    refine ((trans_apply (relabelAt_tprod o _ _ y fun _ => rfl)).trans (unitAt_tprod o e _)).trans
      (Eq.symm ?_)
    exact (trans_apply (cast_tprod o _ rfl _)).trans ((trans_apply (unitAt_tprod o _ _)).trans
      ((trans_apply (cast_tprod o _ _ _)).trans
        (relabelAt_tprod o _ e _ (Fin.cases rfl fun _ => rfl))))
  fuse_fuse e a b c d T := fuse_fuse o e a b c d T
  unit_unit e T := iso_ext o fun x => by
    refine ((trans_apply (unitAt_tprod o _ x)).trans (unitAt_tprod o e _)).trans (Eq.symm ?_)
    refine (trans_apply (cast_tprod o _ rfl x)).trans ((trans_apply (unitAt_tprod o _ _)).trans
      ((trans_apply (unitAt_tprod o _ _)).trans ((trans_apply (cast_tprod o _ _ _)).trans
      ((relabelAt_tprod o _ e (cons (a := 𝟙_ (ModuleCat.{u} k)) (1 : k)
        (cons (a := 𝟙_ (ModuleCat.{u} k)) (1 : k) x))
        (Fin.cases rfl (Fin.cases rfl fun _ => rfl))).trans ?_))))
    rfl
  fuse_unit e a b T := iso_ext o fun x => by
    refine ((trans_apply (fuseAt_tprod o _ x)).trans ((trans_apply (unitAt_tprod o _ _)).trans
      ((trans_apply (cast_tprod o _ _ _)).trans (relabelAt_tprod o _ e
        (cons (x 0 ⊗ₜ[k] x 1) (cons (a := 𝟙_ (ModuleCat.{u} k)) (1 : k) fun i => x i.succ.succ))
        (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))))).trans (Eq.symm ?_)
    refine (trans_apply (cast_tprod o _ _ x)).trans ((trans_apply (relabelAt_tprod o _ _
      (cons (x 1) (cons (x 0) fun i => x i.succ.succ))
      (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))).trans
      ((trans_apply (unitAt_tprod o _ _)).trans ((trans_apply (cast_tprod o _ _ _)).trans
      ((trans_apply (relabelAt_tprod o _ _
        (cons (x 0) (cons (x 1) (cons (a := 𝟙_ (ModuleCat.{u} k)) (1 : k) fun i => x i.succ.succ)))
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))))).trans
      ((fuseAt_tprod o e _).trans ?_)))))
    exact congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
  fuse_assoc e a b c T := fuse_assoc o e a b c T
  fuse_unit_left e a T := iso_ext o fun x =>
    ((trans_apply (unitAt_tprod o _ x)).trans ((trans_apply (fuseAt_tprod o e _)).trans
      (mapIso_tprod o e _ _))).trans
      (congrArg (PiTensorProduct.tprod k) (funext (Fin.cases (one_smul k (x 0)) fun _ => rfl)))
  fuse_unit_right e a T := fuse_unit_right o e a T
  fuse_braiding e a b T := fuse_braiding o e a b T
  turn_twist e a T := iso_ext o fun x =>
    (mapIso_tprod o e _ x).trans
      (congrArg (PiTensorProduct.tprod k) (funext (Fin.cases rfl fun _ => rfl))) |>.symm

end Canon.TrivialCoefficients

end
