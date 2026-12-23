import Canon.Other.Proofs.Algebra.MoritaBicategory.TransferContext

/-!
# Stellar structures on algebras

A stellar structure on an algebra is a Morita context between the algebra and its opposite together
with an isomorphism of this context with its conjugate that squares to the identity: a form of a
`*`-structure that does not change under Morita equivalence. It is transferred along a Morita
context by composing on both sides.
-/

open CategoryTheory Bicategory

universe u

namespace Canon

open AdjointEquivalence

variable {k : Type u} [CommRing k]

namespace Alg2

variable {A B : Alg2 k} (f : A ≌ B) {s : A ≌ opp A}

section ConjSwap

variable {s' : A ≌ opp A}

/-- The trilinear map exchanging the outer factors and changing the middle one. -/
noncomputable def outerSwap (p : space s.hom →ₗ[k] space s'.hom) :
    space f.inv →ₗ[k] space s.hom →ₗ[k] space f.inv →ₗ[k] space (transferContext f s').hom :=
  LinearMap.mk₂ k (fun y m => ((transferMkMap f s').flip (p m)).flip y)
    (fun y y' m => by simp) (fun c y m => by simp) (fun y m m' => by ext; simp)
    (fun c y m => by ext; simp)

/-- `outerSwap` on three elements. -/
@[simp] lemma outerSwap_apply (p : space s.hom →ₗ[k] space s'.hom) (y : space f.inv)
    (m : space s.hom) (x : space f.inv) :
    outerSwap f p y m x = transferMk f s' x (p m) y := rfl

/-- The trilinear map exchanging the outer factors of the inverse. -/
noncomputable def outerSwapInv (p : space s.inv →ₗ[k] space s'.inv) :
    space f.hom →ₗ[k] space s.inv →ₗ[k] space f.hom →ₗ[k] space (transferContext f s').inv :=
  LinearMap.mk₂ k (fun y n => ((transferMkInvMap f s').flip (p n)).flip y)
    (fun y y' n => by simp) (fun c y n => by simp) (fun y n n' => by ext; simp)
    (fun c y n => by ext; simp)

/-- `outerSwapInv` on three elements. -/
@[simp] lemma outerSwapInv_apply (p : space s.inv →ₗ[k] space s'.inv) (y : space f.hom)
    (n : space s.inv) (x : space f.hom) :
    outerSwapInv f p y n x = transferMkInv f s' x (p n) y := rfl

variable (s)

/-- Exchanging the outer factors identifies the transfer of a conjugate with the conjugate of the
transfer. -/
noncomputable def transferConjEquiv :
    space (transferContext f (conjContext s)).hom ≃ₗ[k]
      space (conjContext (transferContext f s)).hom :=
  LinearEquiv.ofLinearMap
    ((toConj (transferContext f s)).toLinearMap.comp <|
      transferLift f (outerSwap f (toConj s).symm.toLinearMap)
        (fun y m a x => by
          obtain ⟨m, rfl⟩ := (toConj s).surjective m
          simp [ract_toConj, transferMk_balance_left])
        (fun y a m x => by
          obtain ⟨m, rfl⟩ := (toConj s).surjective m
          simp [lact_toConj, transferMk_balance_right]))
    ((transferLift f (outerSwap f (toConj s).toLinearMap)
        (fun y m a x => by
          have h := transferMk_balance_left f (s := conjContext s) x (opLin A a) (toConj s m) y
          simpa [lact_toConj] using h)
        (fun y a m x => by
          have h :=
            transferMk_balance_right f (s := conjContext s) x (toConj s m) ((opLin A).symm a) y
          simpa [ract_toConj] using h)).comp
      (toConj (transferContext f s)).symm.toLinearMap)
    (LinearMap.ext fun z => by
      obtain ⟨z, rfl⟩ := (toConj (transferContext f s)).surjective z
      induction z using transferMk_induction with
      | zero => simp
      | mk y m x => simp [transferLift_transferMk]
      | add z z' hz hz' => simp only [map_add, LinearMap.id_apply] at hz hz' ⊢; rw [hz, hz'])
    (LinearMap.ext fun z => by
      induction z using transferMk_induction with
      | zero => simp
      | mk y m x =>
        obtain ⟨m, rfl⟩ := (toConj s).surjective m
        simp [transferLift_transferMk]
      | add z z' hz hz' => simp only [map_add, LinearMap.id_apply] at hz hz' ⊢; rw [hz, hz'])

/-- The same identification for the inverse bimodules. -/
noncomputable def transferConjInvEquiv :
    space (transferContext f (conjContext s)).inv ≃ₗ[k]
      space (conjContext (transferContext f s)).inv :=
  LinearEquiv.ofLinearMap
    ((toConjInv (transferContext f s)).toLinearMap.comp <|
      transferLiftInv f (outerSwapInv f (toConjInv s).symm.toLinearMap)
        (fun y a n x => by
          obtain ⟨n, rfl⟩ := (toConjInv s).surjective n
          simp [lact_toConjInv, transferMkInv_balance_right])
        (fun y n a x => by
          obtain ⟨n, rfl⟩ := (toConjInv s).surjective n
          simp [ract_toConjInv, transferMkInv_balance_left]))
    ((transferLiftInv f (outerSwapInv f (toConjInv s).toLinearMap)
        (fun y a n x => by
          have h :=
            transferMkInv_balance_right f (s := conjContext s) x (toConjInv s n) (opLin A a) y
          simpa [ract_toConjInv] using h.symm)
        (fun y n a x => by
          have h :=
            transferMkInv_balance_left f (s := conjContext s) x ((opLin A).symm a) (toConjInv s n) y
          simpa [lact_toConjInv] using h)).comp
      (toConjInv (transferContext f s)).symm.toLinearMap)
    (LinearMap.ext fun z => by
      obtain ⟨z, rfl⟩ := (toConjInv (transferContext f s)).surjective z
      induction z using transferMkInv_induction with
      | zero => simp
      | mk y n x => simp [transferLiftInv_transferMkInv]
      | add z z' hz hz' => simp only [map_add, LinearMap.id_apply] at hz hz' ⊢; rw [hz, hz'])
    (LinearMap.ext fun z => by
      induction z using transferMkInv_induction with
      | zero => simp
      | mk y n x =>
        obtain ⟨n, rfl⟩ := (toConjInv s).surjective n
        simp [transferLiftInv_transferMkInv]
      | add z z' hz hz' => simp only [map_add, LinearMap.id_apply] at hz hz' ⊢; rw [hz, hz'])

/-- `transferConjEquiv` exchanges the outer factors. -/
@[simp] lemma transferConjEquiv_mk (y : space f.inv) (m : space s.hom) (x : space f.inv) :
    transferConjEquiv f s (transferMk f (conjContext s) y (toConj s m) x) =
      toConj (transferContext f s) (transferMk f s x m y) := by
  simp [transferConjEquiv, transferLift_transferMk]

/-- `transferConjInvEquiv` exchanges the outer factors. -/
@[simp] lemma transferConjInvEquiv_mk (y : space f.hom) (n : space s.inv) (x : space f.hom) :
    transferConjInvEquiv f s (transferMkInv f (conjContext s) y (toConjInv s n) x) =
      toConjInv (transferContext f s) (transferMkInv f s x n y) := by
  simp [transferConjInvEquiv, transferLiftInv_transferMkInv]

/-- The transfer of the conjugate is the conjugate of the transfer, with outer factors exchanged. -/
noncomputable def transferConjHomIso :
    (transferContext f (conjContext s)).hom ≅ (conjContext (transferContext f s)).hom :=
  isoMk (transferConjEquiv f s)
    (fun b z => by
      induction z using transferMk_induction with
      | zero => simp
      | mk y m x =>
        obtain ⟨m, rfl⟩ := (toConj s).surjective m
        simp [lact_transferMk, lact_toConj, ract_transferMk]
      | add z z' hz hz' => simp only [map_add, hz, hz'])
    (fun z b => by
      induction z using transferMk_induction with
      | zero => simp
      | mk y m x =>
        obtain ⟨m, rfl⟩ := (toConj s).surjective m
        simp [lact_transferMk, ract_toConj, ract_transferMk]
      | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz'])

/-- The same identification for the inverse bimodules. -/
noncomputable def transferConjInvIso :
    (transferContext f (conjContext s)).inv ≅ (conjContext (transferContext f s)).inv :=
  isoMk (transferConjInvEquiv f s)
    (fun b z => by
      induction z using transferMkInv_induction with
      | zero => simp
      | mk y n x =>
        obtain ⟨n, rfl⟩ := (toConjInv s).surjective n
        simp [lact_transferMkInv, lact_toConjInv, ract_transferMkInv]
      | add z z' hz hz' => simp only [map_add, hz, hz'])
    (fun z b => by
      induction z using transferMkInv_induction with
      | zero => simp
      | mk y n x =>
        obtain ⟨n, rfl⟩ := (toConjInv s).surjective n
        simp [lact_transferMkInv, ract_toConjInv, ract_transferMkInv]
      | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz'])

/-- `transferConjEquiv` and `transferConjInvEquiv` respect the pairings. -/
lemma counitPairing_transferConjEquiv (z : space (transferContext f (conjContext s)).hom)
    (w : space (transferContext f (conjContext s)).inv) :
    counitPairing (conjContext (transferContext f s)) (transferConjEquiv f s z)
        (transferConjInvEquiv f s w) =
      counitPairing (transferContext f (conjContext s)) z w := by
  induction z using transferMk_induction with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  | mk y m x =>
    induction w using transferMkInv_induction with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | mk y' n x' =>
      obtain ⟨m, rfl⟩ := (toConj s).surjective m
      obtain ⟨n, rfl⟩ := (toConjInv s).surjective n
      refine (congrArg₂ (fun a b => counitPairing (conjContext (transferContext f s)) a b)
        (transferConjEquiv_mk f s y m x) (transferConjInvEquiv_mk f s y' n x')).trans ?_
      rw [counitPairing_toConj, unitPairing_transferContext, counitPairing_transferContext,
        ract_toConj, counitPairing_toConj, LinearEquiv.symm_apply_apply, ← unitPairing_balance,
        counitPairing_balance]

/-- The transfer of a conjugate context is isomorphic to the conjugate of the transfer. -/
noncomputable def transferConjIso :
    EquivalenceIso (transferContext f (conjContext s)) (conjContext (transferContext f s)) :=
  equivalenceIsoOfPairing (transferConjHomIso f s) (transferConjInvIso f s)
    (counitPairing_transferConjEquiv f s)

end ConjSwap

end Alg2

open Alg2

/-- A stellar structure on an algebra: a Morita context between the algebra and its opposite, and
an isomorphism of this context with its conjugate whose square is the identity.

-/
structure StellarStructure (A : Alg2 k) where
  /-- The Morita context between the algebra and its opposite. -/
  context : A ≌ opp A
  /-- The isomorphism of the context with its conjugate. -/
  swap : EquivalenceIso context (conjContext context)
  /-- Applying the isomorphism twice gives back every element of the bimodule. -/
  swap_swap : ∀ m, (toConj context).symm (app swap.homIso.hom
    ((toConj context).symm (app swap.homIso.hom m))) = m
  /-- Applying the isomorphism twice gives back every element of the inverse bimodule. -/
  swap_swap_inv : ∀ n, (toConjInv context).symm (app swap.invIso.hom
    ((toConjInv context).symm (app swap.invIso.hom n))) = n

namespace StellarStructure

variable {A B : Alg2 k}

/-- The transferred isomorphism with the conjugate: the middle factor is swapped and the outer
factors are exchanged. Its square is the identity: see `StellarStructure.transfer`. -/
noncomputable def transferSwap (S : StellarStructure A) (f : A ≌ B) :
    EquivalenceIso (transferContext f S.context) (conjContext (transferContext f S.context)) :=
  (transferIso f S.swap).trans (transferConjIso f S.context)

/-- The transferred isomorphism on the element `y ⊗ m ⊗ x`. -/
lemma app_transferSwap_homIso (S : StellarStructure A) (f : A ≌ B) (y : space f.inv)
    (m : space S.context.hom) (x : space f.inv) :
    app (S.transferSwap f).homIso.hom (transferMk f S.context y m x) =
      toConj (transferContext f S.context)
        (transferMk f S.context x ((toConj S.context).symm (app S.swap.homIso.hom m)) y) := by
  refine (congrArg (transferConjEquiv f S.context)
    (app_transferIso_homIso f S.swap y m x)).trans ?_
  obtain ⟨m', hm⟩ := (toConj S.context).surjective (app S.swap.homIso.hom m)
  simp [← hm]

/-- The transferred isomorphism on the element `y ⊗ n ⊗ x` of the inverse. -/
lemma app_transferSwap_invIso (S : StellarStructure A) (f : A ≌ B) (y : space f.hom)
    (n : space S.context.inv) (x : space f.hom) :
    app (S.transferSwap f).invIso.hom (transferMkInv f S.context y n x) =
      toConjInv (transferContext f S.context)
        (transferMkInv f S.context x ((toConjInv S.context).symm (app S.swap.invIso.hom n)) y) := by
  refine (congrArg (transferConjInvEquiv f S.context)
    (app_transferIso_invIso f S.swap y n x)).trans ?_
  obtain ⟨n', hn⟩ := (toConjInv S.context).surjective (app S.swap.invIso.hom n)
  simp [← hn]

/-- The transfer of a stellar structure along a Morita context: the transferred context, with the
transferred isomorphism, whose square is again the identity.

-/
noncomputable def transfer (S : StellarStructure A) (f : A ≌ B) : StellarStructure B where
  context := transferContext f S.context
  swap := S.transferSwap f
  swap_swap z := by
    induction z using transferMk_induction with
    | zero => simp
    | mk y m x => simp [app_transferSwap_homIso, S.swap_swap]
    | add z z' hz hz' => simp only [map_add, hz, hz']
  swap_swap_inv z := by
    induction z using transferMkInv_induction with
    | zero => simp
    | mk y n x => simp [app_transferSwap_invIso, S.swap_swap_inv]
    | add z z' hz hz' => simp only [map_add, hz, hz']

end StellarStructure

end Canon
