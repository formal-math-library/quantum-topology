import Canon.Other.Proofs.Lemmas.Algebra.BalancedTensor

/-!
# Induced modules

For a map of algebras `f : B → A` and an action `g` of `B` on `N`, the balanced tensor product as a
module over `A`, with its universal property: a map `h` of `N` into an `A`-module that carries the
action of `b` to that of `f b` extends uniquely to a linear map over `A`.
-/

noncomputable section

namespace Canon.BalancedTensor

universe u v w x

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A] {B : Type w} [Ring B]
  [Algebra k B] {N : Type x} [AddCommGroup N] [Module k N] {f : B →ₐ[k] A}
  {g : B →ₐ[k] Module.End k N}

variable (f g) in
/-- The balanced tensor product with its action of `A`. -/
def Induced : Type (max v x) := BalancedTensor f g

instance : AddCommGroup (Induced f g) := inferInstanceAs (AddCommGroup (BalancedTensor f g))

instance : Module A (Induced f g) := Module.compHom (BalancedTensor f g) (mulLeft f g).toRingHom

namespace Induced

variable (f g) in
/-- The pure tensors. -/
def tmul : A →+ N →+ Induced f g where
  toFun a := (BalancedTensor.tmul f g a).toAddMonoidHom
  map_zero' := AddMonoidHom.ext fun n => LinearMap.congr_fun (map_zero (BalancedTensor.tmul f g)) n
  map_add' a a' := AddMonoidHom.ext fun n =>
    LinearMap.congr_fun (map_add (BalancedTensor.tmul f g) a a') n

/-- An element of `B` moves across a pure tensor. -/
lemma tmul_mul (a : A) (b : B) (n : N) : tmul f g (a * f b) n = tmul f g a (g b n) :=
  BalancedTensor.tmul_mul f g a b n

/-- The action on a pure tensor. -/
@[simp] lemma smul_tmul (r a : A) (n : N) : r • tmul f g a n = tmul f g (r * a) n := rfl

lemma induction {motive : Induced f g → Prop} (p : Induced f g) (zero : motive 0)
    (pure : ∀ a n, motive (tmul f g a n)) (add : ∀ p q, motive p → motive q → motive (p + q)) :
    motive p :=
  BalancedTensor.induction zero pure add p

variable {A' : Type*} [Ring A'] {V : Type*} [AddCommGroup V] [Module A' V] {φ : A →+* A'}

variable (φ) in
/-- The semilinear map of a map of `N`. -/
def lift (h : N →+ V) (hb : ∀ b n, h (g b n) = φ (f b) • h n) : Induced f g →ₛₗ[φ] V :=
  letI : Module A V := Module.compHom V φ
  letI : Module k V := Module.compHom V (algebraMap k A)
  have hk : ∀ (c : k) (n : N), h (c • n) = algebraMap k A c • h n := fun c n => by
    show h (c • n) = φ (algebraMap k A c) • h n
    rw [← AlgHom.commutes f, ← hb, AlgHom.commutes]
    rfl
  let l : BalancedTensor f g →ₗ[k] V :=
    BalancedTensor.lift
      (LinearMap.mk₂ k (fun a n => a • h n) (fun a a' n => add_smul a a' _)
        (fun c a n => by
          show (c • a) • h n = algebraMap k A c • a • h n
          rw [Algebra.smul_def, mul_smul])
        (fun a n n' => by rw [map_add, smul_add])
        fun c a n => by
          show a • h (c • n) = algebraMap k A c • a • h n
          rw [hk, smul_smul, smul_smul, Algebra.commutes])
      fun a b n => by
        show (a * f b) • h n = a • h (g b n)
        rw [hb, mul_smul]
        rfl
  { toFun := l
    map_add' := map_add l
    map_smul' := fun r p => by
      show (l : Induced f g → V) (r • p) = r • (l : Induced f g → V) p
      have hadd : ∀ x y : Induced f g, (l : Induced f g → V) (x + y) = l x + l y := map_add l
      refine Induced.induction (motive := fun p : Induced f g =>
        (l : Induced f g → V) (r • p) = r • (l : Induced f g → V) p) p ?_ (fun a n => ?_)
        fun s t hs ht => ?_
      · rw [smul_zero]
        show l 0 = r • l 0
        rw [map_zero, smul_zero]
      · exact mul_smul r a (h n)
      · rw [smul_add, hadd, hadd, hs, ht, smul_add] }

@[simp] lemma lift_tmul (h : N →+ V) (hb : ∀ b n, h (g b n) = φ (f b) • h n) (a : A) (n : N) :
    lift φ h hb (tmul f g a n) = φ a • h n :=
  rfl

variable {W : Type*} [AddCommGroup W]

/-- The additive map of a biadditive map that is balanced over `B`. -/
def liftAdd (h : A →+ N →+ W) (hb : ∀ a b n, h (a * f b) n = h a (g b n)) : Induced f g →+ W :=
  letI : Module A (A →+ W) :=
    { smul := fun r φ => φ.comp (AddMonoidHom.mulRight r)
      one_smul := fun φ => AddMonoidHom.ext fun c => congrArg φ (mul_one c)
      mul_smul := fun r s φ => AddMonoidHom.ext fun c => congrArg φ (mul_assoc c r s).symm
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      add_smul := fun r s φ => AddMonoidHom.ext fun c =>
        (congrArg φ (mul_add c r s)).trans (map_add φ _ _)
      zero_smul := fun φ => AddMonoidHom.ext fun c =>
        (congrArg φ (mul_zero c)).trans (map_zero φ) }
  ((lift (f := f) (g := g) (RingHom.id A) h.flip fun b n => AddMonoidHom.ext fun c =>
      (hb c b n).symm).toAddMonoidHom).flip 1

/-- The value on a pure tensor. -/
@[simp] lemma liftAdd_tmul (h : A →+ N →+ W) (hb : ∀ a b n, h (a * f b) n = h a (g b n)) (a : A)
    (n : N) : liftAdd h hb (tmul f g a n) = h a n :=
  congrArg (fun c => h c n) (one_mul a)

end Induced

end Canon.BalancedTensor

end
