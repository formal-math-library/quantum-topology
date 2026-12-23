import Canon.Other.Proofs.Algebra.MoritaBicategory.Context

/-!
# Morita contexts from surjective pairings

Two bimodules with associative pairings into the two algebras form a Morita context as soon as both
pairings take the value `1`; that they are then bijective is Morita's theorem.
-/

universe u

namespace Canon.Alg2

open CategoryTheory Bicategory
open scoped TensorProduct

variable {k : Type u} [CommRing k] {A B : Alg2 k}

/-- Associative pairings of two bimodules into the two algebras, both with `1` among their
values. -/
structure SurjectivePairing (M : A ⟶ B) (N : B ⟶ A) where
  /-- The pairing into the source algebra. -/
  fst : space N →ₗ[k] space M →ₗ[k] A
  /-- The pairing into the target algebra. -/
  snd : space M →ₗ[k] space N →ₗ[k] B
  fst_lact : ∀ a n m, fst (lact N a n) m = a * fst n m
  fst_ract : ∀ n m a, fst n (ract M m a) = fst n m * a
  fst_balance : ∀ n b m, fst (ract N n b) m = fst n (lact M b m)
  snd_lact : ∀ b m n, snd (lact M b m) n = b * snd m n
  snd_ract : ∀ m n b, snd m (ract N n b) = snd m n * b
  snd_balance : ∀ m a n, snd (ract M m a) n = snd m (lact N a n)
  assoc : ∀ m n m', lact M (snd m n) m' = ract M m (fst n m')
  assoc' : ∀ n m n', lact N (fst n m) n' = ract N n (snd m n')
  exists_fst_eq_one : ∃ z, TensorProduct.lift fst z = 1
  exists_snd_eq_one : ∃ z, TensorProduct.lift snd z = 1

namespace SurjectivePairing

variable {M : A ⟶ B} {N : B ⟶ A} (p : SurjectivePairing M N)

/-- The pairing into the source algebra on the composite. -/
noncomputable def fstMap : space (M ≫ N) →ₗ[k] A :=
  cdesc (f := M) (g := N) p.fst p.fst_balance

lemma fstMap_cmk (n : space N) (m : space M) : p.fstMap (cmk M N n m) = p.fst n m :=
  cdesc_cmk _ _ _ _ _ _

/-- An element of the algebra times the representative of `1`. -/
noncomputable def fstInv : A →ₗ[k] space (M ≫ N) :=
  ((TensorProduct.lift.equiv (RingHom.id k) (space N) (space M) (space (M ≫ N))).toLinearMap.comp
    ((LinearMap.llcomp k (space N) (space N) (space M →ₗ[k] space (M ≫ N)) (cmk M N)).comp
      (lact N))).flip p.exists_fst_eq_one.choose

lemma fstInv_apply (a : A) :
    p.fstInv a = TensorProduct.lift ((cmk M N).comp (lact N a)) p.exists_fst_eq_one.choose :=
  rfl

lemma fstMap_fstInv (a : A) : p.fstMap (p.fstInv a) = a := by
  have h : ∀ z, p.fstMap (TensorProduct.lift ((cmk M N).comp (lact N a)) z) =
      a * TensorProduct.lift p.fst z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul n m => simp [fstMap_cmk, p.fst_lact]
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  rw [fstInv_apply, h, p.exists_fst_eq_one.choose_spec, mul_one]

lemma fstInv_fstMap (x : space (M ≫ N)) : p.fstInv (p.fstMap x) = x := by
  have h : ∀ n m z, TensorProduct.lift ((cmk M N).comp (lact N (p.fst n m))) z =
      cmk M N n (ract M m (TensorProduct.lift p.fst z)) := fun n m z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul n' m' =>
      simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, p.assoc', cmk_ract, p.assoc]
    | add x y hx hy => simp only [map_add, hx, hy]
  induction x using cmk_induction with
  | zero => simp
  | tmul n m => rw [fstMap_cmk, fstInv_apply, h, p.exists_fst_eq_one.choose_spec, ract_one]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The pairing into the target algebra on the composite. -/
noncomputable def sndMap : space (N ≫ M) →ₗ[k] B :=
  cdesc (f := N) (g := M) p.snd p.snd_balance

lemma sndMap_cmk (m : space M) (n : space N) : p.sndMap (cmk N M m n) = p.snd m n :=
  cdesc_cmk _ _ _ _ _ _

/-- An element of the target algebra times the representative of `1`. -/
noncomputable def sndInv : B →ₗ[k] space (N ≫ M) :=
  ((TensorProduct.lift.equiv (RingHom.id k) (space M) (space N) (space (N ≫ M))).toLinearMap.comp
    ((LinearMap.llcomp k (space M) (space M) (space N →ₗ[k] space (N ≫ M)) (cmk N M)).comp
      (lact M))).flip p.exists_snd_eq_one.choose

lemma sndInv_apply (b : B) :
    p.sndInv b = TensorProduct.lift ((cmk N M).comp (lact M b)) p.exists_snd_eq_one.choose :=
  rfl

lemma sndMap_sndInv (b : B) : p.sndMap (p.sndInv b) = b := by
  have h : ∀ z, p.sndMap (TensorProduct.lift ((cmk N M).comp (lact M b)) z) =
      b * TensorProduct.lift p.snd z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp [sndMap_cmk, p.snd_lact]
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  rw [sndInv_apply, h, p.exists_snd_eq_one.choose_spec, mul_one]

lemma sndInv_sndMap (x : space (N ≫ M)) : p.sndInv (p.sndMap x) = x := by
  have h : ∀ m n z, TensorProduct.lift ((cmk N M).comp (lact M (p.snd m n))) z =
      cmk N M m (ract N n (TensorProduct.lift p.snd z)) := fun m n z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m' n' =>
      simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, p.assoc, cmk_ract, p.assoc']
    | add x y hx hy => simp only [map_add, hx, hy]
  induction x using cmk_induction with
  | zero => simp
  | tmul m n => rw [sndMap_cmk, sndInv_apply, h, p.exists_snd_eq_one.choose_spec, ract_one]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The pairing into the source algebra, as an isomorphism of bimodules. -/
noncomputable def fstIso : M ≫ N ≅ 𝟙 A :=
  isoMk (N := 𝟙 A)
    (LinearEquiv.ofLinearMap p.fstMap p.fstInv (LinearMap.ext p.fstMap_fstInv)
      (LinearMap.ext p.fstInv_fstMap))
    (comm_lact_of_cmk _ _ _ fun a n m =>
      (p.fstMap_cmk _ _).trans ((p.fst_lact a n m).trans (Eq.trans
        (congrArg (a * ·) (p.fstMap_cmk n m).symm) (lact_id a _).symm)))
    (comm_ract_of_cmk _ _ _ fun n m a =>
      (p.fstMap_cmk _ _).trans ((p.fst_ract n m a).trans (Eq.trans
        (congrArg (· * a) (p.fstMap_cmk n m).symm) (ract_id _ a).symm)))

/-- The pairing into the target algebra, as an isomorphism of bimodules. -/
noncomputable def sndIso : N ≫ M ≅ 𝟙 B :=
  isoMk (N := 𝟙 B)
    (LinearEquiv.ofLinearMap p.sndMap p.sndInv (LinearMap.ext p.sndMap_sndInv)
      (LinearMap.ext p.sndInv_sndMap))
    (comm_lact_of_cmk _ _ _ fun b m n =>
      (p.sndMap_cmk _ _).trans ((p.snd_lact b m n).trans (Eq.trans
        (congrArg (b * ·) (p.sndMap_cmk m n).symm) (lact_id b _).symm)))
    (comm_ract_of_cmk _ _ _ fun m n b =>
      (p.sndMap_cmk _ _).trans ((p.snd_ract m n b).trans (Eq.trans
        (congrArg (· * b) (p.sndMap_cmk m n).symm) (ract_id _ b).symm)))

lemma app_fstIso (n : space N) (m : space M) : app p.fstIso.hom (cmk M N n m) = p.fst n m :=
  p.fstMap_cmk n m

lemma app_sndIso (m : space M) (n : space N) : app p.sndIso.hom (cmk N M m n) = p.snd m n :=
  p.sndMap_cmk m n

/-- The Morita context of two associative pairings with `1` among their values. -/
noncomputable def context : A ≌ B :=
  mkContext M N p.fstIso.symm p.sndIso fun m n m' =>
    (congrArg (fun b => lact M b m') (p.app_sndIso m n)).trans
      ((p.assoc m n m').trans (congrArg (ract M m) (p.app_fstIso n m').symm))

lemma unitPairing_context (n : space N) (m : space M) :
    unitPairing p.context n m = p.fst n m :=
  p.app_fstIso n m

lemma counitPairing_context (m : space M) (n : space N) :
    counitPairing p.context m n = p.snd m n :=
  p.app_sndIso m n

end SurjectivePairing

end Canon.Alg2
