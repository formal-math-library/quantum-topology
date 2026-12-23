import Canon.Lemmas.Stratified.IdempotentIdeal
import Canon.Lemmas.Stratified.Standardization
import Mathlib.Algebra.Module.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# A five-dimensional algebra with a duality that fixes its strata

The algebra `BlockFive k` of the matrices `[[a, 0, 0], [b, a, c], [d, 0, e]]` is the algebra of
endomorphisms of `R ⊕ k` over `R = k[x] / (x²)`, in the basis `1`, `x`, `u`. It has the
idempotents `u` (`e = 1`) and `g` (`a = 1`), and exchanging the entries `c` and `d` is an
anti-automorphism that fixes both. The chain `u`, `g` is a standard stratification: the ideal of
`u` is the set `a = 0`, the sum of two copies of the column `A u`, and the quotient by it is `k`.
-/

universe u

open StandardStratification

/-- The matrix `[[a, 0, 0], [b, a, c], [d, 0, e]]`. -/
@[ext]
structure BlockFive (k : Type*) where
  /-- The entries `(1, 1)` and `(2, 2)`. -/
  a : k
  /-- The entry `(2, 1)`. -/
  b : k
  /-- The entry `(2, 3)`. -/
  c : k
  /-- The entry `(3, 1)`. -/
  d : k
  /-- The entry `(3, 3)`. -/
  e : k

namespace BlockFive

section Algebra

variable {k : Type*} [CommRing k]

instance : Zero (BlockFive k) := ⟨⟨0, 0, 0, 0, 0⟩⟩

instance : One (BlockFive k) := ⟨⟨1, 0, 0, 0, 1⟩⟩

instance : Add (BlockFive k) :=
  ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e⟩⟩

instance : Neg (BlockFive k) := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d, -x.e⟩⟩

instance : Mul (BlockFive k) :=
  ⟨fun x y => ⟨x.a * y.a, x.b * y.a + x.a * y.b + x.c * y.d, x.a * y.c + x.c * y.e,
    x.d * y.a + x.e * y.d, x.e * y.e⟩⟩

instance : SMul k (BlockFive k) :=
  ⟨fun t x => ⟨t * x.a, t * x.b, t * x.c, t * x.d, t * x.e⟩⟩

@[simp] theorem zero_a : (0 : BlockFive k).a = 0 := rfl
@[simp] theorem zero_b : (0 : BlockFive k).b = 0 := rfl
@[simp] theorem zero_c : (0 : BlockFive k).c = 0 := rfl
@[simp] theorem zero_d : (0 : BlockFive k).d = 0 := rfl
@[simp] theorem zero_e : (0 : BlockFive k).e = 0 := rfl
@[simp] theorem one_a : (1 : BlockFive k).a = 1 := rfl
@[simp] theorem one_b : (1 : BlockFive k).b = 0 := rfl
@[simp] theorem one_c : (1 : BlockFive k).c = 0 := rfl
@[simp] theorem one_d : (1 : BlockFive k).d = 0 := rfl
@[simp] theorem one_e : (1 : BlockFive k).e = 1 := rfl
@[simp] theorem add_a (x y : BlockFive k) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : BlockFive k) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : BlockFive k) : (x + y).c = x.c + y.c := rfl
@[simp] theorem add_d (x y : BlockFive k) : (x + y).d = x.d + y.d := rfl
@[simp] theorem add_e (x y : BlockFive k) : (x + y).e = x.e + y.e := rfl
@[simp] theorem neg_a (x : BlockFive k) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : BlockFive k) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : BlockFive k) : (-x).c = -x.c := rfl
@[simp] theorem neg_d (x : BlockFive k) : (-x).d = -x.d := rfl
@[simp] theorem neg_e (x : BlockFive k) : (-x).e = -x.e := rfl
@[simp] theorem mul_a (x y : BlockFive k) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_b (x y : BlockFive k) :
    (x * y).b = x.b * y.a + x.a * y.b + x.c * y.d := rfl
@[simp] theorem mul_c (x y : BlockFive k) : (x * y).c = x.a * y.c + x.c * y.e := rfl
@[simp] theorem mul_d (x y : BlockFive k) : (x * y).d = x.d * y.a + x.e * y.d := rfl
@[simp] theorem mul_e (x y : BlockFive k) : (x * y).e = x.e * y.e := rfl
@[simp] theorem smul_a (t : k) (x : BlockFive k) : (t • x).a = t * x.a := rfl
@[simp] theorem smul_b (t : k) (x : BlockFive k) : (t • x).b = t * x.b := rfl
@[simp] theorem smul_c (t : k) (x : BlockFive k) : (t • x).c = t * x.c := rfl
@[simp] theorem smul_d (t : k) (x : BlockFive k) : (t • x).d = t * x.d := rfl
@[simp] theorem smul_e (t : k) (x : BlockFive k) : (t • x).e = t * x.e := rfl

instance : Ring (BlockFive k) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  neg_add_cancel x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Algebra k (BlockFive k) where
  algebraMap :=
    { toFun := fun t => ⟨t, 0, 0, 0, t⟩
      map_one' := rfl
      map_mul' := fun s t => by ext <;> simp
      map_zero' := rfl
      map_add' := fun s t => by ext <;> simp }
  commutes' t x := by ext <;> simp <;> ring
  smul_def' t x := by ext <;> simp

variable (k)

/-- The idempotent `u`, with `e = 1`. -/
def idU : BlockFive k := ⟨0, 0, 0, 0, 1⟩

/-- The idempotent `g`, with `a = 1`. -/
def idG : BlockFive k := ⟨1, 0, 0, 0, 0⟩

/-- The element with `c = 1`. -/
def upC : BlockFive k := ⟨0, 0, 1, 0, 0⟩

/-- The element with `d = 1`. -/
def downD : BlockFive k := ⟨0, 0, 0, 1, 0⟩

theorem isIdempotentElem_idU : IsIdempotentElem (idU k) := by
  ext <;> simp [idU]

theorem isIdempotentElem_idG : IsIdempotentElem (idG k) := by
  ext <;> simp [idG]

theorem idG_add_idU : idG k + idU k = 1 := by
  ext <;> simp [idG, idU]

/-- The ring homomorphism that reads `a`. -/
def aHom : BlockFive k →ₐ[k] k where
  toFun x := x.a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The anti-automorphism that exchanges the entries `c` and `d`. -/
def swap : BlockFive k ≃ₐ[k] (BlockFive k)ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨x.a, x.b, x.d, x.c, x.e⟩
  invFun y := ⟨y.unop.a, y.unop.b, y.unop.d, y.unop.c, y.unop.e⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply MulOpposite.unop_injective
    ext <;> simp <;> ring
  map_add' x y := rfl
  commutes' t := rfl

@[simp] theorem swap_apply (x : BlockFive k) :
    (swap k x).unop = ⟨x.a, x.b, x.d, x.c, x.e⟩ := rfl

/-- The left ideal `A u`: the matrices with `a = b = d = 0`. -/
def colU : Ideal (BlockFive k) where
  carrier := {x | x.a = 0 ∧ x.b = 0 ∧ x.d = 0}
  add_mem' {x y} hx hy := ⟨by rw [add_a, hx.1, hy.1, add_zero],
    by rw [add_b, hx.2.1, hy.2.1, add_zero], by rw [add_d, hx.2.2, hy.2.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' x y hy := ⟨by simp [hy.1], by simp [hy.1, hy.2.1, hy.2.2],
    by simp [hy.1, hy.2.2]⟩

/-- The left ideal of the matrices with `a = 0`. -/
def kerA : Ideal (BlockFive k) where
  carrier := {x | x.a = 0}
  add_mem' {x y} hx hy := by
    show (x + y).a = 0
    rw [add_a, show x.a = 0 from hx, show y.a = 0 from hy, add_zero]
  zero_mem' := rfl
  smul_mem' x y hy := by
    show (x * y).a = 0
    rw [mul_a, show y.a = 0 from hy, mul_zero]

/-- The ideal `a = 0` is the sum of two copies of `A u`, by the pairs `(c, e)` and `(b, d)`. -/
def kerAEquiv : kerA k ≃ₗ[BlockFive k] colU k × colU k where
  toFun x := (⟨⟨0, 0, x.1.c, 0, x.1.e⟩, rfl, rfl, rfl⟩, ⟨⟨0, 0, x.1.b, 0, x.1.d⟩, rfl, rfl, rfl⟩)
  invFun p := ⟨⟨0, p.2.1.c, p.1.1.c, p.2.1.e, p.1.1.e⟩, rfl⟩
  left_inv x := by
    refine Subtype.ext (BlockFive.ext (show x.1.a = 0 from x.2).symm rfl rfl rfl rfl)
  right_inv p := Prod.ext
    (Subtype.ext (BlockFive.ext p.1.2.1.symm p.1.2.2.1.symm rfl p.1.2.2.2.symm rfl))
    (Subtype.ext (BlockFive.ext p.2.2.1.symm p.2.2.2.1.symm rfl p.2.2.2.2.symm rfl))
  map_add' x y := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext <;> simp
  map_smul' r x := by
    obtain ⟨x, hx⟩ := x
    replace hx : x.a = 0 := hx
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext <;> simp [hx]

/-- The left ideal `A u` is projective: `u` is a right unit of it. -/
theorem projective_colU : Module.Projective (BlockFive k) (colU k) :=
  Ideal.projective_of_mul_eq _ (idU k) ⟨rfl, rfl, rfl⟩ fun x hx => by
    ext <;> simp [idU, hx.1, hx.2.1, hx.2.2]

end Algebra

variable (k : Type u) [Field k]

/-- The ideal of `u` is the set `a = 0`. -/
theorem mem_chainIdeal_one_iff (x : BlockFive k) :
    x ∈ chainIdeal ![idU k, idG k] 1 ↔ x.a = 0 := by
  rw [chainIdeal, TwoSidedIdeal.mem_asIdeal]
  constructor
  · intro hx
    have hle : TwoSidedIdeal.span {a | ∃ j : Fin 2, (j : ℕ) < 1 ∧ ![idU k, idG k] j = a} ≤
        TwoSidedIdeal.ker (aHom k) := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 hj)
      exact (TwoSidedIdeal.mem_ker _).2 rfl
    exact (TwoSidedIdeal.mem_ker _).1 (hle hx)
  · intro hx
    have hu : idU k ∈ TwoSidedIdeal.span {a | ∃ j : Fin 2, (j : ℕ) < 1 ∧ ![idU k, idG k] j = a} :=
      TwoSidedIdeal.subset_span ⟨0, Nat.zero_lt_one, rfl⟩
    have h : x = x * idU k + (x.b • upC k * idU k * downD k + x.d • idU k * downD k) := by
      ext <;> simp [idU, upC, downD, hx]
    rw [h]
    exact add_mem (TwoSidedIdeal.mul_mem_left _ _ _ hu) (add_mem
      (TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hu))
      (TwoSidedIdeal.mul_mem_right _ _ _ (by
        rw [Algebra.smul_def]
        exact TwoSidedIdeal.mul_mem_left _ _ _ hu)))

/-- The ideal of `u` and `g` is the algebra. -/
theorem chainIdeal_two : chainIdeal ![idU k, idG k] 2 = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← idG_add_idU k]
  exact add_mem (TwoSidedIdeal.subset_span ⟨1, Nat.one_lt_two, rfl⟩)
    (TwoSidedIdeal.subset_span ⟨0, Nat.zero_lt_two, rfl⟩)

/-- The first layer of the chain `u`, `g` is projective over the quotient by the zero ideal. -/
theorem projective_layer_zero : Module.Projective (BlockFive k ⧸ chainIdeal ![idU k, idG k] 0)
    ((chainIdeal ![idU k, idG k] 1).map (Ideal.Quotient.mk (chainIdeal ![idU k, idG k] 0))) := by
  let q : BlockFive k ≃+* BlockFive k ⧸ chainIdeal ![idU k, idG k] 0 :=
    RingEquiv.ofBijective (Ideal.Quotient.mk _) ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
      rwa [Ideal.Quotient.eq_zero_iff_mem, chainIdeal_zero, Ideal.mem_bot] at hx,
      Ideal.Quotient.mk_surjective⟩
  have := RingHomInvPair.of_ringEquiv q
  have := RingHomInvPair.of_ringEquiv_symm q
  have : Module.Projective (BlockFive k) (colU k) := projective_colU k
  have : Module.Projective (BlockFive k) (kerA k) := .of_equiv (kerAEquiv k).symm
  let f : kerA k →ₛₗ[(q : BlockFive k →+* BlockFive k ⧸ chainIdeal ![idU k, idG k] 0)]
      (chainIdeal ![idU k, idG k] 1).map (Ideal.Quotient.mk (chainIdeal ![idU k, idG k] 0)) :=
    { toFun := fun x => ⟨q x.1, Ideal.mem_map_of_mem _ ((mem_chainIdeal_one_iff k _).2 x.2)⟩
      map_add' := fun x y => Subtype.ext (map_add q x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_mul q r x.1) }
  refine Module.Projective.of_equiv (LinearEquiv.ofBijective f ⟨fun x y h =>
    Subtype.ext (q.injective (congrArg Subtype.val h)), fun y => ?_⟩)
  obtain ⟨x, hx, hxy⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 y.2
  exact ⟨⟨x, (mem_chainIdeal_one_iff k x).1 hx⟩, Subtype.ext hxy⟩

/-- The standard stratification of the algebra by `u`, then `g`. -/
noncomputable def stratification : StandardStratification (BlockFive k) where
  length := 2
  idem := ![idU k, idG k]
  isIdempotentElem := by
    intro i
    fin_cases i
    · exact isIdempotentElem_idU k
    · exact isIdempotentElem_idG k
  chainIdeal_length := chainIdeal_two k
  projective := by
    intro i
    fin_cases i
    · exact projective_layer_zero k
    · refine Ideal.projective_map_mk_of_mul_sub_mem _ _ (idG k)
        (TwoSidedIdeal.subset_span ⟨1, Nat.lt_succ_self _, rfl⟩) fun x _ => ?_
      show x * idG k - x ∈ chainIdeal ![idU k, idG k] 1
      rw [mem_chainIdeal_one_iff]
      simp [idG, sub_eq_add_neg]

/-- The anti-automorphism `swap` fixes the idempotent of each stratum. -/
theorem swap_idem (i : Fin (stratification k).length) :
    swap k ((stratification k).idem i) = MulOpposite.op ((stratification k).idem i) := by
  fin_cases i <;> rfl

/-- The stratum of `u`. -/
def stratumU : Fin (stratification k).length := ⟨0, Nat.zero_lt_two⟩

/-- The stratum of `g`. -/
def stratumG : Fin (stratification k).length := ⟨1, Nat.one_lt_two⟩

/-- The idempotent `g` becomes `1` modulo the ideal of `u`. -/
theorem stratumIdem_stratumG : (stratification k).stratumIdem (stratumG k) = 1 := by
  show Ideal.Quotient.mk (chainIdeal ![idU k, idG k] 1) (idG k) = 1
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, mem_chainIdeal_one_iff]
  simp [idG, sub_eq_add_neg]

/-- A matrix acts on the bimodule `(A / J₁) ḡ = k` of the stratum of `g` through `a`. -/
theorem smul_standardBimodule_stratumG (x : BlockFive k)
    (l : (stratification k).standardBimodule (stratumG k)) : x • l = x.a • l := by
  obtain ⟨l, hl⟩ := l
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective l
  refine Subtype.ext ?_
  show Ideal.Quotient.mk (chainIdeal ![idU k, idG k] 1) (x * y) =
    Ideal.Quotient.mk (chainIdeal ![idU k, idG k] 1) (x.a • y)
  rw [Ideal.Quotient.eq, mem_chainIdeal_one_iff]
  simp [sub_eq_add_neg]

/-- The class of `1` in the bimodule of the stratum of `g`. -/
noncomputable def classOne : (stratification k).standardBimodule (stratumG k) :=
  ⟨1, (stratification k).mem_standardBimodule_of_stratumIdem_eq_one _ (stratumIdem_stratumG k) _⟩

/-- The bimodule of the stratum of `g` is spanned by the class of `1`. -/
theorem exists_smul_classOne (l : (stratification k).standardBimodule (stratumG k)) :
    ∃ t : k, t • classOne k = l := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective l.1
  refine ⟨y.a, Subtype.ext ?_⟩
  rw [← hy]
  show Ideal.Quotient.mk (chainIdeal ![idU k, idG k] 1) (y.a • 1) = _
  refine Ideal.Quotient.eq.2 ((mem_chainIdeal_one_iff k _).2 ?_)
  simp [sub_eq_add_neg]

/-- The class of `1` is not zero. -/
theorem classOne_ne_zero : classOne k ≠ 0 := fun h => by
  have h' : Ideal.Quotient.mk (chainIdeal ![idU k, idG k] 1) 1 = 0 := congrArg Subtype.val h
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_chainIdeal_one_iff] at h'
  exact one_ne_zero h'

/-- The map from the dual of the simple module of the stratum of `g` to the module that sends
a functional to its value at the class of `1` times that class. -/
noncomputable def twistedDualStratumGHom :
    Module.TwistedDual (swap k) ((stratification k).standardBimodule (stratumG k)) →ₗ[BlockFive k]
      (stratification k).standardBimodule (stratumG k) where
  toFun f := (show Module.Dual k _ from f) (classOne k) • classOne k
  map_add' f g := add_smul ((show Module.Dual k _ from f) (classOne k))
    ((show Module.Dual k _ from g) (classOne k)) (classOne k)
  map_smul' x f := by
    show (show Module.Dual k _ from f) ((swap k x).unop • classOne k) • classOne k =
      x • ((show Module.Dual k _ from f) (classOne k) • classOne k)
    rw [smul_standardBimodule_stratumG, smul_standardBimodule_stratumG k x, map_smul,
      smul_eq_mul, swap_apply]
    exact mul_smul x.a ((show Module.Dual k _ from f) (classOne k)) (classOne k)

/-- The simple module of the stratum of `g` is isomorphic to its dual. -/
noncomputable def twistedDualStratumGEquiv :
    Module.TwistedDual (swap k) ((stratification k).standardBimodule (stratumG k)) ≃ₗ[BlockFive k]
      (stratification k).standardBimodule (stratumG k) :=
  LinearEquiv.ofBijective (twistedDualStratumGHom k)
    ⟨(injective_iff_map_eq_zero _).2 fun f hf => by
      refine LinearMap.ext fun l => ?_
      obtain ⟨t, rfl⟩ := exists_smul_classOne k l
      have h : (show Module.Dual k _ from f) (classOne k) = 0 :=
        (smul_eq_zero.1 hf).resolve_right (classOne_ne_zero k)
      show (show Module.Dual k _ from f) (t • classOne k) = 0
      rw [map_smul, h, smul_zero],
    fun l => by
      obtain ⟨t, rfl⟩ := exists_smul_classOne k l
      obtain ⟨f, hf⟩ : ∃ f : Module.Dual k _, f (classOne k) ≠ 0 :=
        not_forall.1 fun h => classOne_ne_zero k ((Module.forall_dual_apply_eq_zero_iff k _).1 h)
      refine ⟨(show Module.TwistedDual (swap k) _ from (t / f (classOne k)) • f), ?_⟩
      show ((t / f (classOne k)) • f) (classOne k) • classOne k = t • classOne k
      rw [LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hf]⟩

/-- A nonzero module on which every matrix acts through `a` is not projective: its lift to a
free module would have `a = 0` in every coordinate. -/
theorem not_projective_of_smul_eq_a {M : Type*} [AddCommGroup M] [Module k M]
    [Module (BlockFive k) M] [Nontrivial M]
    (hM : ∀ (x : BlockFive k) (m : M), x • m = x.a • m) :
    ¬ Module.Projective (BlockFive k) M := by
  intro hP
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := BlockFive k) (P := M)).1 hP
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hd : downD k • s m = 0 := by
    rw [← map_smul, hM, show (downD k).a = 0 from rfl, zero_smul, map_zero]
  apply hm
  have h := LinearMap.congr_fun hs m
  rw [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.linearCombination_apply] at h
  rw [← h]
  refine Finset.sum_eq_zero fun q _ => ?_
  show s m q • id q = 0
  rw [hM]
  have hq := congrArg (fun y : M →₀ BlockFive k => (y q).d) hd
  simp [downD] at hq
  rw [hq, zero_smul]

/-- The algebra is its quotient by the zero ideal of the chain. -/
noncomputable def quotientZero :
    BlockFive k ⧸ (stratification k).ideal (stratumU k) →+* BlockFive k :=
  Ideal.Quotient.lift _ (RingHom.id _) fun a ha => by
    rwa [show (stratification k).ideal (stratumU k) = ⊥ from chainIdeal_zero _,
      Ideal.mem_bot] at ha

@[simp]
theorem quotientZero_mk (x : BlockFive k) : quotientZero k (Ideal.Quotient.mk _ x) = x :=
  Ideal.Quotient.lift_mk _ _ _

/-- A member of the bimodule `(A / J₀) ū` has `a = b = d = 0`. -/
theorem quotientZero_mem_colU (n : (stratification k).standardBimodule (stratumU k)) :
    quotientZero k n.1 ∈ colU k := by
  have h : quotientZero k n.1 * idU k = quotientZero k n.1 := by
    conv_rhs => rw [← show n.1 * (stratification k).stratumIdem (stratumU k) = n.1 from n.2]
    rw [map_mul]
    exact congrArg _ (quotientZero_mk k (idU k)).symm
  rw [← h]
  exact Ideal.mul_mem_left _ _ ⟨rfl, rfl, rfl⟩

/-- An element of the algebra in the bimodule of the stratum of `u`, when right multiplication
by `u` fixes it. -/
noncomputable def inBimoduleU (x : BlockFive k) (hx : x * idU k = x) :
    (stratification k).standardBimodule (stratumU k) :=
  ⟨Ideal.Quotient.mk _ x, (map_mul _ _ _).symm.trans (congrArg _ hx)⟩

/-- The class of `t u` lies in the algebra `ū (A / J₀) ū` of the stratum of `u`. -/
theorem mk_smul_idU_mem_corner (t : k) :
    Ideal.Quotient.mk ((stratification k).ideal (stratumU k)) (t • idU k) ∈
      Subsemigroup.corner ((stratification k).stratumIdem (stratumU k)) := by
  rw [Subsemigroup.mem_corner_iff ((stratification k).isIdempotentElem_stratumIdem _)]
  have h₁ : idU k * t • idU k = t • idU k := by ext <;> simp [idU]
  have h₂ : t • idU k * idU k = t • idU k := by ext <;> simp [idU]
  exact ⟨(map_mul _ _ _).symm.trans (congrArg _ h₁), (map_mul _ _ _).symm.trans (congrArg _ h₂)⟩

/-- The entry `c`, or `e` for `lower`, of a member of the bimodule of the stratum of `u`, as a
member of the algebra `k` of the stratum. -/
noncomputable def entryU (lower : Bool) :
    (stratification k).standardBimodule (stratumU k) →+
      (stratification k).StratumRing (stratumU k) where
  toFun n := ⟨Ideal.Quotient.mk _
    ((cond lower (quotientZero k n.1).e (quotientZero k n.1).c) • idU k),
    mk_smul_idU_mem_corner k _⟩
  map_zero' := Subtype.ext <| by
    show Ideal.Quotient.mk _ _ = (0 : BlockFive k ⧸ _)
    cases lower <;> simp
  map_add' m n := Subtype.ext <| by
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ + Ideal.Quotient.mk _ _
    cases lower <;> simp [add_smul]

/-- The entry of `n r` is that of `n` times `r`, for `r` in the algebra of the stratum. -/
theorem entryU_op_smul (lower : Bool) (r : (stratification k).StratumRing (stratumU k))
    (n : (stratification k).standardBimodule (stratumU k)) :
    entryU k lower (MulOpposite.op r • n) = entryU k lower n * r := by
  refine Subtype.ext ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective r.1
  have hr : quotientZero k (n.1 * r.1) = quotientZero k n.1 * y := by
    rw [map_mul, ← hy, quotientZero_mk]
  have hu : y * idU k = y := by
    have := ((Subsemigroup.mem_corner_iff
      ((stratification k).isIdempotentElem_stratumIdem (stratumU k))).1 r.2).2
    rw [← hy] at this
    have := congrArg (quotientZero k) ((map_mul _ _ _).trans this)
    rwa [quotientZero_mk, quotientZero_mk] at this
  have hu' : idU k * y = y := by
    have := ((Subsemigroup.mem_corner_iff
      ((stratification k).isIdempotentElem_stratumIdem (stratumU k))).1 r.2).1
    rw [← hy] at this
    have := congrArg (quotientZero k) ((map_mul _ _ _).trans this)
    rwa [quotientZero_mk, quotientZero_mk] at this
  obtain ⟨ha, -, -⟩ := quotientZero_mem_colU k n
  have hc : y.c = 0 := by simpa [idU] using (congrArg BlockFive.c hu').symm
  have ya : y.a = 0 := by simpa [idU] using (congrArg BlockFive.a hu).symm
  have yd : y.d = 0 := by simpa [idU] using (congrArg BlockFive.d hu).symm
  show Ideal.Quotient.mk _ ((cond lower (quotientZero k (n.1 * r.1)).e
      (quotientZero k (n.1 * r.1)).c) • idU k) =
    Ideal.Quotient.mk _ ((cond lower (quotientZero k n.1).e (quotientZero k n.1).c) • idU k) * r.1
  rw [hr, ← hy, ← map_mul]
  refine congrArg _ ?_
  cases lower <;> ext <;> simp [idU, ha, hc, ya, yd]

/-- On a standardization of the stratum of `u`, a vector fixed by `u` and killed by the element
with `c = 1` is zero. -/
theorem eq_zero_of_standardizationModule_stratumU
    (Q : ModuleCat.{u} ((stratification k).StratumRing (stratumU k)))
    (w : (stratification k).standardizationModule ⟨stratumU k, Q⟩)
    (hu : idU k • w = w) (hc : upC k • w = 0) : w = 0 := by
  let π (lower : Bool) : Bimodule.balancedTensor (BlockFive k)
      ((stratification k).StratumRing (stratumU k))
      ((stratification k).standardBimodule (stratumU k)) Q →+ Q :=
    Bimodule.balancedTensor.liftAddHom ((smulAddHom _ Q).comp (entryU k lower))
      fun r n q => by
        show entryU k lower (MulOpposite.op r • n) • q = entryU k lower n • r • q
        rw [entryU_op_smul, mul_smul]
  let u₀ := inBimoduleU k (idU k) (isIdempotentElem_idU k)
  have hmove : ∀ (x : BlockFive k) (n : (stratification k).standardBimodule (stratumU k)),
      quotientZero k (x • n).1 = x * quotientZero k n.1 := fun x n => by
    show quotientZero k (x • n.1) = _
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective n.1
    rw [← hy, quotientZero_mk]
    exact quotientZero_mk k (x * y)
  have key : ∀ v : Bimodule.balancedTensor (BlockFive k)
      ((stratification k).StratumRing (stratumU k))
      ((stratification k).standardBimodule (stratumU k)) Q,
      π false (upC k • v) = π true v ∧
        idU k • v = Bimodule.balancedTensor.tmul _ _ u₀ (π true v) := by
    intro v
    induction v using Bimodule.balancedTensor.induction_on with
    | zero => simp [Bimodule.balancedTensor.tmul_zero]
    | tmul n q =>
      simp only [π, Bimodule.balancedTensor.smul_tmul, Bimodule.balancedTensor.liftAddHom_tmul,
        AddMonoidHom.comp_apply, smulAddHom_apply]
      constructor
      · refine congrArg (· • q) (Subtype.ext ?_)
        show Ideal.Quotient.mk _ ((quotientZero k (upC k • n).1).c • idU k) =
          Ideal.Quotient.mk _ ((quotientZero k n.1).e • idU k)
        rw [hmove]
        simp [upC]
      · refine Eq.trans ?_ (Bimodule.balancedTensor.op_smul_tmul (entryU k true n) u₀ q)
        refine congrArg (Bimodule.balancedTensor.tmul _ _ · q) (Subtype.ext ?_)
        obtain ⟨ha, hb, hd⟩ := quotientZero_mem_colU k n
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective n.1
        rw [← hy, quotientZero_mk] at ha hb hd
        show idU k • n.1 =
          Ideal.Quotient.mk _ (idU k) * Ideal.Quotient.mk _ ((quotientZero k n.1).e • idU k)
        rw [← hy, quotientZero_mk, ← map_mul]
        refine congrArg (Ideal.Quotient.mk _) ?_
        show idU k * y = _
        ext <;> simp [idU, ha, hb, hd]
    | add x y hx hy =>
      exact ⟨by rw [smul_add, map_add, map_add, hx.1, hy.1],
        by rw [smul_add, map_add, Bimodule.balancedTensor.tmul_add, hx.2, hy.2]⟩
  obtain ⟨h₁, h₂⟩ := key w
  have h₀ : π true w = 0 := h₁.symm.trans ((congrArg (π false) hc).trans (map_zero _))
  exact hu.symm.trans (h₂.trans ((congrArg _ h₀).trans (Bimodule.balancedTensor.tmul_zero _)))

/-- On a standardization of the stratum of `g`, a vector fixed by `u` is zero. -/
theorem eq_zero_of_standardizationModule_stratumG
    (Q : ModuleCat.{u} ((stratification k).StratumRing (stratumG k)))
    (w : (stratification k).standardizationModule ⟨stratumG k, Q⟩) (hu : idU k • w = w) :
    w = 0 := by
  have h0 : (stratification k).toStratumRing (stratumG k) (stratumIdem_stratumG k) (idU k) = 0 :=
    Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 ((mem_chainIdeal_one_iff k _).2 rfl))
  let φ := (stratification k).standardizationAddEquiv (stratumG k) (stratumIdem_stratumG k) Q
  have h1 : φ (idU k • w) = (stratification k).toStratumRing (stratumG k)
      (stratumIdem_stratumG k) (idU k) • φ w :=
    (stratification k).standardizationAddEquiv_smul (stratumG k) (stratumIdem_stratumG k) Q _ w
  rw [hu, h0] at h1
  exact φ.map_eq_zero_iff.1 (h1.trans (zero_smul ((stratification k).StratumRing (stratumG k)) (φ w)))

/-- In a module with a filtration by standardizations, a vector fixed by `u` and killed by the
element with `c = 1` is zero: this holds on each standardization and passes to extensions. -/
theorem eq_zero_of_hasFiltration_standardizationModule {V : Type*} [AddCommGroup V]
    [Module (BlockFive k) V]
    (h : Tilting.HasFiltration (BlockFive k)
      (fun x => (stratification k).standardizationModule x) V)
    {v : V} (hu : idU k • v = v) (hc : upC k • v = 0) : v = 0 := by
  rw [Tilting.hasFiltration_iff_reflTransGen] at h
  suffices H : ∀ N : Submodule (BlockFive k) V, Relation.ReflTransGen
      (Tilting.IsFiltrationStep fun x => (stratification k).standardizationModule x) ⊥ N →
      ∀ v ∈ N, idU k • v = v → upC k • v = 0 → v = 0 from H ⊤ h v trivial hu hc
  intro N hN
  induction hN with
  | refl => exact fun v hv _ _ => (Submodule.mem_bot _).1 hv
  | @tail M M' _ hstep ih =>
    intro v hv hu hc
    obtain ⟨-, ⟨⟨i, hi⟩, Q⟩, ⟨φ⟩⟩ := hstep
    let w : M' ⧸ M.submoduleOf M' := Submodule.Quotient.mk ⟨v, hv⟩
    have hwu : idU k • φ w = φ w := by
      rw [← map_smul, ← Submodule.Quotient.mk_smul]
      exact congrArg (fun z : M' => φ (Submodule.Quotient.mk z)) (Subtype.ext hu)
    have hwc : upC k • φ w = 0 := by
      rw [← map_smul, ← Submodule.Quotient.mk_smul]
      exact (congrArg (fun z : M' => φ (Submodule.Quotient.mk z)) (Subtype.ext hc)).trans
        (map_zero φ)
    have hw : φ w = 0 := by
      match i, hi, Q, φ, hwu, hwc with
      | 0, _, Q, φ, hwu, hwc =>
        exact eq_zero_of_standardizationModule_stratumU k Q (φ w) hwu hwc
      | 1, _, Q, φ, hwu, _ => exact eq_zero_of_standardizationModule_stratumG k Q (φ w) hwu
    have hw' : w = 0 := φ.map_eq_zero_iff.1 hw
    exact ih v ((Submodule.Quotient.mk_eq_zero (M.submoduleOf M')).1 hw') hu hc

/-- The dual of the standard module of the stratum of `u` has no filtration by
standardizations: the functional that reads `e` is fixed by `u` and killed by `c`. -/
theorem not_hasFiltration_standardizationModule_twistedDual_stratumU :
    ¬ Tilting.HasFiltration (BlockFive k) (fun x => (stratification k).standardizationModule x)
      (Module.TwistedDual (swap k) ((stratification k).standardBimodule (stratumU k))) := by
  intro h
  let f : Module.Dual k ((stratification k).standardBimodule (stratumU k)) :=
    { toFun := fun n => (quotientZero k n.1).e
      map_add' := fun m n => by
        show (quotientZero k (m.1 + n.1)).e = _
        rw [map_add, add_e]
      map_smul' := fun t n => by
        show (quotientZero k (t • n.1)).e = t * (quotientZero k n.1).e
        obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective n.1
        rw [← hy, quotientZero_mk]
        exact congrArg BlockFive.e (quotientZero_mk k (t • y)) }
  have he : ∀ (x : BlockFive k) (n : (stratification k).standardBimodule (stratumU k)),
      f ((swap k x).unop • n) = x.e * f n := fun x n => by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective n.1
    show (quotientZero k ((swap k x).unop • n.1)).e = x.e * (quotientZero k n.1).e
    rw [← hy, quotientZero_mk]
    exact congrArg BlockFive.e (quotientZero_mk k ((swap k x).unop * y))
  have h0 : (show Module.TwistedDual (swap k) _ from f) = 0 := by
    refine eq_zero_of_hasFiltration_standardizationModule k h ?_ ?_
    · refine LinearMap.ext fun n => (he (idU k) n).trans ?_
      exact one_mul (f n)
    · refine LinearMap.ext fun n => (he (upC k) n).trans ?_
      exact zero_mul (f n)
  have h1 := congrArg (fun g : Module.Dual k _ => g (inBimoduleU k (idU k) (isIdempotentElem_idU k)))
    (show f = 0 from h0)
  change (quotientZero k (Ideal.Quotient.mk _ (idU k))).e = 0 at h1
  rw [quotientZero_mk] at h1
  exact one_ne_zero h1

end BlockFive
