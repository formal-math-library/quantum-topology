/-
The specialised De Concini–Kac form as a quotient of the form over the regular functions.
-/
import Canon.Lemmas.QuantumGroup.DCK.RegularAt
import Canon.QuantumGroup.DeConciniKacSpecialization
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The reduction of the form over the functions regular at `ζ`

Let `S` be the ring of rational functions regular at a unit `ζ`.  The form over `S` is obtained
from the form over `k[v, v⁻¹]` by inverting the polynomials that do not vanish at `ζ`, so the
reduction modulo `v - ζ` extends to it.

* `Uq.exists_smul_mem_formBase`: every element of the form over `S` has such a multiple in the
  form over `k[v, v⁻¹]`.
* `Uq.dckLocalMk`: the reduction `form_S → U_ζ`, with kernel `(v - ζ) form_S`
  (`Uq.exists_eq_smul_of_dckLocalMk_eq_zero`).
* `Uq.dckDescend`: an endomorphism of `U` that preserves the form descends to `U_ζ`.
-/

noncomputable section

open Polynomial

namespace QuantumGroup

namespace Uq

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)

instance instIsScalarTowerScalars {J Λ : Type*} [AddCommGroup Λ] {D : CartanDatum J} {L : Type*}
    [Field L] {q : Lˣ} (R : LatticeDatum D Λ) {k₀ S : Type*} [CommRing k₀] [CommRing S]
    [Algebra k₀ S] [Algebra S L] [Algebra k₀ L] [IsScalarTower k₀ S L] :
    IsScalarTower k₀ S (Uq L q R) :=
  IsScalarTower.of_algebraMap_eq fun a =>
    congrArg (algebraMap L (Uq L q R)) (IsScalarTower.algebraMap_apply k₀ S L a)

/-- The form over the functions regular at `ζ`, as an algebra over `k`. -/
abbrev dckLocalForm :
    Subalgebra k (Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) :=
  (dckForm (regularAt k (ζ : k)) (genericParameter k) C).restrictScalars k

variable {k C ζ}

/-- The form over `k[v, v⁻¹]` lies in the form over `S`. -/
theorem formBase_le_dckLocalForm :
    deConciniKacFormBase k (RootDatum.rootLattice C) ≤ dckLocalForm k C ζ := by
  intro x hx
  rw [Subalgebra.mem_restrictScalars] at hx ⊢
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
    · exact E_mem_dckForm i
    · exact F_mem_dckForm i
    · exact K_mem_dckForm μ
  | algebraMap r =>
    have hr : (r : RatFunc k) ∈ regularAt k (ζ : k) := by
      refine (Algebra.adjoin_le ?_) r.2
      rintro y (rfl | rfl)
      · exact ((regularAtParameter ζ : (regularAt k (ζ : k))ˣ) : regularAt k (ζ : k)).2
      · exact (((regularAtParameter ζ)⁻¹ : (regularAt k (ζ : k))ˣ) : regularAt k (ζ : k)).2
    exact (dckForm (regularAt k (ζ : k)) (genericParameter k) C).algebraMap_mem
      ⟨(r : RatFunc k), hr⟩
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

/-- The form over `k[v, v⁻¹]` is stable under polynomials in the parameter. -/
theorem polynomial_smul_mem_formBase (p : k[X])
    {x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hx : x ∈ deConciniKacFormBase k (RootDatum.rootLattice C)) :
    (algebraMap k[X] (RatFunc k) p) • x ∈ deConciniKacFormBase k (RootDatum.rootLattice C) := by
  have hp : (algebraMap k[X] (RatFunc k) p) ∈ laurentSubalgebra k k := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C]
      exact mul_mem (Subalgebra.algebraMap_mem _ a)
        (pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) n)
  rw [Subalgebra.mem_restrictScalars] at hx ⊢
  exact (deConciniKacForm k k (RootDatum.rootLattice C)).smul_mem hx
    (⟨_, hp⟩ : laurentSubalgebra k k)

/-- The product of a polynomial of the parameter with an element of the form, in the form. -/
def formBaseSMul (p : k[X]) (x : deConciniKacFormBase k (RootDatum.rootLattice C)) :
    deConciniKacFormBase k (RootDatum.rootLattice C) :=
  ⟨(algebraMap k[X] (RatFunc k) p) •
     (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)),
    polynomial_smul_mem_formBase p x.2⟩

/-- The product of a polynomial with an element of the form, as an element of `U`. -/
theorem coe_formBaseSMul (p : k[X]) (x : deConciniKacFormBase k (RootDatum.rootLattice C)) :
    (formBaseSMul p x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      (algebraMap k[X] (RatFunc k) p) •
        (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) :=
  rfl

/-- The value of a polynomial at the parameter, in the form. -/
theorem coe_aeval_parameter (p : k[X]) :
    ((Polynomial.aeval (deConciniKacParameter k (RootDatum.rootLattice C)) p :
        deConciniKacFormBase k (RootDatum.rootLattice C)) :
      Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      algebraMap (RatFunc k) _ (algebraMap k[X] (RatFunc k) p) := by
  rw [← Subalgebra.coe_val, ← Polynomial.aeval_algHom_apply]
  have h : (deConciniKacFormBase k (RootDatum.rootLattice C)).val
      (deConciniKacParameter k (RootDatum.rootLattice C)) =
      algebraMap (RatFunc k) (Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
        RatFunc.X := rfl
  rw [h]
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
      ← IsScalarTower.algebraMap_apply]

/-- Modulo `v - ζ` a polynomial in the parameter acts by its value at `ζ`. -/
theorem mk_formBaseSMul (p : k[X]) (x : deConciniKacFormBase k (RootDatum.rootLattice C)) :
    deConciniKacSpecialization.mk k C ζ (formBaseSMul p x) =
      p.eval (ζ : k) • deConciniKacSpecialization.mk k C ζ x := by
  have h : formBaseSMul p x =
      Polynomial.aeval (deConciniKacParameter k (RootDatum.rootLattice C)) p * x := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, coe_aeval_parameter, coe_formBaseSMul, Algebra.smul_def]
  have hv : deConciniKacSpecialization.mk k C ζ
      (deConciniKacParameter k (RootDatum.rootLattice C)) = algebraMap k _ (ζ : k) := by
    rw [← AlgHom.commutes (deConciniKacSpecialization.mk k C ζ) (ζ : k)]
    exact RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩
  rw [h, map_mul, ← Polynomial.aeval_algHom_apply, hv, Polynomial.aeval_algebraMap_apply,
    Polynomial.coe_aeval_eq_eval, ← Algebra.smul_def]

/-- **Every element of the form over `S` has a multiple in the form over `k[v, v⁻¹]` by a
polynomial that does not vanish at `ζ`.** -/
theorem exists_smul_mem_formBase
    {x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hx : x ∈ dckLocalForm k C ζ) :
    ∃ p : k[X], p.eval (ζ : k) ≠ 0 ∧
      (algebraMap k[X] (RatFunc k) p) • x ∈ deConciniKacFormBase k (RootDatum.rootLattice C) := by
  rw [Subalgebra.mem_restrictScalars] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    refine ⟨1, by simp, ?_⟩
    rw [map_one, one_smul]
    rcases hy with (⟨i, rfl⟩ | ⟨μ, rfl⟩) | ⟨i, rfl⟩
    · exact F_mem_deConciniKacFormBase k _ i
    · exact K_mem_deConciniKacFormBase k _ μ
    · exact E_mem_deConciniKacFormBase k _ i
  | algebraMap r =>
    refine ⟨(r : RatFunc k).denom, r.2, ?_⟩
    have h1 : (algebraMap k[X] (RatFunc k) ((r : RatFunc k).denom)) * (r : RatFunc k) =
        (algebraMap k[X] (RatFunc k) ((r : RatFunc k).num)) := by
      nth_rewrite 2 [← RatFunc.num_div_denom (r : RatFunc k)]
      rw [mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))]
    rw [IsScalarTower.algebraMap_apply (regularAt k (ζ : k)) (RatFunc k),
      Algebra.smul_def (algebraMap k[X] (RatFunc k) ((r : RatFunc k).denom)), ← map_mul,
      show algebraMap (regularAt k (ζ : k)) (RatFunc k) r = (r : RatFunc k) from rfl, h1,
      Algebra.algebraMap_eq_smul_one]
    exact polynomial_smul_mem_formBase _ (one_mem _)
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, hya⟩ := hy
    obtain ⟨b, hb, hzb⟩ := hz
    refine ⟨a * b, by rw [eval_mul]; exact mul_ne_zero ha hb, ?_⟩
    rw [map_mul, smul_add, mul_comm (algebraMap k[X] (RatFunc k) a), mul_smul,
      mul_comm (algebraMap k[X] (RatFunc k) b), mul_smul]
    exact add_mem (polynomial_smul_mem_formBase b hya) (polynomial_smul_mem_formBase a hzb)
  | mul y z _ _ hy hz =>
    obtain ⟨a, ha, hya⟩ := hy
    obtain ⟨b, hb, hzb⟩ := hz
    refine ⟨a * b, by rw [eval_mul]; exact mul_ne_zero ha hb, ?_⟩
    rw [map_mul, ← smul_mul_smul_comm]
    exact mul_mem hya hzb

variable (k C ζ)

/-- The multiplier chosen for an element of the form over `S`. -/
def localDenom (x : dckLocalForm k C ζ) : k[X] :=
  (exists_smul_mem_formBase x.2).choose

/-- The element `x` times its multiplier, in the form over `k[v, v⁻¹]`. -/
def localNum (x : dckLocalForm k C ζ) : deConciniKacFormBase k (RootDatum.rootLattice C) :=
  ⟨_, (exists_smul_mem_formBase x.2).choose_spec.2⟩

/-- The reduction of an element of the form over `S`. -/
def dckLocalMkFun (x : dckLocalForm k C ζ) :
    deConciniKacSpecialization k C ζ :=
  ((localDenom k C ζ x).eval (ζ : k))⁻¹ •
    deConciniKacSpecialization.mk k C ζ (localNum k C ζ x)

variable {k C ζ}

/-- The reduction does not depend on the multiplier. -/
theorem dckLocalMkFun_eq (x : dckLocalForm k C ζ) {p : k[X]} (hp : p.eval (ζ : k) ≠ 0)
    (y : deConciniKacFormBase k (RootDatum.rootLattice C))
    (hy : (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      (algebraMap k[X] (RatFunc k) p) • x) :
    dckLocalMkFun k C ζ x = (p.eval (ζ : k))⁻¹ •
      deConciniKacSpecialization.mk k C ζ y := by
  have hd : (localDenom k C ζ x).eval (ζ : k) ≠ 0 :=
    (exists_smul_mem_formBase x.2).choose_spec.1
  have he : formBaseSMul p (localNum k C ζ x) = formBaseSMul (localDenom k C ζ x) y := by
    apply Subtype.ext
    change (algebraMap k[X] (RatFunc k) p) •
      ((algebraMap k[X] (RatFunc k) (localDenom k C ζ x)) • (x : Uq (RatFunc k) (genericParameter k)
      (RootDatum.rootLattice C))) =
      (algebraMap k[X] (RatFunc k) (localDenom k C ζ x)) •
        (y : Uq (RatFunc k) _ _)
    rw [hy, smul_comm]
  have h2 := congrArg (deConciniKacSpecialization.mk k C ζ) he
  rw [mk_formBaseSMul, mk_formBaseSMul] at h2
  rw [dckLocalMkFun, eq_inv_smul_iff₀ hp, smul_comm, inv_smul_eq_iff₀ hd, h2]

variable (k C ζ)

/-- **The reduction modulo `v - ζ` on the form over `S`.** -/
def dckLocalMk : dckLocalForm k C ζ →ₐ[k]
    deConciniKacSpecialization k C ζ :=
  AlgHom.ofLinearMap
    { toFun := dckLocalMkFun k C ζ
      map_add' := fun x y => by
        obtain ⟨a, ha, hxa⟩ := exists_smul_mem_formBase x.2
        obtain ⟨b, hb, hyb⟩ := exists_smul_mem_formBase y.2
        rw [dckLocalMkFun_eq x ha ⟨_, hxa⟩ rfl, dckLocalMkFun_eq y hb ⟨_, hyb⟩ rfl,
          dckLocalMkFun_eq (x + y) (p := a * b) (by rw [eval_mul]; exact mul_ne_zero ha hb)
            (formBaseSMul b ⟨_, hxa⟩ + formBaseSMul a ⟨_, hyb⟩) (by
              rw [AddMemClass.coe_add, AddMemClass.coe_add, coe_formBaseSMul, coe_formBaseSMul,
                map_mul,
                smul_add, smul_smul, smul_smul, mul_comm (algebraMap k[X] (RatFunc k) b)]),
          map_add, mk_formBaseSMul, mk_formBaseSMul, eval_mul, smul_add, smul_smul, smul_smul]
        congr 2 <;> field_simp
      map_smul' := fun c x => by
        obtain ⟨a, ha, hxa⟩ := exists_smul_mem_formBase x.2
        rw [dckLocalMkFun_eq x ha ⟨_, hxa⟩ rfl, RingHom.id_apply,
          dckLocalMkFun_eq (c • x) ha (c • ⟨_, hxa⟩) (by
            rw [SetLike.val_smul, SetLike.val_smul, smul_comm]),
          map_smul, smul_comm] }
    (by
      show dckLocalMkFun k C ζ 1 = 1
      rw [dckLocalMkFun_eq (1 : dckLocalForm k C ζ) (p := 1) (by simp) 1 (by simp), map_one,
        eval_one, inv_one, one_smul])
    (fun x y => by
      show dckLocalMkFun k C ζ (x * y) = dckLocalMkFun k C ζ x * dckLocalMkFun k C ζ y
      obtain ⟨a, ha, hxa⟩ := exists_smul_mem_formBase x.2
      obtain ⟨b, hb, hyb⟩ := exists_smul_mem_formBase y.2
      rw [dckLocalMkFun_eq x ha ⟨_, hxa⟩ rfl, dckLocalMkFun_eq y hb ⟨_, hyb⟩ rfl,
        dckLocalMkFun_eq (x * y) (p := a * b) (by rw [eval_mul]; exact mul_ne_zero ha hb)
          (⟨_, hxa⟩ * ⟨_, hyb⟩) (by
            rw [MulMemClass.coe_mul, MulMemClass.coe_mul, map_mul, smul_mul_smul_comm]),
        map_mul, smul_mul_smul_comm, eval_mul, mul_inv])

variable {k C ζ}

/-- The reduction, unfolded. -/
theorem dckLocalMk_apply (x : dckLocalForm k C ζ) :
    dckLocalMk k C ζ x = dckLocalMkFun k C ζ x :=
  rfl

/-- The reduction on the form over `S` extends the reduction modulo `v - ζ`. -/
theorem dckLocalMk_inclusion (y : deConciniKacFormBase k (RootDatum.rootLattice C)) :
    dckLocalMk k C ζ (Subalgebra.inclusion formBase_le_dckLocalForm y) =
      deConciniKacSpecialization.mk k C ζ y := by
  rw [dckLocalMk_apply, dckLocalMkFun_eq _ (p := 1) (by simp) y
    (by rw [map_one, one_smul, Subalgebra.coe_inclusion]), eval_one, inv_one, one_smul]

/-- The reduction on the form over `S` is surjective. -/
theorem dckLocalMk_surjective : Function.Surjective (dckLocalMk k C ζ) := fun z => by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ z
  exact ⟨_, dckLocalMk_inclusion y⟩

/-- The reduction is semilinear over the functions regular at `ζ`. -/
theorem dckLocalMk_smul (s : regularAt k (ζ : k))
    (x : dckLocalForm k C ζ) (hsx : (s : RatFunc k) • (x : Uq (RatFunc k) (genericParameter k)
      (RootDatum.rootLattice C)) ∈ dckLocalForm k C ζ) :
    dckLocalMk k C ζ ⟨_, hsx⟩ = evalAt k (ζ : k) s • dckLocalMk k C ζ x := by
  obtain ⟨a, ha, hxa⟩ := exists_smul_mem_formBase x.2
  have hd : (s : RatFunc k).denom.eval (ζ : k) ≠ 0 := s.2
  rw [dckLocalMk_apply, dckLocalMk_apply]
  rw [dckLocalMkFun_eq x ha ⟨_, hxa⟩ rfl,
    dckLocalMkFun_eq ⟨_, hsx⟩ (p := (s : RatFunc k).denom * a)
      (by rw [eval_mul]; exact mul_ne_zero hd ha) (formBaseSMul (s : RatFunc k).num ⟨_, hxa⟩) (by
        have h1 : (algebraMap k[X] (RatFunc k) ((s : RatFunc k).denom)) * (s : RatFunc k) =
            (algebraMap k[X] (RatFunc k) ((s : RatFunc k).num)) := by
          nth_rewrite 2 [← RatFunc.num_div_denom (s : RatFunc k)]
          rw [mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))]
        rw [coe_formBaseSMul, map_mul, smul_smul, smul_smul, ← h1]
        congr 1
        ring),
    mk_formBaseSMul, smul_smul, smul_smul]
  congr 1
  change _ = RatFunc.eval (RingHom.id k) (ζ : k) (s : RatFunc k) * _
  rw [RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id, eval_mul]
  field_simp

/-- **The kernel of the reduction is `(v - ζ) form_S`.** -/
theorem exists_eq_smul_of_dckLocalMk_eq_zero {x : dckLocalForm k C ζ}
    (hx : dckLocalMk k C ζ x = 0) :
    ∃ y ∈ dckLocalForm k C ζ,
      (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        (RatFunc.X - RatFunc.C (ζ : k)) • y := by
  obtain ⟨a, ha, hxa⟩ := exists_smul_mem_formBase x.2
  have h0 : deConciniKacSpecialization.mk k C ζ ⟨_, hxa⟩ = 0 := by
    have := hx
    change dckLocalMkFun k C ζ x = 0 at this
    rw [dckLocalMkFun_eq x ha ⟨_, hxa⟩ rfl, smul_eq_zero, inv_eq_zero] at this
    exact this.resolve_left ha
  let B := deConciniKacFormBase k (RootDatum.rootLattice C)
  let c : B := deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k B (ζ : k)
  have hc : ∀ z : B, c * z = z * c := fun z => by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul]
    have : (c : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        algebraMap (RatFunc k) _ (RatFunc.X - RatFunc.C (ζ : k)) := by
      rw [map_sub, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      rfl
    rw [this]
    exact Algebra.commutes _ _
  let J : Ideal B := Ideal.span {c}
  have : J.IsTwoSided := ⟨fun {z} b hz => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact Ideal.mem_span_singleton'.mpr ⟨d * b, by rw [mul_assoc, ← hc, ← mul_assoc]⟩⟩
  have hJ : (⟨_, hxa⟩ : B) ∈ J := by
    have hrel : ∀ ⦃u w : B⦄, deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ u w →
        Ideal.Quotient.mkₐ k J u = Ideal.Quotient.mkₐ k J w := fun u w huw => by
      obtain ⟨rfl, rfl⟩ := huw
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton'.mpr ⟨1, one_mul _⟩)
    have hg : RingQuot.liftAlgHom k ⟨Ideal.Quotient.mkₐ k J, hrel⟩
        (deConciniKacSpecialization.mk k C ζ ⟨_, hxa⟩) =
        Ideal.Quotient.mkₐ k J ⟨_, hxa⟩ :=
      RingQuot.liftAlgHom_mkAlgHom_apply k _ hrel _
    have h1 := congrArg (RingQuot.liftAlgHom k ⟨Ideal.Quotient.mkₐ k J, hrel⟩) h0
    replace h1 := h1.trans (map_zero _)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hg.symm.trans h1)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hJ
  refine ⟨(algebraMap k[X] (RatFunc k) a)⁻¹ •
      (d : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)),
    ?_, ?_⟩
  · rw [Subalgebra.mem_restrictScalars]
    refine smul_mem_of_mem_scalarRange (S := regularAt k (ζ : k)) _
      (c := (algebraMap k[X] (RatFunc k) a)⁻¹)
      ⟨(⟨(algebraMap k[X] (RatFunc k) a)⁻¹, inv_mem_regularAt (algebraMap_mem_regularAt a)
      (by rw [evalAt_algebraMap]; exact ha)⟩ : regularAt k (ζ : k)), rfl⟩ ?_
    exact Subalgebra.mem_restrictScalars k |>.mp (formBase_le_dckLocalForm d.2)
  · have h1 := congrArg Subtype.val hd
    rw [MulMemClass.coe_mul] at h1
    have h2 : (c : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        algebraMap (RatFunc k) _ (RatFunc.X - RatFunc.C (ζ : k)) := by
      rw [map_sub, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      rfl
    have hne : (algebraMap k[X] (RatFunc k) a) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h => ha (by rw [h, eval_zero]))
    rw [h2, ← Algebra.commutes, ← Algebra.smul_def] at h1
    rw [smul_comm, h1, inv_smul_smul₀ hne]

variable (φ : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) →ₐ[RatFunc k]
    Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
  (hφ : ∀ x ∈ dckLocalForm k C ζ, φ x ∈ dckLocalForm k C ζ)

/-- An endomorphism of the form over `S`, restricted from `U`. -/
def dckLocalRestrict : dckLocalForm k C ζ →ₐ[k] dckLocalForm k C ζ :=
  ((φ.restrictScalars k).comp (dckLocalForm k C ζ).val).codRestrict _ fun x => hφ x x.2

/-- **An endomorphism of `U` that preserves the form over `S` descends to `U_ζ`.** -/
def dckDescend : deConciniKacSpecialization k C ζ →ₐ[k]
    deConciniKacSpecialization k C ζ :=
  RingQuot.liftAlgHom k ⟨(dckLocalMk k C ζ).comp ((dckLocalRestrict φ hφ).comp
    (Subalgebra.inclusion formBase_le_dckLocalForm)), fun {u w} huw => by
    obtain ⟨rfl, rfl⟩ := huw
    rw [AlgHom.commutes]
    have h : (dckLocalRestrict φ hφ) (Subalgebra.inclusion formBase_le_dckLocalForm
        (deConciniKacParameter k (RootDatum.rootLattice C))) =
        Subalgebra.inclusion formBase_le_dckLocalForm
          (deConciniKacParameter k (RootDatum.rootLattice C)) :=
      Subtype.ext (φ.commutes RatFunc.X)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h, dckLocalMk_inclusion,
      ← AlgHom.commutes (deConciniKacSpecialization.mk k C ζ) (ζ : k)]
    exact RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩⟩

/-- The restriction of an endomorphism, as an element of `U`. -/
theorem coe_dckLocalRestrict (x : dckLocalForm k C ζ) :
    (dckLocalRestrict φ hφ x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      φ x :=
  rfl

/-- The descended endomorphism on the form over `k[v, v⁻¹]`. -/
theorem dckDescend_base (y : deConciniKacFormBase k (RootDatum.rootLattice C)) :
    dckDescend φ hφ (deConciniKacSpecialization.mk k C ζ y) =
      dckLocalMk k C ζ ⟨φ y, hφ y (formBase_le_dckLocalForm y.2)⟩ := by
  have h : dckLocalRestrict φ hφ (Subalgebra.inclusion formBase_le_dckLocalForm y) =
      (⟨φ y, hφ y (formBase_le_dckLocalForm y.2)⟩ : dckLocalForm k C ζ) :=
    Subtype.ext (by rw [coe_dckLocalRestrict, Subalgebra.coe_inclusion])
  refine (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ y).trans ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, h]

/-- The descended endomorphism commutes with the reduction. -/
theorem dckDescend_mk (x : dckLocalForm k C ζ) :
    dckDescend φ hφ (dckLocalMk k C ζ x) =
      dckLocalMk k C ζ ⟨φ x, hφ x x.2⟩ := by
  obtain ⟨a, ha, hxa⟩ := exists_smul_mem_formBase x.2
  have h2 : dckLocalMk k C ζ x = (a.eval (ζ : k))⁻¹ •
      deConciniKacSpecialization.mk k C ζ ⟨_, hxa⟩ :=
    (dckLocalMk_apply x).trans (dckLocalMkFun_eq x ha ⟨_, hxa⟩ rfl)
  rw [h2, map_smul, dckDescend_base]
  have h3 := dckLocalMk_smul ⟨_, algebraMap_mem_regularAt a⟩ (⟨φ x, hφ x x.2⟩ : dckLocalForm k C ζ)
    (by
      show (algebraMap k[X] (RatFunc k) a) • φ x ∈ _
      rw [← map_smul]; exact hφ _ (formBase_le_dckLocalForm hxa))
  rw [evalAt_algebraMap] at h3
  rw [inv_smul_eq_iff₀ ha, ← h3]
  exact congrArg (dckLocalMk k C ζ) (Subtype.ext (map_smul φ _ _))

end Uq

end QuantumGroup
