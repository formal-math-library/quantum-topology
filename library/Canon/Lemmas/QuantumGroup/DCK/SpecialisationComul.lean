/-
The coproduct and the counit of the specialised De Concini–Kac form.
-/
import Canon.Lemmas.QuantumGroup.DCK.BracketCenter
import Canon.Lemmas.QuantumGroup.DCK.Central
import Canon.Lemmas.Algebra.QOscillatorChebyshev
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.RootSystem.WordPositivity
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The bialgebra structure of `U_ζ`

The coproduct and the counit of the generic quantum group map the form `U_S` over the functions
regular at `ζ` into the image of `U_S ⊗ U_S` and into `S`.  At a good value of the parameter the
PBW basis shows that the reduction of an element of this image does not depend on the way it is
written, so both descend to `U_ζ`.

## Main definitions

* `Uq.comulSpec`: the coproduct of `U_ζ`.
* `Uq.counitSpec`: the counit of `U_ζ`.

## Main results

* `Uq.comulSpec_coassoc`, `Uq.counitSpec_rTensor`, `Uq.counitSpec_lTensor`: the bialgebra laws.
* `Uq.comulSpec_dckAd`: the coproduct carries the derivation of an element with central class to
  the sum of the derivations of the tensor factors of its coproduct.
* `Uq.comulSpec_centreBracket`: the coproduct respects the bracket of the centre.
* `Uq.comulSpec_E_pow`, `Uq.comulSpec_F_pow`: the coproduct of `E_i ^ l` and `F_i ^ l`.
* `Uq.counitSpec_dckPoisson`, `Uq.counitSpec_centreBracket`: the counit of a bracket vanishes.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} {k : Type v} [Field k] {C : CartanDatum I} {ζ : kˣ}

section Counit

/-- The counit takes values regular at `ζ` on the form over the regular functions. -/
theorem counit_mem_regularAt {x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hx : x ∈ dckLocalForm k C ζ) :
    counit (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) x ∈
      regularAt k (ζ : k) := by
  rw [Subalgebra.mem_restrictScalars] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, rfl⟩ | ⟨μ, rfl⟩) | ⟨i, rfl⟩
    · rw [counit_F]; exact zero_mem _
    · rw [counit_K]; exact one_mem _
    · rw [counit_E]; exact zero_mem _
  | algebraMap r =>
    show counit (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)
      (algebraMap (RatFunc k) _ (r : RatFunc k)) ∈ _
    rw [AlgHom.commutes]
    exact r.2
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

variable (k C ζ) in
/-- The value at `ζ` of the counit, on the form over the regular functions. -/
def counitLocal : dckLocalForm k C ζ →ₐ[k] k :=
  (evalAt k (ζ : k)).comp
    ((((counit (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)).restrictScalars k).comp
      (dckLocalForm k C ζ).val).codRestrict _ fun x => counit_mem_regularAt x.2)

/-- The counit of an element of the local form, from its value in `S`. -/
theorem counitLocal_eq (x : dckLocalForm k C ζ) {s : regularAt k (ζ : k)}
    (h : counit (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) x = s) :
    counitLocal k C ζ x = evalAt k (ζ : k) s :=
  congrArg (evalAt k (ζ : k)) (Subtype.ext h)

/-- `v - ζ` has the value `0` at `ζ`. -/
theorem evalAt_paramSub :
    evalAt k (ζ : k) (⟨_, paramSub_mem_regularAt⟩ : regularAt k (ζ : k)) = 0 := by
  have e : (⟨_, paramSub_mem_regularAt⟩ : regularAt k (ζ : k)) =
      ⟨_, algebraMap_mem_regularAt (Polynomial.X - Polynomial.C (ζ : k))⟩ :=
    Subtype.ext (show paramSub ζ = algebraMap (Polynomial k) (RatFunc k)
        (Polynomial.X - Polynomial.C (ζ : k)) by
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C])
  refine (congrArg (evalAt k (ζ : k)) e).trans ?_
  rw [evalAt_algebraMap, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

/-- Elements with the same class have the same counit. -/
theorem counitLocal_congr {x y : dckLocalForm k C ζ}
    (h : dckLocalMk k C ζ x = dckLocalMk k C ζ y) :
    counitLocal k C ζ x = counitLocal k C ζ y := by
  obtain ⟨z, hz, e⟩ := exists_eq_smul_of_dckLocalMk_eq_zero (x := x - y)
    (by rw [map_sub, h, sub_self])
  rw [← sub_eq_zero, ← map_sub,
    counitLocal_eq (x - y) (s := ⟨_, paramSub_mem_regularAt⟩ * ⟨_, counit_mem_regularAt hz⟩) (by
      rw [e, map_smul, MulMemClass.coe_mul, smul_eq_mul]),
    map_mul, evalAt_paramSub, zero_mul]

variable (k C ζ) in
/-- **The counit of `U_ζ`.** -/
def counitSpec : deConciniKacSpecialization k C ζ →ₐ[k] k where
  toFun u := counitLocal k C ζ (dckLocalMk_surjective u).choose
  map_one' := by
    rw [counitLocal_congr ((dckLocalMk_surjective _).choose_spec.trans (map_one _).symm), map_one]
  map_mul' u u' := by
    rw [counitLocal_congr ((dckLocalMk_surjective (u * u')).choose_spec.trans (by
      rw [map_mul, (dckLocalMk_surjective u).choose_spec,
        (dckLocalMk_surjective u').choose_spec] :
        u * u' = dckLocalMk k C ζ ((dckLocalMk_surjective u).choose *
          (dckLocalMk_surjective u').choose))), map_mul]
  map_zero' := by
    rw [counitLocal_congr ((dckLocalMk_surjective _).choose_spec.trans (map_zero _).symm), map_zero]
  map_add' u u' := by
    rw [counitLocal_congr ((dckLocalMk_surjective (u + u')).choose_spec.trans (by
      rw [map_add, (dckLocalMk_surjective u).choose_spec,
        (dckLocalMk_surjective u').choose_spec] :
        u + u' = dckLocalMk k C ζ ((dckLocalMk_surjective u).choose +
          (dckLocalMk_surjective u').choose))), map_add]
  commutes' c := by
    rw [counitLocal_congr ((dckLocalMk_surjective _).choose_spec.trans
      ((dckLocalMk k C ζ).commutes c).symm), AlgHom.commutes]

/-- The counit of a class is the value at `ζ` of the counit. -/
theorem counitSpec_mk (x : dckLocalForm k C ζ) :
    counitSpec k C ζ (dckLocalMk k C ζ x) = counitLocal k C ζ x :=
  counitLocal_congr (dckLocalMk_surjective _).choose_spec

/-- `ε E_i = 0`. -/
@[simp]
theorem counitSpec_E (i : I) :
    counitSpec k C ζ (deConciniKacSpecialization.E k C ζ i) = 0 := by
  rw [← dckLocalMk_localE, counitSpec_mk, counitLocal_eq _ (s := 0) (counit_E i), map_zero]

/-- `ε F_i = 0`. -/
@[simp]
theorem counitSpec_F (i : I) :
    counitSpec k C ζ (deConciniKacSpecialization.F k C ζ i) = 0 := by
  rw [← dckLocalMk_localF, counitSpec_mk, counitLocal_eq _ (s := 0) (counit_F i), map_zero]

/-- `ε K_μ = 1`. -/
@[simp]
theorem counitSpec_K (μ : I →₀ ℤ) :
    counitSpec k C ζ (deConciniKacSpecialization.K k C ζ μ) = 1 := by
  rw [← dckLocalMk_localK, counitSpec_mk, counitLocal_eq _ (s := 1) (counit_K μ), map_one]

/-- **The counit of a bracket vanishes.** -/
theorem counitSpec_dckPoisson (x y : dckLocalForm k C ζ) :
    counitSpec k C ζ (dckPoisson x y) = 0 := by
  by_cases h : dckLocalMk k C ζ x * dckLocalMk k C ζ y = dckLocalMk k C ζ y * dckLocalMk k C ζ x
  · obtain ⟨z, hz, e⟩ := exists_dckPoisson h
    have h0 := congrArg (counit (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) hz
    rw [map_sub, map_mul, map_mul, map_smul, mul_comm, sub_self, eq_comm, smul_eq_zero] at h0
    rw [e, counitSpec_mk, counitLocal_eq z (s := 0) (h0.resolve_left paramSub_ne_zero), map_zero]
  · rw [dckPoisson, dif_neg h, map_zero]

/-- The counit of a bracket in the centre vanishes. -/
theorem counitSpec_centreBracket
    (a b : deConciniKacSpecialization k C ζ) :
    counitSpec k C ζ (centreBracket a b) = 0 :=
  counitSpec_dckPoisson _ _

end Counit

section TensorForm

variable (k C ζ)

/-- The map of `U_S ⊗ U_S` to the tensor square of `U` over `k(v)`. -/
def localTensorVal : dckLocalForm k C ζ ⊗[k] dckLocalForm k C ζ →ₐ[k]
    Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) ⊗[RatFunc k]
      Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft (R := RatFunc k) (S := RatFunc k)
      (A := Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))).restrictScalars k).comp
        (dckLocalForm k C ζ).val)
    ((Algebra.TensorProduct.includeRight.restrictScalars k).comp (dckLocalForm k C ζ).val)
    fun x y => by
      show ((x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ⊗ₜ[RatFunc k]
        (1 : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) * (1 ⊗ₜ[RatFunc k]
          (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) =
        (1 ⊗ₜ[RatFunc k] (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) *
          ((x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ⊗ₜ[RatFunc k] 1)
      simp

/-- The reduction of `U_S ⊗ U_S`. -/
def localTensorMk : dckLocalForm k C ζ ⊗[k] dckLocalForm k C ζ →ₐ[k]
    deConciniKacSpecialization k C ζ ⊗[k]
      deConciniKacSpecialization k C ζ :=
  Algebra.TensorProduct.map (dckLocalMk k C ζ) (dckLocalMk k C ζ)

variable {k C ζ}

/-- The map to the tensor square of `U`, on pure tensors. -/
@[simp]
theorem localTensorVal_tmul (x y : dckLocalForm k C ζ) :
    localTensorVal k C ζ (x ⊗ₜ y) =
      (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ⊗ₜ
        (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) := by
  rw [localTensorVal, Algebra.TensorProduct.lift_tmul]
  show ((x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ⊗ₜ[RatFunc k]
    (1 : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) * (1 ⊗ₜ[RatFunc k]
      (y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) = _
  simp

/-- The reduction, on pure tensors. -/
@[simp]
theorem localTensorMk_tmul (x y : dckLocalForm k C ζ) :
    localTensorMk k C ζ (x ⊗ₜ y) = dckLocalMk k C ζ x ⊗ₜ dckLocalMk k C ζ y :=
  Algebra.TensorProduct.map_tmul _ _ _ _

/-- A regular function times an element of the image of `U_S ⊗ U_S`. -/
theorem localTensorVal_localSMul (s : regularAt k (ζ : k))
    (t : dckLocalForm k C ζ ⊗[k] dckLocalForm k C ζ) :
    localTensorVal k C ζ ((localSMul s 1 ⊗ₜ 1) * t) = (s : RatFunc k) • localTensorVal k C ζ t := by
  rw [map_mul, localTensorVal_tmul, coe_localSMul, OneMemClass.coe_one, ← TensorProduct.smul_tmul',
    ← Algebra.TensorProduct.one_def, smul_mul_assoc, one_mul]

/-- The reduction is semilinear over the regular functions. -/
theorem localTensorMk_localSMul (s : regularAt k (ζ : k))
    (t : dckLocalForm k C ζ ⊗[k] dckLocalForm k C ζ) :
    localTensorMk k C ζ ((localSMul s 1 ⊗ₜ 1) * t) =
      evalAt k (ζ : k) s • localTensorMk k C ζ t := by
  rw [map_mul, localTensorMk_tmul, dckLocalMk_localSMul, map_one, ← TensorProduct.smul_tmul',
    ← Algebra.TensorProduct.one_def, smul_mul_assoc, one_mul]

/-- The coproduct of an element of `U_S` comes from `U_S ⊗ U_S`. -/
theorem comul_mem_range_localTensorVal
    {x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
    (hx : x ∈ dckLocalForm k C ζ) :
    ∃ t, localTensorVal k C ζ t =
      comul (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) x := by
  rw [Subalgebra.mem_restrictScalars] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, rfl⟩ | ⟨μ, rfl⟩) | ⟨i, rfl⟩
    · refine ⟨localF C ζ i ⊗ₜ 1 +
        localK C ζ (-(RootDatum.rootLattice C).root i) ⊗ₜ localF C ζ i, ?_⟩
      simp [coe_localF, coe_localK]
    · refine ⟨localK C ζ μ ⊗ₜ localK C ζ μ, ?_⟩
      simp [coe_localK]
    · refine ⟨localE C ζ i ⊗ₜ localK C ζ ((RootDatum.rootLattice C).root i) +
        1 ⊗ₜ localE C ζ i, ?_⟩
      simp [coe_localE, coe_localK]
  | algebraMap r =>
    refine ⟨(localSMul r 1 ⊗ₜ 1) * 1, ?_⟩
    show _ = comul (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)
      (algebraMap (RatFunc k) _ (r : RatFunc k))
    rw [localTensorVal_localSMul, map_one, AlgHom.commutes]
    exact (Algebra.algebraMap_eq_smul_one _).symm
  | add y z _ _ hy hz =>
    obtain ⟨a, ha⟩ := hy
    obtain ⟨b, hb⟩ := hz
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, ha⟩ := hy
    obtain ⟨b, hb⟩ := hz
    exact ⟨a * b, by rw [map_mul, map_mul, ha, hb]⟩

/-- **The kernel of the reduction of `U_S ⊗ U_S`.** -/
theorem exists_eq_smul_of_localTensorMk_eq_zero
    {t : dckLocalForm k C ζ ⊗[k] dckLocalForm k C ζ} (ht : localTensorMk k C ζ t = 0) :
    ∃ t', localTensorVal k C ζ t = paramSub ζ • localTensorVal k C ζ t' := by
  set f := (dckLocalMk k C ζ).toLinearMap
  have hf : Function.Surjective f := dckLocalMk_surjective
  have hex : Function.Exact (LinearMap.ker f).subtype f := LinearMap.exact_subtype_ker_map f
  have ht' : t ∈ LinearMap.ker (TensorProduct.map f f) := ht
  rw [TensorProduct.map_ker hex hf hex hf, Submodule.mem_sup] at ht'
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := ht'
  clear ht
  obtain ⟨u', hu⟩ : ∃ t', localTensorVal k C ζ ((LinearMap.ker f).subtype.lTensor _ u) =
      paramSub ζ • localTensorVal k C ζ t' := by
    induction u with
    | zero => exact ⟨0, by simp⟩
    | tmul x y =>
      obtain ⟨z, hz, e⟩ := exists_eq_smul_of_dckLocalMk_eq_zero (x := y.1) y.2
      refine ⟨x ⊗ₜ ⟨z, hz⟩, ?_⟩
      rw [LinearMap.lTensor_tmul, localTensorVal_tmul, Submodule.subtype_apply, e,
        TensorProduct.tmul_smul, localTensorVal_tmul]
    | add c d hc hd =>
      obtain ⟨r, hr⟩ := hc
      obtain ⟨r', hr'⟩ := hd
      exact ⟨r + r', by rw [map_add, map_add, hr, hr', map_add, smul_add]⟩
  obtain ⟨w', hw⟩ : ∃ t', localTensorVal k C ζ ((LinearMap.ker f).subtype.rTensor _ w) =
      paramSub ζ • localTensorVal k C ζ t' := by
    induction w with
    | zero => exact ⟨0, by simp⟩
    | tmul x y =>
      obtain ⟨z, hz, e⟩ := exists_eq_smul_of_dckLocalMk_eq_zero (x := x.1) x.2
      refine ⟨⟨z, hz⟩ ⊗ₜ y, ?_⟩
      rw [LinearMap.rTensor_tmul, localTensorVal_tmul, Submodule.subtype_apply, e,
        ← TensorProduct.smul_tmul', localTensorVal_tmul]
    | add c d hc hd =>
      obtain ⟨r, hr⟩ := hc
      obtain ⟨r', hr'⟩ := hd
      exact ⟨r + r', by rw [map_add, map_add, hr, hr', map_add, smul_add]⟩
  exact ⟨u' + w', by rw [map_add, hu, hw, map_add, smul_add]⟩

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)
include hC hζ

/-- **Reduction is well defined on the image of `U_S ⊗ U_S`.** -/
theorem localTensorMk_eq_zero {t : dckLocalForm k C ζ ⊗[k] dckLocalForm k C ζ}
    (ht : localTensorVal k C ζ t = 0) : localTensorMk k C ζ t = 0 := by
  obtain ⟨w, hw⟩ := CartanDatum.IsFiniteType.exists_isLongestWord C hC
  obtain ⟨b, hb⟩ := exists_basis_dckMonomial hC (genericParameter_not_root (k := k)) hw
  obtain ⟨bs, hbs⟩ := exists_basis_specMonomial hC hζ hw
  have hcoord : ∀ (x : dckLocalForm k C ζ) (p), ∃ r : regularAt k (ζ : k),
      b.repr (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) p = r ∧
      bs.repr (dckLocalMk k C ζ x) p = evalAt k (ζ : k) r := fun x p => by
    have hx := x.2
    rw [Subalgebra.mem_restrictScalars, ← Subalgebra.mem_toSubmodule,
      ← span_dckMonomial_eq_dckForm hC genericParameter_not_root (isFormRing_regularAt hζ) hw,
      Finsupp.mem_span_range_iff_exists_finsupp] at hx
    obtain ⟨c, hc⟩ := hx
    have e : x = ∑ q ∈ c.support,
        localSMul (c q) ⟨_, dckMonomial_mem_dckLocalForm hC hζ hw q⟩ := by
      apply Subtype.ext
      rw [← hc, AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun q _ =>
        (IsScalarTower.algebraMap_smul (RatFunc k) (c q) _).symm
    refine ⟨c p, ?_, ?_⟩
    · rw [e, AddSubmonoidClass.coe_finsetSum, map_sum, Finsupp.finsetSum_apply]
      simp only [coe_localSMul, map_smul, Finsupp.smul_apply, ← congrFun hb _, b.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finsupp.mem_support_iff]
      split_ifs with h
      · rfl
      · rw [Finsupp.notMem_support_iff] at h; rw [h]; rfl
    · rw [e, map_sum, map_sum, Finsupp.finsetSum_apply]
      have hs : ∀ q, dckLocalMk k C ζ ⟨_, dckMonomial_mem_dckLocalForm hC hζ hw q⟩ = bs q :=
        fun q => (congrFun hbs q).symm
      simp only [dckLocalMk_localSMul, map_smul, Finsupp.smul_apply, hs, bs.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finsupp.mem_support_iff]
      split_ifs with h
      · rfl
      · rw [Finsupp.notMem_support_iff] at h; rw [h, map_zero]
  apply (bs.tensorProduct bs).repr.injective
  ext ⟨p, q⟩
  rw [map_zero, Finsupp.zero_apply]
  suffices H : ∀ t, ∃ r : regularAt k (ζ : k),
      (b.tensorProduct b).repr (localTensorVal k C ζ t) (p, q) = r ∧
      (bs.tensorProduct bs).repr (localTensorMk k C ζ t) (p, q) = evalAt k (ζ : k) r by
    obtain ⟨r, hr, hr'⟩ := H t
    rw [ht, map_zero, Finsupp.zero_apply] at hr
    rw [hr', show r = 0 from Subtype.ext hr.symm, map_zero]
  clear ht t
  intro t
  induction t with
  | zero => exact ⟨0, by simp, by simp⟩
  | tmul x y =>
    obtain ⟨r, hr, hr'⟩ := hcoord x p
    obtain ⟨s, hs, hs'⟩ := hcoord y q
    refine ⟨s * r, ?_, ?_⟩
    · rw [localTensorVal_tmul, Module.Basis.tensorProduct_repr_tmul_apply, hr, hs, smul_eq_mul,
        MulMemClass.coe_mul]
    · rw [localTensorMk_tmul, Module.Basis.tensorProduct_repr_tmul_apply, hr', hs', smul_eq_mul,
        map_mul]
  | add a c ha hc =>
    obtain ⟨r, hr, hr'⟩ := ha
    obtain ⟨s, hs, hs'⟩ := hc
    exact ⟨r + s, by rw [map_add, map_add, Finsupp.add_apply, hr, hs, AddMemClass.coe_add],
      by rw [map_add, map_add, Finsupp.add_apply, hr', hs', map_add]⟩

/-- Equal images in the tensor square of `U` have equal reductions. -/
theorem localTensorMk_congr {t t' : dckLocalForm k C ζ ⊗[k] dckLocalForm k C ζ}
    (h : localTensorVal k C ζ t = localTensorVal k C ζ t') :
    localTensorMk k C ζ t = localTensorMk k C ζ t' := by
  rw [← sub_eq_zero, ← map_sub]
  exact localTensorMk_eq_zero hC hζ (by rw [map_sub, h, sub_self])

/-- The reduced coproduct on `U_S`. -/
def comulLocal : dckLocalForm k C ζ →ₐ[k]
    deConciniKacSpecialization k C ζ ⊗[k]
      deConciniKacSpecialization k C ζ where
  toFun x := localTensorMk k C ζ (comul_mem_range_localTensorVal x.2).choose
  map_one' := by
    rw [← map_one (localTensorMk k C ζ)]
    exact localTensorMk_congr hC hζ
      ((comul_mem_range_localTensorVal (OneMemClass.one_mem _)).choose_spec.trans (by simp))
  map_mul' x y := by
    rw [← map_mul]
    refine localTensorMk_congr hC hζ
      ((comul_mem_range_localTensorVal (x * y).2).choose_spec.trans ?_)
    rw [map_mul (localTensorVal k C ζ), (comul_mem_range_localTensorVal x.2).choose_spec,
      (comul_mem_range_localTensorVal y.2).choose_spec]
    exact map_mul _ _ _
  map_zero' := by
    rw [← map_zero (localTensorMk k C ζ)]
    exact localTensorMk_congr hC hζ
      ((comul_mem_range_localTensorVal (ZeroMemClass.zero_mem _)).choose_spec.trans (by simp))
  map_add' x y := by
    rw [← map_add]
    refine localTensorMk_congr hC hζ
      ((comul_mem_range_localTensorVal (x + y).2).choose_spec.trans ?_)
    rw [map_add (localTensorVal k C ζ), (comul_mem_range_localTensorVal x.2).choose_spec,
      (comul_mem_range_localTensorVal y.2).choose_spec]
    exact map_add _ _ _
  commutes' c := by
    rw [← AlgHom.commutes (localTensorMk k C ζ)]
    refine localTensorMk_congr hC hζ ((comul_mem_range_localTensorVal (algebraMap k
      (dckLocalForm k C ζ) c).2).choose_spec.trans ?_)
    rw [AlgHom.commutes]
    exact ((comul (RatFunc k) (genericParameter k)
      (RootDatum.rootLattice C)).restrictScalars k).commutes c

/-- The reduced coproduct, from any preimage. -/
theorem comulLocal_eq (x : dckLocalForm k C ζ)
    {t : dckLocalForm k C ζ ⊗[k] dckLocalForm k C ζ}
    (ht : localTensorVal k C ζ t =
      comul (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) x) :
    comulLocal hC hζ x = localTensorMk k C ζ t :=
  localTensorMk_congr hC hζ ((comul_mem_range_localTensorVal x.2).choose_spec.trans ht.symm)

/-- Elements with the same class have the same reduced coproduct. -/
theorem comulLocal_congr {x y : dckLocalForm k C ζ}
    (h : dckLocalMk k C ζ x = dckLocalMk k C ζ y) :
    comulLocal hC hζ x = comulLocal hC hζ y := by
  obtain ⟨z, hz, e⟩ := exists_eq_smul_of_dckLocalMk_eq_zero (x := x - y)
    (by rw [map_sub, h, sub_self])
  obtain ⟨t, ht⟩ := comul_mem_range_localTensorVal hz
  rw [← sub_eq_zero, ← map_sub, comulLocal_eq hC hζ (x - y)
    (t := (localSMul ⟨_, paramSub_mem_regularAt⟩ 1 ⊗ₜ 1) * t) (by
      rw [localTensorVal_localSMul, ht, e, map_smul]),
    localTensorMk_localSMul, evalAt_paramSub, zero_smul]

/-- **The coproduct of `U_ζ`.** -/
def comulSpec : deConciniKacSpecialization k C ζ →ₐ[k]
    deConciniKacSpecialization k C ζ ⊗[k]
      deConciniKacSpecialization k C ζ where
  toFun u := comulLocal hC hζ (dckLocalMk_surjective u).choose
  map_one' := by
    rw [comulLocal_congr hC hζ ((dckLocalMk_surjective _).choose_spec.trans (map_one _).symm),
      map_one]
  map_mul' u u' := by
    rw [comulLocal_congr hC hζ ((dckLocalMk_surjective (u * u')).choose_spec.trans (by
      rw [map_mul, (dckLocalMk_surjective u).choose_spec,
        (dckLocalMk_surjective u').choose_spec] :
        u * u' = dckLocalMk k C ζ ((dckLocalMk_surjective u).choose *
          (dckLocalMk_surjective u').choose))), map_mul]
  map_zero' := by
    rw [comulLocal_congr hC hζ ((dckLocalMk_surjective _).choose_spec.trans (map_zero _).symm),
      map_zero]
  map_add' u u' := by
    rw [comulLocal_congr hC hζ ((dckLocalMk_surjective (u + u')).choose_spec.trans (by
      rw [map_add, (dckLocalMk_surjective u).choose_spec,
        (dckLocalMk_surjective u').choose_spec] :
        u + u' = dckLocalMk k C ζ ((dckLocalMk_surjective u).choose +
          (dckLocalMk_surjective u').choose))), map_add]
  commutes' c := by
    rw [comulLocal_congr hC hζ ((dckLocalMk_surjective _).choose_spec.trans
      ((dckLocalMk k C ζ).commutes c).symm), AlgHom.commutes]

/-- The coproduct of a class is the reduction of the coproduct. -/
theorem comulSpec_mk (x : dckLocalForm k C ζ) :
    comulSpec hC hζ (dckLocalMk k C ζ x) = comulLocal hC hζ x :=
  comulLocal_congr hC hζ (dckLocalMk_surjective _).choose_spec

/-- `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
@[simp]
theorem comulSpec_E (i : I) :
    comulSpec hC hζ (deConciniKacSpecialization.E k C ζ i) =
      deConciniKacSpecialization.E k C ζ i ⊗ₜ
          deConciniKacSpecialization.K k C ζ
            ((RootDatum.rootLattice C).root i) +
        1 ⊗ₜ deConciniKacSpecialization.E k C ζ i := by
  rw [← dckLocalMk_localE, comulSpec_mk, comulLocal_eq hC hζ _
    (t := localE C ζ i ⊗ₜ localK C ζ ((RootDatum.rootLattice C).root i) + 1 ⊗ₜ localE C ζ i)
    (by simp [coe_localE, coe_localK])]
  simp [dckLocalMk_localK]

/-- `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
@[simp]
theorem comulSpec_F (i : I) :
    comulSpec hC hζ (deConciniKacSpecialization.F k C ζ i) =
      deConciniKacSpecialization.F k C ζ i ⊗ₜ 1 +
        deConciniKacSpecialization.K k C ζ
            (-(RootDatum.rootLattice C).root i) ⊗ₜ
          deConciniKacSpecialization.F k C ζ i := by
  rw [← dckLocalMk_localF, comulSpec_mk, comulLocal_eq hC hζ _
    (t := localF C ζ i ⊗ₜ 1 + localK C ζ (-(RootDatum.rootLattice C).root i) ⊗ₜ localF C ζ i)
    (by simp [coe_localF, coe_localK])]
  simp [dckLocalMk_localK]

/-- `Δ K_μ = K_μ ⊗ K_μ`. -/
@[simp]
theorem comulSpec_K (μ : I →₀ ℤ) :
    comulSpec hC hζ (deConciniKacSpecialization.K k C ζ μ) =
      deConciniKacSpecialization.K k C ζ μ ⊗ₜ
        deConciniKacSpecialization.K k C ζ μ := by
  rw [← dckLocalMk_localK, comulSpec_mk, comulLocal_eq hC hζ _
    (t := localK C ζ μ ⊗ₜ localK C ζ μ) (by simp [coe_localK])]
  simp

/-- **Coassociativity.** -/
theorem comulSpec_coassoc :
    (Algebra.TensorProduct.assoc k k k _ _ _).toAlgHom.comp
        ((Algebra.TensorProduct.map (comulSpec hC hζ) (.id k _)).comp (comulSpec hC hζ)) =
      (Algebra.TensorProduct.map (.id k _) (comulSpec hC hζ)).comp (comulSpec hC hζ) := by
  refine AlgHom.ext_of_adjoin_eq_top
    (deConciniKacSpecialization.adjoin_eq_top k C ζ) ?_
  rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩) <;>
    simp [TensorProduct.tmul_add, TensorProduct.add_tmul, Algebra.TensorProduct.one_def, add_assoc]

/-- The counit is a left unit for the coproduct. -/
theorem counitSpec_rTensor :
    (Algebra.TensorProduct.map (counitSpec k C ζ) (.id k _)).comp (comulSpec hC hζ) =
      (Algebra.TensorProduct.lid k
        (deConciniKacSpecialization k C ζ)).symm := by
  refine AlgHom.ext_of_adjoin_eq_top
    (deConciniKacSpecialization.adjoin_eq_top k C ζ) ?_
  rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩) <;> simp

/-- The counit is a right unit for the coproduct. -/
theorem counitSpec_lTensor :
    (Algebra.TensorProduct.map (.id k _) (counitSpec k C ζ)).comp (comulSpec hC hζ) =
      (Algebra.TensorProduct.rid k k
        (deConciniKacSpecialization k C ζ)).symm := by
  refine AlgHom.ext_of_adjoin_eq_top
    (deConciniKacSpecialization.adjoin_eq_top k C ζ) ?_
  rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩) <;> simp

/-- **The coproduct and the divided commutators.** If the class of `x` is central and its
coproduct is `∑ a_i ⊗ b_i` with central classes, then on a class whose coproduct is central
the derivation of `x` is carried to `∑ (ad a_i ⊗ b_i + a_i ⊗ ad b_i)`. -/
theorem comulSpec_dckAd {x : dckLocalForm k C ζ}
    (hx : dckLocalMk k C ζ x ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    {ι : Type*} (s : Finset ι) (a b : ι → dckLocalForm k C ζ)
    (ha : ∀ i, dckLocalMk k C ζ (a i) ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (hb : ∀ i, dckLocalMk k C ζ (b i) ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (hab : comulSpec hC hζ (dckLocalMk k C ζ x) =
      ∑ i ∈ s, dckLocalMk k C ζ (a i) ⊗ₜ dckLocalMk k C ζ (b i))
    {u : deConciniKacSpecialization k C ζ}
    (hu : comulSpec hC hζ u ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ ⊗[k]
        deConciniKacSpecialization k C ζ)) :
    comulSpec hC hζ (dckAd x hx u) = ∑ i ∈ s,
      (TensorProduct.map (dckAd (a i) (ha i))
          (LinearMap.mulLeft k (dckLocalMk k C ζ (b i))) (comulSpec hC hζ u) +
        TensorProduct.map (LinearMap.mulLeft k (dckLocalMk k C ζ (a i)))
          (dckAd (b i) (hb i)) (comulSpec hC hζ u)) := by
  obtain ⟨y, rfl⟩ := dckLocalMk_surjective u
  obtain ⟨z, hz, e⟩ := exists_dckPoisson (x := x) (y := y)
    (Subalgebra.mem_center_iff.1 hx _).symm
  obtain ⟨t, ht⟩ := comul_mem_range_localTensorVal x.2
  obtain ⟨t', ht'⟩ := comul_mem_range_localTensorVal y.2
  rw [comulSpec_mk, comulLocal_eq hC hζ y ht'] at hu
  rw [comulSpec_mk, comulLocal_eq hC hζ x ht] at hab
  have hcomm : ∀ i, ∀ w : dckLocalForm k C ζ ⊗[k] dckLocalForm k C ζ,
      ∃ r : dckLocalForm k C ζ ⊗[k] dckLocalForm k C ζ,
        localTensorVal k C ζ ((a i ⊗ₜ b i) * w - w * (a i ⊗ₜ b i)) =
            paramSub ζ • localTensorVal k C ζ r ∧
        localTensorMk k C ζ r =
          TensorProduct.map (dckAd (a i) (ha i))
              (LinearMap.mulLeft k (dckLocalMk k C ζ (b i))) (localTensorMk k C ζ w) +
            TensorProduct.map (LinearMap.mulLeft k (dckLocalMk k C ζ (a i)))
              (dckAd (b i) (hb i)) (localTensorMk k C ζ w) := by
    intro i w
    induction w with
    | zero => exact ⟨0, by simp, by simp⟩
    | tmul c d =>
      obtain ⟨p, hp, ep⟩ := exists_dckPoisson (x := a i) (y := c)
        (Subalgebra.mem_center_iff.1 (ha i) _).symm
      obtain ⟨q, hq, eq⟩ := exists_dckPoisson (x := b i) (y := d)
        (Subalgebra.mem_center_iff.1 (hb i) _).symm
      refine ⟨p ⊗ₜ (b i * d) + (c * a i) ⊗ₜ q, ?_, ?_⟩
      · simp only [map_sub, map_add, localTensorVal_tmul, MulMemClass.coe_mul,
          Algebra.TensorProduct.tmul_mul_tmul, smul_add, TensorProduct.smul_tmul', ← hp]
        rw [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, ← hq, TensorProduct.sub_tmul,
          TensorProduct.tmul_sub]
        abel
      · simp only [map_add, localTensorMk_tmul, map_mul, TensorProduct.map_tmul,
          LinearMap.mulLeft_apply, dckAd_mk, ep, eq,
          ← Subalgebra.mem_center_iff.1 (ha i) (dckLocalMk k C ζ c)]
    | add c d hc hd =>
      obtain ⟨r, hr, hr'⟩ := hc
      obtain ⟨r', hr2, hr2'⟩ := hd
      refine ⟨r + r', ?_, ?_⟩
      · rw [mul_add, add_mul, add_sub_add_comm, map_add, hr, hr2, map_add, smul_add]
      · rw [map_add (localTensorMk k C ζ), hr', hr2', map_add (localTensorMk k C ζ), map_add,
          map_add]
        abel
  choose r hr hr' using fun i => hcomm i t'
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : dckLocalForm k C ζ ⊗[k] dckLocalForm k C ζ,
      localTensorVal k C ζ t = localTensorVal k C ζ (∑ i ∈ s, a i ⊗ₜ b i) +
        paramSub ζ • localTensorVal k C ζ t₀ := by
    obtain ⟨t₀, ht₀⟩ := exists_eq_smul_of_localTensorMk_eq_zero
      (t := t - ∑ i ∈ s, a i ⊗ₜ b i) (by simp [hab])
    exact ⟨t₀, by rw [← ht₀, map_sub, add_sub_cancel]⟩
  rw [dckAd_mk, e, comulSpec_mk, comulSpec_mk, comulLocal_eq hC hζ y ht',
    comulLocal_eq hC hζ z (t := ∑ i ∈ s, r i + (t₀ * t' - t' * t₀)) ?_]
  · rw [map_add, map_sum, map_sub, map_mul, map_mul,
      Subalgebra.mem_center_iff.1 hu (localTensorMk k C ζ t₀), sub_self, add_zero]
    exact Finset.sum_congr rfl fun i _ => hr' i
  · refine smul_right_injective _ (paramSub_ne_zero (ζ := ζ))
      (?_ : paramSub ζ • _ = paramSub ζ • _)
    rw [← map_smul (comul (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)), ← hz,
      map_sub, map_mul, map_mul, ← ht, ← ht', ht₀, map_add, map_sum, smul_add, Finset.smul_sum,
      ← Finset.sum_congr rfl (fun i _ => hr i), ← map_sum]
    simp only [map_sub, map_mul, map_sum, smul_sub, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_sub_distrib, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    abel

/-- **The coproduct respects the bracket of the centre.** -/
theorem comulSpec_centreBracket {a b : deConciniKacSpecialization k C ζ}
    (ha : a ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (hb : b ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a₁ a₂ : ι → deConciniKacSpecialization k C ζ)
    (b₁ b₂ : κ → deConciniKacSpecialization k C ζ)
    (ha₁ : ∀ i, a₁ i ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (ha₂ : ∀ i, a₂ i ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (hb₁ : ∀ j, b₁ j ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (hb₂ : ∀ j, b₂ j ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (hab : comulSpec hC hζ a = ∑ i ∈ s, a₁ i ⊗ₜ a₂ i)
    (hbb : comulSpec hC hζ b = ∑ j ∈ t, b₁ j ⊗ₜ b₂ j) :
    comulSpec hC hζ (centreBracket a b) = ∑ i ∈ s, ∑ j ∈ t,
      (centreBracket (a₁ i) (b₁ j) ⊗ₜ (a₂ i * b₂ j) +
        (a₁ i * b₁ j) ⊗ₜ centreBracket (a₂ i) (b₂ j)) := by
  obtain ⟨x, rfl⟩ := dckLocalMk_surjective a
  choose c₁ hc₁ using fun i => dckLocalMk_surjective (a₁ i)
  choose c₂ hc₂ using fun i => dckLocalMk_surjective (a₂ i)
  have hu : comulSpec hC hζ b ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ ⊗[k]
        deConciniKacSpecialization k C ζ) := by
    rw [hbb]
    refine sum_mem fun j _ => Subalgebra.mem_center_iff.2 fun w => ?_
    induction w with
    | zero => simp
    | tmul u v => rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Subalgebra.mem_center_iff.1 (hb₁ j) u, Subalgebra.mem_center_iff.1 (hb₂ j) v]
    | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  rw [centreBracket_eq_dckAd ha hb, comulSpec_dckAd hC hζ ha s c₁ c₂
    (fun i => by rw [hc₁]; exact ha₁ i) (fun i => by rw [hc₂]; exact ha₂ i)
    (by simp only [hc₁, hc₂]; exact hab) hu, hbb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, ← centreBracket_eq_dckAd (x := c₁ i) _ (hb₁ j),
    ← centreBracket_eq_dckAd (x := c₂ i) _ (hb₂ j), hc₁, hc₂]

variable {l : ℕ} (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hprim : IsPrimitiveRoot (ζ : k) l)
include hl hodd hd hprim

omit [Fintype I] [DecidableEq I] hC hζ hl in
/-- `ζ_i ^ 2` has order `l`. -/
theorem isPrimitiveRoot_pow_two_mul_d (i : I) :
    IsPrimitiveRoot ((ζ ^ (2 * (C.d i : ℤ)) : kˣ) : k) l := by
  rw [show (2 * (C.d i : ℤ)) = ((2 * C.d i : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    Units.val_pow_eq_pow_val]
  exact hprim.pow_of_coprime _ (Nat.Coprime.mul_left
    (Nat.coprime_two_left.mpr hodd) (hd i).symm)

/-- `Δ E_i^l = E_i^l ⊗ K_i^l + 1 ⊗ E_i^l`. -/
theorem comulSpec_E_pow (i : I) :
    comulSpec hC hζ (deConciniKacSpecialization.E k C ζ i ^ l) =
      (deConciniKacSpecialization.E k C ζ i ^ l) ⊗ₜ
          (deConciniKacSpecialization.K k C ζ
            ((RootDatum.rootLattice C).root i) ^ l) +
        1 ⊗ₜ (deConciniKacSpecialization.E k C ζ i ^ l) := by
  rw [map_pow, comulSpec_E, add_comm, QOscillator.add_pow_of_isPrimitiveRoot
    (p := ((ζ ^ (2 * (C.d i : ℤ)) : kˣ) : k)) _
    (isPrimitiveRoot_pow_two_mul_d hodd hd hprim i) (by omega),
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, add_comm]
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    deConciniKacSpecialization.K_mul_E, TensorProduct.tmul_smul, pairing_root_self]

/-- `Δ F_i^l = F_i^l ⊗ 1 + K_i^{-l} ⊗ F_i^l`. -/
theorem comulSpec_F_pow (i : I) :
    comulSpec hC hζ (deConciniKacSpecialization.F k C ζ i ^ l) =
      (deConciniKacSpecialization.F k C ζ i ^ l) ⊗ₜ 1 +
        (deConciniKacSpecialization.K k C ζ
            (-(RootDatum.rootLattice C).root i) ^ l) ⊗ₜ
          (deConciniKacSpecialization.F k C ζ i ^ l) := by
  rw [map_pow, comulSpec_F, QOscillator.add_pow_of_isPrimitiveRoot
    (p := ((ζ ^ (2 * (C.d i : ℤ)) : kˣ) : k)) _
    (isPrimitiveRoot_pow_two_mul_d hodd hd hprim i) (by omega),
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    deConciniKacSpecialization.K_mul_F, TensorProduct.smul_tmul', map_neg, neg_neg,
    pairing_root_self]

end TensorForm

end Uq

end QuantumGroup

end
