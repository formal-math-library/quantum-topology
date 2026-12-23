/-
The bracket of the specialised De Concini–Kac form, computed in the local form.
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationHom
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization
import Canon.QuantumGroup.DeConciniKacBracket

/-!
# Divided commutators in the local form

If the classes in `U_ζ` of two elements `x`, `y` of the form over the functions regular at `ζ`
commute, their commutator is `(v - ζ)` times an element of the form, whose class is `dckPoisson x y`.
For central classes this is the bracket of De Concini, Kac and Procesi; for a central class of
`x` alone it gives a derivation `dckAd x` of `U_ζ`.

## Main definitions

* `Uq.dckPoisson x y`: the class of `(x y - y x) / (v - ζ)`.
* `Uq.dckAd x hx`: the derivation `u ↦ (x û - û x) / (v - ζ)` of `U_ζ`.

## Main results

* `Uq.isBracket_iff_dckPoisson`: on the centre the relation `IsBracket` is the graph of `dckPoisson`.
* `Uq.dckAd_mem_center`: the derivation preserves the centre.
* `Uq.dckAd_jacobi`: the Jacobi identity.
* `Uq.dckAd_mem_adjoin`: a subalgebra of the centre is closed under the bracket when the brackets
  of its generators lie in it.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

variable (ζ) in
/-- The element `v - ζ` of `k(v)`. -/
abbrev paramSub : RatFunc k := RatFunc.X - RatFunc.C (ζ : k)

/-- `v - ζ` does not vanish. -/
theorem paramSub_ne_zero : paramSub ζ ≠ 0 := by
  have h : paramSub ζ = algebraMap (Polynomial k) (RatFunc k)
      (Polynomial.X - Polynomial.C (ζ : k)) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)

/-- `v - ζ` is regular at `ζ`. -/
theorem paramSub_mem_regularAt : paramSub ζ ∈ regularAt k (ζ : k) := by
  have h : paramSub ζ = algebraMap (Polynomial k) (RatFunc k)
      (Polynomial.X - Polynomial.C (ζ : k)) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [h]
  exact algebraMap_mem_regularAt _

/-- A multiple of `v - ζ` in the form reduces to zero. -/
theorem dckLocalMk_eq_zero_of_eq_smul {x z : dckLocalForm k C ζ}
    (h : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      paramSub ζ • (z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) :
    dckLocalMk k C ζ x = 0 := by
  have hx : x = localSMul ⟨_, paramSub_mem_regularAt⟩ z := Subtype.ext h
  have h0 : evalAt k (ζ : k) (⟨_, paramSub_mem_regularAt⟩ : regularAt k (ζ : k)) = 0 := by
    have e : (⟨_, paramSub_mem_regularAt⟩ : regularAt k (ζ : k)) =
        ⟨_, algebraMap_mem_regularAt (Polynomial.X - Polynomial.C (ζ : k))⟩ :=
      Subtype.ext (show paramSub ζ = algebraMap (Polynomial k) (RatFunc k)
          (Polynomial.X - Polynomial.C (ζ : k)) by
        rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C])
    refine (congrArg (evalAt k (ζ : k)) e).trans ?_
    rw [evalAt_algebraMap, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  rw [hx, dckLocalMk_localSMul, h0, zero_smul]

/-- The commutator of two lifts of commuting classes is divisible by `v - ζ`. -/
theorem exists_commutator_eq_smul {x y : dckLocalForm k C ζ}
    (h : dckLocalMk k C ζ x * dckLocalMk k C ζ y = dckLocalMk k C ζ y * dckLocalMk k C ζ x) :
    ∃ z : dckLocalForm k C ζ,
      ((x * y - y * x : dckLocalForm k C ζ) :
          Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        paramSub ζ • (z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) := by
  obtain ⟨z, hz, e⟩ := exists_eq_smul_of_dckLocalMk_eq_zero (x := x * y - y * x)
    (by rw [map_sub, map_mul, map_mul, h, sub_self])
  exact ⟨⟨z, hz⟩, e⟩

open Classical in
/-- The class of `(x y - y x) / (v - ζ)`, and `0` when the classes of `x` and `y` do not
commute. -/
def dckPoisson (x y : dckLocalForm k C ζ) :
    deConciniKacSpecialization k C ζ :=
  if h : dckLocalMk k C ζ x * dckLocalMk k C ζ y = dckLocalMk k C ζ y * dckLocalMk k C ζ x then
    dckLocalMk k C ζ (exists_commutator_eq_smul h).choose
  else 0

/-- A quotient of the commutator computes `dckPoisson`. -/
theorem dckPoisson_eq {x y z : dckLocalForm k C ζ}
    (h : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) * y - y * x =
      paramSub ζ • (z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) :
    dckPoisson x y = dckLocalMk k C ζ z := by
  have hc : dckLocalMk k C ζ x * dckLocalMk k C ζ y =
      dckLocalMk k C ζ y * dckLocalMk k C ζ x := by
    rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
    exact dckLocalMk_eq_zero_of_eq_smul h
  unfold dckPoisson
  refine (dif_pos hc).trans (congrArg _ (Subtype.ext ?_))
  have e0 : ((x * y - y * x : dckLocalForm k C ζ) :
      Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      paramSub ζ • (z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) := by
    rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul, h]
  have e := ((exists_commutator_eq_smul hc).choose_spec).symm.trans e0
  exact smul_right_injective _ paramSub_ne_zero e

/-- The quotient of the commutator of two elements with commuting classes. -/
theorem exists_dckPoisson {x y : dckLocalForm k C ζ}
    (h : dckLocalMk k C ζ x * dckLocalMk k C ζ y = dckLocalMk k C ζ y * dckLocalMk k C ζ x) :
    ∃ z : dckLocalForm k C ζ,
      (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) * y - y * x =
        paramSub ζ • (z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∧
      dckPoisson x y = dckLocalMk k C ζ z := by
  obtain ⟨z, hz⟩ := exists_commutator_eq_smul h
  rw [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul] at hz
  exact ⟨z, hz, dckPoisson_eq hz⟩

/-- The divided commutator does not depend on the lift in the second argument. -/
theorem dckPoisson_congr_right {x y y' : dckLocalForm k C ζ}
    (hx : dckLocalMk k C ζ x ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (hy : dckLocalMk k C ζ y = dckLocalMk k C ζ y') : dckPoisson x y = dckPoisson x y' := by
  obtain ⟨z, hz, ez⟩ := exists_dckPoisson (x := x) (y := y)
    ((Subalgebra.mem_center_iff.1 hx _).symm)
  obtain ⟨w, hw, e⟩ := exists_eq_smul_of_dckLocalMk_eq_zero (x := y' - y)
    (by rw [map_sub, hy, sub_self])
  rw [AddSubgroupClass.coe_sub, sub_eq_iff_eq_add] at e
  obtain ⟨u, hu, eu⟩ := exists_dckPoisson (x := x) (y := ⟨w, hw⟩)
    ((Subalgebra.mem_center_iff.1 hx _).symm)
  have h1 : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) * y' - y' * x =
      paramSub ζ • ((z + localSMul ⟨_, paramSub_mem_regularAt⟩ u : dckLocalForm k C ζ) :
        Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) := by
    rw [AddMemClass.coe_add, coe_localSMul, smul_add, ← hz, ← hu, e, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  rw [ez, dckPoisson_eq h1, map_add, dckLocalMk_eq_zero_of_eq_smul
    (x := localSMul ⟨_, paramSub_mem_regularAt⟩ ⟨u, u.2⟩) (z := u) rfl, add_zero]

/-- The divided commutator is antisymmetric. -/
theorem dckPoisson_swap {x y : dckLocalForm k C ζ}
    (h : dckLocalMk k C ζ x * dckLocalMk k C ζ y = dckLocalMk k C ζ y * dckLocalMk k C ζ x) :
    dckPoisson y x = -dckPoisson x y := by
  obtain ⟨z, hz, e⟩ := exists_dckPoisson h
  rw [e, ← map_neg]
  exact dckPoisson_eq (by rw [← neg_sub, hz, NegMemClass.coe_neg, smul_neg])

/-- For a central second argument the divided commutator does not depend on the first lift. -/
theorem dckPoisson_congr_left {x x' y : dckLocalForm k C ζ}
    (hy : dckLocalMk k C ζ y ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (hx : dckLocalMk k C ζ x = dckLocalMk k C ζ x') : dckPoisson x y = dckPoisson x' y := by
  rw [dckPoisson_swap (Subalgebra.mem_center_iff.1 hy _).symm,
    dckPoisson_swap (Subalgebra.mem_center_iff.1 hy _).symm, dckPoisson_congr_right hy hx]

/-- **The derivation of `U_ζ` of an element with central class**: `u ↦ (x û - û x) / (v - ζ)`. -/
def dckAd (x : dckLocalForm k C ζ) (hx : dckLocalMk k C ζ x ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ)) :
    deConciniKacSpecialization k C ζ →ₗ[k]
      deConciniKacSpecialization k C ζ where
  toFun u := dckPoisson x (dckLocalMk_surjective u).choose
  map_add' u u' := by
    obtain ⟨y, hy⟩ : ∃ y, dckLocalMk k C ζ y = u := dckLocalMk_surjective u
    obtain ⟨y', hy'⟩ : ∃ y, dckLocalMk k C ζ y = u' := dckLocalMk_surjective u'
    obtain ⟨z, hz, e⟩ := exists_dckPoisson (x := x) (y := y)
      (Subalgebra.mem_center_iff.1 hx _).symm
    obtain ⟨z', hz', e'⟩ := exists_dckPoisson (x := x) (y := y')
      (Subalgebra.mem_center_iff.1 hx _).symm
    rw [dckPoisson_congr_right hx ((dckLocalMk_surjective u).choose_spec.trans hy.symm), e,
      dckPoisson_congr_right hx ((dckLocalMk_surjective u').choose_spec.trans hy'.symm), e',
      dckPoisson_congr_right (y' := y + y') hx ((dckLocalMk_surjective (u + u')).choose_spec.trans
        (by rw [map_add, hy, hy'])), ← map_add]
    exact dckPoisson_eq (by
      rw [AddMemClass.coe_add, AddMemClass.coe_add, smul_add, ← hz, ← hz', mul_add, add_mul]
      abel)
  map_smul' c u := by
    obtain ⟨y, hy⟩ : ∃ y, dckLocalMk k C ζ y = u := dckLocalMk_surjective u
    obtain ⟨z, hz, e⟩ := exists_dckPoisson (x := x) (y := y)
      (Subalgebra.mem_center_iff.1 hx _).symm
    rw [RingHom.id_apply,
      dckPoisson_congr_right hx ((dckLocalMk_surjective u).choose_spec.trans hy.symm), e,
      dckPoisson_congr_right (y' := c • y) hx ((dckLocalMk_surjective (c • u)).choose_spec.trans
        (by rw [map_smul, hy])), ← map_smul]
    exact dckPoisson_eq (by
      rw [SetLike.val_smul, SetLike.val_smul, smul_comm, ← hz, smul_sub, mul_smul_comm,
        smul_mul_assoc])

variable {x : dckLocalForm k C ζ} (hx : dckLocalMk k C ζ x ∈ Subalgebra.center k
  (deConciniKacSpecialization k C ζ))

/-- The derivation on the class of a given lift. -/
theorem dckAd_mk (y : dckLocalForm k C ζ) : dckAd x hx (dckLocalMk k C ζ y) = dckPoisson x y :=
  dckPoisson_congr_right hx (dckLocalMk_surjective _).choose_spec

/-- **The Leibniz rule.** -/
theorem dckAd_mul (u u' : deConciniKacSpecialization k C ζ) :
    dckAd x hx (u * u') = dckAd x hx u * u' + u * dckAd x hx u' := by
  obtain ⟨y, rfl⟩ := dckLocalMk_surjective u
  obtain ⟨y', rfl⟩ := dckLocalMk_surjective u'
  obtain ⟨z, hz, e⟩ := exists_dckPoisson (x := x) (y := y) (Subalgebra.mem_center_iff.1 hx _).symm
  obtain ⟨z', hz', e'⟩ := exists_dckPoisson (x := x) (y := y') (Subalgebra.mem_center_iff.1 hx _).symm
  rw [dckAd_mk, dckAd_mk, e, e', ← map_mul, dckAd_mk, ← map_mul, ← map_mul, ← map_add]
  refine dckPoisson_eq ?_
  rw [AddMemClass.coe_add, MulMemClass.coe_mul, MulMemClass.coe_mul, MulMemClass.coe_mul,
    smul_add, ← smul_mul_assoc, ← hz, ← mul_smul_comm, ← hz']
  noncomm_ring

/-- The derivation kills the scalars. -/
theorem dckAd_algebraMap (c : k) :
    dckAd x hx (algebraMap k (deConciniKacSpecialization k C ζ) c) = 0 := by
  have h1 := dckAd_mul hx 1 1
  have h0 : dckAd x hx 1 = 0 := by simpa using h1
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h0, smul_zero]

/-- **The derivation preserves the centre.** -/
theorem dckAd_mem_center {b : deConciniKacSpecialization k C ζ}
    (hb : b ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    dckAd x hx b ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ) := by
  rw [Subalgebra.mem_center_iff] at hb ⊢
  intro u
  have h := congrArg (dckAd x hx) (hb u)
  rw [dckAd_mul, dckAd_mul, hb (dckAd x hx u), add_comm] at h
  exact add_right_cancel h

/-- **The Jacobi identity**: the derivation of a bracket is the commutator of derivations. -/
theorem dckAd_jacobi {y z : dckLocalForm k C ζ}
    (hy : dckLocalMk k C ζ y ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (hz : dckLocalMk k C ζ z ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (h : dckLocalMk k C ζ z = dckPoisson x y)
    {b : deConciniKacSpecialization k C ζ}
    (hb : b ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    dckAd z hz b = dckAd x hx (dckAd y hy b) - dckAd y hy (dckAd x hx b) := by
  obtain ⟨w, rfl⟩ := dckLocalMk_surjective b
  obtain ⟨c, hc, ec⟩ := exists_dckPoisson (x := x) (y := y) (Subalgebra.mem_center_iff.1 hx _).symm
  obtain ⟨p, hp, ep⟩ := exists_dckPoisson (x := y) (y := w) (Subalgebra.mem_center_iff.1 hy _).symm
  obtain ⟨q, hq, eq⟩ := exists_dckPoisson (x := x) (y := w) (Subalgebra.mem_center_iff.1 hx _).symm
  obtain ⟨r, hr, er⟩ := exists_dckPoisson (x := x) (y := p) (Subalgebra.mem_center_iff.1 hx _).symm
  obtain ⟨s, hs, es⟩ := exists_dckPoisson (x := y) (y := q) (Subalgebra.mem_center_iff.1 hy _).symm
  rw [dckAd_mk, dckAd_mk, dckAd_mk, ep, eq, dckAd_mk, dckAd_mk, er, es, ← map_sub,
    dckPoisson_congr_left (x' := c) hb (h.trans ec)]
  refine dckPoisson_eq (smul_right_injective _ paramSub_ne_zero (?_ : paramSub ζ • _ = paramSub ζ • _))
  have h1 : ∀ a b : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C),
      paramSub ζ • (a * b - b * a) = (paramSub ζ • a) * b - b * (paramSub ζ • a) ∧
      paramSub ζ • (a * b - b * a) = a * (paramSub ζ • b) - (paramSub ζ • b) * a := fun a b => by
    constructor <;> rw [smul_sub, mul_smul_comm, smul_mul_assoc]
  have h2 : paramSub ζ • ((r - s : dckLocalForm k C ζ) :
      Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      ((x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) * p - p * x) -
        ((y : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) * q - q * y) := by
    rw [AddSubgroupClass.coe_sub, hr, hs, smul_sub]
  rw [h2, smul_sub (paramSub ζ) (_ - _ : Uq (RatFunc k) (genericParameter k)
    (RootDatum.rootLattice C)), (h1 _ _).1, (h1 _ _).2, (h1 _ _).2, ← hc, ← hp, ← hq]
  noncomm_ring

/-- **On the centre `IsBracket` is the graph of the divided commutator.** -/
theorem isBracket_iff_dckPoisson {y : dckLocalForm k C ζ}
    (hy : dckLocalMk k C ζ y ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    {c : deConciniKacSpecialization k C ζ} (hx : dckLocalMk k C ζ x ∈
      Subalgebra.center k (deConciniKacSpecialization k C ζ)) :
    deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ (dckLocalMk k C ζ x)
      (dckLocalMk k C ζ y) c ↔ dckPoisson x y = c := by
  have hpar : ((deConciniKacParameter k (RootDatum.rootLattice C) -
      algebraMap k (deConciniKacFormBase k (RootDatum.rootLattice C)) (ζ : k) :
        deConciniKacFormBase k (RootDatum.rootLattice C)) :
      Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      algebraMap (RatFunc k) _ (paramSub ζ) := by
    rw [map_sub, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    rfl
  have key : ∀ {a b e : deConciniKacFormBase k (RootDatum.rootLattice C)},
      a * b - b * a = (deConciniKacParameter k (RootDatum.rootLattice C) -
        algebraMap k _ (ζ : k)) * e →
      dckPoisson (Subalgebra.inclusion formBase_le_dckLocalForm a : dckLocalForm k C ζ)
        (Subalgebra.inclusion formBase_le_dckLocalForm b) =
        deConciniKacSpecialization.mk k C ζ e := fun {a b e} h => by
    rw [← dckLocalMk_inclusion e]
    refine dckPoisson_eq ?_
    rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion, Subalgebra.coe_inclusion,
      Algebra.smul_def, ← hpar, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul,
      ← AddSubgroupClass.coe_sub, ← MulMemClass.coe_mul, h]
  constructor
  · rintro ⟨a, b, e, ha, hb, rfl, h⟩
    change deConciniKacSpecialization.mk k C ζ a = _ at ha
    change deConciniKacSpecialization.mk k C ζ b = _ at hb
    change _ = deConciniKacSpecialization.mk k C ζ e
    rw [← key h]
    rw [← dckLocalMk_inclusion a] at ha
    rw [← dckLocalMk_inclusion b] at hb
    rw [dckPoisson_congr_left hy ha.symm,
      dckPoisson_congr_right (by rw [ha]; exact hx) hb.symm]
  · rintro rfl
    obtain ⟨a, ha⟩ := RingQuot.mkAlgHom_surjective k
      (deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ) (dckLocalMk k C ζ x)
    obtain ⟨b, hb⟩ := RingQuot.mkAlgHom_surjective k
      (deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ) (dckLocalMk k C ζ y)
    obtain ⟨e, he⟩ := (deConciniKacSpecialization.mk_eq_mk_iff k C ζ
      (a * b) (b * a)).mp (by
        rw [map_mul, map_mul]
        exact (congrArg₂ (· * ·) ha hb).trans ((Subalgebra.mem_center_iff.1 hx _).symm.trans
          (congrArg₂ (· * ·) hb ha).symm))
    refine ⟨a, b, e, ha, hb, ?_, he⟩
    change deConciniKacSpecialization.mk k C ζ e = _
    have ha' := (dckLocalMk_inclusion (ζ := ζ) a).trans ha
    have hb' := (dckLocalMk_inclusion (ζ := ζ) b).trans hb
    rw [← key he, dckPoisson_congr_right (by rw [ha']; exact hx) hb', dckPoisson_congr_left hy ha']

/-- **Closure under the bracket.** A derivation that maps generators of a subalgebra into the
subalgebra preserves it. -/
theorem dckAd_mem_adjoin {G : Set (deConciniKacSpecialization k C ζ)}
    (hG : ∀ g ∈ G, dckAd x hx g ∈ Algebra.adjoin k G)
    {b : deConciniKacSpecialization k C ζ}
    (hb : b ∈ Algebra.adjoin k G) : dckAd x hx b ∈ Algebra.adjoin k G := by
  induction hb using Algebra.adjoin_induction with
  | mem g hg => exact hG g hg
  | algebraMap c => rw [dckAd_algebraMap]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [dckAd_mul]; exact add_mem (mul_mem ha hb') (mul_mem ha' hb)

end Uq

end QuantumGroup
