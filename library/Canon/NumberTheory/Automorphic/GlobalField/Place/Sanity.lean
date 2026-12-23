import Canon.NumberTheory.Automorphic.GlobalField.Place
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

open scoped RestrictedProduct NumberField

noncomputable section

namespace PlaceSanity

variable {V : Type*} [Finite V] {R : Type*} [Field R] {C : Type*} [SetLike C R]
  [SubringClass C R] (O : C)

/-- The constant adèle `(q)_v` over a finite index set. -/
def constAdele (q : R) : Πʳ _ : V, [R, O] :=
  ⟨fun _ => q, by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot⟩

/-- The constant idèle `(q)_v`, `q ≠ 0`, over a finite index set. -/
def constUnit (q : R) (hq : q ≠ 0) : (Πʳ _ : V, [R, O])ˣ where
  val := constAdele O q
  inv := constAdele O q⁻¹
  val_inv := Subtype.ext <| funext fun _ => mul_inv_cancel₀ hq
  inv_val := Subtype.ext <| funext fun _ => inv_mul_cancel₀ hq

/-- Transfer: if `ℤ[x]` is the image of an injective `P → F` whose integral elements lie in its
image, then `y ∈ O_F(x)` iff `y` is integral over `P`. -/
lemma mem_ringOfIntegers_iff_of_range {F : Type*} [Field F] (x : F) {P : Type*} [CommRing P]
    [Algebra P F] (hι : Function.Injective (algebraMap P F))
    (h1 : ∀ q : P, algebraMap P F q ∈ Subring.closure {x})
    (h2 : ∀ a ∈ Subring.closure {x}, a ∈ (algebraMap P F).range)
    (hP : ∀ y : F, IsIntegral P y → y ∈ (algebraMap P F).range) (y : F) :
    y ∈ GlobalField.ringOfIntegers F x ↔ IsIntegral P y := by
  set A := Algebra.adjoin ℤ ({x} : Set F)
  set ι := algebraMap P F
  have h1' (q : P) : ι q ∈ A :=
    Subring.closure_le (t := A.toSubring).2 (Set.singleton_subset_iff.2
      (Algebra.self_mem_adjoin_singleton ℤ x)) (h1 q)
  have h2' (a : F) (ha : a ∈ A) : a ∈ ι.range := by
    refine h2 a ?_
    induction ha using Algebra.adjoin_induction with
    | mem z hz => exact Subring.subset_closure hz
    | algebraMap z => rw [eq_intCast]; exact intCast_mem _ z
    | add z w _ _ hz hw => exact add_mem hz hw
    | mul z w _ _ hz hw => exact mul_mem hz hw
  let e : P ≃+* ι.range := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hι)
  let φ : A →+* P := e.symm.toRingHom.comp (Subring.inclusion (S := A.toSubring)
    (T := ι.range) fun a ha => h2' a ha)
  let : Algebra A P := φ.toAlgebra
  have : IsScalarTower A P F := IsScalarTower.of_algebraMap_eq fun a => by
    change (a : F) = ι (e.symm ⟨a, h2' a a.2⟩)
    exact congrArg Subtype.val (e.apply_symm_apply ⟨a, h2' a a.2⟩).symm
  change IsIntegral A y ↔ IsIntegral P y
  refine ⟨fun h => h.tower_top, fun h => ?_⟩
  obtain ⟨q, rfl⟩ := hP y h
  exact isIntegral_algebraMap (R := A) (x := ⟨ι q, h1' q⟩)

end PlaceSanity

open PlaceSanity

/-- `O_F` for `x = 0` is the integral closure of `ℤ`: `y ∈ O_F ↔ y` is integral over `ℤ`.
Catalogue: nt-def-ring-of-integers-of-a-global-field. -/
theorem mem_ringOfIntegers_zero_iff {F : Type*} [Field F] (y : F) :
    y ∈ GlobalField.ringOfIntegers F 0 ↔ IsIntegral ℤ y := by
  have : Algebra.IsIntegral ℤ (Algebra.adjoin ℤ ({0} : Set F)) :=
    Algebra.IsIntegral.adjoin fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]; exact isIntegral_zero
  exact ⟨fun h => isIntegral_trans y h, fun h => h.tower_top⟩

/-- For a number field `K`, `O_K` (with `x = 0`) is Mathlib's `𝓞 K`.
Catalogue: nt-def-ring-of-integers-of-a-global-field. -/
theorem mem_ringOfIntegers_zero_iff_exists {K : Type*} [Field K] [NumberField K] (y : K) :
    y ∈ GlobalField.ringOfIntegers K 0 ↔ ∃ z : 𝓞 K, (z : K) = y := by
  rw [mem_ringOfIntegers_zero_iff]
  exact ⟨fun h => ⟨⟨y, h⟩, rfl⟩, fun ⟨z, hz⟩ => hz ▸ NumberField.RingOfIntegers.isIntegral_coe z⟩

/-- `O_ℚ = ℤ`.
Catalogue: nt-def-ring-of-integers-of-a-global-field. -/
theorem ringOfIntegers_rat : GlobalField.ringOfIntegers ℚ 0 = (Int.castRingHom ℚ).range := by
  ext y
  rw [mem_ringOfIntegers_zero_iff, IsIntegrallyClosed.isIntegral_iff, RingHom.mem_range]
  simp only [algebraMap_int_eq]

/-- `1/2 ∉ O_ℚ`.
Catalogue: nt-def-ring-of-integers-of-a-global-field. -/
theorem half_not_mem_ringOfIntegers_rat : (1 / 2 : ℚ) ∉ GlobalField.ringOfIntegers ℚ 0 := by
  rw [ringOfIntegers_rat]
  rintro ⟨z, hz⟩
  rw [eq_intCast] at hz
  have h : ((2 * z : ℤ) : ℚ) = 1 := by push_cast; rw [hz]; norm_num
  have : 2 * z = 1 := by exact_mod_cast h
  omega

/-- `x ∈ O_F(x)`: the chosen element is integral over `ℤ[x]` (the definition depends on `x`).
Catalogue: nt-def-ring-of-integers-of-a-global-field. -/
theorem mem_ringOfIntegers_self {F : Type*} [Field F] (x : F) :
    x ∈ GlobalField.ringOfIntegers F x :=
  isIntegral_algebraMap (R := Algebra.adjoin ℤ ({x} : Set F)) (x := ⟨x, Algebra.subset_adjoin rfl⟩)

/-- `O_ℚ(1/2) ≠ O_ℚ(0)`: the choice of `x` changes the ring (`1/2 ∈ ℤ[1/2]`, `1/2 ∉ ℤ`).
Catalogue: nt-def-ring-of-integers-of-a-global-field. -/
theorem ringOfIntegers_rat_half_ne_zero :
    GlobalField.ringOfIntegers ℚ (1 / 2) ≠ GlobalField.ringOfIntegers ℚ 0 := fun h =>
  half_not_mem_ringOfIntegers_rat (h ▸ mem_ringOfIntegers_self (1 / 2 : ℚ))

/-- Agreement (function-field case): for `F = F_p(X)` and `x = X`, `O_F` is Mathlib's
`FunctionField.ringOfIntegers F_p F_p(X)`, the integral closure of `F_p[X]` (so `F_p[X]`).
Catalogue: nt-def-ring-of-integers-of-a-global-field. -/
theorem ringOfIntegers_ratFunc_X (p : ℕ) [Fact p.Prime] :
    GlobalField.ringOfIntegers (RatFunc (ZMod p)) RatFunc.X =
      (FunctionField.ringOfIntegers (ZMod p) (RatFunc (ZMod p))).toSubring := by
  ext y
  refine (mem_ringOfIntegers_iff_of_range _ (IsFractionRing.injective _ _) (fun q => ?_)
    (fun a ha => ?_) (fun z hz => IsIntegrallyClosed.isIntegral_iff.1 hz) y).trans Iff.rfl
  · induction q using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | monomial n c =>
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_intCast, map_mul, map_pow,
        map_intCast, RatFunc.algebraMap_X]
      exact mul_mem (intCast_mem _ k) (pow_mem (Subring.subset_closure (Set.mem_singleton _)) n)
  · induction ha using Subring.closure_induction with
    | mem z hz => rw [Set.mem_singleton_iff.1 hz]; exact ⟨Polynomial.X, RatFunc.algebraMap_X⟩
    | zero => exact zero_mem _
    | one => exact one_mem _
    | add z w _ _ hz hw => exact add_mem hz hw
    | neg z _ hz => exact neg_mem hz
    | mul z w _ _ hz hw => exact mul_mem hz hw

/-- The `p`-adic place of `ℚ` is finite for `O_ℚ = ℤ`.
Catalogue: nt-def-finite-place-and-infinite-place. -/
theorem isFinitePlaceFor_padic (p : ℕ) [Fact p.Prime] :
    (Rat.AbsoluteValue.padic p).IsFinitePlaceFor (GlobalField.ringOfIntegers ℚ 0) := by
  intro a ha
  rw [ringOfIntegers_rat] at ha
  obtain ⟨z, rfl⟩ := ha
  rw [eq_intCast]
  exact Rat.AbsoluteValue.padic_le_one p z

/-- Non-instance: the `p`-adic place of `ℚ` is not infinite for `O_ℚ = ℤ`.
Catalogue: nt-def-finite-place-and-infinite-place. -/
theorem not_isInfinitePlaceFor_padic (p : ℕ) [Fact p.Prime] :
    ¬ (Rat.AbsoluteValue.padic p).IsInfinitePlaceFor (GlobalField.ringOfIntegers ℚ 0) :=
  fun h => h (isFinitePlaceFor_padic p)

/-- The archimedean place of `ℚ` is infinite for `O_ℚ = ℤ` (`|2|_∞ = 2 > 1`).
Catalogue: nt-def-finite-place-and-infinite-place. -/
theorem isInfinitePlaceFor_real :
    Rat.AbsoluteValue.real.IsInfinitePlaceFor (GlobalField.ringOfIntegers ℚ 0) := by
  intro h
  have h2 := h 2 (by rw [ringOfIntegers_rat]; exact ⟨2, by norm_num⟩)
  rw [Rat.AbsoluteValue.real_eq_abs] at h2
  norm_num at h2

/-- Agreement: every finite place of a number field in Mathlib's sense is finite for `𝓞 K`.
Catalogue: nt-def-finite-place-and-infinite-place. -/
theorem isFinitePlaceFor_of_isFinitePlace {K : Type*} [Field K] [NumberField K]
    {w : AbsoluteValue K ℝ} (hw : NumberField.IsFinitePlace w) :
    w.IsFinitePlaceFor (GlobalField.ringOfIntegers K 0) := by
  obtain ⟨v, rfl⟩ := hw
  intro a ha
  obtain ⟨z, rfl⟩ := (mem_ringOfIntegers_zero_iff_exists a).1 ha
  rw [NumberField.place_apply]
  exact NumberField.FinitePlace.norm_le_one (K := K) (v := v) z

/-- Agreement: every infinite place of a number field in Mathlib's sense is infinite for `𝓞 K`.
Catalogue: nt-def-finite-place-and-infinite-place. -/
theorem isInfinitePlaceFor_of_isInfinitePlace {K : Type*} [Field K] [NumberField K]
    {w : AbsoluteValue K ℝ} (hw : NumberField.IsInfinitePlace w) :
    w.IsInfinitePlaceFor (GlobalField.ringOfIntegers K 0) := by
  obtain ⟨φ, rfl⟩ := hw
  intro h
  have h2 := h (1 + 1) (add_mem (one_mem _) (one_mem _))
  rw [NumberField.place_apply, map_add, map_one, one_add_one_eq_two, Complex.norm_two] at h2
  norm_num at h2

/-- Class invariance: equivalent absolute values are finite for `O` together, so finiteness is a
property of the place (the class of `v`).
Catalogue: nt-def-finite-place-and-infinite-place. -/
theorem isFinitePlaceFor_iff_of_isEquiv {F : Type*} [Field F] (O : Subring F)
    {v w : AbsoluteValue F ℝ} (h : v.IsEquiv w) :
    v.IsFinitePlaceFor O ↔ w.IsFinitePlaceFor O :=
  forall₂_congr fun _ _ => h.le_one_iff

section AS

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] {C : V → Type*}
  [∀ v, SetLike (C v) (K v)] [∀ v, SubringClass (C v) (K v)] (O : ∀ v, C v)

/-- Degenerate: `A(S) = A` when `S` is every place.
Catalogue: nt-def-a-s-and-i-s-adeles-and-ideles-unramified-outside-s. -/
theorem integralOutside_univ : RestrictedProduct.integralOutside K O Set.univ = ⊤ :=
  eq_top_iff.2 fun _ _ v hv => absurd (Set.mem_univ v) hv

/-- Degenerate: `A(∅)` is the product `∏_v O_v`: every component is integral.
Catalogue: nt-def-a-s-and-i-s-adeles-and-ideles-unramified-outside-s. -/
theorem mem_integralOutside_empty (a : Πʳ v, [K v, O v]) :
    a ∈ RestrictedProduct.integralOutside K O ∅ ↔ ∀ v, a v ∈ O v :=
  ⟨fun h v => h v (Set.notMem_empty v), fun h v _ => h v⟩

/-- Agreement: for finite `S`, `A(S)` is the image of Mathlib's restricted product over the
principal filter, `Πʳ v, [K v, O v]_[𝓟 Sᶜ]`, under `RestrictedProduct.inclusion`.
Catalogue: nt-def-a-s-and-i-s-adeles-and-ideles-unramified-outside-s. -/
theorem coe_integralOutside_eq_range_inclusion (T : Set V) (hT : T.Finite) :
    (RestrictedProduct.integralOutside K O T : Set (Πʳ v, [K v, O v])) =
      Set.range (RestrictedProduct.inclusion K (fun v => (O v : Set (K v)))
        (Filter.le_principal_iff.2 hT.compl_mem_cofinite)) := by
  rw [RestrictedProduct.range_inclusion]
  ext a
  exact Filter.eventually_principal.symm

end AS

/-- The integers `ℤ ⊆ ℚ`, the integral subring of the toy adèle ring. -/
abbrev intSubring : Subring ℚ := (Int.castRingHom ℚ).range

/-- `(1/2, 1/2) ∉ A({true})` in `∏_{Bool} [ℚ, ℤ]`: the condition bites outside `S`.
Catalogue: nt-def-a-s-and-i-s-adeles-and-ideles-unramified-outside-s. -/
theorem half_not_mem_integralOutside :
    constAdele (V := Bool) intSubring (1 / 2) ∉
      RestrictedProduct.integralOutside (fun _ : Bool => ℚ) (fun _ => intSubring) {true} := by
  intro h
  have h' := h false (by simp only [Set.mem_singleton_iff, Bool.false_eq_true, not_false_eq_true])
  exact half_not_mem_ringOfIntegers_rat (ringOfIntegers_rat ▸ h')

/-- `(-1, -1) ∈ I(∅)`: a unit of `ℤ` everywhere (so `I(S)` is not ⸢trivial outside `S`⸣).
Catalogue: nt-def-a-s-and-i-s-adeles-and-ideles-unramified-outside-s. -/
theorem neg_one_mem_unitsIntegralOutside :
    constUnit (V := Bool) intSubring (-1) (by norm_num) ∈
      RestrictedProduct.unitsIntegralOutside (fun _ : Bool => ℚ) (fun _ => intSubring) ∅ :=
  ⟨fun _ _ => show ∃ z : ℤ, Int.castRingHom ℚ z = -1 from ⟨-1,
      by simp only [Int.reduceNeg, eq_intCast, Int.cast_neg, Int.cast_one]⟩,
    fun _ _ => show ∃ z : ℤ, Int.castRingHom ℚ z = (-1)⁻¹ from ⟨-1,
      by simp only [Int.reduceNeg, eq_intCast, Int.cast_neg, Int.cast_one, inv_neg, inv_one]⟩⟩

/-- `(2, 2) ∉ I(∅)`: `|2|_v ≤ 1` but `|2|_v ≠ 1` (`1/2 ∉ ℤ`); `I(S)` is not `Aˣ ∩ A(S)`.
Catalogue: nt-def-a-s-and-i-s-adeles-and-ideles-unramified-outside-s. -/
theorem two_not_mem_unitsIntegralOutside :
    constUnit (V := Bool) intSubring 2 (by norm_num) ∉
      RestrictedProduct.unitsIntegralOutside (fun _ : Bool => ℚ) (fun _ => intSubring) ∅ := by
  intro h
  have h' : (2 : ℚ)⁻¹ ∈ GlobalField.ringOfIntegers ℚ 0 :=
    ringOfIntegers_rat ▸ h.2 true (Set.notMem_empty _)
  exact half_not_mem_ringOfIntegers_rat (by rw [one_div]; exact h')

section Decomposition

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] {C : V → Type*}
  [∀ v, SetLike (C v) (K v)] [∀ v, SubringClass (C v) (K v)] (O : ∀ v, C v) (T : Set V)
  (a : (Πʳ v, [K v, O v])ˣ)

open Classical in
/-- `a = a_S · â_S`.
Catalogue: nt-con-decomposition-of-an-idele-relative-to-a-finite-set-of-places. -/
theorem unitsRestrict_mul_unitsRestrict_compl :
    RestrictedProduct.unitsRestrict K O T a * RestrictedProduct.unitsRestrict K O Tᶜ a = a := by
  refine Units.ext ?_
  ext v
  show (if v ∈ T then (a : Πʳ v, [K v, O v]) v else 1) *
    @ite _ (v ∈ Tᶜ) (Classical.propDecidable _) ((a : Πʳ v, [K v, O v]) v) 1 =
      (a : Πʳ v, [K v, O v]) v
  by_cases hv : v ∈ T
  · rw [if_pos hv, if_neg (show v ∉ Tᶜ from not_not_intro hv), mul_one]
  · rw [if_neg hv, if_pos (show v ∈ Tᶜ from hv), one_mul]

open Classical in
/-- `a_S ∈ I_S`: the `S`-part is trivial outside `S`.
Catalogue: nt-con-decomposition-of-an-idele-relative-to-a-finite-set-of-places. -/
theorem unitsRestrict_mem_unitsSupportedIn :
    RestrictedProduct.unitsRestrict K O T a ∈ RestrictedProduct.unitsSupportedIn K O T :=
  fun v hv => show (if v ∈ T then (a : Πʳ v, [K v, O v]) v else 1) = 1 from if_neg hv

open Classical in
/-- Uniqueness: if `a = b c` with `b ∈ I_S` and `c` trivial on `S`, then `b = a_S`.
Catalogue: nt-con-decomposition-of-an-idele-relative-to-a-finite-set-of-places. -/
theorem eq_unitsRestrict_of_mul_eq {b c : (Πʳ v, [K v, O v])ˣ}
    (hb : b ∈ RestrictedProduct.unitsSupportedIn K O T)
    (hc : c ∈ RestrictedProduct.unitsSupportedIn K O Tᶜ) (h : b * c = a) :
    b = RestrictedProduct.unitsRestrict K O T a := by
  subst h
  refine Units.ext ?_
  ext v
  show (b : Πʳ v, [K v, O v]) v =
    if v ∈ T then (b : Πʳ v, [K v, O v]) v * (c : Πʳ v, [K v, O v]) v else 1
  by_cases hv : v ∈ T
  · have hcv : (c : Πʳ v, [K v, O v]) v = 1 := hc v (not_not_intro hv)
    rw [if_pos hv, hcv, mul_one]
  · rw [if_neg hv]
    exact hb v hv

end Decomposition

section Congruence

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] {C : V → Type*}
  [∀ v, SetLike (C v) (K v)] [∀ v, SubringClass (C v) (K v)] (O : ∀ v, C v)
  [∀ v, IsLocalRing (O v)]

/-- Characterisation: `a ∈ I_D^S` iff for every `p ∈ S`, `a_p = u` for a unit `u ∈ O_p^×`
with `u ≡ 1 mod 𝔪_p^{m_p}`.
Catalogue: nt-def-idele-congruence-subgroup-i-d-s. -/
theorem mem_unitsCongruenceSubgroup_iff (D : V →₀ ℕ) (T : Set V) (a : (Πʳ v, [K v, O v])ˣ) :
    a ∈ RestrictedProduct.unitsCongruenceSubgroup K O D T ↔
      ∀ v ∈ T, ∃ u : (O v)ˣ,
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal (O v) ^ D v) (u : O v) = 1 ∧
          ((u : O v) : K v) = (a : Πʳ v, [K v, O v]) v := by
  simp only [RestrictedProduct.unitsCongruenceSubgroup, RestrictedProduct.localCongruence,
    Subgroup.mem_iInf, Subgroup.mem_comap, Subgroup.mem_map, MonoidHom.mem_ker]
  refine forall₂_congr fun v _ => exists_congr fun u => and_congr ?_ ?_ <;> rw [Units.ext_iff] <;>
    rfl

/-- Degenerate: `I_D^∅ = I` (no condition).
Catalogue: nt-def-idele-congruence-subgroup-i-d-s. -/
theorem unitsCongruenceSubgroup_empty (D : V →₀ ℕ) :
    RestrictedProduct.unitsCongruenceSubgroup K O D ∅ = ⊤ :=
  eq_top_iff.2 fun a _ => (mem_unitsCongruenceSubgroup_iff K O D ∅ a).2 fun _ h => h.elim

end Congruence

/-- `ℤ_3` is local (as the subring `PadicInt.subring 3` of `ℚ_3`). -/
instance : IsLocalRing (PadicInt.subring 3) := inferInstanceAs (IsLocalRing ℤ_[3])

/-- An integer prime to `3` is a unit of `ℤ_3`. -/
lemma isUnit_intCast_padicInt {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) : IsUnit (k : ℤ_[3]) :=
  PadicInt.isUnit_iff.2 <| le_antisymm (PadicInt.norm_le_one _) <| not_lt.1 fun h =>
    hk (by exact_mod_cast (PadicInt.norm_int_lt_one_iff_dvd k).1 h)

/-- A multiple of `3` is not a unit of `ℤ_3`. -/
lemma not_isUnit_intCast_padicInt {k : ℤ} (hk : (3 : ℤ) ∣ k) : ¬ IsUnit (k : ℤ_[3]) := by
  rw [PadicInt.isUnit_iff]
  have := (PadicInt.norm_int_lt_one_iff_dvd (p := 3) k).2 (by exact_mod_cast hk)
  exact this.ne

/-- The divisor `D = p` (exponent `1` at the single place of the toy idèle group). -/
abbrev divisorOne : Unit →₀ ℕ := Finsupp.single () 1

/-- `-1 ∈ I_0^S`: at `D = 0` the condition is only `a_p ∈ O_p^×`.
Catalogue: nt-def-idele-congruence-subgroup-i-d-s. -/
theorem neg_one_mem_unitsCongruenceSubgroup_zero :
    constUnit (V := Unit) (PadicInt.subring 3) (-1) (by norm_num) ∈
      RestrictedProduct.unitsCongruenceSubgroup (fun _ : Unit => ℚ_[3])
        (fun _ => PadicInt.subring 3) 0 Set.univ := by
  rw [mem_unitsCongruenceSubgroup_iff]
  intro v _
  refine ⟨-1, ?_, rfl⟩
  have : Subsingleton (PadicInt.subring 3 ⧸ IsLocalRing.maximalIdeal (PadicInt.subring 3) ^
      (0 : Unit →₀ ℕ) v) :=
    Ideal.Quotient.subsingleton_iff.2 (by
      simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Ideal.one_eq_top])
  exact Subsingleton.elim _ _

/-- `-1 ∉ I_D^S` for `D = 3` in `ℤ_3`: `-1 - 1 = -2` is a unit, so `-1 ≢ 1 mod 3`.
Catalogue: nt-def-idele-congruence-subgroup-i-d-s. -/
theorem neg_one_not_mem_unitsCongruenceSubgroup :
    constUnit (V := Unit) (PadicInt.subring 3) (-1) (by norm_num) ∉
      RestrictedProduct.unitsCongruenceSubgroup (fun _ : Unit => ℚ_[3])
        (fun _ => PadicInt.subring 3) divisorOne Set.univ := by
  rw [mem_unitsCongruenceSubgroup_iff]
  intro h
  obtain ⟨u, hu1, hu2⟩ := h () (Set.mem_univ _)
  have hu : (u : PadicInt.subring 3) = ((-1 : ℤ) : PadicInt.subring 3) :=
    Subtype.ext (by rw [hu2]; simp only [constUnit, constAdele, inv_neg, inv_one,
      RestrictedProduct.mk_apply, Int.reduceNeg, Int.cast_neg, Int.cast_one, NegMemClass.coe_neg,
      OneMemClass.coe_one])
  rw [hu, divisorOne, Finsupp.single_eq_same, pow_one, ← map_one (Ideal.Quotient.mk _),
    Ideal.Quotient.eq] at hu1
  have h2 : IsUnit (((-2 : ℤ) : ℤ_[3])) := isUnit_intCast_padicInt (by decide)
  refine (IsLocalRing.mem_maximalIdeal _).1 hu1 ?_
  have e : ((-1 : ℤ) : PadicInt.subring 3) - 1 = ((-2 : ℤ) : PadicInt.subring 3) := by
    push_cast; ring
  rw [e]
  exact h2

/-- `3 ∉ I_0^S`: `3` is not a unit of `ℤ_3`, so the unit condition bites even at `D = 0`.
Catalogue: nt-def-idele-congruence-subgroup-i-d-s. -/
theorem three_not_mem_unitsCongruenceSubgroup_zero :
    constUnit (V := Unit) (PadicInt.subring 3) 3 (by norm_num) ∉
      RestrictedProduct.unitsCongruenceSubgroup (fun _ : Unit => ℚ_[3])
        (fun _ => PadicInt.subring 3) 0 Set.univ := by
  rw [mem_unitsCongruenceSubgroup_iff]
  intro h
  obtain ⟨u, -, hu2⟩ := h () (Set.mem_univ _)
  have hu : (u : PadicInt.subring 3) = ((3 : ℤ) : PadicInt.subring 3) :=
    Subtype.ext (by rw [hu2]; simp only [constUnit, constAdele, RestrictedProduct.mk_apply,
      Int.cast_ofNat]; rfl)
  have h3 : ¬ IsUnit (((3 : ℤ) : ℤ_[3])) := not_isUnit_intCast_padicInt (by decide)
  exact h3 (hu ▸ u.isUnit)

/-- `4 ∈ I_D^S` for `D = 3` in `ℤ_3`: `4` is a unit and `4 - 1 = 3 ∈ 3ℤ_3` (but not `9ℤ_3`).
Catalogue: nt-def-idele-congruence-subgroup-i-d-s. -/
theorem four_mem_unitsCongruenceSubgroup :
    constUnit (V := Unit) (PadicInt.subring 3) 4 (by norm_num) ∈
      RestrictedProduct.unitsCongruenceSubgroup (fun _ : Unit => ℚ_[3])
        (fun _ => PadicInt.subring 3) divisorOne Set.univ := by
  rw [mem_unitsCongruenceSubgroup_iff]
  intro v _
  have h4 : IsUnit (((4 : ℤ) : PadicInt.subring 3)) := isUnit_intCast_padicInt (by decide)
  refine ⟨h4.unit, ?_, by
    rw [IsUnit.unit_spec]; simp only [Int.cast_ofNat, constUnit, constAdele,
      RestrictedProduct.mk_apply]; rfl⟩
  rw [IsUnit.unit_spec, divisorOne, Finsupp.single_eq_same, pow_one,
    ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  refine (IsLocalRing.mem_maximalIdeal _).2 ?_
  have e : ((4 : ℤ) : PadicInt.subring 3) - 1 = ((3 : ℤ) : PadicInt.subring 3) := by
    push_cast; ring
  rw [e]
  exact not_isUnit_intCast_padicInt (by decide)
