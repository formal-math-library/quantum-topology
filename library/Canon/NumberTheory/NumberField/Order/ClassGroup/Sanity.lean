import Canon.NumberTheory.NumberField.Order.ClassGroup
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

noncomputable section

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace NumberField

section Order

/-- The subring `ℤ ⊆ K` (the bottom subring) is `ℤ`-linearly equivalent to `ℤ`, `n ↦ n·1`.
Catalogue: nt-def-order-in-a-number-field-2. -/
def botSubringEquivInt (F : Type*) [Field F] [CharZero F] : ℤ ≃ₗ[ℤ] (⊥ : Subring F) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ (⊥ : Subring F) 1)
    ⟨fun a b hab => by
      have := congrArg (fun y : (⊥ : Subring F) => (y : F)) hab
      simpa using this,
     fun x => by
      obtain ⟨n, hn⟩ := Subring.mem_bot.1 x.2
      exact ⟨n, Subtype.ext (by simpa using hn)⟩⟩

variable {K : Type*} [Field K] [NumberField K]

/-- The ring of integers `𝒪_K` is an order of `K` (the maximal one).
Catalogue: nt-def-order-in-a-number-field-2. -/
theorem isOrder_ringOfIntegers : IsOrder (integralClosure ℤ K).toSubring :=
  ⟨inferInstanceAs (Module.Finite ℤ (𝓞 K)), RingOfIntegers.rank K⟩

/-- Degenerate case `K = ℚ`: `ℤ` is an order of `ℚ`.
Catalogue: nt-def-order-in-a-number-field-2. -/
theorem isOrder_bot_rat : IsOrder (⊥ : Subring ℚ) :=
  ⟨Module.Finite.equiv (botSubringEquivInt ℚ), by
    rw [← (botSubringEquivInt ℚ).finrank_eq, Module.finrank_self, Module.finrank_self]⟩

/-- Non-instance: if `[K : ℚ] ≠ 1`, the subring `ℤ` is not an order of `K` (its rank is too small).
Catalogue: nt-def-order-in-a-number-field-2. -/
theorem not_isOrder_bot (h : Module.finrank ℚ K ≠ 1) : ¬ IsOrder (⊥ : Subring K) := fun hR =>
  h (by rw [← hR.finrank_eq, ← (botSubringEquivInt K).finrank_eq, Module.finrank_self])

end Order

section Conductor

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- `R_1 = 𝒪_K`: the order of conductor `1` is the maximal order.
Catalogue: nt-def-conductor-of-an-order. -/
theorem orderOfConductor_one : orderOfConductor K 1 = (integralClosure ℤ K).toSubring := by
  unfold orderOfConductor
  simp only [Nat.cast_one, one_mul]
  apply le_antisymm
  · rw [Subring.closure_le]
    rintro _ ⟨y, rfl⟩
    exact y.2
  · intro x hx
    exact Subring.subset_closure ⟨⟨x, hx⟩, rfl⟩

omit [NumberField K] in
/-- `R_f` is literally `ℤ + f·𝒪_K`: its elements are the `n + f·y` with `n ∈ ℤ`, `y ∈ 𝒪_K`.
Catalogue: nt-def-conductor-of-an-order. -/
theorem mem_orderOfConductor (f : ℕ) (x : K) :
    x ∈ orderOfConductor K f ↔ ∃ n : ℤ, ∃ y : 𝓞 K, x = n + f * (y : K) := by
  constructor
  · intro hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact ⟨0, y, by simp⟩
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨1, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, a, rfl⟩ := hx
      obtain ⟨m, b, rfl⟩ := hy
      exact ⟨n + m, a + b, by
        simp only [RingOfIntegers.coe_eq_algebraMap, map_add]; push_cast; ring⟩
    | neg x _ hx =>
      obtain ⟨n, a, rfl⟩ := hx
      exact ⟨-n, -a, by simp only [RingOfIntegers.coe_eq_algebraMap, map_neg]; push_cast; ring⟩
    | mul x y _ _ hx hy =>
      obtain ⟨n, a, rfl⟩ := hx
      obtain ⟨m, b, rfl⟩ := hy
      refine ⟨n * m, n * b + m * a + f * a * b, ?_⟩
      simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast, map_natCast]
      push_cast
      ring
  · rintro ⟨n, y, rfl⟩
    exact add_mem (intCast_mem _ n) (Subring.subset_closure ⟨y, rfl⟩)

omit [NumberField K] in
/-- The maximal order `𝒪_K` has conductor `1`.
Catalogue: nt-def-conductor-of-an-order. -/
theorem orderConductor_ringOfIntegers : orderConductor (integralClosure ℤ K).toSubring = 1 := by
  have h1 : 1 ∈ {f : ℕ | 0 < f ∧ (integralClosure ℤ K).toSubring = orderOfConductor K f} :=
    ⟨one_pos, orderOfConductor_one.symm⟩
  exact le_antisymm (Nat.sInf_le h1) (Nat.sInf_mem ⟨1, h1⟩).1

end Conductor

section ClassGroup

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- For `R = 𝒪_K` (as a subring of `K`) the class group `Cl(R)` is the class group of `K`.
Catalogue: nt-def-class-group. -/
theorem classGroup_ringOfIntegers :
    Nonempty (ClassGroup (integralClosure ℤ K).toSubring ≃* ClassGroup (𝓞 K)) :=
  ⟨MulEquiv.refl _⟩

end ClassGroup

section RayClassGroup

variable {K : Type*} [Field K] [NumberField K]

/-- Degenerate modulus `𝔪 = 0`: only `𝒪_K` is comaximal with `0`, so `Id(0)` is trivial.
Catalogue: nt-def-ray-class-group-3. -/
theorem idealsPrimeTo_bot : idealsPrimeTo K ⊥ = ⊥ := by
  rw [eq_bot_iff, idealsPrimeTo, Subgroup.closure_le]
  rintro I ⟨J, hIJ, hJ⟩
  rw [sup_bot_eq] at hJ
  rw [SetLike.mem_coe, Subgroup.mem_bot]
  apply Units.ext
  rw [Units.val_one, hIJ, hJ, FractionalIdeal.coeIdeal_top]

/-- `P_{𝔪,1} ⊆ Id(𝔪)`: an element `a ≡ 1 (mod 𝔪)` generates an ideal prime to `𝔪`.
Catalogue: nt-def-ray-class-group-3. -/
theorem rayPrincipalIdeals_le_idealsPrimeTo (𝔪 : Ideal (𝓞 K)) :
    rayPrincipalIdeals K 𝔪 ≤ idealsPrimeTo K 𝔪 := by
  rw [rayPrincipalIdeals, Subgroup.closure_le]
  rintro _ ⟨u, ⟨a, hua, ha⟩, rfl⟩
  refine Subgroup.subset_closure ⟨Ideal.span {a}, ?_, ?_⟩
  · rw [coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton, hua,
      RingOfIntegers.coe_eq_algebraMap]
  · have h1 : (1 : 𝓞 K) = a - (a - 1) := by ring
    rw [Ideal.eq_top_iff_one, h1]
    exact sub_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)) (Ideal.mem_sup_right ha)

/-- Modulus `𝔪 = 𝒪_K`: every fractional ideal is prime to `𝒪_K`, `Id(1) = I_K`.
Catalogue: nt-def-ray-class-group-3. -/
theorem idealsPrimeTo_top : idealsPrimeTo K ⊤ = ⊤ := by
  refine eq_top_iff.2 fun I _ => ?_
  obtain ⟨a, J, ha, hI⟩ :=
    FractionalIdeal.exists_eq_spanSingleton_mul (I : FractionalIdeal (𝓞 K)⁰ K)
  have ha' : algebraMap (𝓞 K) K a ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ha
  have hJ : (J : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := fun h => I.ne_zero (by rw [hI, h, mul_zero])
  have hJmem : Units.mk0 _ hJ ∈ idealsPrimeTo K ⊤ :=
    Subgroup.subset_closure ⟨J, rfl, sup_top_eq J⟩
  have hamem : toPrincipalIdeal (𝓞 K) K (Units.mk0 _ ha') ∈ idealsPrimeTo K ⊤ :=
    rayPrincipalIdeals_le_idealsPrimeTo ⊤
      (Subgroup.subset_closure ⟨_, ⟨a, rfl, Submodule.mem_top⟩, rfl⟩)
  have hIeq : I = Units.mk0 _ hJ * (toPrincipalIdeal (𝓞 K) K (Units.mk0 _ ha'))⁻¹ := by
    apply Units.ext
    simp only [hI, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, coe_toPrincipalIdeal,
      FractionalIdeal.spanSingleton_inv]
    exact mul_comm _ _
  rw [hIeq]
  exact mul_mem hJmem (inv_mem hamem)

/-- Modulus `𝔪 = 𝒪_K`: `P_{1,1}` is the group of all principal fractional ideals.
Catalogue: nt-def-ray-class-group-3. -/
theorem rayPrincipalIdeals_top :
    rayPrincipalIdeals K ⊤ = (toPrincipalIdeal (𝓞 K) K).range := by
  apply le_antisymm
  · rw [rayPrincipalIdeals, Subgroup.closure_le]
    rintro _ ⟨u, -, rfl⟩
    exact ⟨u, rfl⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 K) (x : K)
    have ha : algebraMap (𝓞 K) K a ≠ 0 := by
      intro h
      rw [h, zero_div] at hab
      exact x.ne_zero hab.symm
    have hb' : algebraMap (𝓞 K) K b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hx : x = Units.mk0 _ ha * (Units.mk0 _ hb')⁻¹ := by
      apply Units.ext
      rw [← hab]
      simp [div_eq_mul_inv]
    have hgen : ∀ (c : 𝓞 K) (hc : algebraMap (𝓞 K) K c ≠ 0),
        toPrincipalIdeal (𝓞 K) K (Units.mk0 _ hc) ∈ rayPrincipalIdeals K ⊤ :=
      fun c _ => Subgroup.subset_closure ⟨_, ⟨c, rfl, Submodule.mem_top⟩, rfl⟩
    rw [hx, map_mul, map_inv]
    exact mul_mem (hgen a ha) (inv_mem (hgen b hb'))

/-- The ray class group modulo `𝔪 = 𝒪_K` is the ideal class group of `K`.
Catalogue: nt-def-ray-class-group-3. -/
theorem rayClassGroup_top : Nonempty (rayClassGroup K ⊤ ≃* ClassGroup (𝓞 K)) := by
  let e : idealsPrimeTo K ⊤ ≃* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    (MulEquiv.subgroupCongr idealsPrimeTo_top).trans Subgroup.topEquiv
  have he : ((rayPrincipalIdeals K ⊤).subgroupOf (idealsPrimeTo K ⊤)).map
      (e : idealsPrimeTo K ⊤ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ) =
        (toPrincipalIdeal (𝓞 K) K).range := by
    rw [← rayPrincipalIdeals_top]
    ext I
    constructor
    · rintro ⟨J, hJ, rfl⟩
      exact hJ
    · intro hI
      exact ⟨⟨I, rayPrincipalIdeals_le_idealsPrimeTo ⊤ hI⟩, hI, rfl⟩
  exact ⟨(QuotientGroup.congr _ _ e he).trans (ClassGroup.equiv K).symm⟩

end RayClassGroup

section RingClassField

variable {K : Type*} [Field K] [NumberField K] (r : ArtinReciprocityMap K)

/-- The idèles trivial at every finite place (arbitrary at the infinite places) act trivially on
every ring class field: `K_R` is cut out by `K_∞^× R̂^×`, not by `R̂^×` alone.
Catalogue: nt-def-ring-class-field. -/
theorem reciprocity_apply_ringClassField (R : Subring K) (α : (AdeleRing (𝓞 K) K)ˣ)
    (hα : (α : AdeleRing (𝓞 K) K).2 = 1) (x : ringClassField r R) :
    r.reciprocity α (x : maximalAbelianExtension K (AlgebraicClosure K)) = x := by
  have hinv : ((α⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 = 1 := by
    have h : (α : AdeleRing (𝓞 K) K).2 * ((α⁻¹ : (AdeleRing (𝓞 K) K)ˣ) : AdeleRing (𝓞 K) K).2 =
        1 := congrArg Prod.snd α.mul_inv
    rwa [hα, one_mul] at h
  have h1 : (1 : FiniteAdeleRing (𝓞 K) K) ∈
      closure (algebraMap K (FiniteAdeleRing (𝓞 K) K) '' R) :=
    subset_closure ⟨1, R.one_mem, map_one _⟩
  refine (IntermediateField.mem_fixedField_iff _ _).1 x.2 _
    (Subgroup.mem_map_of_mem _ (Subgroup.subset_closure ?_))
  exact ⟨by rw [hα]; exact h1, by rw [hinv]; exact h1⟩

/-- A smaller order has a larger ring class field: `R ⊆ R'` gives `K_{R'} ⊆ K_R`; in particular the
Hilbert class field `K_{𝒪_K}` lies in every ring class field.
Catalogue: nt-def-ring-class-field. -/
theorem ringClassField_antitone {R R' : Subring K} (h : R ≤ R') :
    ringClassField r R' ≤ ringClassField r R := by
  have hc : closure (algebraMap K (FiniteAdeleRing (𝓞 K) K) '' R) ⊆
      closure (algebraMap K (FiniteAdeleRing (𝓞 K) K) '' R') :=
    closure_mono (Set.image_mono (SetLike.coe_subset_coe.2 h))
  exact IntermediateField.fixedField_le
    (Subgroup.map_mono (Subgroup.closure_mono fun α hα => ⟨hc hα.1, hc hα.2⟩))

end RingClassField

end NumberField

namespace FractionalIdeal

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- Degenerate case: the zero ideal is never proper (even when `R = K`, where its multiplier ring
`K` equals `R`).
Catalogue: nt-def-proper-fractional-ideal-of-an-order. -/
theorem not_isProper_zero : ¬ IsProper (0 : FractionalIdeal R⁰ K) := fun h => h.1 rfl

/-- Principal ideals are proper: the multiplier ring of `αR`, `α ≠ 0`, is `R`. With `α = 1`: the
unit ideal `R` is proper (it is not a ⸢proper ideal⸣ in the sense `≠ R`).
Catalogue: nt-def-proper-fractional-ideal-of-an-order. -/
theorem isProper_spanSingleton [IsFractionRing R K] {α : K} (hα : α ≠ 0) :
    IsProper (spanSingleton R⁰ α) := by
  refine ⟨spanSingleton_eq_zero_iff.not.2 hα, fun x hx => ?_⟩
  obtain ⟨z, hz⟩ := (mem_spanSingleton R⁰).1 (hx α (mem_spanSingleton_self R⁰ α))
  rw [Algebra.smul_def] at hz
  exact ⟨z, mul_right_cancel₀ hα hz⟩

/-- Invertible fractional ideals are proper: if `IJ = R` and `x·I ⊆ I`, then `x ∈ xIJ ⊆ IJ = R`.
This is the direction invertible ⇒ proper of Milne, Prop. 12.3.
Catalogue: nt-def-proper-fractional-ideal-of-an-order. -/
theorem isProper_of_isUnit [IsFractionRing R K] {I : FractionalIdeal R⁰ K} (hI : IsUnit I) :
    I.IsProper := by
  obtain ⟨J, hJ⟩ : ∃ J, I * J = 1 := ⟨↑hI.unit⁻¹, hI.mul_val_inv⟩
  refine ⟨?_, fun x hx => ?_⟩
  · rintro rfl
    simp at hJ
  · have hle : spanSingleton R⁰ x * I ≤ I := by
      rw [mul_le]
      intro i hi j hj
      obtain ⟨z, rfl⟩ := (mem_spanSingleton R⁰).1 hi
      rw [smul_mul_assoc]
      exact Submodule.smul_mem (I : Submodule R K) z (hx j hj)
    have hx1 : spanSingleton R⁰ x ≤ 1 :=
      calc spanSingleton R⁰ x = spanSingleton R⁰ x * I * J := by rw [mul_assoc, hJ, mul_one]
        _ ≤ I * J := by gcongr
        _ = 1 := hJ
    obtain ⟨r, hr⟩ := (mem_one_iff R⁰).1 (hx1 (mem_spanSingleton_self R⁰ x))
    exact ⟨r, hr⟩

end FractionalIdeal

namespace FractionalIdeal

variable {K : Type*} [Field K]

/-- Non-instance: `𝒪_K`, regarded as a fractional ideal of a subring `R ⊆ K`, is proper only if
`𝒪_K ⊆ R` (its multiplier ring contains `𝒪_K`). So `𝒪_K` is not a proper ideal of any order
strictly smaller than `𝒪_K`.
Catalogue: nt-def-proper-fractional-ideal-of-an-order. -/
theorem integralClosure_le_of_isProper (R : Subring K) (I : FractionalIdeal R⁰ K)
    (hI : ∀ x : K, x ∈ I ↔ x ∈ integralClosure ℤ K) (h : I.IsProper) :
    (integralClosure ℤ K).toSubring ≤ R := by
  intro y hy
  obtain ⟨⟨z, hz⟩, rfl⟩ := h.2 y fun w hw => (hI _).2 (mul_mem hy ((hI w).1 hw))
  exact hz

end FractionalIdeal

namespace FractionalIdeal

section Agreement

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- Agreement (product of fractional ideals): Mathlib's product `I * J` of `FractionalIdeal`
(whose underlying submodule is `↑I * ↑J`, `FractionalIdeal.coe_mul`) is the set of finite sums
`Σ aᵢbᵢ` with `aᵢ ∈ I`, `bᵢ ∈ J`; for invertible `I`, `J` the product is again proper.
Catalogue: nt-con-product-of-fractional-ideals. -/
theorem mul_finiteSums_agreement [IsFractionRing R K] (I J : FractionalIdeal R⁰ K) (x : K) :
    (x ∈ I * J ↔ ∃ s : Multiset (K × K), (∀ p ∈ s, p.1 ∈ I ∧ p.2 ∈ J) ∧
      (s.map fun p => p.1 * p.2).sum = x) ∧
    (IsUnit I → IsUnit J → (I * J).IsProper) := by
  refine ⟨?_, fun hI hJ => isProper_of_isUnit (hI.mul hJ)⟩
  rw [← mem_coe, coe_mul]
  constructor
  · intro hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      refine ⟨{(a, b)}, fun p hp => ?_, by simp⟩
      rw [Multiset.mem_singleton] at hp
      subst hp
      exact ⟨mem_coe.1 ha, mem_coe.1 hb⟩
    · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
      exact ⟨s + t, fun p hp => (Multiset.mem_add.1 hp).elim (hs p) (ht p), by simp⟩
  · rintro ⟨s, hs, rfl⟩
    refine multiset_sum_mem _ fun y hy => ?_
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hy
    exact Submodule.mul_mem_mul (mem_coe.2 (hs p hp).1) (mem_coe.2 (hs p hp).2)

/-- Agreement (principal ideal): for `α ∈ K^×`, the unit `toPrincipalIdeal R K α` is the fractional
ideal `FractionalIdeal.spanSingleton R⁰ α`, whose elements are exactly the `rα`, `r ∈ R` — the
ideal `αR` — and which is proper.
Catalogue: nt-def-principal-ideal. -/
theorem spanSingleton_principal_agreement [IsFractionRing R K] (α : Kˣ) (x : K) :
    (toPrincipalIdeal R K α : FractionalIdeal R⁰ K) = spanSingleton R⁰ (α : K) ∧
      (x ∈ spanSingleton R⁰ (α : K) ↔ ∃ r : R, x = algebraMap R K r * α) ∧
      (spanSingleton R⁰ (α : K)).IsProper := by
  refine ⟨coe_toPrincipalIdeal α, ?_, isProper_spanSingleton α.ne_zero⟩
  rw [mem_spanSingleton]
  simp only [Algebra.smul_def, eq_comm]

/-- Agreement (class group): Mathlib's `ClassGroup R` is the quotient of the group of invertible
fractional ideals of `R` (all of them proper) by the subgroup of principal ones `αR`; an ideal has
trivial class exactly when it is principal.
Catalogue: nt-def-class-group. -/
theorem classGroup_quotient_agreement [IsDomain R] [IsFractionRing R K] :
    Nonempty (ClassGroup R ≃* (FractionalIdeal R⁰ K)ˣ ⧸ (toPrincipalIdeal R K).range) ∧
      (∀ I : (FractionalIdeal R⁰ K)ˣ, ClassGroup.mk K I = 1 ↔ (I : Submodule R K).IsPrincipal) ∧
      ∀ I : (FractionalIdeal R⁰ K)ˣ, (I : FractionalIdeal R⁰ K).IsProper :=
  ⟨⟨ClassGroup.equiv K⟩, fun _ => ClassGroup.mk_eq_one_iff,
    fun I => isProper_of_isUnit I.isUnit⟩

end Agreement

end FractionalIdeal

namespace NumberField.OrderPrep

/-- The Gaussian field `ℚ(i) = ℚ(ζ₄)`, an imaginary quadratic field. -/
abbrev GaussianField : Type := CyclotomicField 4 ℚ

/-- `ℚ(i)` has degree `φ(4) = 2` over `ℚ`. -/
theorem finrank_gaussianField : Module.finrank ℚ GaussianField = 2 := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {4} ℚ GaussianField := CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.finrank (n := 4) GaussianField
    (Polynomial.cyclotomic.irreducible_rat (by norm_num))]
  decide

/-- The ring of integers `ℤ[i]` of the imaginary quadratic field `ℚ(i)` is an order of `ℚ(i)`:
a subring free of rank `2 = [ℚ(i) : ℚ]` over `ℤ`, the maximal order (Milne, §12, p. 122).
Catalogue: nt-def-order-in-a-number-field-2. -/
theorem ordGauss_prepWitness : IsOrder (integralClosure ℤ GaussianField).toSubring :=
  isOrder_ringOfIntegers

/-- The order `ℤ[i]` of `ℚ(i)` has `ℤ`-rank `2`: the witness is not the rank-one case `ℤ ⊆ ℚ`.
Catalogue: nt-def-order-in-a-number-field-2. -/
theorem finrank_gaussianIntegers_prepWitness :
    Module.finrank ℤ (integralClosure ℤ GaussianField).toSubring = 2 :=
  ordGauss_prepWitness.finrank_eq.trans finrank_gaussianField

end NumberField.OrderPrep

end
