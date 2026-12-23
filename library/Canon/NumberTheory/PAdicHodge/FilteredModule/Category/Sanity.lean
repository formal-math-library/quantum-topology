import Canon.NumberTheory.PAdicHodge.FilteredModule.Category

open CategoryTheory DirectSum

noncomputable section

universe u

/-- The step filtration, `⊤` in degrees `i ≤ r` and `⊥` in degrees `i > r`. -/
def stepFil {σ : Type*} [CompleteLattice σ] (r i : ℤ) : σ := if i ≤ r then ⊤ else ⊥

theorem stepFil_antitone {σ : Type*} [CompleteLattice σ] (r : ℤ) :
    Antitone (stepFil r : ℤ → σ) := fun i j h => by
  unfold stepFil
  split_ifs <;> first | exact le_rfl | exact bot_le | omega

/-- A decreasing filtration with `1 ∈ F 0` and `F i F j ⊆ F (i + j)` is a ring filtration
indexed by `ℤᵒᵈ` in Mathlib's sense. -/
theorem isRingFiltration_of {R σ : Type*} [Semiring R] [Preorder σ] [SetLike σ R] (F : ℤ → σ)
    (hF : Antitone F) (one : (1 : R) ∈ F 0)
    (mul : ∀ {i j : ℤ} {a b : R}, a ∈ F i → b ∈ F j → a * b ∈ F (i + j)) :
    IsRingFiltration (fun i : ℤᵒᵈ => F i.ofDual) (fun i => F (i.ofDual + 1)) where
  mono i j h := hF (show j.ofDual ≤ i.ofDual from h)
  is_le := fun {i j} h => hF (show j.ofDual + 1 ≤ i.ofDual from h)
  is_sup _ j h := h (OrderDual.toDual (j.ofDual + 1)) (show j.ofDual < j.ofDual + 1 by omega)
  one_mem := one
  mul_mem := fun _ _ _ _ ha hb => mul ha hb

theorem stepFil_mul_mem {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {i j : ℤ} {a b : A}
    (ha : a ∈ (stepFil 0 i : Submodule k A)) (hb : b ∈ (stepFil 0 j : Submodule k A)) :
    a * b ∈ (stepFil 0 (i + j) : Submodule k A) := by
  simp only [stepFil] at ha hb ⊢
  split_ifs at ha hb ⊢ <;> first | omega | simp_all

namespace FilteredRing

/-- The `2`-adic filtration `Fil^i ℤ = 2^{max(i,0)} ℤ`. -/
def twoAdic : FilteredRing ℤ where
  fil i := AddSubgroup.zmultiples ((2 : ℤ) ^ i.toNat)
  isRingFiltration := isRingFiltration_of (fun i : ℤ => AddSubgroup.zmultiples ((2 : ℤ) ^ i.toNat))
    (fun i j h x hx => Int.mem_zmultiples_iff.2
      ((pow_dvd_pow 2 (by omega : i.toNat ≤ j.toNat)).trans (Int.mem_zmultiples_iff.1 hx)))
    (Int.mem_zmultiples_iff.2 (by simp))
    (@fun i j a b ha hb => Int.mem_zmultiples_iff.2 <|
      (pow_dvd_pow 2 (by omega : (i + j).toNat ≤ i.toNat + j.toNat)).trans <| by
        rw [pow_add]; exact mul_dvd_mul (Int.mem_zmultiples_iff.1 ha) (Int.mem_zmultiples_iff.1 hb))
  exhaustive := eq_top_iff.2 (le_iSup_of_le 0 fun x _ => Int.mem_zmultiples_iff.2 (by simp))
  separated := eq_bot_iff.2 fun x hx => by
    have h := Int.mem_zmultiples_iff.1 ((AddSubgroup.mem_iInf.1 hx) (x.natAbs : ℤ))
    have e : ((x.natAbs : ℕ) : ℤ).toNat = x.natAbs := by omega
    rw [e] at h
    refine (AddSubgroup.mem_bot).2 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ?_)
    rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self

/-- The `2`-adic filtration `2^{max(i,0)} ℤ` makes `ℤ` a filtered ring (a filtered ring whose
filtration never reaches `0`). -/
theorem filteredRing_nonempty : Nonempty (FilteredRing ℤ) := ⟨twoAdic⟩

/-- On a nonzero ring the constant filtration `R_i = R` is not a filtered ring (not separated). -/
theorem not_exists_fil_eq_top (R : Type*) [Ring R] [Nontrivial R] :
    ¬ ∃ 𝓡 : FilteredRing R, ∀ i, 𝓡.fil i = ⊤ := by
  rintro ⟨𝓡, h⟩
  have hs := 𝓡.separated
  simp only [h, iInf_const] at hs
  have h1 : (1 : R) ∈ (⊤ : AddSubgroup R) := AddSubgroup.mem_top 1
  rw [hs, AddSubgroup.mem_bot] at h1
  exact one_ne_zero h1

/-- On a nonzero ring, `R_i = R` for `i ≤ 1` and `0` for `i ≥ 2` is not a filtered ring:
`1 ∈ R_1` but `1 · 1 ∉ R_2`. -/
theorem not_exists_fil_eq_stepFil_one (R : Type*) [Ring R] [Nontrivial R] :
    ¬ ∃ 𝓡 : FilteredRing R, ∀ i, 𝓡.fil i = stepFil 1 i := by
  rintro ⟨𝓡, h⟩
  have h1 : (1 : R) ∈ 𝓡.fil 1 := by rw [h]; simp [stepFil]
  have h2 : (1 : R) * 1 ∈ 𝓡.fil (1 + 1) :=
    𝓡.isRingFiltration.mul_mem (i := OrderDual.toDual 1) (j := OrderDual.toDual 1) h1 h1
  rw [h, mul_one] at h2
  simp [stepFil] at h2

/-- `gr^•` of the `2`-adic filtration is killed by `2` (each piece is `0` or `ℤ/2`). -/
theorem add_self_gr_twoAdic (x : twoAdic.gr) : x + x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact add_zero _
  | of i y =>
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← map_add, ← Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).2, map_zero]
    show (y : ℤ) + y ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ (i + 1).toNat)
    have hy : (2 : ℤ) ^ i.toNat ∣ y :=
      Int.mem_zmultiples_iff.1 (y.2 : (y : ℤ) ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ i.toNat))
    rw [Int.mem_zmultiples_iff, ← two_mul]
    exact (pow_dvd_pow 2 (by omega : (i + 1).toNat ≤ i.toNat + 1)).trans
      (by rw [pow_succ, mul_comm]; exact mul_dvd_mul_left 2 hy)
  | add x y hx hy => rw [add_add_add_comm, hx, hy, add_zero]

/-- `gr^0` of the `2`-adic filtration is nonzero: the class of `1` in `ℤ / 2ℤ`. -/
theorem exists_gr_twoAdic_ne_zero : ∃ x : twoAdic.gr, x 0 ≠ 0 := by
  refine ⟨DirectSum.of _ 0 (Submodule.Quotient.mk ⟨1, (Int.mem_zmultiples_iff.2 (by simp) :
    (1 : ℤ) ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ (0 : ℤ).toNat))⟩), ?_⟩
  rw [DirectSum.of_eq_same, Ne, Submodule.Quotient.mk_eq_zero]
  show ¬ (1 : ℤ) ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ (0 + 1 : ℤ).toNat)
  rw [Int.mem_zmultiples_iff]
  decide

end FilteredRing

namespace FilteredAlgebra

variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]

/-- The trivial filtered algebra, `A_i = A` for `i ≤ 0` and `0` for `i > 0`. -/
def step : FilteredAlgebra k A where
  fil := stepFil 0
  isRingFiltration :=
    isRingFiltration_of _ (stepFil_antitone 0) (by simp [stepFil]) stepFil_mul_mem
  exhaustive := eq_top_iff.2 (le_iSup_of_le 0 (by simp [stepFil]))
  separated := eq_bot_iff.2 (iInf_le_of_le 1 (by simp [stepFil]))

/-- Every `k`-algebra carries the trivial filtration `A_i = A` (`i ≤ 0`), `0` (`i > 0`), which is
decreasing (and not increasing). -/
theorem filteredAlgebra_nonempty : Nonempty (FilteredAlgebra k A) := ⟨step k A⟩

/-- On a nonzero algebra, `A_i = A` for `i ≤ -1` and `0` for `i ≥ 0` is not a filtered algebra:
`1 ∉ A_0`. -/
theorem not_exists_fil_eq_stepFil_neg_one [Nontrivial A] :
    ¬ ∃ 𝒜 : FilteredAlgebra k A, ∀ i, 𝒜.fil i = stepFil (-1) i := by
  rintro ⟨𝒜, h⟩
  have h1 : (1 : A) ∈ 𝒜.fil 0 := 𝒜.isRingFiltration.one_mem
  rw [h] at h1
  simp [stepFil] at h1

/-- `gr^{-1}` of the trivial filtered algebra vanishes (`A_{-1} = A_0 = A`). -/
theorem gr_step_neg_one (x : (step k A).gr) : x (-1) = 0 := by
  have hs : Subsingleton
      (↥((step k A).fil (-1)) ⧸ ((step k A).fil (-1 + 1)).comap ((step k A).fil (-1)).subtype) :=
    Submodule.Quotient.subsingleton_iff.2 <| eq_top_iff.2 fun y _ => by
      show (y : A) ∈ (stepFil 0 (-1 + 1) : Submodule k A)
      simp [stepFil]
  exact @Subsingleton.elim _ hs _ _

/-- `gr^0` of the trivial filtered algebra on a nonzero algebra is nonzero (it is `A`). -/
theorem exists_gr_step_ne_zero [Nontrivial A] : ∃ x : (step k A).gr, x 0 ≠ 0 := by
  refine ⟨DirectSum.of _ 0 (Submodule.Quotient.mk ⟨1, by simp [step, stepFil]⟩), ?_⟩
  rw [DirectSum.of_eq_same, Ne, Submodule.Quotient.mk_eq_zero]
  show ¬ (1 : A) ∈ (stepFil 0 (0 + 1) : Submodule k A)
  simp [stepFil]

/-- The class `[a]_0 ∈ gr^0 = A` of the trivial filtration, as an element of `gr^•` (the
inclusion `DirectSum.of` over the additive groups `A_i / A_{i+1}`, as in `FilteredAlgebra.gr`). -/
abbrev stepClass (a : A) : (step k A).gr :=
  @DirectSum.of ℤ (fun i => ↥((step k A).fil i) ⧸
    ((step k A).fil (i + 1)).comap ((step k A).fil i).subtype)
    (fun _ => AddCommGroup.toAddCommMonoid) _ 0
    (Submodule.Quotient.mk ⟨a, by simp [step, stepFil]⟩)

/-- In the ring `gr^•` of the trivial filtration, `[a]_0 · [b]_0 = [ab]_0`: the product of `gr^0`
is the product of `A` (in this order; `A` need not be commutative). -/
theorem stepClass_mul (a b : A) : stepClass k A a * stepClass k A b = stepClass k A (a * b) := by
  unfold stepClass
  rw [DirectSum.of_mul_of]
  exact DirectSum.of_eq_of_gradedMonoid_eq
    (Submodule.gradedMonoid_mk_eq (step k A).fil (add_zero 0) rfl _ _)

/-- In the ring `gr^•` of the trivial filtration, `[a]_0 · (-[b]_0) = [-(ab)]_0`: `gr^•` has
negation, and it is the negation of `A` on `gr^0`. -/
theorem stepClass_mul_neg (a b : A) :
    stepClass k A a * -stepClass k A b = stepClass k A (-(a * b)) := by
  rw [mul_neg, stepClass_mul]
  unfold stepClass
  rw [← map_neg, ← Submodule.Quotient.mk_neg]
  rfl

/-- The `X`-adic filtration `Fil^i ℚ[X] = X^{max(i,0)} ℚ[X]` makes `ℚ[X]` a filtered `ℚ`-algebra:
decreasing, exhaustive (`Fil^0 = ℚ[X]`) and separated (a nonzero `p` is not divisible by
`X^{deg p + 1}`); its filtration never reaches `0`. -/
def xAdic : FilteredAlgebra ℚ (Polynomial ℚ) where
  fil i := (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ i.toNat}).restrictScalars ℚ
  isRingFiltration := isRingFiltration_of
    (fun i : ℤ => (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ i.toNat}).restrictScalars ℚ)
    (fun i j h x hx => by
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hx ⊢
      exact (pow_dvd_pow _ (by omega : i.toNat ≤ j.toNat)).trans hx)
    (by rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton]; simp)
    (@fun i j a b ha hb => by
      rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at ha hb ⊢
      exact (pow_dvd_pow _ (by omega : (i + j).toNat ≤ i.toNat + j.toNat)).trans
        (by rw [pow_add]; exact mul_dvd_mul ha hb))
  exhaustive := eq_top_iff.2 (le_iSup_of_le 0 fun x _ => by
    rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton]; simp)
  separated := eq_bot_iff.2 fun x hx => by
    have h := (Submodule.mem_iInf _).1 hx ((x.natDegree + 1 : ℕ) : ℤ)
    rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
      show (((x.natDegree + 1 : ℕ) : ℤ)).toNat = x.natDegree + 1 by omega] at h
    rw [Submodule.mem_bot]
    by_contra hx0
    have := Polynomial.natDegree_le_of_dvd h hx0
    rw [Polynomial.natDegree_X_pow] at this
    omega

/-- `ℚ[X]` with its `X`-adic filtration is a filtered `ℚ`-algebra. -/
theorem xAdic_nonempty : Nonempty (FilteredAlgebra ℚ (Polynomial ℚ)) := ⟨xAdic⟩

/-- Some filtered `ℚ`-algebra structure on `ℚ[X]` has `Fil^n ≠ 0` for every `n`: the `X`-adic
filtration `Fil^i = X^{max(i,0)} ℚ[X]`, separated although no piece is `0` (built here, with its
separatedness proof, rather than through `xAdic`). -/
theorem exists_fil_ne_bot :
    ∃ 𝒜 : FilteredAlgebra ℚ (Polynomial ℚ), ∀ n, 𝒜.fil n ≠ ⊥ := by
  refine ⟨{ fil := fun i => (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ i.toNat}).restrictScalars ℚ
            isRingFiltration := isRingFiltration_of
              (fun i : ℤ =>
                (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ i.toNat}).restrictScalars ℚ)
              (fun i j h x hx => by
                rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hx ⊢
                exact (pow_dvd_pow _ (by omega : i.toNat ≤ j.toNat)).trans hx)
              (by rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton]; simp)
              (@fun i j a b ha hb => by
                rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at ha hb ⊢
                exact (pow_dvd_pow _ (by omega : (i + j).toNat ≤ i.toNat + j.toNat)).trans
                  (by rw [pow_add]; exact mul_dvd_mul ha hb))
            exhaustive := eq_top_iff.2 (le_iSup_of_le 0 fun x _ => by
              rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton]; simp)
            separated := eq_bot_iff.2 fun x hx => by
              have h := (Submodule.mem_iInf _).1 hx ((x.natDegree + 1 : ℕ) : ℤ)
              rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
                show (((x.natDegree + 1 : ℕ) : ℤ)).toNat = x.natDegree + 1 by omega] at h
              rw [Submodule.mem_bot]
              by_contra hx0
              have := Polynomial.natDegree_le_of_dvd h hx0
              rw [Polynomial.natDegree_X_pow] at this
              omega }, fun n h => ?_⟩
  have hX : (Polynomial.X : Polynomial ℚ) ^ n.toNat ∈
      (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ n.toNat}).restrictScalars ℚ := by
    rw [Submodule.restrictScalars_mem]
    exact Ideal.mem_span_singleton_self _
  rw [show (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ n.toNat}).restrictScalars ℚ = ⊥ from h,
    Submodule.mem_bot] at hX
  exact pow_ne_zero _ Polynomial.X_ne_zero hX

end FilteredAlgebra

namespace Submodule

/-- In `gr^•` of the trivial filtration of a nonzero algebra, `[1] · [1] = [1] ≠ 0` in `gr^0`. -/
theorem gradedMul_stepFil_one_ne_zero (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
    [Nontrivial A] :
    gradedMul (stepFil 0 : ℤ → Submodule k A) stepFil_mul_mem 0 0
      (Quotient.mk ⟨1, by simp [stepFil]⟩) (Quotient.mk ⟨1, by simp [stepFil]⟩) ≠ 0 := by
  intro h
  have h' : (1 : A) * 1 ∈ (stepFil 0 (0 + 0 + 1) : Submodule k A) :=
    (Quotient.mk_eq_zero ((stepFil 0 (0 + 0 + 1) : Submodule k A).comap
      (stepFil 0 (0 + 0) : Submodule k A).subtype)).1 h
  simp [stepFil] at h'

/-- In `gr^•` of the `2`-adic filtration, `[2]_1 · [2]_1 = [4]_2 ≠ 0` (`4 ∉ 8ℤ`). -/
theorem gradedMul_twoAdic_two_two_ne_zero :
    gradedMul (fun j => (FilteredRing.twoAdic.fil j).toIntSubmodule)
      (@fun i j _ _ ha hb => FilteredRing.twoAdic.isRingFiltration.mul_mem
        (i := OrderDual.toDual i) (j := OrderDual.toDual j) ha hb) 1 1
      (Quotient.mk ⟨2, (Int.mem_zmultiples_iff.2 (by decide) :
        (2 : ℤ) ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ (1 : ℤ).toNat))⟩)
      (Quotient.mk ⟨2, (Int.mem_zmultiples_iff.2 (by decide) :
        (2 : ℤ) ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ (1 : ℤ).toNat))⟩) ≠ 0 := by
  intro h
  have h' : (2 : ℤ) * 2 ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ (1 + 1 + 1 : ℤ).toNat) :=
    (Quotient.mk_eq_zero (((FilteredRing.twoAdic.fil (1 + 1 + 1)).toIntSubmodule).comap
      (FilteredRing.twoAdic.fil (1 + 1)).toIntSubmodule.subtype)).1 h
  rw [Int.mem_zmultiples_iff] at h'
  exact absurd h' (by decide)

end Submodule

namespace FilteredRing

/-- The class `[2]_1 ∈ gr^1 = 2ℤ / 4ℤ` of the `2`-adic filtration, in `gr^•` (the
inclusion `DirectSum.of` over the additive groups `R_i / R_{i+1}`, as in `FilteredRing.gr`). -/
abbrev twoClass : twoAdic.gr :=
  @DirectSum.of ℤ (fun i => ↥(twoAdic.fil i).toIntSubmodule ⧸
    (twoAdic.fil (i + 1)).toIntSubmodule.comap (twoAdic.fil i).toIntSubmodule.subtype)
    (fun _ => AddCommGroup.toAddCommMonoid) _ 1
    (Submodule.Quotient.mk ⟨2, (Int.mem_zmultiples_iff.2 (by decide) :
      (2 : ℤ) ∈ AddSubgroup.zmultiples ((2 : ℤ) ^ (1 : ℤ).toNat))⟩)

/-- In the ring `gr^•` of the `2`-adic filtration, `[2]_1 · [2]_1 = [4]_2 ≠ 0` (`4 ∉ 8ℤ`). -/
theorem twoClass_mul_twoClass_ne_zero : twoClass * twoClass ≠ 0 := by
  unfold twoClass
  intro h
  rw [DirectSum.of_mul_of] at h
  have h' := congrArg (fun x : twoAdic.gr => x (1 + 1)) h
  simp only [DirectSum.of_eq_same, DirectSum.zero_apply] at h'
  exact Submodule.gradedMul_twoAdic_two_two_ne_zero h'

/-- In the ring `gr^•` of the `2`-adic filtration, `[2]_1 · (-[2]_1) = [2]_1 · [2]_1`: the ring's
negation law applies to the `-` and `*` of `gr^•`, and `gr^•` is killed by `2`. -/
theorem twoClass_mul_neg_twoClass : twoClass * -twoClass = twoClass * twoClass := by
  rw [mul_neg, neg_eq_iff_add_eq_zero, add_self_gr_twoAdic]

end FilteredRing

namespace Submodule

/-- `dim (Fil^i / Fil^{i+1}) = dim Fil^i - dim Fil^{i+1}` for `Fil^{i+1} ⊆ Fil^i`. -/
theorem finrank_quot_comap {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (p q : Submodule F V) (h : q ≤ p) :
    Module.finrank F (↥p ⧸ q.comap p.subtype) = Module.finrank F p - Module.finrank F q := by
  have h1 := Submodule.finrank_quotient_add_finrank (q.comap p.subtype)
  rw [(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h1
  omega

end Submodule

namespace FDFilteredVectCat

variable (F : Type u) [Field F]

/-- `F[1]`, the line `F` with `Fil^i = F` for `i ≤ 1` and `0` for `i > 1`. -/
def shiftOne : FDFilteredVectCat F :=
  ⟨{ carrier := F
     fil := stepFil 1
     antitone := stepFil_antitone 1
     exhaustive := eq_top_iff.2 (le_iSup_of_le 0 (by simp [stepFil]))
     separated := eq_bot_iff.2 (iInf_le_of_le 2 (by simp [stepFil])) }, Module.Finite.self F⟩

/-- The zero object of `Fil_F`. -/
def zeroObj : FDFilteredVectCat F :=
  ⟨{ carrier := PUnit.{u + 1}
     fil := fun _ => ⊤
     antitone := fun _ _ _ => le_rfl
     exhaustive := iSup_const
     separated := eq_bot_iff.2 fun x _ => (Submodule.mem_bot F).2 (Subsingleton.elim x 0) },
    (Module.Finite.of_finite : Module.Finite F PUnit.{u + 1})⟩

/-- The identity of `F`, a morphism `F[0] → F[1]` that is not strict. -/
def idMap : unit F ⟶ shiftOne F := ObjectProperty.homMk ⟨LinearMap.id, fun i => by
  have hle : (FilteredPhiNModule.unitFil i : Submodule F F) ≤ stepFil 1 i := by
    unfold FilteredPhiNModule.unitFil stepFil
    split_ifs <;> first | exact le_rfl | exact bot_le | omega
  rintro _ ⟨x, hx, rfl⟩
  exact hle hx⟩

/-- The zero morphism `0 → F[0]`. -/
def zeroTo : zeroObj F ⟶ unit F :=
  ObjectProperty.homMk ⟨0, fun _ => by rintro _ ⟨x, -, rfl⟩; exact zero_mem _⟩

/-- Every object of `Fil_F` has `Fil^a = D` and `Fil^b = 0` for some `a`, `b` (finite dimension). -/
theorem exists_fil_eq_top_and_bot (D : FDFilteredVectCat F) :
    ∃ a b, D.obj.fil a = ⊤ ∧ D.obj.fil b = ⊥ := by
  have : FiniteDimensional F D.obj := D.2
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := wellFounded_gt.has_min (Set.range D.obj.fil) ⟨_, 0, rfl⟩
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := wellFounded_lt.has_min (Set.range D.obj.fil) ⟨_, 0, rfl⟩
  refine ⟨a, b, eq_top_iff.2 <| D.obj.exhaustive.ge.trans <| iSup_le fun i => ?_,
    eq_bot_iff.2 <| (le_iInf fun i => ?_).trans D.obj.separated.le⟩
  · exact (D.obj.antitone (min_le_right a i)).trans
      ((D.obj.antitone (min_le_left a i)).eq_of_not_lt (ha _ ⟨_, rfl⟩)).ge
  · exact ((D.obj.antitone (le_max_left b i)).eq_of_not_lt (hb _ ⟨_, rfl⟩)).ge.trans
      (D.obj.antitone (le_max_right b i))

/-- `F[0]` has its jump at `0`: `dim Fil^0 F[0] = 1` and `Fil^1 F[0] = 0`. -/
theorem unit_fil_zero_one :
    Module.finrank F ((unit F).obj.fil 0) = 1 ∧ (unit F).obj.fil 1 = ⊥ := by
  refine ⟨?_, (show (unit F).obj.fil 1 = (if (1 : ℤ) ≤ 0 then ⊤ else ⊥) from rfl).trans
    (if_neg (by omega))⟩
  show Module.finrank F (FilteredPhiNModule.unitFil 0 : Submodule F F) = 1
  rw [FilteredPhiNModule.unitFil, if_pos le_rfl, finrank_top, Module.finrank_self]

/-- `F[0] ⊗ F[0] = F[0]` on filtrations: `Fil^0 = F ⊗ F` and `Fil^1 = 0`. -/
theorem tensor_unit_unit_fil :
    (tensor (unit F) (unit F)).obj.fil 0 = ⊤ ∧ (tensor (unit F) (unit F)).obj.fil 1 = ⊥ := by
  have hu (a : ℤ) : (unit F).obj.fil a = if a ≤ 0 then ⊤ else ⊥ := rfl
  constructor
  · refine eq_top_iff.2 (le_iSup_of_le 0 (le_of_eq ?_))
    rw [sub_self, hu, if_pos le_rfl, TensorProduct.map₂_mk_top_top_eq_top]
    exact rfl
  · refine eq_bot_iff.2 (iSup_le fun a => ?_)
    rcases le_or_gt a 0 with h | h
    · exact le_of_eq (by
        rw [hu (1 - a), if_neg (show ¬ (1 - a ≤ 0) by omega), Submodule.map₂_bot_right]; exact rfl)
    · exact le_of_eq (by
        rw [hu a, if_neg (show ¬ (a ≤ 0) by omega), Submodule.map₂_bot_left]; exact rfl)

/-- The underlying space of `D ⊗ D'` has dimension `dim D · dim D'`. -/
theorem finrank_tensor (D D' : FDFilteredVectCat F) :
    Module.finrank F (tensor D D').obj = Module.finrank F D.obj * Module.finrank F D'.obj :=
  Module.finrank_tensorProduct

/-- `F[0]^∨ = F[0]`: `Fil^i F[0]^∨ = F^∨` for `i ≤ 0` and `0` for `i > 0`. -/
theorem dual_unit_fil (i : ℤ) :
    (dual (unit F)).obj.fil i = if i ≤ 0 then ⊤ else ⊥ := by
  show (FilteredPhiNModule.unitFil (1 - i) : Submodule F F).dualAnnihilator = _
  unfold FilteredPhiNModule.unitFil
  split_ifs <;> first | omega | (simp; exact rfl)

/-- `F[n]`, the line `F` with `Fil^i = F` for `i ≤ n` and `0` for `i > n`. -/
def line (n : ℤ) : FDFilteredVectCat F :=
  ⟨{ carrier := F
     fil := stepFil n
     antitone := stepFil_antitone n
     exhaustive := eq_top_iff.2 (le_iSup_of_le n (by simp [stepFil]))
     separated := eq_bot_iff.2 (iInf_le_of_le (n + 1) (by simp [stepFil])) },
    Module.Finite.self F⟩

/-- `F[n]^∨ = F[-n]`: `Fil^i F[n]^∨ = F[n]^∨` exactly when `i ≤ -n`. -/
theorem dual_line_fil_eq_top_iff (n i : ℤ) : (dual (line F n)).obj.fil i = ⊤ ↔ i ≤ -n := by
  show (stepFil n (1 - i) : Submodule F F).dualAnnihilator = ⊤ ↔ i ≤ -n
  unfold stepFil
  split_ifs with h
  · rw [Submodule.dualAnnihilator_top]
    refine iff_of_false (fun h' => ?_) (by omega)
    have h0 : (LinearMap.id : Module.Dual F F) = 0 :=
      (Submodule.mem_bot F).1 (h' ▸ Submodule.mem_top)
    exact one_ne_zero (LinearMap.congr_fun h0 (1 : F))
  · rw [Submodule.dualAnnihilator_bot]
    exact iff_of_true rfl (by omega)

/-- Every finite dimension occurs in `Fil_F`: `F^n` with `Fil^i = F^n` for `i ≤ 0`, `0` above. -/
theorem exists_finrank_eq : ∀ n : ℕ, ∃ D : FDFilteredVectCat F, Module.finrank F D.obj = n :=
  fun n => ⟨⟨{ carrier := Fin n → F
               fil := stepFil 0
               antitone := stepFil_antitone 0
               exhaustive := eq_top_iff.2 (le_iSup_of_le 0 (by simp [stepFil]))
               separated := eq_bot_iff.2 (iInf_le_of_le 1 (by simp [stepFil])) },
    (inferInstance : FiniteDimensional F (Fin n → F))⟩, Module.finrank_fin_fun F⟩

/-- `0 → 0 → F[0] → F[0] → 0` (zero map, then the identity) is short exact in `Fil_F`. -/
theorem isShortExact_zero_id : IsShortExact (zeroTo F) (𝟙 (unit F)) := by
  refine ⟨fun x y _ => rfl, fun x => ⟨x, rfl⟩,
    fun y => ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩, fun i => ?_, fun i => ?_⟩
  · refine (eq_bot_iff.2 ?_).trans (eq_bot_iff.2 (inf_le_left.trans ?_)).symm
    · rintro _ ⟨x, -, rfl⟩; exact zero_mem _
    · rintro _ ⟨x, rfl⟩; exact zero_mem _
  · show Submodule.map LinearMap.id _ = LinearMap.range LinearMap.id ⊓ _
    rw [Submodule.map_id, LinearMap.range_id, top_inf_eq]

/-- `0 → 0 → F[0] → F[1] → 0` (the identity of `F`) is exact on spaces but not short exact in
`Fil_F`: `F[1]` does not carry the quotient filtration of `F[0]`. -/
theorem not_isShortExact_zero_idMap : ¬ IsShortExact (zeroTo F) (idMap F) := by
  rintro ⟨-, -, -, -, h⟩
  have h1 := h 1
  change Submodule.map LinearMap.id (FilteredPhiNModule.unitFil 1) =
    LinearMap.range LinearMap.id ⊓ stepFil 1 1 at h1
  rw [Submodule.map_id, LinearMap.range_id, top_inf_eq] at h1
  have h2 : (1 : F) ∈ (stepFil 1 1 : Submodule F F) := by simp [stepFil]
  rw [← h1] at h2
  simp [FilteredPhiNModule.unitFil] at h2

/-- `gr(F[0]) = F` in degree `0`: `gr(F[0])_{-1} = 0`. -/
theorem gr_unit_subsingleton_neg_one : Subsingleton ((gr.obj (unit F)).obj (-1)) := by
  show Subsingleton (↥(FilteredPhiNModule.unitFil (-1) : Submodule F F) ⧸
    (FilteredPhiNModule.unitFil (-1 + 1) : Submodule F F).comap
      (FilteredPhiNModule.unitFil (-1) : Submodule F F).subtype)
  exact Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun y _ => by
    show (y : F) ∈ (FilteredPhiNModule.unitFil (-1 + 1) : Submodule F F)
    simp [FilteredPhiNModule.unitFil])

/-- `gr(F[0]) = F` in degree `0`: `gr(F[0])_1 = 0`. -/
theorem gr_unit_subsingleton_one : Subsingleton ((gr.obj (unit F)).obj 1) := by
  show Subsingleton (↥(FilteredPhiNModule.unitFil 1 : Submodule F F) ⧸
    (FilteredPhiNModule.unitFil (1 + 1) : Submodule F F).comap
      (FilteredPhiNModule.unitFil 1 : Submodule F F).subtype)
  exact Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun y _ => by
    have hy : (y : F) = 0 := by
      have := y.2
      simpa [FilteredPhiNModule.unitFil] using this
    show (y : F) ∈ (FilteredPhiNModule.unitFil (1 + 1) : Submodule F F)
    rw [hy]
    exact zero_mem _)

/-- The identity `gr(F[0]) = F` in degree `0`: `gr(F[0])_0 ≠ 0`. -/
theorem gr_unit_nontrivial_zero : Nontrivial ((gr.obj (unit F)).obj 0) := by
  show Nontrivial (↥(FilteredPhiNModule.unitFil 0 : Submodule F F) ⧸
    (FilteredPhiNModule.unitFil (0 + 1) : Submodule F F).comap
      (FilteredPhiNModule.unitFil 0 : Submodule F F).subtype)
  refine ⟨⟨Submodule.Quotient.mk ⟨1, by simp [FilteredPhiNModule.unitFil]⟩, 0, ?_⟩⟩
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  show ¬ (1 : F) ∈ (FilteredPhiNModule.unitFil (0 + 1) : Submodule F F)
  simp [FilteredPhiNModule.unitFil]

/-- `gr(F[0]) = F` concentrated in degree `0`: `gr(F[0])_i = 0` for every `i ≠ 0`, and
`gr(F[0])_0` is a line. -/
theorem gr_unit_test :
    (∀ i ≠ 0, Subsingleton ((gr.obj (unit F)).obj i)) ∧
      Module.finrank F ((gr.obj (unit F)).obj 0) = 1 := by
  have hu (a : ℤ) : (unit F).obj.fil a = if a ≤ 0 then ⊤ else ⊥ := rfl
  refine ⟨fun i hi => ?_, ?_⟩
  · have hle : (unit F).obj.fil i ≤ (unit F).obj.fil (i + 1) := by
      rw [hu, hu]
      split_ifs <;> first | exact le_rfl | exact bot_le | omega
    exact Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun y _ => hle y.2)
  · show Module.finrank F (↥((unit F).obj.fil 0) ⧸
      ((unit F).obj.fil (0 + 1)).comap ((unit F).obj.fil 0).subtype) = 1
    have : FiniteDimensional F (unit F).obj := (unit F).2
    rw [Submodule.finrank_quot_comap _ _ ((unit F).obj.antitone (by omega : (0 : ℤ) ≤ 0 + 1)),
      hu, hu,
      if_pos le_rfl, if_neg (by omega), finrank_top, finrank_bot]
    exact Module.finrank_self F

end FDFilteredVectCat
