import Canon.Lemmas.QHolonomic.Summation

/-!
# Shifts and relations of a function on the lattice over a subfield

Let `F` be a function on the lattice `ι → ℤ` with values in a field `K`, let `v` be a unit of `K`
and let `K₀` be a field over which `K` is an algebra.  This file fixes the vocabulary for the
recursion relations of `F` with coefficients in `K₀`:

* `QHolonomic.shiftGen v G (a, b)`: the function `x ↦ v ^ (a ⬝ x) G (x + b)`;
* `QHolonomic.baseSpan K₀ v m F`: the span over `K₀` of these functions with `a`, `b` in the box
  of size `m`; its dimension over `K₀` is at most the degree of `K` over `K₀` times the
  dimension of the space of shifts over `K` (`QHolonomic.finrank_baseSpan_le`);
* `QHolonomic.relSum K₀ v G c`: the combination `∑ c (a, b) • (x ↦ v ^ (a ⬝ x) G (x + b))` of
  shifts of `G` with coefficients in `K₀`; the family `c` is a relation of `G` over `K₀` when
  this combination is zero;
* `QHolonomic.HasGrowth.pow`: the growth exponent for a unit bounds that for its powers;
* `QHolonomic.zeroExtend f`: the extension by zero to the lattice of a function on the points
  with non-negative coordinates.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Finset Module

noncomputable section

namespace QHolonomic

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The function `x ↦ v ^ (a ⬝ x) G (x + b)` obtained from `G` by the operator with exponents
`p = (a, b)`. -/
def shiftGen (v : Kˣ) (G : (ι → ℤ) → K) (p : (ι → ℤ) × (ι → ℤ)) : (ι → ℤ) → K :=
  fun x => qchar v p.1 x * G (x + p.2)

/-- A function `shiftGen v F (a, b)` with `a`, `b` in the box of size `m` lies in the space of
shifts by this box. -/
theorem shiftGen_mem_shiftSpan (v : Kˣ) {m : ℕ} (F : (ι → ℤ) → K) {a b : ι → ℤ}
    (ha : a ∈ box ι m) (hb : b ∈ box ι m) : shiftGen v F (a, b) ∈ shiftSpan v m F :=
  Submodule.subset_span ⟨a, b, ha, hb, rfl⟩

/-!
## Spans over a subfield

From here on `K₀` is a field over which `K` is an algebra, and the unit `v` of `K` is the image
of a unit `v₀` of `K₀`.
-/

variable {K₀ : Type*} [Field K₀] [Algebra K₀ K]

omit [DecidableEq ι] in
/-- The characters of a unit that comes from the subfield take their values in the subfield. -/
theorem qchar_eq_algebraMap {v : Kˣ} {v₀ : K₀ˣ} (hv₀ : (v : K) = algebraMap K₀ K v₀)
    (a x : ι → ℤ) : qchar v a x = algebraMap K₀ K (qchar v₀ a x) := by
  have h1 : v = Units.map (algebraMap K₀ K : K₀ →* K) v₀ := Units.ext hv₀
  rw [h1]
  simp only [qchar, ← map_zpow, Units.coe_map, MonoidHom.coe_coe]

variable (K₀) in
/-- The span over the subfield `K₀` of the functions `x ↦ v ^ (a ⬝ x) F (x + b)` with `a`, `b` in
the box of size `m`. -/
def baseSpan (v : Kˣ) (m : ℕ) (F : (ι → ℤ) → K) : Submodule K₀ ((ι → ℤ) → K) :=
  Submodule.span K₀ (shiftGen v F '' ((box ι m ×ˢ box ι m : Finset _) : Set _))

/-- A function `shiftGen v F (a, b)` with `a`, `b` in the box of size `m` lies in the span over
`K₀` of the shifts by this box. -/
theorem shiftGen_mem_baseSpan (v : Kˣ) {m : ℕ} (F : (ι → ℤ) → K) {a b : ι → ℤ}
    (ha : a ∈ box ι m) (hb : b ∈ box ι m) : shiftGen v F (a, b) ∈ baseSpan K₀ v m F :=
  Submodule.subset_span ⟨(a, b), by simp [ha, hb], rfl⟩

/-- The spans over `K₀` of the shifts by boxes increase with the box. -/
theorem baseSpan_mono (v : Kˣ) {m m' : ℕ} (h : m ≤ m') (F : (ι → ℤ) → K) :
    baseSpan K₀ v m F ≤ baseSpan K₀ v m' F := by
  refine Submodule.span_mono (Set.image_mono ?_)
  intro p hp
  simp only [coe_product, Set.mem_prod, mem_coe] at hp ⊢
  exact ⟨box_mono h hp.1, box_mono h hp.2⟩

/-- The span over `K₀` of the shifts by a box has finite dimension. -/
theorem finiteDimensional_baseSpan (v : Kˣ) (m : ℕ) (F : (ι → ℤ) → K) :
    FiniteDimensional K₀ (baseSpan K₀ v m F) :=
  FiniteDimensional.span_of_finite K₀ ((Finset.finite_toSet _).image _)

/-- The dimension over `K₀` of the span over `K₀` of the shifts by a box is at most the degree of
`K` over `K₀` times the dimension over `K` of the span over `K`. -/
theorem finrank_baseSpan_le [Module.Finite K₀ K] (v : Kˣ) (m : ℕ) (F : (ι → ℤ) → K) :
    finrank K₀ (baseSpan K₀ v m F) ≤ finrank K₀ K * finrank K (shiftSpan v m F) := by
  have hfd : FiniteDimensional K (shiftSpan v m F) := finiteDimensional_shiftSpan v m F
  have h1 : baseSpan K₀ v m F ≤ (shiftSpan v m F).restrictScalars K₀ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, b⟩, hp, rfl⟩
    simp only [coe_product, Set.mem_prod, mem_coe] at hp
    exact shiftGen_mem_shiftSpan v F hp.1 hp.2
  have h2 : Module.Finite K₀ ↥(shiftSpan v m F) := Module.Finite.trans K _
  have h3 : Module.Finite K₀ ↥((shiftSpan v m F).restrictScalars K₀) := h2
  have h4 : finrank K₀ ↥((shiftSpan v m F).restrictScalars K₀) =
      finrank K₀ ↥(shiftSpan v m F) := rfl
  rw [Module.finrank_mul_finrank K₀ K ↥(shiftSpan v m F), ← h4]
  exact Submodule.finrank_mono h1

variable (K₀) in
/-- The linear combination `∑ c (a, b) • (x ↦ v ^ (a ⬝ x) G (x + b))` of shifts of `G` with the
finitely supported family of coefficients `c` in the subfield `K₀`.  The family `c` is a
relation of `G` over `K₀` when this combination is zero. -/
def relSum (v : Kˣ) (G : (ι → ℤ) → K) : ((ι → ℤ) × (ι → ℤ) →₀ K₀) →ₗ[K₀] ((ι → ℤ) → K) :=
  Finsupp.linearCombination K₀ (shiftGen v G)

omit [DecidableEq ι] in
/-- The value of a combination of shifts at a lattice point. -/
theorem relSum_apply (v : Kˣ) (G : (ι → ℤ) → K) (c : (ι → ℤ) × (ι → ℤ) →₀ K₀) (x : ι → ℤ) :
    relSum K₀ v G c x = c.sum fun p k => k • (qchar v p.1 x * G (x + p.2)) := by
  rw [relSum, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  rfl

omit [DecidableEq ι] in
/-- The combination of shifts is additive in the function. -/
theorem relSum_sub (v : Kˣ) (G G' : (ι → ℤ) → K) (c : (ι → ℤ) × (ι → ℤ) →₀ K₀) :
    relSum K₀ v (G - G') c = relSum K₀ v G c - relSum K₀ v G' c := by
  funext x
  simp only [relSum_apply, Pi.sub_apply, Finsupp.sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← smul_sub]
  congr 1
  ring

/-- The spaces of shifts of `F` for the unit `v ^ e`, `e ≥ 1`, lie in those for `v` and the box
`e` times as large. -/
theorem shiftSpan_pow_le (v : Kˣ) {e : ℕ} (he : e ≠ 0) (m : ℕ) (F : (ι → ℤ) → K) :
    shiftSpan (v ^ e) m F ≤ shiftSpan v (e * m) F := by
  rw [shiftSpan, Submodule.span_le]
  rintro _ ⟨a, b, ha, hb, rfl⟩
  have h1 : (fun x => qchar (v ^ e) a x * F (x + b)) = shiftGen v F ((e : ℤ) • a, b) := by
    funext x
    have h2 : qchar (v ^ e) a x = qchar v ((e : ℤ) • a) x := by
      unfold qchar
      congr 1
      rw [← zpow_natCast v e, ← zpow_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
    simp only [shiftGen, h2]
  rw [h1]
  refine shiftGen_mem_shiftSpan v F ?_
    (box_mono (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero he)) hb)
  rw [mem_box] at ha ⊢
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (ha i) (Nat.cast_nonneg e)

/-- The growth exponent of `F` for the unit `v` bounds that for the powers `v ^ e`, `e ≥ 1`. -/
theorem HasGrowth.pow {v : Kˣ} {d : ℕ} {F : (ι → ℤ) → K} (hF : HasGrowth v d F) {e : ℕ}
    (he : e ≠ 0) : HasGrowth (v ^ e) d F := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨C * e ^ d, fun m => ?_⟩
  have := finiteDimensional_shiftSpan v (e * m) F
  refine (Submodule.finrank_mono (shiftSpan_pow_le v he m F)).trans ((hC (e * m)).trans ?_)
  have h1 : e * m + 1 ≤ e * (m + 1) := by
    have := Nat.pos_of_ne_zero he
    nlinarith
  calc C * (e * m + 1) ^ d ≤ C * (e * (m + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = C * e ^ d * (m + 1) ^ d := by rw [mul_pow, mul_assoc]

/-- The extension by zero of a function on the points of the lattice with non-negative
coordinates to the whole lattice. -/
def zeroExtend (f : (ι → ℕ) → K) : (ι → ℤ) → K :=
  fun x => if ∀ i, 0 ≤ x i then f fun i => (x i).toNat else 0

omit [DecidableEq ι] in
/-- The extension by zero at a point with non-negative coordinates. -/
theorem zeroExtend_natCast (f : (ι → ℕ) → K) (n : ι → ℕ) :
    zeroExtend f (fun i => (n i : ℤ)) = f n := by
  simp [zeroExtend]

omit [DecidableEq ι] in
/-- The extension by zero of a difference. -/
theorem zeroExtend_sub (f g : (ι → ℕ) → K) :
    zeroExtend (f - g) = zeroExtend f - zeroExtend g := by
  funext x
  by_cases hx : ∀ i, 0 ≤ x i <;> simp [zeroExtend, hx]

omit [DecidableEq ι] in
/-- A function on the lattice that vanishes at the points with a negative coordinate is the
extension by zero of its restriction to the points with non-negative coordinates. -/
theorem zeroExtend_natCast_of_forall {F : (ι → ℤ) → K}
    (hF : ∀ x : ι → ℤ, ¬ (∀ i, 0 ≤ x i) → F x = 0) :
    zeroExtend (fun n : ι → ℕ => F fun i => (n i : ℤ)) = F := by
  funext x
  by_cases hx : ∀ i, 0 ≤ x i
  · have h1 : (fun i => (((x i).toNat : ℕ) : ℤ)) = x := funext fun i => Int.toNat_of_nonneg (hx i)
    simp only [zeroExtend, if_pos hx, h1]
  · rw [zeroExtend, if_neg hx, hF x hx]

end QHolonomic

end
