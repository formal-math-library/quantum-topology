/-
Elementary facts about the curves `z ↦ (z ^ p, z ^ q)` on the torus `Circle × Circle`.
Everything is stated over Mathlib alone.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear curves on the torus `Circle × Circle`

For integers `p`, `q` the map `z ↦ (z ^ p, z ^ q)` from the circle to the torus
`Circle × Circle` parametrises the closed curve of slope `(p, q)`.  This file collects the facts
about these maps that the tests and proofs about torus curves use.

## Main results

* `Torus.slopeMap_injective`: for coprime `p`, `q` the map is injective.
* `Torus.isEmbedding_slopeMap`: for coprime `p`, `q` the map is a topological embedding.
* `Torus.range_slopeMap_mul`: the image for `(g * p, g * q)`, `g ≠ 0`, is the image for `(p, q)`.
* `Torus.range_slopeMap_neg`: the image for `(-p, -q)` is the image for `(p, q)`.
* `Torus.range_slopeMap_zero`: the image for `(0, 0)` is a point.
* `Torus.range_slopeMap_one_zero_inter`: the curves of slopes `(1, 0)` and `(0, 1)` meet in
  exactly one point.
* `Torus.unimodular_fst` and its companions: the change of coordinates of a commutative group by
  an integer matrix of determinant one, and its inverse.
* `Torus.ncard_range_slopeMap_inter`: the curves of coprime slopes `(p, q)` and `(r, s)` meet in
  `|p * s - q * r|` points when this number is not zero.
-/

open Topology

namespace Torus

/-- The power map `z ↦ z ^ n` on the circle is onto when `n ≠ 0`. -/
theorem zpow_surjective {n : ℤ} (hn : n ≠ 0) : Function.Surjective fun z : Circle => z ^ n := by
  intro w
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  refine ⟨Circle.exp (t / n), ?_⟩
  show Circle.exp (t / n) ^ n = Circle.exp t
  rw [← Circle.exp_intCast_mul]
  congr 1
  field_simp

/-- The map `z ↦ (z ^ p, z ^ q)` from the circle to the torus is continuous. -/
theorem continuous_slopeMap (p q : ℤ) : Continuous fun z : Circle => (z ^ p, z ^ q) :=
  (continuous_zpow p).prodMk (continuous_zpow q)

/-- For coprime integers `p`, `q` the map `z ↦ (z ^ p, z ^ q)` is injective: a point of the
circle is recovered from its `p`-th and `q`-th powers by a Bézout relation. -/
theorem slopeMap_injective {p q : ℤ} (h : IsCoprime p q) :
    Function.Injective fun z : Circle => (z ^ p, z ^ q) := by
  obtain ⟨a, b, hab⟩ := h
  intro z w hzw
  have h1 : z ^ p = w ^ p := congrArg Prod.fst hzw
  have h2 : z ^ q = w ^ q := congrArg Prod.snd hzw
  have hz : z = (z ^ p) ^ a * (z ^ q) ^ b := by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p a, mul_comm q b, hab, zpow_one]
  have hw : w = (w ^ p) ^ a * (w ^ q) ^ b := by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p a, mul_comm q b, hab, zpow_one]
  rw [hz, hw, h1, h2]

/-- If `z ↦ (z ^ p, z ^ q)` is injective then `p` and `q` are coprime. -/
theorem isCoprime_of_slopeMap_injective {p q : ℤ}
    (h : Function.Injective fun z : Circle => (z ^ p, z ^ q)) : IsCoprime p q := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hg
  set g : ℕ := Int.gcd p q with hgdef
  obtain ⟨p', hp'⟩ : (g : ℤ) ∣ p := Int.gcd_dvd_left p q
  obtain ⟨q', hq'⟩ : (g : ℤ) ∣ q := Int.gcd_dvd_right p q
  by_cases hg0 : g = 0
  · -- both exponents vanish: the map is constant
    have hp0 : p = 0 := by rw [hp', hg0]; simp
    have hq0 : q = 0 := by rw [hq', hg0]; simp
    have := @h (-1) 1 (by simp [hp0, hq0])
    exact Circle.neg_ne_self 1 this
  · -- a nontrivial `g`-th root of unity has the same image as `1`
    have hg2 : 2 ≤ g := by omega
    set ζ : Circle := Circle.exp (2 * Real.pi / g) with hζ
    have hζg : ζ ^ (g : ℤ) = 1 := by
      rw [hζ, ← Circle.exp_intCast_mul]
      have : ((g : ℤ) : ℝ) * (2 * Real.pi / g) = 2 * Real.pi := by
        have : (g : ℝ) ≠ 0 := by exact_mod_cast hg0
        push_cast
        field_simp
      rw [this, Circle.exp_two_pi]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, ← Circle.exp_zero, Circle.exp_eq_exp] at h1
      obtain ⟨m, hm⟩ := h1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hgpos : (0 : ℝ) < g := by exact_mod_cast (zero_lt_two.trans_le hg2 : 0 < g)
      have hm' : (1 : ℝ) = m * g := by
        have : 2 * Real.pi / g = m * (2 * Real.pi) := by linarith
        field_simp at this
        linarith
      have hm'' : (1 : ℤ) = m * g := by exact_mod_cast hm'
      have : (g : ℤ) ∣ 1 := ⟨m, by rw [hm'']; ring⟩
      have := Int.le_of_dvd one_pos this
      omega
    have := @h ζ 1 (by
      simp only [one_zpow, Prod.mk.injEq]
      constructor
      · rw [hp', zpow_mul, hζg, one_zpow]
      · rw [hq', zpow_mul, hζg, one_zpow])
    exact hζ1 this

/-- The map `z ↦ (z ^ p, z ^ q)` is injective exactly when `p` and `q` are coprime. -/
theorem slopeMap_injective_iff {p q : ℤ} :
    (Function.Injective fun z : Circle => (z ^ p, z ^ q)) ↔ IsCoprime p q :=
  ⟨isCoprime_of_slopeMap_injective, slopeMap_injective⟩

/-- For coprime `p`, `q` the map `z ↦ (z ^ p, z ^ q)` is a topological embedding of the circle
into the torus. -/
theorem isEmbedding_slopeMap {p q : ℤ} (h : IsCoprime p q) :
    IsEmbedding fun z : Circle => (z ^ p, z ^ q) :=
  ((continuous_slopeMap p q).isClosedEmbedding (slopeMap_injective h)).isEmbedding

/-- The image of `z ↦ (z ^ (g * p), z ^ (g * q))`, for `g ≠ 0`, is the image of
`z ↦ (z ^ p, z ^ q)`: the curve of slope `(g p, g q)` runs `|g|` times along the curve of slope
`(p, q)`. -/
theorem range_slopeMap_mul {g : ℤ} (hg : g ≠ 0) (p q : ℤ) :
    Set.range (fun z : Circle => (z ^ (g * p), z ^ (g * q))) =
      Set.range fun z : Circle => (z ^ p, z ^ q) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z ^ g, by simp only [zpow_mul]⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨z, rfl⟩ := zpow_surjective hg w
    exact ⟨z, by simp only [zpow_mul]⟩

/-- The curves of slopes `(-p, -q)` and `(p, q)` have the same image. -/
theorem range_slopeMap_neg (p q : ℤ) :
    Set.range (fun z : Circle => (z ^ (-p), z ^ (-q))) =
      Set.range fun z : Circle => (z ^ p, z ^ q) := by
  have := range_slopeMap_mul (g := -1) (by norm_num) p q
  simpa using this

/-- The curve of slope `(0, 0)` is the single point `(1, 1)`. -/
theorem range_slopeMap_zero :
    Set.range (fun z : Circle => (z ^ (0 : ℤ), z ^ (0 : ℤ))) = {((1 : Circle), (1 : Circle))} := by
  ext x
  simp only [zpow_zero, Set.mem_range, exists_const, Set.mem_singleton_iff]
  exact eq_comm

/-- The curve of slope `(1, 0)` is the circle `Circle × {1}`. -/
theorem range_slopeMap_one_zero :
    Set.range (fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ))) = {x : Circle × Circle | x.2 = 1} := by
  ext ⟨a, b⟩
  simp only [zpow_one, zpow_zero, Set.mem_range, Prod.mk.injEq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, -, rfl⟩; rfl
  · rintro rfl; exact ⟨a, rfl, rfl⟩

/-- The curve of slope `(0, 1)` is the circle `{1} × Circle`. -/
theorem range_slopeMap_zero_one :
    Set.range (fun z : Circle => (z ^ (0 : ℤ), z ^ (1 : ℤ))) = {x : Circle × Circle | x.1 = 1} := by
  ext ⟨a, b⟩
  simp only [zpow_one, zpow_zero, Set.mem_range, Prod.mk.injEq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl, -⟩; rfl
  · rintro rfl; exact ⟨b, rfl, rfl⟩

/-- The curves of slopes `(1, 0)` and `(0, 1)` meet in exactly one point. -/
theorem range_slopeMap_one_zero_inter :
    Set.range (fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ))) ∩
      Set.range (fun z : Circle => (z ^ (0 : ℤ), z ^ (1 : ℤ))) = {((1 : Circle), (1 : Circle))} := by
  rw [range_slopeMap_one_zero, range_slopeMap_zero_one]
  ext ⟨a, b⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  exact and_comm

/-- Every point of the curve of slope `(p, q)` satisfies the equation `x ^ (-q) * y ^ p = 1`. -/
theorem slopeMap_mem_kernel (p q : ℤ) (z : Circle) : (z ^ p) ^ (-q) * (z ^ q) ^ p = 1 := by
  rw [← zpow_mul, ← zpow_mul, ← zpow_add]
  have : p * -q + q * p = 0 := by ring
  rw [this, zpow_zero]

/-- For coprime `p`, `q` the curve of slope `(p, q)` is exactly the set of solutions of
`x ^ (-q) * y ^ p = 1` on the torus. -/
theorem range_slopeMap_eq_kernel {p q : ℤ} (h : IsCoprime p q) :
    Set.range (fun z : Circle => (z ^ p, z ^ q)) =
      {x : Circle × Circle | x.1 ^ (-q) * x.2 ^ p = 1} := by
  obtain ⟨a, b, hab⟩ := h
  ext ⟨x, y⟩
  simp only [Set.mem_range, Prod.mk.injEq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact slopeMap_mem_kernel p q z
  · intro hxy
    have hxy' : y ^ p = x ^ q := by
      have := hxy
      rw [zpow_neg, inv_mul_eq_one] at this
      exact this.symm
    refine ⟨x ^ a * y ^ b, ?_, ?_⟩
    · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm b p, zpow_mul y p b, hxy', ← zpow_mul,
        ← zpow_add]
      have : a * p + q * b = 1 := by linarith
      rw [this, zpow_one]
    · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm a q, zpow_mul x q a, ← hxy', ← zpow_mul,
        ← zpow_add]
      have : p * a + b * q = 1 := by linarith
      rw [this, zpow_one]

/-! ### Unimodular changes of coordinates -/

section Unimodular

variable {G : Type*} [CommGroup G]

/-- Change of coordinates on a commutative group by a unimodular integer matrix, first
coordinate: with `a p + b q = 1`, the pair `(x ^ a * y ^ b, x ^ (-q) * y ^ p)` determines `x`. -/
theorem unimodular_fst {a b p q : ℤ} (hab : a * p + b * q = 1) (x y : G) :
    (x ^ a * y ^ b) ^ p * (x ^ (-q) * y ^ p) ^ (-b) = x := by
  simp only [mul_zpow, ← zpow_mul]
  rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  have e1 : a * p + -q * -b = 1 := by linarith
  have e2 : b * p + p * -b = 0 := by ring
  rw [e1, e2, zpow_one, zpow_zero, mul_one]

/-- Change of coordinates on a commutative group by a unimodular integer matrix, second
coordinate. -/
theorem unimodular_snd {a b p q : ℤ} (hab : a * p + b * q = 1) (x y : G) :
    (x ^ a * y ^ b) ^ q * (x ^ (-q) * y ^ p) ^ a = y := by
  simp only [mul_zpow, ← zpow_mul]
  rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  have e1 : a * q + -q * a = 0 := by ring
  have e2 : b * q + p * a = 1 := by linarith
  rw [e1, e2, zpow_one, zpow_zero, one_mul]

/-- The inverse change of coordinates, first coordinate. -/
theorem unimodular_inv_fst {a b p q : ℤ} (hab : a * p + b * q = 1) (z u : G) :
    (z ^ p * u ^ (-b)) ^ a * (z ^ q * u ^ a) ^ b = z := by
  simp only [mul_zpow, ← zpow_mul]
  rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  have e1 : p * a + q * b = 1 := by linarith
  have e2 : -b * a + a * b = 0 := by ring
  rw [e1, e2, zpow_one, zpow_zero, mul_one]

/-- The inverse change of coordinates, second coordinate. -/
theorem unimodular_inv_snd {a b p q : ℤ} (hab : a * p + b * q = 1) (z u : G) :
    (z ^ p * u ^ (-b)) ^ (-q) * (z ^ q * u ^ a) ^ p = u := by
  simp only [mul_zpow, ← zpow_mul]
  rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  have e1 : p * -q + q * p = 0 := by ring
  have e2 : -b * -q + a * p = 1 := by linarith
  rw [e1, e2, zpow_one, zpow_zero, one_mul]

end Unimodular

/-! ### Arcs and roots of unity -/

/-! ### Counting intersection points -/

/-- On the circle, `z ^ d = 1` for an integer `d` is the same as `z ^ |d| = 1`. -/
theorem zpow_eq_one_iff_pow_natAbs (z : Circle) (d : ℤ) : z ^ d = 1 ↔ z ^ d.natAbs = 1 := by
  rcases Int.natAbs_eq d with h | h
  · conv_lhs => rw [h, zpow_natCast]
  · conv_lhs => rw [h, zpow_neg, zpow_natCast, inv_eq_one]

/-- The circle contains exactly `|d|` solutions of `z ^ d = 1`, for a non-zero integer `d`. -/
theorem ncard_zpow_eq_one {d : ℤ} (hd : d ≠ 0) : {z : Circle | z ^ d = 1}.ncard = d.natAbs := by
  have hn : d.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hd
  have : NeZero d.natAbs := ⟨hn⟩
  have e : {z : Circle | z ^ d = 1} ≃ rootsOfUnity d.natAbs Circle :=
    { toFun := fun z => ⟨toUnits z.1, by
        rw [mem_rootsOfUnity, ← map_pow, (zpow_eq_one_iff_pow_natAbs z.1 d).1 z.2, map_one]⟩
      invFun := fun u => ⟨toUnits.symm u.1, by
        have h1 := u.2
        rw [mem_rootsOfUnity] at h1
        rw [Set.mem_ofPred_eq, zpow_eq_one_iff_pow_natAbs, ← map_pow, h1, map_one]⟩
      left_inv := fun z => by simp
      right_inv := fun u => by simp }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e,
    Nat.card_congr (rootsOfUnityCircleEquiv d.natAbs).toEquiv, Complex.card_rootsOfUnity]

/-- For coprime `(p, q)` and coprime `(r, s)` with non-zero determinant `p * s - q * r`, the
curves of slopes `(p, q)` and `(r, s)` on the torus meet in exactly `|p * s - q * r|` points. -/
theorem ncard_range_slopeMap_inter {p q r s : ℤ} (hpq : IsCoprime p q) (hrs : IsCoprime r s)
    (hd : p * s - q * r ≠ 0) :
    (Set.range (fun z : Circle => (z ^ p, z ^ q)) ∩
      Set.range (fun z : Circle => (z ^ r, z ^ s))).ncard = (p * s - q * r).natAbs := by
  have h1 : Set.range (fun z : Circle => (z ^ p, z ^ q)) ∩
      Set.range (fun z : Circle => (z ^ r, z ^ s)) =
      (fun z : Circle => (z ^ p, z ^ q)) '' {z : Circle | z ^ (-(p * s - q * r)) = 1} := by
    rw [range_slopeMap_eq_kernel hrs]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨z, rfl⟩, hz⟩
      refine ⟨z, ?_, rfl⟩
      simp only at hz
      rw [← zpow_mul, ← zpow_mul, ← zpow_add] at hz
      rw [← hz]
      congr 1
      ring
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, rfl⟩, ?_⟩
      simp only
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← hz]
      congr 1
      ring
  rw [h1, Set.ncard_image_of_injective _ (slopeMap_injective hpq),
    ncard_zpow_eq_one (neg_ne_zero.2 hd), Int.natAbs_neg]

end Torus
