/-
Leading terms of elements of a quantum torus with respect to an additive weight.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Max

/-!
# Leading terms in a quantum torus

An element of the quantum torus has the leading exponent `a` for an additive weight `φ` on the
lattice if it is a non-zero multiple of `e a` plus generators of strictly smaller weight.  Leading
exponents add under multiplication, and elements with pairwise distinct leading exponents are
linearly independent.
-/

namespace Skein.QuantumTorus

variable {k : Type*} [Field k] {q : kˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}
  (φ : Λ →+ ℤ)

/-- The span of the generators of weight smaller than `d`. -/
noncomputable def weightBelow (q : kˣ) (ω : Λ →+ Λ →+ ℤ) (φ : Λ →+ ℤ) (d : ℤ) :
    Submodule k (QuantumTorus k q ω) :=
  Submodule.span k (e q ω '' {b | φ b < d})

/-- The element `x` is a non-zero multiple of `e a` plus generators of weight smaller than that
of `a`. -/
def HasTopTerm (x : QuantumTorus k q ω) (a : Λ) : Prop :=
  ∃ c : k, c ≠ 0 ∧ x - c • e q ω a ∈ weightBelow q ω φ (φ a)

variable {φ}

/-- A generator of small weight lies in the span of the generators of small weight. -/
theorem e_mem_weightBelow {b : Λ} {d : ℤ} (h : φ b < d) : e q ω b ∈ weightBelow q ω φ d :=
  Submodule.subset_span ⟨b, h, rfl⟩

/-- The spans of generators of bounded weight grow with the bound. -/
theorem weightBelow_mono {d d' : ℤ} (h : d ≤ d') :
    weightBelow q ω φ d ≤ weightBelow q ω φ d' :=
  Submodule.span_mono (Set.image_mono fun _ hb => lt_of_lt_of_le hb h)

/-- Multiplication by a generator shifts the bound on the weight. -/
theorem e_mul_mem_weightBelow {a : Λ} {d : ℤ} {y : QuantumTorus k q ω}
    (hy : y ∈ weightBelow q ω φ d) : e q ω a * y ∈ weightBelow q ω φ (φ a + d) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, rfl⟩ := hy
    rw [e_mul_e]
    exact Submodule.smul_mem _ _ (e_mem_weightBelow (by rw [map_add]; exact add_lt_add_right hb _))
  | zero => simp
  | add p r _ _ hp hr => simpa [mul_add] using Submodule.add_mem _ hp hr
  | smul c p _ hp => simpa using Submodule.smul_mem _ c hp

/-- The product of elements of bounded weight has bounded weight. -/
theorem mul_mem_weightBelow {d d' : ℤ} {x y : QuantumTorus k q ω}
    (hx : x ∈ weightBelow q ω φ d) (hy : y ∈ weightBelow q ω φ d') :
    x * y ∈ weightBelow q ω φ (d + d') := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact weightBelow_mono (by have : φ a < d := ha; omega) (e_mul_mem_weightBelow hy)
  | zero => simp
  | add p r _ _ hp hr => simpa [add_mul] using Submodule.add_mem _ hp hr
  | smul c p _ hp => simpa using Submodule.smul_mem _ c hp

/-- Multiplication by a generator on the right shifts the bound on the weight. -/
theorem mul_e_mem_weightBelow {a : Λ} {d : ℤ} {x : QuantumTorus k q ω}
    (hx : x ∈ weightBelow q ω φ d) : x * e q ω a ∈ weightBelow q ω φ (d + φ a) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb, rfl⟩ := hy
    rw [e_mul_e]
    exact Submodule.smul_mem _ _ (e_mem_weightBelow (by rw [map_add]; exact add_lt_add_left hb _))
  | zero => simp
  | add p r _ _ hp hr => simpa [add_mul] using Submodule.add_mem _ hp hr
  | smul c p _ hp => simpa using Submodule.smul_mem _ c hp

/-- A non-zero multiple of a generator has the exponent of that generator as leading exponent. -/
theorem hasTopTerm_smul_e {c : k} (hc : c ≠ 0) (a : Λ) : HasTopTerm φ (c • e q ω a) a :=
  ⟨c, hc, by simp⟩

/-- A generator has its exponent as leading exponent. -/
theorem hasTopTerm_e (a : Λ) : HasTopTerm φ (e q ω a) a :=
  ⟨1, one_ne_zero, by simp⟩

/-- Adding terms of smaller weight keeps the leading exponent. -/
theorem HasTopTerm.add_below {x y : QuantumTorus k q ω} {a : Λ} (hx : HasTopTerm φ x a)
    (hy : y ∈ weightBelow q ω φ (φ a)) : HasTopTerm φ (x + y) a := by
  obtain ⟨c, hc, h⟩ := hx
  exact ⟨c, hc, by rw [add_sub_right_comm]; exact add_mem h hy⟩

/-- Leading exponents add under multiplication. -/
theorem HasTopTerm.mul {x y : QuantumTorus k q ω} {a b : Λ} (hx : HasTopTerm φ x a)
    (hy : HasTopTerm φ y b) : HasTopTerm φ (x * y) (a + b) := by
  obtain ⟨c, hc, hx⟩ := hx
  obtain ⟨d, hd, hy⟩ := hy
  refine ⟨c * d * ((q ^ ω a b : kˣ) : k),
    mul_ne_zero (mul_ne_zero hc hd) (Units.ne_zero _), ?_⟩
  have key : x * y - (c * d * ((q ^ ω a b : kˣ) : k)) • e q ω (a + b) =
      (x - c • e q ω a) * (y - d • e q ω b) + d • ((x - c • e q ω a) * e q ω b) +
        c • (e q ω a * (y - d • e q ω b)) := by
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, e_mul_e,
      mul_assoc]
    abel
  rw [key, map_add]
  exact add_mem (add_mem (mul_mem_weightBelow hx hy)
    (Submodule.smul_mem _ d (mul_e_mem_weightBelow hx)))
    (Submodule.smul_mem _ c (e_mul_mem_weightBelow hy))

/-- A power has the multiple of the leading exponent as leading exponent. -/
theorem HasTopTerm.pow {x : QuantumTorus k q ω} {a : Λ} (hx : HasTopTerm φ x a) (m : ℕ) :
    HasTopTerm φ (x ^ m) (m • a) := by
  induction m with
  | zero => simpa [e_zero] using (hasTopTerm_e (q := q) (ω := ω) (φ := φ) 0)
  | succ m ih => simpa [pow_succ, succ_nsmul] using ih.mul hx

/-- An ordered product of powers has the corresponding combination of the leading exponents as
leading exponent. -/
theorem hasTopTerm_prod_pow {N : ℕ} {x : Fin N → QuantumTorus k q ω} {a : Fin N → Λ}
    (hx : ∀ i, HasTopTerm φ (x i) (a i)) (m : Fin N → ℕ) :
    HasTopTerm φ (List.ofFn fun i => x i ^ m i).prod (∑ i, m i • a i) := by
  induction N with
  | zero => simpa [e_zero] using (hasTopTerm_e (q := q) (ω := ω) (φ := φ) 0)
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact ((hx 0).pow _).mul (ih (fun i => hx i.succ) fun i => m i.succ)

/-- The coefficient of a generator vanishes on generators of weight below its own. -/
theorem coeff_apply_eq_zero {d : ℤ} {b : Λ} {y : QuantumTorus k q ω}
    (hy : y ∈ weightBelow q ω φ d) (hb : d ≤ φ b) : coeff q ω y b = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    rw [coeff_e, Finsupp.single_eq_of_ne]
    rintro rfl
    exact absurd (lt_of_lt_of_le (show φ b < d from ha) hb) (lt_irrefl _)
  | zero => simp
  | add p r _ _ hp hr => simp [hp, hr]
  | smul c p _ hp => simp [hp]

/-- Elements with pairwise distinct leading exponents are linearly independent. -/
theorem linearIndependent_of_hasTopTerm {ι : Type*} {x : ι → QuantumTorus k q ω} {a : ι → Λ}
    (hx : ∀ i, HasTopTerm φ (x i) (a i)) (ha : Function.Injective a) :
    LinearIndependent k x := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hgi
  obtain ⟨j, hj, hmax⟩ := (s.filter fun j => g j ≠ 0).exists_max_image (fun j => φ (a j))
    ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  rw [Finset.mem_filter] at hj
  obtain ⟨c, hc, hxj⟩ := hx j
  have h := congrArg (fun v => coeff q ω v (a j)) hg
  simp only [map_sum, map_smul, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem j hj.1] at h
  · have hcoef : coeff q ω (x j) (a j) = c := by
      have := coeff_apply_eq_zero hxj (le_refl (φ (a j)))
      simpa [map_sub, map_smul, coeff_e, sub_eq_zero] using this
    rw [hcoef, smul_eq_mul] at h
    exact mul_ne_zero hj.2 hc h
  · intro l hl hlj
    by_cases hgl : g l = 0
    · simp [hgl]
    obtain ⟨d, -, hxl⟩ := hx l
    have := coeff_apply_eq_zero hxl (hmax l (Finset.mem_filter.2 ⟨hl, hgl⟩))
    have hne : a j ≠ a l := fun h => hlj (ha h).symm
    simp only [map_sub, map_smul, coeff_e, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
      Pi.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero, sub_zero] at this
    simp [this]

end Skein.QuantumTorus
