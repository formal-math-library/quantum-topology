import Canon.LinearAlgebra.QuadraticForm.Lattice
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped TensorProduct
open LinearMap (BilinForm)
open LinearMap.BilinForm

namespace LatticeSanity

/-- The Gram matrix `[[2, -1], [-1, 2]]` on `ℤ²` (the root lattice `A₂`). -/
def a2 : BilinForm ℤ (Fin 2 → ℤ) :=
  LinearMap.mk₂ ℤ (fun v w => 2 * v 0 * w 0 - v 0 * w 1 - v 1 * w 0 + 2 * v 1 * w 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The standard form `diag(1, 1)` on `ℤ²`. -/
def std2 : BilinForm ℤ (Fin 2 → ℤ) :=
  LinearMap.mk₂ ℤ (fun v w => v 0 * w 0 + v 1 * w 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The degenerate form `diag(2, 2, 0)` on `ℤ³`. -/
def d3 : BilinForm ℤ (Fin 3 → ℤ) :=
  LinearMap.mk₂ ℤ (fun v w => 2 * v 0 * w 0 + 2 * v 1 * w 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- `U ⊕ U` on `ℤ⁴`, Gram `[[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]]`, where `U` is the
hyperbolic plane: the even unimodular lattice `II_{2,2}`. -/
def hypUU : BilinForm ℤ (Fin 4 → ℤ) :=
  LinearMap.mk₂ ℤ (fun v w => v 0 * w 1 + v 1 * w 0 + v 2 * w 3 + v 3 * w 2)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The form `2xy` on `ℤ` (the root lattice `A₁ = ⟨2⟩`). -/
def a1 : BilinForm ℤ ℤ :=
  LinearMap.mk₂ ℤ (fun x y => 2 * x * y)
    (fun _ _ _ => by ring) (fun _ _ _ => by simp only [smul_eq_mul]; ring)
    (fun _ _ _ => by ring) (fun _ _ _ => by simp only [smul_eq_mul]; ring)

/-- A positive-definite real quadratic form on a finite-dimensional space has `sigPos` equal to
the dimension. -/
theorem sigPos_eq_finrank_of_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) :
    sigPos Q = Module.finrank ℝ V := by
  refine le_antisymm (sigPos_le_finrank Q) ?_
  have h : (Q.restrict ⊤).PosDef := fun x hx => by
    rw [QuadraticMap.restrict_apply]
    exact hQ _ (by simpa using hx)
  simpa using le_sigPos_of_posDef Q h

/-- A positive-definite real quadratic form has `sigNeg = 0`. -/
theorem sigNeg_eq_zero_of_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) : sigNeg Q = 0 := by
  have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := ⊤) fun x _ => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · simpa using (hQ x hx).le
  rw [finrank_top, sigPos_neg] at h
  omega

/-- `ℝ ⊗[ℤ] ℤ²` has real dimension `2`. -/
theorem finrank_real_tensor_fin_two : Module.finrank ℝ (ℝ ⊗[ℤ] (Fin 2 → ℤ)) = 2 := by
  rw [Module.finrank_baseChange, Module.finrank_fin_fun]

/-- `ℝ ⊗[ℤ] ℤ⁴` has real dimension `4`. -/
theorem finrank_real_tensor_fin_four : Module.finrank ℝ (ℝ ⊗[ℤ] (Fin 4 → ℤ)) = 4 := by
  rw [Module.finrank_baseChange, Module.finrank_fin_fun]

/-- In `ℝ ⊗[ℤ] ℤ⁴` with basis `bᵢ = 1 ⊗ eᵢ`, the plane spanned by `b₀ + s b₁` and `b₂ + s b₃`
(the range of `(a, c) ↦ a (b₀ + s b₁) + c (b₂ + s b₃)`) has dimension `2`. -/
theorem finrank_range_pair_fin_four (s : ℝ) :
    let b := Algebra.TensorProduct.basis ℝ (Pi.basisFun ℤ (Fin 4))
    Module.finrank ℝ (LinearMap.range
      ((LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).smulRight (b 0 + s • b 1) +
        (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).smulRight (b 2 + s • b 3))) = 2 := by
  intro b
  rw [LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  intro c d h
  have h0 := congrArg (fun x => b.repr x 0) h
  have h2 := congrArg (fun x => b.repr x 2) h
  simp at h0 h2
  funext i
  fin_cases i <;> simp [h0, h2]

/-- On that plane the real extension of `U ⊕ U` is `2s(a² + c²)`. -/
theorem hypUU_real_apply_pair (s : ℝ) (c : Fin 2 → ℝ) :
    let b := Algebra.TensorProduct.basis ℝ (Pi.basisFun ℤ (Fin 4))
    LinearMap.BilinMap.toQuadraticMap (hypUU.baseChange ℝ)
      (((LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).smulRight (b 0 + s • b 1) +
        (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).smulRight (b 2 + s • b 3)) c) =
      2 * s * (c 0 * c 0 + c 1 * c 1) := by
  intro b
  simp [b, hypUU, Algebra.TensorProduct.basis_apply, LinearMap.BilinMap.toQuadraticMap_apply]
  ring

/-- `U ⊕ U` is symmetric. -/
theorem hypUU_isSymm : IsSymm hypUU :=
  ⟨fun x y => by simp only [hypUU, LinearMap.mk₂_apply]; ring⟩

/-- `U ⊕ U` is nondegenerate (its Gram determinant is `1`). -/
theorem hypUU_nondegenerate : Nondegenerate hypUU := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have h0 := hx (Pi.single 0 1)
    have h1 := hx (Pi.single 1 1)
    have h2 := hx (Pi.single 2 1)
    have h3 := hx (Pi.single 3 1)
    simp [hypUU] at h0 h1 h2 h3
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  · have h0 := hy (Pi.single 0 1)
    have h1 := hy (Pi.single 1 1)
    have h2 := hy (Pi.single 2 1)
    have h3 := hy (Pi.single 3 1)
    simp [hypUU] at h0 h1 h2 h3
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3]

/-- `A₂` is even, while the standard lattice `ℤ²` is not (`(e₀, e₀) = 1`). Catches a definition
of ⸢even⸣ that asks for every value `B(x, y)` to be even (`A₂` has `B(e₀, e₁) = -1`).
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
theorem isEven_a2_and_not_std : IsEven a2 ∧ ¬ IsEven std2 := by
  refine ⟨fun x => ⟨x 0 * x 0 - x 0 * x 1 + x 1 * x 1, ?_⟩, fun h => ?_⟩
  · simp only [a2, LinearMap.mk₂_apply]
    ring
  · obtain ⟨r, hr⟩ := h (Pi.single 0 1)
    simp [std2] at hr
    omega

/-- `A₂` is symmetric.
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
theorem a2_isSymm : IsSymm a2 :=
  ⟨fun x y => by simp only [a2, LinearMap.mk₂_apply]; ring⟩

/-- `A₂` is nondegenerate (its Gram determinant is `3`).
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
theorem a2_nondegenerate : Nondegenerate a2 := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have h0 := hx (Pi.single 0 1)
    have h1 := hx (Pi.single 1 1)
    simp [a2] at h0 h1
    have ha : x 0 = 0 := by omega
    have hb : x 1 = 0 := by omega
    funext i
    fin_cases i <;> simp [ha, hb]
  · have h0 := hy (Pi.single 0 1)
    have h1 := hy (Pi.single 1 1)
    simp [a2] at h0 h1
    have ha : y 0 = 0 := by omega
    have hb : y 1 = 0 := by omega
    funext i
    fin_cases i <;> simp [ha, hb]

/-- The real extension of `A₂` is positive definite: `2c₀² - 2c₀c₁ + 2c₁² > 0` for `c ≠ 0`.
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
theorem a2_real_posDef : (LinearMap.BilinMap.toQuadraticMap (a2.baseChange ℝ)).PosDef := by
  intro x hx
  let b := Algebra.TensorProduct.basis ℝ (Pi.basisFun ℤ (Fin 2))
  have hx' : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 :=
    (b.sum_repr x).symm.trans (Fin.sum_univ_two _)
  have hne : b.repr x 0 ≠ 0 ∨ b.repr x 1 ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_or, not_not] at h
    apply hx
    rw [hx', h.1, h.2]
    simp
  rw [LinearMap.BilinMap.toQuadraticMap_apply, hx']
  simp [b, a2, Algebra.TensorProduct.basis_apply]
  rcases hne with h | h
  · nlinarith [sq_nonneg (b.repr x 0 - b.repr x 1), sq_nonneg (b.repr x 1), mul_self_pos.2 h]
  · nlinarith [sq_nonneg (b.repr x 0 - b.repr x 1), sq_nonneg (b.repr x 0), mul_self_pos.2 h]

/-- `A₂` is an even lattice of signature `(2, 0)`. Catches a swapped signature
convention (negative index first), a definition of ⸢even⸣ that asks `B(x, y)` to be even for all
`x, y`, and a signature taken with the wrong sign.
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
theorem a2_isEvenLatticeOfSignature : IsEvenLatticeOfSignature a2 2 0 := by
  refine ⟨isEven_a2_and_not_std.1, a2_isSymm, a2_nondegenerate, ?_, ?_⟩
  · rw [sigPos_eq_finrank_of_posDef a2_real_posDef, finrank_real_tensor_fin_two]
  · exact sigNeg_eq_zero_of_posDef a2_real_posDef

/-- Non-instance: the odd lattice `ℤ²` with `diag(1, 1)` is not an even lattice of signature
`(2, 0)`, although it is symmetric, unimodular and positive definite. Catches a definition that
drops evenness.
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
theorem std2_not_isEvenLatticeOfSignature : ¬ IsEvenLatticeOfSignature std2 2 0 :=
  fun h => isEven_a2_and_not_std.2 h.1

/-- Non-instance: the degenerate even form `diag(2, 2, 0)` on `ℤ³` is not an even lattice of
signature `(2, 0)`, although its real extension has `sigPos = 2` and `sigNeg = 0`. Catches a
definition that drops nondegeneracy.
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
theorem d3_not_isEvenLatticeOfSignature : ¬ IsEvenLatticeOfSignature d3 2 0 := fun h => by
  have h0 := h.2.2.1.1 (Pi.single 2 1) (fun y => by simp [d3])
  simpa using congrFun h0 2

/-- `U ⊕ U` is even: `B(x, x) = 2(x₀x₁ + x₂x₃)`.
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
theorem hypUU_isEven : IsEven hypUU :=
  fun x => ⟨x 0 * x 1 + x 2 * x 3, by simp only [hypUU, LinearMap.mk₂_apply]; ring⟩

/-- With `n ≥ 1`: `II_{2,2} = U ⊕ U` is an even lattice of signature `(2, 2)`. The real
extension is positive definite on the plane spanned by `b₀ + b₁, b₂ + b₃` and negative definite on
the plane spanned by `b₀ - b₁, b₂ - b₃`, and `sigPos + sigNeg ≤ 4`. Catches a definition that
ignores the negative index (`sigNeg = 0`, which admits only positive-definite lattices), a
swapped or doubled index, and a signature read off the Gram diagonal (which is zero here).
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
theorem hypUU_isEvenLatticeOfSignature : IsEvenLatticeOfSignature hypUU 2 2 := by
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := LinearMap.BilinMap.toQuadraticMap (hypUU.baseChange ℝ))
  rw [finrank_real_tensor_fin_four] at h
  have hp : 2 ≤ sigPos (LinearMap.BilinMap.toQuadraticMap (hypUU.baseChange ℝ)) := by
    refine (finrank_range_pair_fin_four 1) ▸ le_sigPos_of_posDef _ ?_
    rintro ⟨_, c, rfl⟩ hx
    rw [QuadraticMap.restrict_apply, hypUU_real_apply_pair]
    have hc : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra hc
      simp only [ne_eq, not_or, not_not] at hc
      apply hx
      ext1
      simp [hc.1, hc.2]
    rcases hc with hc | hc
    · nlinarith [mul_self_pos.2 hc, mul_self_nonneg (c 1)]
    · nlinarith [mul_self_pos.2 hc, mul_self_nonneg (c 0)]
  have hn : 2 ≤ sigNeg (LinearMap.BilinMap.toQuadraticMap (hypUU.baseChange ℝ)) := by
    refine (finrank_range_pair_fin_four (-1)) ▸ le_sigNeg_of_negDef _ ?_
    rintro ⟨_, c, rfl⟩ hx
    rw [QuadraticMap.restrict_apply, _root_.neg_apply, hypUU_real_apply_pair]
    have hc : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra hc
      simp only [ne_eq, not_or, not_not] at hc
      apply hx
      ext1
      simp [hc.1, hc.2]
    rcases hc with hc | hc
    · nlinarith [mul_self_pos.2 hc, mul_self_nonneg (c 1)]
    · nlinarith [mul_self_pos.2 hc, mul_self_nonneg (c 0)]
  exact ⟨hypUU_isEven, hypUU_isSymm, hypUU_nondegenerate, by omega, by omega⟩

/-- Non-instance in the negative index alone: `A₂` is even, symmetric, nondegenerate and has
`sigPos = 2`, but it is not of signature `(2, 1)`, since its `sigNeg` is `0`. Catches a
definition that ignores `q` or only bounds the negative index from above (`sigNeg ≤ q`).
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
theorem a2_not_isEvenLatticeOfSignature_two_one : ¬ IsEvenLatticeOfSignature a2 2 1 :=
  fun h => by have := h.2.2.2.2.symm.trans a2_isEvenLatticeOfSignature.2.2.2.2; omega

/-- Non-instance in the negative index alone: `II_{2,2}` is not of signature `(2, 1)`, since its
`sigNeg` is `2`. Catches a definition that only bounds the negative index from below
(`q ≤ sigNeg`).
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
theorem hypUU_not_isEvenLatticeOfSignature_two_one : ¬ IsEvenLatticeOfSignature hypUU 2 1 :=
  fun h => by have := h.2.2.2.2.symm.trans hypUU_isEvenLatticeOfSignature.2.2.2.2; omega

/-- `A₁ = ⟨2⟩` is symmetric.
Catalogue: nt-def-discriminant-form-of-a-lattice. -/
theorem a1_isSymm : IsSymm a1 :=
  ⟨fun x y => by simp only [a1, LinearMap.mk₂_apply]; ring⟩

/-- `A₁ = ⟨2⟩` is even.
Catalogue: nt-def-even-lattice-of-signature-2-n. -/
theorem a1_isEven : IsEven a1 :=
  fun x => ⟨x * x, by simp only [a1, LinearMap.mk₂_apply]; ring⟩

/-- Agreement with Mathlib's `LinearMap.BilinForm.dualSubmodule`: `1/2 ⊗ 1` lies in
the dual lattice of `A₁`, since `(1/2 ⊗ 1, 1 ⊗ l) = l ∈ ℤ`. Catches a dual lattice that pairs
against all of `ℚ ⊗ L` (and is then `0`), or that is `L` itself.
Catalogue: nt-def-discriminant-form-of-a-lattice. -/
theorem a1_half_mem_dualLattice :
    (1 / 2 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) ∈ a1.dualLattice ∧
      (1 / 2 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) ∈
        dualSubmodule (a1.baseChange ℚ) (LinearMap.range (TensorProduct.mk ℤ ℚ ℤ 1)) := by
  have h : (1 / 2 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) ∈
      dualSubmodule (a1.baseChange ℚ) (LinearMap.range (TensorProduct.mk ℤ ℚ ℤ 1)) := by
    rintro _ ⟨l, rfl⟩
    refine Submodule.mem_one.2 ⟨l, ?_⟩
    change _ = a1.baseChange ℚ ((1 / 2 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) ((1 : ℚ) ⊗ₜ[ℤ] l)
    rw [baseChange_tmul]
    norm_num [a1]
    ring
  exact ⟨h, h⟩

/-- In the discriminant group `ℤ/2` of `A₁`, the class of `1/2 ⊗ 1` is nonzero, because
`1/2 ⊗ 1` is not in `L`. Catches a carrier that is trivial, and a quotient by the dual lattice
instead of by `L`.
Catalogue: nt-def-discriminant-form-of-a-lattice. -/
theorem a1_discriminantGroup_half_ne_zero :
    (Submodule.Quotient.mk ⟨(1 / 2 : ℚ) ⊗ₜ[ℤ] (1 : ℤ), a1_half_mem_dualLattice.1⟩ :
      a1.DiscriminantGroup) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  intro hmem
  obtain ⟨l, hl⟩ := LinearMap.mem_range.1 hmem
  change (1 : ℚ) ⊗ₜ[ℤ] l = (1 / 2 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) at hl
  have h := congrArg (TensorProduct.rid ℤ ℚ) hl
  rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul] at h
  have h4 : (l : ℚ) = 1 / 2 := by simpa using h
  have h5 : (2 * l : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℚ) * l = 1 by rw [h4]; norm_num)
  omega

/-- The discriminant form of `A₁` takes the value `q(1/2 ⊗ 1) = (1/2)²·2/2 = 1/4 mod ℤ`,
which is nonzero. Catches the normalisation `B(x, x) mod ℤ` (which gives `1/2`) and the sign
`-B(x, x)/2` (which gives `3/4`).
Catalogue: nt-def-discriminant-form-of-a-lattice. -/
theorem a1_discriminantForm_half :
    a1.discriminantForm a1_isSymm a1_isEven
        (Submodule.Quotient.mk ⟨(1 / 2 : ℚ) ⊗ₜ[ℤ] (1 : ℤ), a1_half_mem_dualLattice.1⟩) =
      ((1 / 4 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ∧
    ((1 / 4 : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ≠ 0 := by
  constructor
  · show ((a1.baseChange ℚ ((1 / 2 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) ((1 / 2 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) / 2 : ℚ) :
      ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = _
    rw [baseChange_tmul]
    congr 1
    norm_num [a1]
  · intro h
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨k, hk⟩ := h
    rw [zsmul_eq_mul, mul_one] at hk
    have h4 : (4 * k : ℤ) = 1 := by
      exact_mod_cast (show (4 : ℚ) * k = 1 by rw [hk]; norm_num)
    omega

/-- Non-membership: `1/4 ⊗ 1` is not in the dual lattice of `A₁`, since
`(1/4 ⊗ 1, 1 ⊗ 1) = 1/2 ∉ ℤ`. Catches a dual lattice that is all of `ℚ ⊗ L`, or that pairs
against `ℤ`-multiples of `2` only.
Catalogue: nt-def-discriminant-form-of-a-lattice. -/
theorem a1_quarter_not_mem_dualLattice : (1 / 4 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) ∉ a1.dualLattice := by
  intro h
  obtain ⟨n, hn⟩ := Submodule.mem_one.1
    (h _ (LinearMap.mem_range_self (TensorProduct.mk ℤ ℚ ℤ 1) 1))
  change _ = a1.baseChange ℚ ((1 / 4 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) ((1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ)) at hn
  rw [baseChange_tmul] at hn
  norm_num [a1] at hn
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (show (2 : ℚ) * n = 1 by rw [hn]; norm_num)
  omega

/-- Degenerate case (unimodular): the discriminant group of the standard lattice `ℤ²` with
`diag(1, 1)` is trivial, since an `x = c₀ b₀ + c₁ b₁` in the dual lattice has `cⱼ = (x, 1 ⊗ eⱼ) ∈ ℤ`
and so lies in `L`. Catches a dual lattice that is larger than `L'` (one paired against a proper
sublattice of `L`) and a quotient by less than `L`. The kernel is entered with
`rw [Submodule.mem_comap]`, which the `ℤ`-module instance on the image of `L` must allow.
Catalogue: nt-def-discriminant-form-of-a-lattice. -/
theorem std2_discriminantGroup_subsingleton : Subsingleton std2.DiscriminantGroup := by
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  rintro ⟨x, hx⟩ -
  rw [Submodule.mem_comap]
  let b := Algebra.TensorProduct.basis ℚ (Pi.basisFun ℤ (Fin 2))
  have hx' : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 :=
    (b.sum_repr x).symm.trans (Fin.sum_univ_two _)
  have hc : ∀ j : Fin 2, ∃ n : ℤ, (n : ℚ) = b.repr x j := by
    intro j
    obtain ⟨n, hn⟩ := Submodule.mem_one.1
      (hx _ (LinearMap.mem_range_self (TensorProduct.mk ℤ ℚ (Fin 2 → ℤ) 1) (Pi.single j 1)))
    refine ⟨n, ?_⟩
    rw [hx'] at hn
    fin_cases j <;> simpa [b, std2, Algebra.TensorProduct.basis_apply] using hn
  obtain ⟨n0, h0⟩ := hc 0
  obtain ⟨n1, h1⟩ := hc 1
  refine ⟨![n0, n1], ?_⟩
  change (1 : ℚ) ⊗ₜ[ℤ] ![n0, n1] = x
  rw [hx', ← h0, ← h1]
  simp only [b, Algebra.TensorProduct.basis_apply, Pi.basisFun_apply]
  rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
    mul_one, ← zsmul_one n0, ← zsmul_one n1, TensorProduct.smul_tmul, TensorProduct.smul_tmul,
    ← TensorProduct.tmul_add]
  congr 1
  funext i
  fin_cases i <;> simp

end LatticeSanity
