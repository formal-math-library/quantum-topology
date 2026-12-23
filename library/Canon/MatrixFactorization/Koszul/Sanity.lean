import Canon.MatrixFactorization.Koszul
import Canon.MatrixFactorization.Cohomology
import Canon.MatrixFactorization.Operations
import Canon.Lemmas.MatrixFactorization.Computations
import Mathlib.Algebra.Ring.GeomSum

/-!
# Tests for the Koszul factorization of rank one

The factorization `{a, b}` has one even and one odd basis element, the differential multiplies
the even one by `a` and the odd one by `b`, and the odd one sits in degree `n + 1 - deg a`.  Its
cohomology is computed when `a` and `b` have no constant term and when `a` has one, its shift is
`{b, a}` with the grading raised, and the arc factorization of Khovanov and Rozansky is an
instance.
-/

namespace MatrixFactorization

section

open CategoryTheory

variable {ι : Type}

/-- Property. The factorization `{a, b}` has the form `R → R{n + 1 - k} → R`: an even basis
element `g₀` of degree `0` and an odd one `g₁` of degree `n + 1 - k`, and no others; the
differential takes `g₀` to `a g₁` and `g₁` to `b g₀`. -/
theorem koszul_form (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k)) :
    let K := koszul n a b k ha hb
    ∃ g₀ g₁ : K.Gen,
      (∀ g, g = g₀ ∨ g = g₁) ∧ K.parity g₀ = 0 ∧ K.parity g₁ = 1 ∧
      K.deg g₀ = 0 ∧ K.deg g₁ = n + 1 - k ∧
      K.d (K.basis g₀) = a • K.basis g₁ ∧ K.d (K.basis g₁) = b • K.basis g₀ := by
  intro K
  refine ⟨(0 : Fin 2), (1 : Fin 2), ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro g
    change Fin 2 at g
    fin_cases g
    · exact Or.inl rfl
    · exact Or.inr rfl
  · show Matrix.toLin' !![0, b; a, 0] (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 0)
      = a • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 1
    funext i
    fin_cases i <;> simp [Matrix.mulVec]
  · show Matrix.toLin' !![0, b; a, 0] (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 1)
      = b • Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) 0
    funext i
    fin_cases i <;> simp [Matrix.mulVec]

/-- Value. When `a` and `b` have no constant term, the even cohomology of `{a, b}` is one
dimensional in degree `0` and vanishes in the other degrees. -/
theorem koszul_finrank_cohomology_even (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ)
    (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k))
    (ha0 : MvPolynomial.constantCoeff a = 0) (hb0 : MvPolynomial.constantCoeff b = 0) (j : ℤ) :
    Module.finrank ℚ ((koszul n a b k ha hb).cohomology 0 j) = if j = 0 then 1 else 0 := by
  obtain ⟨g₀, g₁, hall, hp0, hp1, hd0, hd1, h0, h1⟩ := koszul_form n a b k ha hb
  have hne : g₀ ≠ g₁ := fun h => absurd (hp0.symm.trans (h ▸ hp1)) (by decide)
  rw [GradedFactorization.finrank_cohomology_of_two _ g₀ g₁ hne hall a b h0 h1 ha0 hb0, hp0, hp1,
    hd0]
  have h01 : ¬ ((1 : ZMod 2) = 0) := by decide
  simp [h01, eq_comm]

/-- Value. When `a` and `b` have no constant term, the odd cohomology of `{a, b}` is one
dimensional in degree `n + 1 - k` and vanishes in the other degrees. -/
theorem koszul_finrank_cohomology_odd (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ)
    (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k))
    (ha0 : MvPolynomial.constantCoeff a = 0) (hb0 : MvPolynomial.constantCoeff b = 0) (j : ℤ) :
    Module.finrank ℚ ((koszul n a b k ha hb).cohomology 1 j)
      = if j = n + 1 - k then 1 else 0 := by
  obtain ⟨g₀, g₁, hall, hp0, hp1, hd0, hd1, h0, h1⟩ := koszul_form n a b k ha hb
  have hne : g₀ ≠ g₁ := fun h => absurd (hp0.symm.trans (h ▸ hp1)) (by decide)
  rw [GradedFactorization.finrank_cohomology_of_two _ g₀ g₁ hne hall a b h0 h1 ha0 hb0, hp0, hp1,
    hd1]
  have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
  simp [h01, eq_comm]

/-- Value. When `a` has a nonzero constant term, the factorization `{a, b}` has no cohomology. -/
theorem koszul_subsingleton_cohomology (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ)
    (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k))
    (ha0 : MvPolynomial.constantCoeff a ≠ 0) (ε : ZMod 2) (j : ℤ) :
    Subsingleton ((koszul n a b k ha hb).cohomology ε j) := by
  obtain ⟨g₀, g₁, hall, hp0, hp1, hd0, hd1, h0, h1⟩ := koszul_form n a b k ha hb
  have hne : g₀ ≠ g₁ := fun h => absurd (hp0.symm.trans (h ▸ hp1)) (by decide)
  exact GradedFactorization.subsingleton_cohomology_of_two _ g₀ g₁ hne hall a h0 ha0 ε j

theorem repr_toLin'_basisFun (A : Matrix (Fin 2) (Fin 2) (MvPolynomial ι ℚ)) (g h : Fin 2) :
    (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2)).repr
      (Matrix.toLin' A (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2) g)) h = A h g := by
  simp [Pi.basisFun_apply]

theorem hasDegree_neg_one : HasDegree (-1 : MvPolynomial ι ℚ) 0 := HasDegree.one.neg

/-- Property. The shift of `{a, b}` is `{b, a}` with the grading raised by `deg b - n - 1`. -/
theorem koszul_shift_iso (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ) (ha : HasDegree a k)
    (hb : HasDegree b (2 * (n + 1) - k))
    (ha' : HasDegree a (2 * (n + 1) - (2 * (n + 1) - k))) :
    Nonempty ((koszul n a b k ha hb).shift ≅
      ((koszul n b a (2 * (n + 1) - k) hb ha').gradingShift (2 * (n + 1) - k - n - 1)).ofEq
        (mul_comm b a)) := by
  have hf : IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
      (fun g : Fin 2 => (if g = 0 then (0 : ZMod 2) else 1) + 1)
      (fun g : Fin 2 => if g = 0 then (0 : ℤ) else n + 1 - k)
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
      (fun g : Fin 2 => if g = 0 then (0 : ZMod 2) else 1)
      (fun g : Fin 2 => (if g = 0 then (0 : ℤ) else n + 1 - (2 * (n + 1) - k))
        + (2 * (n + 1) - k - n - 1))
      (Matrix.toLin' !![0, 1; -1, 0]) 0 0 := by
    intro g h
    rw [repr_toLin'_basisFun]
    fin_cases g <;> fin_cases h
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · refine ⟨fun hne => absurd (by decide) hne, ?_⟩
      show HasDegree (-1 : MvPolynomial ι ℚ)
        ((0 : ℤ) + 0 - (n + 1 - (2 * (n + 1) - k) + (2 * (n + 1) - k - n - 1)))
      have e : (0 : ℤ) + 0 - (n + 1 - (2 * (n + 1) - k) + (2 * (n + 1) - k - n - 1)) = 0 := by ring
      rw [e]
      exact hasDegree_neg_one
    · refine ⟨fun hne => absurd (by decide) hne, ?_⟩
      show HasDegree (1 : MvPolynomial ι ℚ)
        (((n : ℤ) + 1 - k) + 0 - (0 + (2 * (n + 1) - k - n - 1)))
      have e : ((n : ℤ) + 1 - k) + 0 - (0 + (2 * (n + 1) - k - n - 1)) = 0 := by ring
      rw [e]
      exact HasDegree.one
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
  have hf' : IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
      (fun g : Fin 2 => if g = 0 then (0 : ZMod 2) else 1)
      (fun g : Fin 2 => (if g = 0 then (0 : ℤ) else n + 1 - (2 * (n + 1) - k))
        + (2 * (n + 1) - k - n - 1))
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
      (fun g : Fin 2 => (if g = 0 then (0 : ZMod 2) else 1) + 1)
      (fun g : Fin 2 => if g = 0 then (0 : ℤ) else n + 1 - k)
      (Matrix.toLin' !![0, -1; 1, 0]) 0 0 := by
    intro g h
    rw [repr_toLin'_basisFun]
    fin_cases g <;> fin_cases h
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · refine ⟨fun hne => absurd (by decide) hne, ?_⟩
      show HasDegree (1 : MvPolynomial ι ℚ)
        ((0 : ℤ) + (2 * (n + 1) - k - n - 1) + 0 - (n + 1 - k))
      have e : (0 : ℤ) + (2 * (n + 1) - k - n - 1) + 0 - (n + 1 - k) = 0 := by ring
      rw [e]
      exact HasDegree.one
    · refine ⟨fun hne => absurd (by decide) hne, ?_⟩
      show HasDegree (-1 : MvPolynomial ι ℚ)
        (((n : ℤ) + 1 - (2 * (n + 1) - k)) + (2 * (n + 1) - k - n - 1) + 0 - 0)
      have e : ((n : ℤ) + 1 - (2 * (n + 1) - k)) + (2 * (n + 1) - k - n - 1) + 0 - 0 = 0 := by ring
      rw [e]
      exact hasDegree_neg_one
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
  have hc : (Matrix.toLin' !![0, 1; -1, 0] : (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
      ∘ₗ (-Matrix.toLin' !![0, b; a, 0]) = Matrix.toLin' !![0, a; b, 0]
        ∘ₗ Matrix.toLin' !![0, 1; -1, 0] := by
    refine LinearMap.ext fun x => funext fun i => ?_
    fin_cases i <;> simp [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  have hc' : (Matrix.toLin' !![0, -1; 1, 0] : (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
      ∘ₗ Matrix.toLin' !![0, a; b, 0] = (-Matrix.toLin' !![0, b; a, 0])
        ∘ₗ Matrix.toLin' !![0, -1; 1, 0] := by
    refine LinearMap.ext fun x => funext fun i => ?_
    fin_cases i <;> simp [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail, mul_comm]
  have e1 : (Matrix.toLin' !![0, -1; 1, 0] : (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
      ∘ₗ Matrix.toLin' !![0, 1; -1, 0] = LinearMap.id := by
    refine LinearMap.ext fun x => funext fun i => ?_
    fin_cases i <;> simp [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  have e2 : (Matrix.toLin' !![0, 1; -1, 0] : (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
      ∘ₗ Matrix.toLin' !![0, -1; 1, 0] = LinearMap.id := by
    refine LinearMap.ext fun x => funext fun i => ?_
    fin_cases i <;> simp [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
  exact ⟨⟨⟨Matrix.toLin' !![0, 1; -1, 0], hf, hc⟩, ⟨Matrix.toLin' !![0, -1; 1, 0], hf', hc'⟩,
    Subtype.ext e1, Subtype.ext e2⟩⟩

/-- Property (Proposition 2 of the source for one pair, first half). On `K = {a, b}` the
multiplication by `a` is null-homotopic: `a = h d + d h` for a map `h` that reverses the parity
and has the degree `-(n + 1)` of a homotopy when the multiplication is read as a homomorphism
from `S = K{deg a}` to `K`. Hence `a` acts by zero on the cohomology of `{a, b}`. -/
theorem koszul_fst_smul_eq_homotopy (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ)
    (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k)) :
    let K := koszul n a b k ha hb
    let S := K.gradingShift k
    ∃ h : K.carrier →ₗ[MvPolynomial ι ℚ] K.carrier,
      IsGradedMap S.basis S.parity S.deg K.basis K.parity K.deg h 1 (-(n + 1)) ∧
        a • LinearMap.id = h ∘ₗ K.d + K.d ∘ₗ h := by
  intro K S
  have hh : IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
      (fun g : Fin 2 => if g = 0 then (0 : ZMod 2) else 1)
      (fun g : Fin 2 => (if g = 0 then (0 : ℤ) else n + 1 - k) + k)
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
      (fun g : Fin 2 => if g = 0 then (0 : ZMod 2) else 1)
      (fun g : Fin 2 => if g = 0 then (0 : ℤ) else n + 1 - k)
      (Matrix.toLin' !![0, 1; 0, 0]) 1 (-(n + 1)) := by
    intro g h
    rw [repr_toLin'_basisFun]
    fin_cases g <;> fin_cases h
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · refine ⟨fun hne => absurd (by decide) hne, ?_⟩
      show HasDegree (1 : MvPolynomial ι ℚ) (((n : ℤ) + 1 - k) + k + -(n + 1) - 0)
      have e : ((n : ℤ) + 1 - k) + k + -(n + 1) - 0 = 0 := by ring
      rw [e]
      exact HasDegree.one
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
  have e1 : a • (LinearMap.id : (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
      = Matrix.toLin' !![0, 1; 0, 0] ∘ₗ Matrix.toLin' !![0, b; a, 0]
        + Matrix.toLin' !![0, b; a, 0] ∘ₗ Matrix.toLin' !![0, 1; 0, 0] := by
    refine LinearMap.ext fun x => funext fun i => ?_
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail, mul_comm]
  exact ⟨Matrix.toLin' !![0, 1; 0, 0], hh, e1⟩

/-- Property (Proposition 2 of the source for one pair, second half). On `K = {a, b}` the
multiplication by `b` is null-homotopic: `b = h d + d h` for a map `h` that reverses the parity
and has the degree `-(n + 1)` of a homotopy when the multiplication is read as a homomorphism
from `S = K{deg b}` to `K`. Hence `b` acts by zero on the cohomology of `{a, b}`. -/
theorem koszul_snd_smul_eq_homotopy (n : ℕ) (a b : MvPolynomial ι ℚ) (k : ℤ)
    (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k)) :
    let K := koszul n a b k ha hb
    let S := K.gradingShift (2 * (n + 1) - k)
    ∃ h : K.carrier →ₗ[MvPolynomial ι ℚ] K.carrier,
      IsGradedMap S.basis S.parity S.deg K.basis K.parity K.deg h 1 (-(n + 1)) ∧
        b • LinearMap.id = h ∘ₗ K.d + K.d ∘ₗ h := by
  intro K S
  have hh : IsGradedMap (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
      (fun g : Fin 2 => if g = 0 then (0 : ZMod 2) else 1)
      (fun g : Fin 2 => (if g = 0 then (0 : ℤ) else n + 1 - k) + (2 * (n + 1) - k))
      (Pi.basisFun (MvPolynomial ι ℚ) (Fin 2))
      (fun g : Fin 2 => if g = 0 then (0 : ZMod 2) else 1)
      (fun g : Fin 2 => if g = 0 then (0 : ℤ) else n + 1 - k)
      (Matrix.toLin' !![0, 0; 1, 0]) 1 (-(n + 1)) := by
    intro g h
    rw [repr_toLin'_basisFun]
    fin_cases g <;> fin_cases h
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · refine ⟨fun hne => absurd (by decide) hne, ?_⟩
      show HasDegree (1 : MvPolynomial ι ℚ)
        ((0 : ℤ) + (2 * (n + 1) - k) + -(n + 1) - (n + 1 - k))
      have e : (0 : ℤ) + (2 * (n + 1) - k) + -(n + 1) - (n + 1 - k) = 0 := by ring
      rw [e]
      exact HasDegree.one
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
    · exact ⟨fun _ => rfl, HasDegree.zero _⟩
  have e1 : b • (LinearMap.id : (Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] _)
      = Matrix.toLin' !![0, 0; 1, 0] ∘ₗ Matrix.toLin' !![0, b; a, 0]
        + Matrix.toLin' !![0, b; a, 0] ∘ₗ Matrix.toLin' !![0, 0; 1, 0] := by
    refine LinearMap.ext fun x => funext fun i => ?_
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail, mul_comm]
  exact ⟨Matrix.toLin' !![0, 0; 1, 0], hh, e1⟩

/-- The polynomial `π = (x₀ⁿ⁺¹ - x₁ⁿ⁺¹) / (x₀ - x₁)` in two variables. -/
noncomputable def arcPi (n : ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (n + 1), MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (n - i)

theorem arcPi_mul (n : ℕ) :
    arcPi n * (MvPolynomial.X 0 - MvPolynomial.X 1)
      = MvPolynomial.X 0 ^ (n + 1) - MvPolynomial.X 1 ^ (n + 1) := by
  have := Commute.geom_sum₂_mul (Commute.all (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)
    (MvPolynomial.X 1)) (n + 1)
  simpa [arcPi] using this

theorem hasDegree_arcPi (n : ℕ) : HasDegree (arcPi n) (2 * n) := by
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h0 := (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Fin 2 => (2 : ℤ)) 0).pow i
  have h1 := (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Fin 2 => (2 : ℤ)) 1).pow (n - i)
  have := h0.mul h1
  convert this using 1
  simp only [nsmul_eq_mul]
  push_cast [Nat.cast_sub hi']
  ring

theorem hasDegree_X_sub_X (n : ℕ) :
    HasDegree (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
      (2 * (n + 1) - 2 * n) := by
  have e : (2 : ℤ) * (n + 1) - 2 * n = 2 := by ring
  rw [e, sub_eq_add_neg]
  exact (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Fin 2 => (2 : ℤ)) 0).add
    (HasDegree.neg (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Fin 2 => (2 : ℤ)) 1))

/-- Example. The factorization of an arc of Khovanov and Rozansky, `{π, x₀ - x₁}` with `π` of
degree `2 n`, is a factorization of `x₀ⁿ⁺¹ - x₁ⁿ⁺¹` of the form `R → R{1 - n} → R`: it has an
even basis element `g₀` of degree `0` and an odd one `g₁` of degree `1 - n`, and no others, with
`d g₀ = π g₁` and `d g₁ = (x₀ - x₁) g₀`. -/
theorem koszul_arc (n : ℕ) :
    let x : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let y : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let K := koszul n (arcPi n) (x - y) (2 * n) (hasDegree_arcPi n) (hasDegree_X_sub_X n)
    let G := K.Gen
    let B := K.basis
    arcPi n * (x - y) = x ^ (n + 1) - y ^ (n + 1) ∧
      ∃ g₀ g₁ : G, (∀ g, g = g₀ ∨ g = g₁) ∧ K.parity g₀ = 0 ∧ K.parity g₁ = 1 ∧
        K.deg g₀ = 0 ∧ K.deg g₁ = 1 - n ∧ K.d (B g₀) = arcPi n • B g₁ ∧
        K.d (B g₁) = (x - y) • B g₀ := by
  intro _ _ _ _ _
  obtain ⟨g₀, g₁, hall, hp0, hp1, hd0, hd1, h0, h1⟩ :=
    koszul_form n (arcPi n) (MvPolynomial.X 0 - MvPolynomial.X 1) (2 * n) (hasDegree_arcPi n)
      (hasDegree_X_sub_X n)
  exact ⟨arcPi_mul n, g₀, g₁, hall, hp0, hp1, hd0, by rw [hd1]; ring, h0, h1⟩

end

end MatrixFactorization
