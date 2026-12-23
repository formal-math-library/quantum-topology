/-
The symplectic density of a family of irreducible representations depends only on the trace
functions of the family.
-/
import Canon.Lemmas.SU2Rep.SymplecticVolume
import Canon.Lemmas.SU2Rep.TraceClass

/-!
# The symplectic density and the trace functions

The Goldman pairing of crossed homomorphisms passes to cohomology classes and is invariant under
conjugation: `SU2Rep.goldmanForm_add_coboundary`, `SU2Rep.goldmanForm_conj`.  At an irreducible
representation the class of a crossed homomorphism is detected by the trace functions
(`SU2Rep.mem_coboundaries_of_re_trace_eq_zero`).  Hence two families of representations with the
same trace functions near a parameter `x`, which are conjugate and irreducible at `x`, have the
same matrix of Goldman pairings of their tangents at `x`, and the same symplectic density:
`SU2Rep.familyDensity_eq_of_re_trace_eq`.
-/

open Matrix Topology

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-! ### The pairing on cohomology classes -/

section Pairing

variable {g : ℕ} (a b : Fin g → Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)

/-- The Goldman pairing is unchanged when the representation and the two functions are
conjugated by a matrix of `SU(2)`. -/
theorem goldmanForm_conj (A : specialUnitaryGroup (Fin 2) ℂ)
    (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b (conj A ρ) (fun γ => A.1 * u γ * (A⁻¹).1) (fun γ => A.1 * v γ * (A⁻¹).1) =
      goldmanForm a b ρ u v := by
  rw [goldmanForm_eq_foxSum, goldmanForm_eq_foxSum]
  exact foxSum_congr a b fun x y => cup_conj ρ A u v x y

variable {a b ρ}

/-- The Goldman pairing of a principal crossed homomorphism with a crossed homomorphism
vanishes, when the product of the commutators is `1`. -/
theorem goldmanForm_coboundary_left
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    {c v : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hc : c ∈ coboundaries ρ) (hv : v ∈ cocycles ρ) :
    goldmanForm a b ρ c v = 0 := by
  obtain ⟨X, -, rfl⟩ := (mem_coboundaries_iff ρ).1 hc
  rw [goldmanForm_eq_foxSum]
  exact foxSum_cup_coboundary_left ρ a b hR X ((mem_cocycles_iff ρ).1 hv).2

/-- The Goldman pairing of a crossed homomorphism with a principal crossed homomorphism
vanishes, when the product of the commutators is `1`. -/
theorem goldmanForm_coboundary_right
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    {u d : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ cocycles ρ) (hd : d ∈ coboundaries ρ) :
    goldmanForm a b ρ u d = 0 := by
  have hd' := coboundaries_le_cocycles ρ hd
  have h := foxSum_cup_antisymm ρ a b hR ((mem_cocycles_iff ρ).1 hu).2
    ((mem_cocycles_iff ρ).1 hd').2
  have h0 := goldmanForm_coboundary_left hR hd hu
  rw [goldmanForm_eq_foxSum] at h0 ⊢
  rw [h, h0, neg_zero]

/-- The Goldman pairing of two crossed homomorphisms depends only on their classes modulo the
principal crossed homomorphisms, when the product of the commutators is `1`. -/
theorem goldmanForm_add_coboundary
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    {u v c d : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ cocycles ρ) (hv : v ∈ cocycles ρ)
    (hc : c ∈ coboundaries ρ) (hd : d ∈ coboundaries ρ) :
    goldmanForm a b ρ (u + c) (v + d) = goldmanForm a b ρ u v := by
  have h1 := goldmanForm_coboundary_right hR hu hd
  have h2 := goldmanForm_coboundary_left hR hc hv
  have h3 := goldmanForm_coboundary_left hR hc (coboundaries_le_cocycles ρ hd)
  rw [← goldmanFormBilin_apply] at h1 h2 h3 ⊢
  simp only [map_add, LinearMap.add_apply, h1, h2, h3, add_zero]
  rfl

end Pairing

/-! ### Families with the same trace functions -/

section Family

variable {n : ℕ}

/-- The derivative of the trace function of `γ` along a family of representations in the `i`-th
coordinate direction is the real part of the trace of the tangent of the family at `γ` times
the image of `γ`. -/
theorem fderiv_re_trace (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x) (i : Fin n)
    (γ : Γ) :
    fderiv ℝ (fun y => ((ρ y γ).1.trace).re) x (EuclideanSpace.single i 1) =
      ((tangentCocycle ρ x i γ * (ρ x γ).1).trace).re := by
  have e : (fun y => ((ρ y γ).1.trace).re) =
      fun y => Complex.reCLM ((ρ y γ).1 0 0 + (ρ y γ).1 1 1) := by
    funext y
    rw [Matrix.trace_fin_two]
    rfl
  have hd : HasFDerivAt (fun y => (ρ y γ).1 0 0 + (ρ y γ).1 1 1)
      (fderiv ℝ (fun y => (ρ y γ).1 0 0) x + fderiv ℝ (fun y => (ρ y γ).1 1 1) x) x :=
    (hρ γ 0 0).hasFDerivAt.add (hρ γ 1 1).hasFDerivAt
  have h : HasFDerivAt (fun y => ((ρ y γ).1.trace).re)
      (Complex.reCLM.comp (fderiv ℝ (fun y => (ρ y γ).1 0 0) x +
        fderiv ℝ (fun y => (ρ y γ).1 1 1) x)) x := by
    rw [e]
    exact Complex.reCLM.hasFDerivAt.comp x hd
  rw [h.fderiv]
  unfold tangentCocycle
  rw [mul_assoc, coe_inv_mul_self, mul_one, Matrix.trace_fin_two]
  simp

/-- **The pairings of the tangents depend only on the trace functions.**  Let `ρ` and `ρ'` be two
families of representations, differentiable at `x`, whose trace functions agree near `x`, such
that `ρ x` is a conjugate of `ρ' x` and `ρ' x` is irreducible.  Then the Goldman pairings of the
tangents of the two families at `x` agree, when the product of the commutators is `1`. -/
theorem goldmanForm_tangentCocycle_eq_of_re_trace_eq {g : ℕ} {a b : Fin g → Γ}
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    (ρ ρ' : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x)
    (hρ' : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ' y γ).1 p q) x)
    (htr : ∀ γ : Γ, (fun y => ((ρ y γ).1.trace).re) =ᶠ[𝓝 x] fun y => ((ρ' y γ).1.trace).re)
    {A : specialUnitaryGroup (Fin 2) ℂ} (hconj : ρ x = conj A (ρ' x))
    (hirr : IsIrreducible (ρ' x)) (i j : Fin n) :
    goldmanForm a b (ρ x) (tangentCocycle ρ x i) (tangentCocycle ρ x j) =
      goldmanForm a b (ρ' x) (tangentCocycle ρ' x i) (tangentCocycle ρ' x j) := by
  obtain ⟨γ₀, δ₀, hne⟩ := (forall_invariant_iff_exists_not_commute _).1 hirr
  have hτ : ∀ i, tangentCocycle ρ x i ∈ cocycles (ρ x) := tangentCocycle_mem_cocycles ρ hρ
  have hτ' : ∀ i, tangentCocycle ρ' x i ∈ cocycles (ρ' x) := tangentCocycle_mem_cocycles ρ' hρ'
  have hA1 : (A⁻¹).1 * A.1 = 1 := coe_inv_mul_self A
  have hA2 : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
  have hA1' : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (A⁻¹).1 * (A.1 * X) = X := fun X => by
    rw [← mul_assoc, hA1, one_mul]
  have hA2' : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, A.1 * ((A⁻¹).1 * X) = X := fun X => by
    rw [← mul_assoc, hA2, one_mul]
  have hval : ∀ γ, (ρ x γ).1 = A.1 * (ρ' x γ).1 * (A⁻¹).1 := fun γ => by
    rw [hconj]
    rfl
  have hinv : ∀ γ, ((ρ x γ)⁻¹).1 = A.1 * ((ρ' x γ)⁻¹).1 * (A⁻¹).1 := fun γ => by
    have h : (ρ x γ)⁻¹ = A * (ρ' x γ)⁻¹ * A⁻¹ := by
      rw [hconj]
      change (A * ρ' x γ * A⁻¹)⁻¹ = _
      group
    rw [h]
    rfl
  -- the tangents of `ρ`, conjugated back, are crossed homomorphisms for `ρ' x`
  set u : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun i γ => (A⁻¹).1 * tangentCocycle ρ x i γ * A.1 with hu
  have hu_mem : ∀ i, u i ∈ cocycles (ρ' x) := by
    intro i
    refine (mem_cocycles_iff _).2 ⟨fun γ => ?_, fun γ δ => ?_⟩
    · have h := conj_mem_su2 A⁻¹ (((mem_cocycles_iff _).1 (hτ i)).1 γ)
      rwa [inv_inv] at h
    · simp only [hu]
      rw [((mem_cocycles_iff _).1 (hτ i)).2 γ δ, hval, hinv]
      simp only [mul_add, add_mul, mul_assoc, hA1', hA1, mul_one]
  -- the difference with the tangents of `ρ'` is killed by all trace functions
  have hw : ∀ i, u i - tangentCocycle ρ' x i ∈ coboundaries (ρ' x) := by
    intro i
    refine mem_coboundaries_of_re_trace_eq_zero hne (sub_mem (hu_mem i) (hτ' i)) fun γ => ?_
    have h1 := fderiv_re_trace ρ hρ i γ
    have h2 := fderiv_re_trace ρ' hρ' i γ
    rw [(htr γ).fderiv_eq, h2] at h1
    have h3 : (u i γ * (ρ' x γ).1).trace = (tangentCocycle ρ x i γ * (ρ x γ).1).trace := by
      simp only [hu]
      rw [hval γ]
      calc ((A⁻¹).1 * tangentCocycle ρ x i γ * A.1 * (ρ' x γ).1).trace
          = ((A⁻¹).1 * (tangentCocycle ρ x i γ * (A.1 * (ρ' x γ).1))).trace := by
            simp only [mul_assoc]
        _ = (tangentCocycle ρ x i γ * (A.1 * (ρ' x γ).1) * (A⁻¹).1).trace :=
            Matrix.trace_mul_comm _ _
        _ = (tangentCocycle ρ x i γ * (A.1 * (ρ' x γ).1 * (A⁻¹).1)).trace := by
            simp only [mul_assoc]
    rw [Pi.sub_apply, sub_mul, Matrix.trace_sub, Complex.sub_re, h3, h1, sub_self]
  -- conjugation invariance and invariance under principal crossed homomorphisms
  have hconjτ : ∀ i, tangentCocycle ρ x i = fun γ => A.1 * u i γ * (A⁻¹).1 := by
    intro i
    funext γ
    simp only [hu, mul_assoc, hA2', hA2, mul_one]
  have hsum : ∀ i, u i = tangentCocycle ρ' x i + (u i - tangentCocycle ρ' x i) := fun i => by
    abel
  rw [hconjτ i, hconjτ j, hconj, goldmanForm_conj, hsum i, hsum j]
  exact goldmanForm_add_coboundary hR (hτ' i) (hτ' j) (hw i) (hw j)

/-- **The symplectic density depends only on the trace functions.**  Two families of
representations, differentiable at `x`, whose trace functions agree near `x`, such that the
representations at `x` are conjugate and irreducible, have the same symplectic density at `x`,
when the product of the commutators is `1`. -/
theorem familyDensity_eq_of_re_trace_eq {g : ℕ} {a b : Fin g → Γ}
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    (ρ ρ' : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x)
    (hρ' : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ' y γ).1 p q) x)
    (htr : ∀ γ : Γ, (fun y => ((ρ y γ).1.trace).re) =ᶠ[𝓝 x] fun y => ((ρ' y γ).1.trace).re)
    {A : specialUnitaryGroup (Fin 2) ℂ} (hconj : ρ x = conj A (ρ' x))
    (hirr : IsIrreducible (ρ' x)) :
    familyDensity a b ρ x = familyDensity a b ρ' x := by
  unfold familyDensity
  have h : (Matrix.of fun i j : Fin n =>
      goldmanForm a b (ρ x) (tangentCocycle ρ x i) (tangentCocycle ρ x j)) =
      Matrix.of fun i j : Fin n =>
        goldmanForm a b (ρ' x) (tangentCocycle ρ' x i) (tangentCocycle ρ' x j) := by
    ext i j
    exact goldmanForm_tangentCocycle_eq_of_re_trace_eq hR ρ ρ' hρ hρ' htr hconj hirr i j
  rw [h]

end Family

end SU2Rep
