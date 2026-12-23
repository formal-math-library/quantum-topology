import Canon.Lemmas.Published5.SchwartzAction.HalfParameter
import Canon.Lemmas.Published5.SchwartzAction.TorusFunction
import Canon.Lemmas.Published5.SchwartzAction.WeylResolvent

/-!
# The maximal domain of the torus with one puncture

Fock and Goncharov let the modular double of the functions on the quantum moduli space act on its
maximal domain in the Hilbert space of a triangulation.  For the torus with one puncture and
`ħ = 1 / 2` this is no ∗-representation: conjugate functions do not have adjoint operators there.
So the Schwartz spaces of a `Published5.ModuliRepresentation` are smaller than the maximal domains.

For `ħ = 1 / 2` the parts of negative weight of every function are divisible by `1 + X ^ 2`, where
`X` is the coordinate of an edge.  This has the value zero where the logarithm of `X` is `π i / 2`,
so the maximal domain contains values of the resolvent of this logarithm that the closures of the
operators on the entire vectors do not have.

## Main results

* `Published5.not_isStarRepresentation_puncturedTorus`: the modular double has no ∗-representation
  on the maximal domain.
* `Published5.ModuliRepresentation.schwartzSpace_ne`: the Schwartz spaces are not the maximal
  domains.
-/

open Complex FareySet FareySet.IdealTriangulation FareySet.Modular FurtherTheory.WeylOrbit Skein
open Skein.QuantumTorus
open scoped InnerProductSpace LaurentPolynomial Real TensorProduct

noncomputable section

namespace Published5

open SchwartzAction

section General

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : NondegenerateTriangulation G p cusp ι → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {lam : C → ℝ} {W : ∀ T, (ι → ℝ) → V T →L[ℂ] V T}

/-- A function that has a part of weight `-2` in the direction of an edge prevents a
∗-representation on the maximal domain for `ħ = 1 / 2`. -/
theorem not_isStarRepresentation_of_eq
    (hW : ∀ T : NondegenerateTriangulation G p cusp ι,
      T.1.IsHeisenbergRepresentation (1 / 2) lam (W T))
    {T T' : NondegenerateTriangulation G p cusp ι} {k : ι} (hk : T.1.IsFlip T'.1 k)
    (hT : ∀ i, Even (T.1.adjacency i k)) {m₀ m₁ : ι → ℤ}
    (hm₀ : 0 ≤ T.1.edgeForm m₀ (Pi.single k 1)) (hm₁ : T.1.edgeForm m₁ (Pi.single k 1) = -2)
    {c : QuantumFunctions G p cusp ι ⊗[ℤ] QuantumFunctions G p cusp ι} (hc : star c = c)
    (hcW : entireAction one_half_pos.ne' hW T c = monomialOperator (hW T).mul_eq m₀ +
      (1 + monomialOperator (hW T).mul_eq (2 • Pi.single k 1)) *
        monomialOperator (hW T).mul_eq m₁) :
    ¬ IsStarRepresentation (maximalSchwartzSpace one_half_pos.ne' hW T)
      (maximalSchwartzAction one_half_pos.ne' hW T) := by
  intro hs
  have := (hW T).nontrivial
  obtain ⟨f', f, h1, h2⟩ := exists_inner_ne (hW T).mul_eq (T.1.sum_mul_adjacency_self _)
    (hW T).map_zero (hW T).norm_map (hW T).continuous (b := fun i => (Pi.single k 1 : ι → ℤ) i)
    (m := fun i => m₁ i) (by
      rw [sum_mul_adjacency, hm₁]
      push_cast
      ring)
  have hb : (complexOperator (hW T).mul_eq fun i => -2 * I * ((Pi.single k 1 : ι → ℤ) i : ℝ)) =
      monomialOperator (hW T).mul_eq (2 • Pi.single k 1) := by
    refine congrArg _ (funext fun i => ?_)
    simp only [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  simp only [hb] at h1 h2
  set a := entireAction one_half_pos.ne' hW T
  have hdom (d) : (∃ g : V T, ∀ w : entireVectors (W T), ⟪g, w⟫_ℂ = ⟪f', a d w⟫_ℂ) ∧
      ∃ g : V T, ∀ w : entireVectors (W T), ⟪g, w⟫_ℂ = ⟪f, a d w⟫_ℂ := by
    obtain ⟨N, hN, _, ⟨B, hB, rfl⟩, hd⟩ := Submodule.mem_sup.1
      ((isDoubleAction_entireAction one_half_pos.ne' hW T).mem_divisibleOperators hk hT (hW T) d)
    rw [← hd]
    refine h1 N (Submodule.span_mono ?_ hN) B (Submodule.span_mono ?_ hB)
    · rintro _ ⟨m, hm, rfl⟩
      refine ⟨fun i => m i, ?_, rfl⟩
      have hm' : (0 : ℝ) ≤ T.1.edgeForm m (Pi.single k 1) := by exact_mod_cast hm
      rw [Set.mem_ofPred_eq, sum_mul_adjacency]
      positivity
    · rintro _ ⟨m, rfl⟩
      exact ⟨fun i => m i, rfl⟩
  have hf := (mem_maximalDomain_iff (hW T).dense_entireVectors).2 fun d => (hdom d).2
  have hf' := (mem_maximalDomain_iff (hW T).dense_entireVectors).2 fun d => (hdom d).1
  refine h2 (fun i => m₀ i) (by
      have hm' : (0 : ℝ) ≤ T.1.edgeForm m₀ (Pi.single k 1) := by exact_mod_cast hm₀
      rw [sum_mul_adjacency]
      positivity) (maximalSchwartzAction one_half_pos.ne' hW T c ⟨f', hf'⟩)
    (maximalSchwartzAction one_half_pos.ne' hW T c ⟨f, hf⟩) (fun w => ?_) (fun w => ?_) ?_
  · rw [inner_maximalSchwartzAction, hc, hcW]
    rfl
  · rw [inner_maximalSchwartzAction, hc, hcW]
    rfl
  · have := hs.inner_apply c ⟨f', hf'⟩ ⟨f, hf⟩
    rwa [hc] at this

end General

namespace SchwartzAction

/-- The form of the Farey triangulation of the torus. -/
theorem edgeForm_puncturedTorus (m n : Fin 3 → ℤ) : puncturedTorus.edgeForm m n =
    ∑ e, ∑ f, (if e = f + 1 then 2 else if f = e + 1 then -2 else 0) * (m e * n f) := by
  show ∑ e, ∑ f, puncturedTorus.adjacency e f * (m e * n f) = _
  simp only [adjacency_puncturedTorus]

/-- The value of `q + q⁻¹` for `ħ = 1 / 2`. -/
theorem phaseHom_half : phaseHom (1 / 2 : ℝ) (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) =
    0 := by
  have h (n : ℤ) := phaseHom_C_mul_T (1 / 2 : ℝ) 1 n
  simp only [map_one, one_mul] at h
  rw [map_add, h, h, show ((1 : ℤ) * (π * (1 / 2 : ℝ) * I) : ℂ) = π / 2 * I by push_cast; ring,
    show ((-1 : ℤ) * (π * (1 / 2 : ℝ) * I) : ℂ) = -π / 2 * I by push_cast; ring,
    exp_pi_div_two_mul_I, exp_neg_pi_div_two_mul_I]
  simp

/-- A function on the quantum moduli space of the torus that is its own conjugate, and its operator
for `ħ = 1 / 2`. -/
theorem exists_torusOperator :
    ∃ A : QuantumFunctions torusGroup (modelProj torusGroup Cusp (Fin 3))
        (modelCusp torusGroup Cusp (Fin 3)) (Fin 3), star A = A ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {lam : Cusp → ℝ} {W : (Fin 3 → ℝ) → H →L[ℂ] H}
        (hW : puncturedTorus.IsHeisenbergRepresentation (1 / 2) lam W) {a},
        IsDoubleAction (1 / 2) ⟨puncturedTorus, isNondegenerate_torus _⟩ W a →
          a (A ⊗ₜ 1) = monomialOperator hW.mul_eq ![0, 1, 1] +
            (1 + monomialOperator hW.mul_eq (2 • Pi.single 1 1)) *
              monomialOperator hW.mul_eq ![0, -1, -1] := by
  obtain ⟨A, hA⟩ := exists_torusFunction
  refine ⟨A, ?_, fun {H} _ _ _ {lam W} hW {a} ha => ?_⟩
  · refine inverseChart_injective ⟨puncturedTorus, isNondegenerate_torus _⟩
      ((basis _ _).repr.injective (Finsupp.ext fun m => ?_))
    rw [repr_inverseChart_star, hA]
    simp only [map_add, map_smul, ← basis_apply, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, map_mul, LaurentPolynomial.invert_T, Finsupp.single_apply,
      apply_ite LaurentPolynomial.invert, map_one, map_zero, neg_neg,
      add_comm (LaurentPolynomial.T (-1))]
  · refine LinearMap.ext fun x => Subtype.ext ?_
    have hx : ∀ m, (monomialOperator hW.mul_eq m x : H) =
        extendedOrbit W x fun i => -(I * m i) := fun m =>
      congrArg (extendedOrbit W x) (funext fun i => by push_cast; ring)
    rw [ha.apply_left, hA, add_mul, one_mul,
      monomialOperator_mul _ (complexForm_adjacency puncturedTorus _), edgeForm_puncturedTorus,
      show (∑ e, ∑ f, _ : ℤ) = 4 by decide,
      show (2 • Pi.single 1 1 + ![0, -1, -1] : Fin 3 → ℤ) = ![0, 1, -1] by decide,
      show cexp (π / 2 * ((4 : ℤ) : ℂ) * I) = 1 from
        (congrArg cexp (by push_cast; ring)).trans exp_two_pi_mul_I, one_smul]
    simp only [map_add _ (_ + _) _, map_add _ (e _ _ _) _, torusValue_smul, torusValue_e,
      phaseHom_half, zero_smul, add_zero, LinearMap.add_apply, Submodule.coe_add, hx]
    abel

end SchwartzAction

variable {V : NondegenerateTriangulation torusGroup (modelProj torusGroup Cusp (Fin 3))
    (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) → Type*}
  [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
  {lam : Cusp → ℝ} {W : ∀ T, (Fin 3 → ℝ) → V T →L[ℂ] V T}

/-- **The modular double of the torus with one puncture has no ∗-representation on its maximal
domain for `ħ = 1 / 2`.** -/
theorem not_isStarRepresentation_puncturedTorus
    (hW : ∀ T : NondegenerateTriangulation torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3),
        T.1.IsHeisenbergRepresentation (1 / 2) lam (W T)) :
    ¬ IsStarRepresentation
      (maximalSchwartzSpace one_half_pos.ne' hW ⟨puncturedTorus, isNondegenerate_torus _⟩)
      (maximalSchwartzAction one_half_pos.ne' hW ⟨puncturedTorus, isNondegenerate_torus _⟩) := by
  obtain ⟨A, hA, hA'⟩ := exists_torusOperator
  obtain ⟨T', hk, -⟩ := exists_isFlip_puncturedTorus
  refine not_isStarRepresentation_of_eq hW (T' := ⟨T', isNondegenerate_torus _⟩) hk (fun i => ?_)
    ?_ ?_ (c := A ⊗ₜ 1) ?_ (hA' (hW ⟨puncturedTorus, isNondegenerate_torus _⟩)
      (isDoubleAction_entireAction one_half_pos.ne' hW _))
  · rw [adjacency_puncturedTorus]
    revert i
    decide
  · rw [edgeForm_puncturedTorus]
    decide
  · rw [edgeForm_puncturedTorus]
    decide
  · simp [hA]

/-- **The Schwartz spaces of the torus with one puncture are not the maximal domains for
`ħ = 1 / 2`.** -/
theorem ModuliRepresentation.schwartzSpace_ne
    {hW : ∀ T : NondegenerateTriangulation torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3),
        T.1.IsHeisenbergRepresentation (1 / 2) lam (W T)}
    (R : ModuliRepresentation hW) : R.schwartzSpace ≠ maximalSchwartzSpace one_half_pos.ne' hW :=
  fun h => not_isStarRepresentation_puncturedTorus hW
    ((R.schwartzSpace_eq_iff one_half_pos isInnerEdge_torus).1 h _)

end Published5
