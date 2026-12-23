/-
The topology of the orbit of an irreducible representation.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.ReducedFiniteCharacters
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The orbit of an irreducible representation is `SL₂(ℂ)/{±1}`

For a representation `ρ` without common eigenvector the matrices `A * E * A⁻¹`, with `E` a matrix
unit, are continuous functions of the conjugate of `ρ` by `A`, since the values of `ρ` span all
matrices. They determine `A` up to sign, properly in `A`. So the orbit map is a closed map onto
the orbit, hence a quotient map, and its fibres are the pairs `{A, -A}`.

## Main results

* `FarTopology.SkeinFloer.conjRep_eq_conjRep_iff`
* `FarTopology.SkeinFloer.isQuotientMap_orbitMap`
-/

open Matrix CharacterVariety Topology

namespace FarTopology.SkeinFloer

variable {G : Type*} [Group G] {ρ : G →* SpecialLinearGroup (Fin 2) ℂ}

/-- The orbit map of a representation, onto its conjugacy orbit. -/
def orbitMap (ρ : G →* SpecialLinearGroup (Fin 2) ℂ) :
    SpecialLinearGroup (Fin 2) ℂ → conjOrbit ρ :=
  fun A => ⟨conjRep A ρ, A, rfl⟩

/-- Two matrices conjugate an irreducible representation to the same one if and only if they
agree up to sign. -/
theorem conjRep_eq_conjRep_iff
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v)
    (A B : SpecialLinearGroup (Fin 2) ℂ) : conjRep A ρ = conjRep B ρ ↔ A = B ∨ A = -B := by
  constructor
  · intro h
    have h' : conjRep (B⁻¹ * A) ρ = ρ := by
      rw [conjRep_mul_eq, h, ← conjRep_mul_eq, inv_mul_cancel, conjRep_one_eq]
    rcases eq_one_or_eq_neg_one_of_conjRep_eq hρ h' with h1 | h1
    · exact Or.inl (inv_mul_eq_one.1 h1).symm
    · refine Or.inr ?_
      calc A = B * (B⁻¹ * A) := (mul_inv_cancel_left B A).symm
        _ = -B := by rw [h1]; exact Subtype.ext (by simp)
  · rintro (rfl | rfl)
    · rfl
    · refine MonoidHom.ext fun g => Subtype.ext ?_
      simp [conjRep_apply_eq, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

/-- The conjugates of the matrix units by a matrix, with the adjugate in place of the inverse.
They are the monomials of degree two in the entries. -/
def unitConjugates (z : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  z * Matrix.single i j 1 * z.adjugate

/-- The monomials of degree two are a proper map of the matrix. -/
theorem isProperMap_unitConjugates : IsProperMap unitConjugates := by
  have hcont : Continuous unitConjugates :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_adjugate
  have : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℂ))
  refine isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun K hK => ?_⟩
  -- the absolute value of each square of an entry is bounded on the preimage
  have hbound : ∀ i j k l : Fin 2, ∃ R : ℝ, ∀ z ∈ unitConjugates ⁻¹' K,
      ‖unitConjugates z i j k l‖ ≤ R := by
    intro i j k l
    have hev : Continuous fun F : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ => ‖F i j k l‖ := by
      fun_prop
    obtain ⟨R, hR⟩ := (hK.image hev).bddAbove
    exact ⟨R, fun z hz => hR ⟨_, hz, rfl⟩⟩
  choose R hR using hbound
  let S : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, (|R i j k l| + 1)
  have hS : ∀ i j k l, |R i j k l| + 1 ≤ S := fun i j k l =>
    le_trans (le_trans (le_trans
      (Finset.single_le_sum (f := fun l => |R i j k l| + 1) (fun _ _ => by positivity)
        (Finset.mem_univ l))
      (Finset.single_le_sum (f := fun k => ∑ l, (|R i j k l| + 1)) (fun _ _ => by positivity)
        (Finset.mem_univ k)))
      (Finset.single_le_sum (f := fun j => ∑ k, ∑ l, (|R i j k l| + 1))
        (fun _ _ => by positivity) (Finset.mem_univ j)))
      (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∑ l, (|R i j k l| + 1))
        (fun _ _ => by positivity) (Finset.mem_univ i))
  -- each entry is bounded by the bound on its square
  have hentry : ∀ z ∈ unitConjugates ⁻¹' K, ∀ a b, z a b ∈ Metric.closedBall (0 : ℂ) S := by
    intro z hz a b
    have hsq : ∃ i j k l, ‖unitConjugates z i j k l‖ = ‖z a b‖ ^ 2 := by
      refine ⟨b, 1 - b, a, 1 - a, ?_⟩
      fin_cases a <;> fin_cases b <;>
        simp [unitConjugates, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
    obtain ⟨i, j, k, l, hsq⟩ := hsq
    have h1 : ‖z a b‖ ^ 2 + 1 ≤ S :=
      le_trans (by linarith [hR i j k l z hz, hsq, le_abs_self (R i j k l)]) (hS i j k l)
    rw [mem_closedBall_zero_iff]
    nlinarith [sq_nonneg (‖z a b‖ - 1), norm_nonneg (z a b)]
  exact IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) S)
    (hK.isClosed.preimage hcont) fun z hz a _ b _ => hentry z hz a b

/-- **The orbit of an irreducible representation is the quotient of `SL₂(ℂ)` by the sign.** -/
theorem isQuotientMap_orbitMap
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g : G, ∃ μ : ℂ, (ρ g).1 *ᵥ v = μ • v) :
    @IsQuotientMap _ _ _ (TopologicalSpace.induced Subtype.val (repTopology G))
      (orbitMap ρ) := by
  let _ := repTopology G
  have hind : IsEmbedding (Subtype.val : SpecialLinearGroup (Fin 2) ℂ → _) :=
    IsEmbedding.subtypeVal
  have hSLclosed : IsClosed {M : Matrix (Fin 2) (Fin 2) ℂ | M.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hval : IsClosedEmbedding
      (Subtype.val : SpecialLinearGroup (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) :=
    hSLclosed.isClosedEmbedding_subtypeVal
  -- the conjugates of the matrix units, as functions of the conjugate representation
  have hspan : ∀ i j : Fin 2, ∃ c : G →₀ ℂ,
      Finsupp.linearCombination ℂ (fun g => (ρ g).1) c = Matrix.single i j 1 := fun i j =>
    (Finsupp.mem_span_range_iff_exists_finsupp (v := fun g => (ρ g).1)).1
      (by rw [span_range_eq_top hρ]; trivial) |>.imp fun c hc => by
        rw [Finsupp.linearCombination_apply]; exact hc
  choose c hc using hspan
  let ψ : (G →* SpecialLinearGroup (Fin 2) ℂ) → Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun η i j => ∑ g ∈ (c i j).support, c i j g • (η g).1
  have hψcont : Continuous ψ :=
    continuous_pi fun i => continuous_pi fun j => continuous_finsetSum _ fun g _ =>
      (continuous_apply_repTopology g).const_smul (c i j g)
  have hψ : ∀ A : SpecialLinearGroup (Fin 2) ℂ, ψ (conjRep A ρ) = unitConjugates A.1 := by
    intro A
    funext i j
    rw [unitConjugates, ← hc i j, Finsupp.linearCombination_apply, Finsupp.sum, Matrix.mul_sum,
      Matrix.sum_mul]
    simp only [ψ, conjRep_apply_eq, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
      Matrix.mul_smul, Matrix.smul_mul]
  have hcont : Continuous (orbitMap ρ) := by
    refine (continuous_induced_rng.2 (continuous_pi fun g => ?_)).subtype_mk _
    simp only [Function.comp_apply, conjRep_apply_eq, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_inv]
    exact (hind.continuous.matrix_mul continuous_const).matrix_mul
      hind.continuous.matrix_adjugate
  have hsurj : Function.Surjective (orbitMap ρ) := by
    rintro ⟨η, A, rfl⟩
    exact ⟨A, rfl⟩
  refine (IsClosedMap.isQuotientMap (fun S hS => ?_) hcont hsurj)
  have himage : orbitMap ρ '' S =
      (fun η : conjOrbit ρ => ψ η.1) ⁻¹' (unitConjugates '' (Subtype.val '' S)) := by
    ext η
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact ⟨A.1, ⟨A, hA, rfl⟩, (hψ A).symm⟩
    · rintro ⟨-, ⟨B, hB, rfl⟩, hBη⟩
      obtain ⟨A, rfl⟩ := hsurj η
      refine ⟨B, hB, Subtype.ext (MonoidHom.ext fun g => Subtype.ext ?_)⟩
      -- equal monomials give equal conjugates of every matrix
      have hBA : unitConjugates B.1 = unitConjugates A.1 := hBη.trans (hψ A)
      have hall : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, B.1 * M * B.1.adjugate =
          A.1 * M * A.1.adjugate := by
        intro M
        rw [Matrix.matrix_eq_sum_single M]
        simp only [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by simp]
        simp only [Matrix.mul_smul, Matrix.smul_mul]
        exact congrArg (M i j • ·) (congrFun (congrFun hBA i) j)
      simp only [orbitMap, conjRep_apply_eq, SpecialLinearGroup.coe_mul,
        SpecialLinearGroup.coe_inv]
      exact hall _
  rw [himage]
  exact (isProperMap_unitConjugates.isClosedMap _ (hval.isClosedMap S hS)).preimage
    (hψcont.comp continuous_subtype_val)

end FarTopology.SkeinFloer
