/-
Orthogonal unitriangular families of symmetric functions.
-/
import Canon.Lemmas.SkeinStructure.Interface.Macdonald
import Canon.Lemmas.SkeinStructure.Macdonald.Degrees

/-!
# Orthogonal unitriangular families

A family that is unitriangular on the Schur functions for the dominance order and orthogonal for
Macdonald's scalar product consists of the Macdonald functions and is a basis.

## Main definitions

* `SkeinStructure.Macdonald.IsUnitriangular P`: the family is unitriangular.

## Main results

* `SkeinStructure.Macdonald.isMacdonaldFunction_of_orthogonal`: the members are Macdonald
  functions.
* `SkeinStructure.Macdonald.eq_of_isMacdonaldFunction`: there are no others.
* `SkeinStructure.Macdonald.span_range_of_isUnitriangular`: they span.
-/

noncomputable section

open MvPolynomial SymmetricFunction

namespace SkeinStructure.Macdonald

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K]

/-- The member of `μ` is the Schur function of `μ` plus lower ones. -/
def IsUnitriangular (P : YoungDiagram → MvPolynomial ℕ K) : Prop :=
  ∀ μ, (schurBasis K).repr (P μ) μ = 1 ∧
    ∀ a, (schurBasis K).repr (P μ) a ≠ 0 → DominanceLE a μ

variable {P : YoungDiagram → MvPolynomial ℕ K}

/-- The Schur function of `μ` from the member of `μ` and the lower ones. -/
theorem schur_eq_sub (hP : IsUnitriangular P) (μ : YoungDiagram) :
    schur K μ = P μ - ∑ a ∈ ((schurBasis K).repr (P μ)).support.erase μ,
      (schurBasis K).repr (P μ) a • schur K a := by
  classical
  have h : P μ = ∑ a ∈ ((schurBasis K).repr (P μ)).support,
      (schurBasis K).repr (P μ) a • schur K a := by
    conv_lhs => rw [← (schurBasis K).linearCombination_repr (P μ)]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  have hμ : μ ∈ ((schurBasis K).repr (P μ)).support := by simp [(hP μ).1]
  rw [eq_sub_iff_add_eq]
  conv_rhs => rw [h, ← Finset.add_sum_erase _ _ hμ, (hP μ).1, one_smul]

/-- The lower terms are strictly below. -/
theorem rowPotential_lt_of_mem_erase (hP : IsUnitriangular P) {μ a : YoungDiagram}
    (h : a ∈ ((schurBasis K).repr (P μ)).support.erase μ) :
    rowPotential a < rowPotential μ ∧ DominanceLE a μ := by
  rw [Finset.mem_erase, Finsupp.mem_support_iff] at h
  have hle := (hP μ).2 a h.2
  obtain ⟨h1, h2⟩ := rowPotential_le hle
  exact ⟨lt_of_le_of_ne h1 fun e => h.1 (h2 e.ge), hle⟩

/-- The family spans. -/
theorem span_range_of_isUnitriangular (hP : IsUnitriangular P) :
    Submodule.span K (Set.range P) = ⊤ := by
  refine eq_top_iff.2 ((span_range_schur K).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨μ, rfl⟩
  induction hμ : rowPotential μ using Nat.strong_induction_on generalizing μ with
  | _ p ih =>
    rw [schur_eq_sub hP μ]
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨μ, rfl⟩)
      (Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_)
    exact ih _ (hμ ▸ (rowPotential_lt_of_mem_erase hP ha).1) a rfl

variable [CharZero K] {q t : K}

variable (hP : IsUnitriangular P)
  (horth : ∀ μ ν, μ ≠ ν →
    pairing q t (powerSumCoords K (P μ)) (powerSumCoords K (P ν)) = 0)

include hP horth

/-- A member is orthogonal to the Schur functions of the diagrams that are not above it, and to
all when it is orthogonal to itself. -/
theorem pairing_schur_eq_zero (μ ν : YoungDiagram)
    (h : ¬ DominanceLE μ ν ∨ pairing q t (powerSumCoords K (P μ)) (powerSumCoords K (P μ)) = 0) :
    pairing q t (powerSumCoords K (P μ)) (powerSumCoords K (schur K ν)) = 0 := by
  induction hν : rowPotential ν using Nat.strong_induction_on generalizing ν with
  | _ p ih =>
    rw [schur_eq_sub hP ν, map_sub, map_sub, map_sum, map_sum]
    have h0 : pairing q t (powerSumCoords K (P μ)) (powerSumCoords K (P ν)) = 0 := by
      rcases eq_or_ne μ ν with rfl | hne
      · exact h.resolve_left fun h' => h' ⟨rfl, fun _ => le_rfl⟩
      · exact horth μ ν hne
    rw [h0, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun a ha => ?_
    obtain ⟨hlt, hle⟩ := rowPotential_lt_of_mem_erase hP ha
    rw [map_smul, map_smul,
      ih _ (hν ▸ hlt) a (h.imp (fun h' h'' => h' (dominanceLE_trans h'' hle)) id) rfl, smul_zero]

/-- The coefficients of a member are triangular and orthogonal below. -/
theorem isOrthogonalTriangular_repr (μ : YoungDiagram) :
    IsOrthogonalTriangular q t μ ((schurBasis K).repr (P μ)) := by
  refine ⟨(hP μ).1, fun ν hν => (hP μ).2 ν (Finsupp.mem_support_iff.1 hν), fun ν hν hne => ?_⟩
  have h := pairing_schur_eq_zero hP horth μ ν (Or.inl fun h' =>
    hne (((rowPotential_le hν).2 (rowPotential_le h').1)))
  conv_lhs at h => rw [← (schurBasis K).linearCombination_repr (P μ)]
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, pairing_schur] using h

variable (hq : ∀ k : ℕ, 0 < k → q ^ k ≠ 1) (ht : ∀ k : ℕ, 0 < k → t ^ k ≠ 1)

include hq ht

/-- No member is orthogonal to itself. -/
theorem pairing_self_ne_zero (μ : YoungDiagram) :
    pairing q t (powerSumCoords K (P μ)) (powerSumCoords K (P μ)) ≠ 0 := fun h0 => by
  have h : ∀ g, pairing q t (powerSumCoords K (P μ)) (powerSumCoords K g) = 0 := fun g => by
    have : g ∈ Submodule.span K (Set.range (schur K)) := by rw [span_range_schur]; trivial
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ν, rfl⟩ := hx
      exact pairing_schur_eq_zero hP horth μ ν (Or.inr h0)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, map_smul, hx, smul_zero]
  have hz := eq_zero_of_pairing_eq_zero hq ht (f := powerSumCoords K (P μ)) fun α _ => by
    rw [pairing_comm, ← (powerSumCoords K).apply_symm_apply (monomial α 1)]
    exact h _
  have h1 := (hP μ).1
  rw [(map_eq_zero_iff _ (powerSumCoords K).injective).1 hz, map_zero] at h1
  simp at h1

/-- The members are linearly independent. -/
theorem linearIndependent_of_orthogonal : LinearIndependent K P := by
  rw [linearIndependent_iff']
  intro s g hg μ hμ
  have h := congrArg (fun F => pairing q t (powerSumCoords K (P μ)) (powerSumCoords K F)) hg
  simp only [map_sum, map_smul, map_zero] at h
  rw [Finset.sum_eq_single μ (fun ν _ hne => by rw [horth μ ν hne.symm, smul_zero])
    (fun h' => absurd hμ h'), smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_right (pairing_self_ne_zero hP horth hq ht μ)

/-- No other coefficients are triangular and orthogonal below. -/
theorem eq_repr_of_isOrthogonalTriangular {μ : YoungDiagram} {c : YoungDiagram →₀ K}
    (hc' : IsOrthogonalTriangular q t μ c) : c = (schurBasis K).repr (P μ) := by
  classical
  obtain ⟨hμ, hle, hc⟩ := hc'
  set δ := c - (schurBasis K).repr (P μ) with hδ
  have hlow : ∀ a ∈ δ.support, DominanceLE a μ ∧ a ≠ μ := fun a ha => by
    rw [Finsupp.mem_support_iff, hδ, Finsupp.sub_apply] at ha
    refine ⟨?_, fun e => ha (by rw [e, hμ, (hP μ).1, sub_self])⟩
    by_contra hn
    exact ha (by rw [Finsupp.notMem_support_iff.1 fun h => hn (hle a h),
      show (schurBasis K).repr (P μ) a = 0 from by_contra fun h => hn ((hP μ).2 a h), sub_self])
  have horth' : ∀ ν, DominanceLE ν μ → ν ≠ μ →
      δ.sum (fun A a => a * schurPairing q t A ν) = 0 := fun ν hν hne => by
    rw [hδ, Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _), hc ν hν hne,
      (isOrthogonalTriangular_repr hP horth μ).2.2 ν hν hne, sub_zero]
  refine sub_eq_zero.1 (?_ : δ = 0)
  by_contra hne
  obtain ⟨a, ha, hmax⟩ := δ.support.exists_max_image rowPotential
    (Finsupp.support_nonempty_iff.2 hne)
  obtain ⟨hale, hane⟩ := hlow a ha
  set x : MvPolynomial ℕ K := δ.sum fun A r => r • schur K A with hx
  -- `x` is orthogonal to the Schur functions below `μ`, hence to the member of `a`
  have hxs : ∀ ν, DominanceLE ν μ → ν ≠ μ →
      pairing q t (powerSumCoords K x) (powerSumCoords K (schur K ν)) = 0 := fun ν h1 h2 => by
    have := horth' ν h1 h2
    simpa [hx, Finsupp.sum, map_sum, pairing_schur] using this
  have hxP : pairing q t (powerSumCoords K x) (powerSumCoords K (P a)) = 0 := by
    rw [← (schurBasis K).linearCombination_repr (P a), Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun ν hν => ?_
    have hνa := (hP a).2 ν (Finsupp.mem_support_iff.1 hν)
    rw [map_smul, map_smul, schurBasis_apply, hxs ν (dominanceLE_trans hνa hale) fun e => hane
      ((rowPotential_le hale).2 (e ▸ (rowPotential_le hνa).1)), smul_zero]
  rw [pairing_comm, hx, Finsupp.sum, map_sum, map_sum,
    Finset.sum_eq_single a (fun ν hν hνne => by
      rw [map_smul, map_smul, pairing_schur_eq_zero hP horth a ν (Or.inl fun h' =>
        hνne ((rowPotential_le h').2 (hmax ν hν)).symm), smul_zero])
      (fun h' => absurd ha h'), map_smul, map_smul, smul_eq_mul] at hxP
  refine Finsupp.mem_support_iff.1 ha ((mul_eq_zero.1 hxP).resolve_right fun h0 => ?_)
  refine pairing_self_ne_zero hP horth hq ht a ?_
  rw [schur_eq_sub hP a, map_sub, map_sub, map_sum, map_sum] at h0
  rwa [Finset.sum_eq_zero (fun ν hν => by
    obtain ⟨hlt, hle'⟩ := rowPotential_lt_of_mem_erase hP hν
    rw [map_smul, map_smul, pairing_schur_eq_zero hP horth a ν (Or.inl fun h' =>
      absurd (rowPotential_le h').1 (not_le.2 hlt)), smul_zero]), sub_zero] at h0

/-- The members are Macdonald functions. -/
theorem isMacdonaldFunction_of_orthogonal (μ : YoungDiagram) :
    IsMacdonaldFunction q t μ (P μ) := by
  refine isMacdonaldFunction_of_coeff (fun k => ht (k + 1) k.succ_pos) _
    (isOrthogonalTriangular_repr hP horth μ) ?_
    fun c' hc' => eq_repr_of_isOrthogonalTriangular hP horth hq ht hc'
  conv_lhs => rw [← (schurBasis K).linearCombination_repr (P μ)]
  simp [Finsupp.linearCombination_apply]

/-- A Macdonald function of `μ` is the member of `μ`. -/
theorem eq_of_isMacdonaldFunction {μ : YoungDiagram} {F : MvPolynomial ℕ K}
    (hF : IsMacdonaldFunction q t μ F) : F = P μ := by
  obtain ⟨c, h1, h2, rfl, h3⟩ := exists_coeff_of_isMacdonaldFunction hF
  rw [eq_repr_of_isOrthogonalTriangular hP horth hq ht ⟨h1, h2, h3⟩]
  conv_rhs => rw [← (schurBasis K).linearCombination_repr (P μ)]
  simp [Finsupp.linearCombination_apply]

end SkeinStructure.Macdonald

end
