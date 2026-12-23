import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Braided
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootVectorWeight

/-!
# Weights of the even monomials

The even monomial `F^(m) K_m Q^ev(κ) E^(n)` has the weight `∑ (n_r - m_r) γ_r`, and an element of
one weight in their lattices only involves the monomials of that weight.

## Main definitions

* `Canon.FormalQuantumGroup.pbwWeight`: the weight of an index.

## Main results

* `Canon.FormalQuantumGroup.isRootWeight_evenMonomial`: the weights.
* `Canon.FormalQuantumGroup.mem_weightLattice_of_isRootWeight`,
  `mem_weightSpan_of_isRootWeight`: elements of one weight.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I]

section Field

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]

/-- The weight `∑ (n_r - m_r) γ_r` of an index of a PBW monomial. -/
def pbwWeight (D : CartanDatum I) {w : List I} (J : PBWIndex w) : I →₀ ℤ :=
  ∑ r, J.2.2 r • D.wordRoot w r - ∑ r, J.1 r • D.wordRoot w r

variable {D : CartanDatum I} {d : I → kˣ} {w : List I}

omit [DecidableEq I] [CharZero k] in
/-- The Cartan part of an even monomial commutes with each `H j`. -/
theorem commute_H_evenCartanMonomial (M : Matrix I I k) (κ : I → ℕ) (j : I) :
    Commute (H D.a d j) (evenCartanMonomial D.a d M κ) := by
  refine Finset.noncommProd_commute _ _ _ _ fun i _ ↦ ?_
  show mk D.a d (PowerSeries.C (freeH j)) * _ = _ * mk D.a d (PowerSeries.C (freeH j))
  rw [← map_mul, ← map_mul]
  refine mk_congr ?_
  rw [map_mul, map_mul, mapAlgHom_evenCartanSeries,
    show PowerSeries.mapAlgHom (constClass D.a d) (PowerSeries.C (freeH j)) =
      PowerSeries.C (constClass D.a d (freeH j)) by simp [PowerSeries.mapAlgHom_apply]]
  refine commute_C_evenCartanSeries ?_ _ _
  simp only [cartanRow, map_sum, map_smul]
  exact Commute.sum_right _ _ _ fun l _ ↦ (commute_constClass_H j l).smul_right _

/-- The even monomials are weight vectors. -/
theorem isRootWeight_evenMonomial (h : IsStandardData D d w) (J : PBWIndex w) :
    IsRootWeight D d (pbwWeight D J) (rootLeg D.a d 0 (evenMonomial D d w J)) := by
  intro j
  have hT : ∀ i, ∃ f : FormalQuantumGroup D.a d →ₐ[k] FormalQuantumGroup D.a d, ∀ u,
      f (mk D.a d u) = mk D.a d (HAdic.extend (braidSymmetry D.a d i) u) := fun i ↦
    let ⟨T, hT⟩ := exists_braidSymmetry_hom_of_scaling h.isFiniteType one_ne_zero
      (fun i ↦ by rw [h.coe_scaling, one_mul]) i
    ⟨T.restrictScalars k, hT⟩
  have hm := H_mul_pbwMonomial_of_descent hT w J.1 0 0 j
  have hn := H_mul_pbwMonomial_of_descent hT w 0 J.2.2 0 j
  have hc : H D.a d j * evenCartanMonomial D.a d (Matrix.diagonal fun i ↦ (d i : k)) J.2.1 -
      evenCartanMonomial D.a d (Matrix.diagonal fun i ↦ (d i : k)) J.2.1 * H D.a d j =
        (0 : k) • evenCartanMonomial D.a d (Matrix.diagonal fun i ↦ (d i : k)) J.2.1 := by
    rw [zero_smul, sub_eq_zero]
    exact commute_H_evenCartanMonomial _ _ j
  have := H_mul_mul_sub_mul_mul_H (H_mul_mul_sub_mul_mul_H hm hc) hn
  rw [← map_mul, ← map_mul, ← map_sub, ← map_smul, evenMonomial, this]
  congr 2
  simp [pbwWeight, add_comm, sub_eq_add_neg]

end Field

variable {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

omit [DecidableEq I] in
/-- In finite type an element of the root lattice is determined by the coroots. -/
theorem eq_of_forall_coroot_eq (hD : D.IsFiniteType) {β γ : I →₀ ℤ}
    (h : ∀ j, D.rootLattice.coroot j β = D.rootLattice.coroot j γ) : β = γ := by
  classical
  by_contra hne
  refine (hD.2 _ (sub_ne_zero.2 hne)).ne' ?_
  rw [IsRootWeight.form_eq_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_sub, h, sub_self, mul_zero, mul_zero]

omit [DecidableEq I] in
/-- A combination of independent weight vectors has the weight `γ` only if the vectors of other
weights do not occur in it. -/
theorem eq_of_isRootWeight_linearCombination {ι : Type*} {b : ι → RootPower D.a d 1}
    {wt : ι → I →₀ ℤ} (hD : D.IsFiniteType) (hb : LinearIndependent (PowerSeries ℂ) b)
    (hwt : ∀ J, IsRootWeight D d (wt J) (b J)) {γ : I →₀ ℤ} {c : ι →₀ PowerSeries ℂ}
    (hc : IsRootWeight D d γ (Finsupp.linearCombination (PowerSeries ℂ) b c)) {J : ι}
    (hJ : c J ≠ 0) : wt J = γ := by
  refine eq_of_forall_coroot_eq hD fun j ↦ ?_
  have key : Finsupp.linearCombination (PowerSeries ℂ) b (Finsupp.onFinset c.support
      (fun L ↦ c L * ((D.rootLattice.coroot j (wt L) - D.rootLattice.coroot j γ : ℤ) :
        PowerSeries ℂ)) fun L hL ↦ Finsupp.mem_support_iff.2 fun h0 ↦ hL (by simp [h0])) = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      Finsupp.support_onFinset_subset _ (by simp)]
    have h1 := hc j
    rw [← sub_eq_zero, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
    refine Eq.trans (Finset.sum_congr rfl fun L _ ↦ ?_) h1
    rw [Finsupp.onFinset_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, hwt L j,
      Int.cast_smul_eq_zsmul ℂ, Int.cast_smul_eq_zsmul ℂ, ← smul_comm (c L), ← smul_sub,
      ← sub_smul, mul_smul, Int.cast_smul_eq_zsmul]
  have h0 := DFunLike.congr_fun (linearIndependent_iff.1 hb _ key) J
  simp only [Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply, mul_eq_zero, hJ, false_or]
    at h0
  rw [← map_intCast (PowerSeries.C (R := ℂ)), map_eq_zero_iff _ PowerSeries.C_injective,
    Int.cast_eq_zero, sub_eq_zero] at h0
  exact h0

variable {ι : Type*} {e : ι → FormalQuantumGroup D.a d} {wt : ι → I →₀ ℤ} {s : ι → PowerSeries ℂ}

omit [DecidableEq I] in
/-- An element of weight `γ` in a lattice of independent weight vectors is in its part of weight
`γ`. -/
theorem mem_weightLattice_of_isRootWeight (hD : D.IsFiniteType)
    (he : LinearIndependent (PowerSeries ℂ) fun J ↦ rootLeg D.a d (0 : Fin 1) (e J))
    (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J))) {γ : I →₀ ℤ}
    {x : RootPower D.a d 1} (hx : x ∈ dilatation (fun J ↦ rootLeg D.a d 0 (e J)) s)
    (hγ : IsRootWeight D d γ x) : x ∈ weightLattice e wt s γ := by
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  let F : ι →₀ PowerSeries ℂ := Finsupp.onFinset f.support
    (fun L ↦ (f L : PowerSeries ℂ) * s L) fun L hL ↦
    Finsupp.mem_support_iff.2 fun h0 ↦ hL (by simp [h0])
  have hF : Finsupp.linearCombination (PowerSeries ℂ) (fun J ↦ rootLeg D.a d (0 : Fin 1) (e J)) F
      = x := by
    rw [← hf, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset F Finsupp.support_onFinset_subset _ (by simp)]
    exact Finset.sum_congr rfl fun L _ ↦ by simp [F, mul_smul, Subring.smul_def]
  rw [← hf]
  refine Submodule.sum_mem _ fun J _ ↦ ?_
  by_cases h0 : F J = 0
  · simp only [Subring.smul_def, smul_smul,
      show (f J : PowerSeries ℂ) * s J = 0 from h0, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨J, eq_of_isRootWeight_linearCombination hD he hwt (hF.symm ▸ hγ) h0⟩, rfl⟩)

omit [DecidableEq I] in
/-- An element of weight `γ` in the integral lattice of independent weight vectors is in its part
of weight `γ`. -/
theorem mem_weightSpan_of_isRootWeight (hD : D.IsFiniteType)
    (he : LinearIndependent (PowerSeries ℂ) fun J ↦ rootLeg D.a d (0 : Fin 1) (e J))
    (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J))) {γ : I →₀ ℤ}
    {x : RootPower D.a d 1} (hx : x ∈ parameterSpan fun J ↦ rootLeg D.a d 0 (e J))
    (hγ : IsRootWeight D d γ x) : x ∈ weightSpan e wt γ := by
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  let F : ι →₀ PowerSeries ℂ := f.mapRange Subtype.val rfl
  have hF : Finsupp.linearCombination (PowerSeries ℂ) (fun J ↦ rootLeg D.a d (0 : Fin 1) (e J)) F
      = x := by
    rw [← hf, Finsupp.linearCombination_apply, show F = f.mapRange Subtype.val rfl from rfl]
    exact (Finsupp.sum_mapRange_index fun J ↦
      zero_smul (PowerSeries ℂ) (rootLeg D.a d (0 : Fin 1) (e J))).trans rfl
  rw [← hf]
  refine Submodule.sum_mem _ fun J hJ ↦ ?_
  have h0 : F J ≠ 0 := by
    simpa [F] using Finsupp.mem_support_iff.1 hJ
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨J, eq_of_isRootWeight_linearCombination hD he hwt (hF.symm ▸ hγ) h0⟩, rfl⟩)

end Canon.FormalQuantumGroup

end
