/-
Level flags counted by the invariant flags with a cut, through the dual family.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.Incidence
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.StableCuts
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.StrictFamily

/-!
# The count through the dual family

When the fibres of the dual family are counted on nilpotent pairs by strict flags with a cut, the
level flags of every pair are counted by its types at the cut: both families lie over the same
pieces of nilpotent orbits, and the incidence turns strict flags into invariant ones.

## Main results

* `SkeinStructure.PlaneCurve.exists_levelFlags_eq_typeCuts_of_dual`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {n : ℕ} [NeZero n] {μ : YoungDiagram}

/-- The dual family over pieces of nilpotent orbits. -/
theorem chi_dualFamily_eq_sum (hμ : μ.cells.card = n) (a : End ℂ (Fin n → ℂ))
    (η : Dual ℂ (Fin n → ℂ)) {N : ℕ} {U : Fin N → Set ((Fin n × Fin n) ⊕ Fin n → ℂ)}
    {r : Fin N → (Fin n × Fin n) ⊕ Fin n → ℂ}
    {g : Fin N → ((Fin n × Fin n) ⊕ Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hU : ∀ k, IsConstructible (complexCoord ⁻¹' U k))
    (hd : Pairwise fun k m => Disjoint (U k) (U m))
    (hcov : {ξ | IsNilpotent (vecMatrix ξ) ∧ ξ ⬝ᵥ pairVec a η = 1} = ⋃ k, U k)
    (hr : ∀ k, r k ∈ U k)
    (hg : ∀ k i j, IsRationalOn (fun z => g k (complexCoord z) i j) (complexCoord ⁻¹' U k))
    (hgU : ∀ k, ∀ ξ ∈ U k, IsUnit (g k ξ).det ∧ pairAct (g k ξ) ξ = r k) :
    subspaceChi (levelFlags μ 1 (fun _ => ⊤) a η) =
      ∑ k, chi (complexCoord ⁻¹' U k) * chi (complexCoord ⁻¹' dualFibre μ (r k)) := by
  have hμ' : μ.cells.card = Fintype.card (Fin n) := by rw [hμ, Fintype.card_fin]
  obtain ⟨hE, hchi⟩ := chi_dualFamily (μ := μ) hμ' a η
  have h1 : ∀ k, ∀ ξ ∈ U k, ξ ⬝ᵥ pairVec a η = 1 := fun k ξ hξ =>
    (hcov.ge (mem_iUnion_of_mem k hξ)).2
  rw [← hchi]
  refine (chi_eq_sum_mul_fibres (r := r) hU hd hg (fun k ξ hξ => (hgU k ξ hξ).1) hE
    (fun z hz => hcov.le ⟨isNilpotent_of_mem_dualFamily hz, hz.2⟩) dualAct
    (levelPairs μ (Fin n)) (fun z hz => hz.1.1)
    (fun X h u hh hdet hu hmem q => isRationalOn_dualAct hh hdet hu hmem q)
    (fun h u hh hu => dualAct_inv_dualAct hh hu) (fun k z hz hzU => ?_)
    fun k u hu ξ hξ => ?_).2.trans (Finset.sum_congr rfl fun k _ => ?_)
  · obtain ⟨hdet, hrk⟩ := hgU k _ hzU
    refine ⟨?_, ?_⟩
    · rw [Sum.elim_comp_inl, Sum.elim_comp_inr, ← hrk]
      exact dualAct_mem_dualFibre hμ' hdet hz.1
    · rw [Sum.elim_comp_inr]
      exact h1 k _ (hr k)
  · obtain ⟨hdet, hrk⟩ := hgU k ξ hξ
    have hback : pairAct (g k ξ)⁻¹ (r k) = ξ := by
      rw [← hrk, ← pairAct_mul, nonsing_inv_mul _ hdet, pairAct_one]
    have hu' := hu.1
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr] at hu'
    refine ⟨?_, ?_⟩
    · have := dualAct_mem_dualFibre hμ' (isUnit_nonsing_inv_det _ hdet) hu'
      rw [hback] at this
      rwa [Sum.elim_comp_inl, Sum.elim_comp_inr]
    · rw [Sum.elim_comp_inr]
      exact h1 k ξ hξ
  · congr 1
    refine congrArg (fun S => chi (complexCoord ⁻¹' S)) (Set.ext fun u => ?_)
    simp only [dualFamily, mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, h1 k _ (hr k),
      and_true]

/-- **The count through the dual family.**  Strict flags counting the dual fibres give types
counting the level flags. -/
theorem exists_levelFlags_eq_typeCuts_of_dual (hμ : μ.cells.card = n)
    (c : (Σ m : ℕ, (Fin (m + 1) → ℕ) × Fin (m + 1)) →₀ ℤ)
    (hc : ∀ (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)), IsNilpotent a →
      chi (complexCoord ⁻¹' dualFibre μ (pairVec a η)) =
        c.sum fun q k => k * subspaceChi (cutFlags true q.2.1 q.2.2 a η)) :
    ∃ c' : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ →₀ ℤ,
      ∀ (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)),
        subspaceChi (levelFlags μ 1 (fun _ => ⊤) a η) =
          c'.sum fun xy k => k * subspaceChi (typeCutSet a η xy.1 xy.2) := by
  choose cI hcI using fun q : Σ m : ℕ, (Fin (m + 1) → ℕ) × Fin (m + 1) =>
    exists_cutFlags_incidence n q.2.1 q.2.2
  choose cT hcT using fun q : Σ m : ℕ, (Fin (m + 1) → ℕ) × Fin (m + 1) =>
    exists_cutFlags_eq_typeCuts n q.2.1 q.2.2
  refine ⟨Finsupp.linearCombination ℤ (fun q => Finsupp.linearCombination ℤ cT (cI q)) c,
    fun a η => ?_⟩
  let val := Finsupp.linearCombination ℤ fun xy : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ =>
    subspaceChi (typeCutSet a η xy.1 xy.2)
  have hval : ∀ d, val d = d.sum fun xy k => k * subspaceChi (typeCutSet a η xy.1 xy.2) :=
    fun d => rfl
  obtain ⟨N, U, r, g, hU, hd, hcov, hr, hg, hgU⟩ := exists_nilpotent_pieces (pairVec a η)
  have hnil : ∀ k, IsNilpotent (vecMatrix (r k)).toLin' := fun k =>
    (hcov.ge (mem_iUnion_of_mem k (hr k))).1.map Matrix.toLinAlgEquiv'
  rw [chi_dualFamily_eq_sum hμ a η hU hd hcov hr hg hgU]
  calc
    _ = ∑ k, chi (complexCoord ⁻¹' U k) * c.sum fun q w => w * subspaceChi
        (cutFlags true q.2.1 q.2.2 (vecMatrix (r k)).toLin'
          (dotProductEquiv ℂ (Fin n) (r k ∘ Sum.inr))) :=
      Finset.sum_congr rfl fun k _ => by rw [← hc _ _ (hnil k), pairVec_vecMatrix]
    _ = c.sum fun q w => w *
        chi (complexCoord ⁻¹' strictFamily q.2.1 q.2.2 (pairVec a η)) := by
      simp only [Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [chi_strictFamily_eq_sum hU hd hcov hr hg hgU (hcI q a η).1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    _ = c.sum fun q w => w *
        (cI q).sum fun q' w' => w' * subspaceChi (cutFlags false q'.2.1 q'.2.2 a η) :=
      Finsupp.sum_congr fun q _ => congrArg _ (hcI q a η).2
    _ = _ := by
      simp only [hcT, ← hval]
      simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_smul, smul_eq_mul]

end SkeinStructure.PlaneCurve

end
