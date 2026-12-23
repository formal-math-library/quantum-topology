/-
Cycles with dual cocycles that span the common zeros of these cocycles.
-/
import Canon.Lemmas.Duality.Oriented.EndPages
import Canon.Lemmas.TopologicalTheories.Rank.Family.Cycles

/-!
# Cycles spanning the common zeros of their duals

Let the second homology of an oriented 4-manifold, compact or not, have rank at most `2m`, and let
`φ i` be cocycles with compact support dual to cycles `l i`, for `m` indices `i`, all of whose
values on the `l j` vanish.  If there are cycles `d j` with `φ i (d j) = δ i j`, then every cycle on
which all `φ i` vanish is rationally homologous to a combination of the `l i`.

## Main results

* `MixedLemmas.HalfSolvable.exists_boundary_eq_sub_sum`
-/

open AlgebraicTopology CategoryTheory Set

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {X : Type} [TopologicalSpace X] [T2Space X] {m : ℕ}
  {O : singularChain X 4 → X → Prop} (hO : IsOrientation O)
  {φ : Fin m → singularCochain X ℚ 2} (hφ : ∀ i, φ i ∈ compactSupportCocycles (univ : Set X) 2)
  {l d : Fin m → singularChain X 2} (hl : ∀ i, singularChainBoundary X 2 (l i) = 0)
  (hd : ∀ i, singularChainBoundary X 2 (d i) = 0)
  (hdual : ∀ i, ∀ w : singularCochain X ℚ 2, singularCoboundary ℚ X ℚ 2 w = 0 →
    Finsupp.linearCombination ℤ w (l i) = Oriented.cupPairing O univ w (φ i))
  (hφd : ∀ i j, Finsupp.linearCombination ℤ (φ i) (d j) = if i = j then 1 else 0)

include hO hφ hd hdual hφd in
/-- The cycles are linearly independent in homology. -/
theorem eq_zero_of_boundary_eq_sum {a : Fin m → ℤ} {B : singularChain X 3}
    (hB : singularChainBoundary X 3 B = ∑ i, a i • l i) : a = 0 := by
  have h : ∑ i, (a i : ℚ) • φ i ∈ compactSupportCoboundaries (univ : Set X) 2 := by
    refine Oriented.mem_compactSupportCoboundaries_of_forall_cupPairing hO (by norm_num) isOpen_univ
      (show 2 + 2 = 4 from rfl) (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφ i))
      fun w hw => ?_
    have hw0 : singularCoboundary ℚ X ℚ 2 w = 0 := isVanishingOn_univ_iff.1 (mem_cocyclesOn.1 hw)
    obtain ⟨F, hF⟩ := Oriented.exists_linearMap_eq_cupPairing (q := 2) hO isOpen_univ
      (show 2 + 2 = 4 from rfl) hw
    rw [← hF _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφ i)), map_sum]
    have h1 := linearCombination_singularCoboundary_eq (R := ℚ) 2 w B
    rw [hw0, hB, linearCombination_zero_cochain, map_sum] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1.symm
    rw [map_smul, hF _ (hφ i), ← hdual i w hw0, map_zsmul, zsmul_eq_mul, smul_eq_mul]
  obtain ⟨η, -, hη⟩ := mem_compactSupportCoboundaries_succ.1 h
  funext j
  have h1 := linearCombination_singularCoboundary_eq (R := ℚ) 1 η (d j)
  rw [hη, hd, map_zero, ← Finsupp.bilinearCombination_apply (S := ℚ) ℤ, map_sum,
    LinearMap.sum_apply] at h1
  simp only [map_smul, LinearMap.smul_apply, Finsupp.bilinearCombination_apply, hφd, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  exact_mod_cast h1

include hO hφ hl hd hdual hφd in
/-- **The cycles span the common zeros of their duals**, rationally and up to boundaries, when the
second homology has rank at most `2m`. -/
theorem exists_boundary_eq_sub_sum
    (hrank : Module.rank ℤ ((singularChainComplexB ℤ X).homology 2) ≤ 2 * m)
    (hφl : ∀ i j, Finsupp.linearCombination ℤ (φ i) (l j) = 0) {c : singularChain X 2}
    (hc : singularChainBoundary X 2 c = 0) (hφc : ∀ i, Finsupp.linearCombination ℤ (φ i) c = 0) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ (a : Fin m → ℤ) (B : singularChain X 3),
      singularChainBoundary X 3 B = N • c - ∑ i, a i • l i := by
  obtain ⟨L, -, -, hker⟩ := FarTopology.Rank.exists_classMap (X := X) 2
  let v : Option (Fin m ⊕ Fin m) → LinearMap.ker (singularChainBoundary X 2) := fun s =>
    s.elim ⟨c, hc⟩ (Sum.elim (fun i => ⟨l i, hl i⟩) fun i => ⟨d i, hd i⟩)
  have hdep : ¬LinearIndependent ℤ fun s => L (v s) := fun h => by
    have h1 := h.cardinal_le_rank.trans hrank
    rw [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at h1
    have h2 : m + m + 1 ≤ 2 * m := by exact_mod_cast h1
    omega
  obtain ⟨g, hg, s, hs⟩ := Fintype.not_linearIndependent_iff.1 hdep
  -- the scalars of the module are the multiples of its group
  let M := (singularChainComplexB ℤ X).homology 2
  have hsm : ∀ (n : ℤ) (a : M), @HSMul.hSMul ℤ M M (@instHSMul ℤ M M.isModule.toSMul) n a = n • a :=
    fun n a => int_smul_eq_zsmul M.isModule n a
  simp only [hsm, ← map_zsmul, ← map_sum] at hg
  obtain ⟨B, hB⟩ := (hker _).1 hg
  have hB' : singularChainBoundary X 3 B =
      g none • c + (∑ i, g (some (.inl i)) • l i + ∑ i, g (some (.inr i)) • d i) := by
    rw [hB]
    simp [v, Fintype.sum_option]
  -- the coefficients of the `d i` vanish
  have hgd : ∀ i, g (some (.inr i)) = 0 := fun j => by
    have h1 := linearCombination_singularCoboundary_eq (R := ℚ) 2 (φ j) B
    rw [(mem_compactSupportCocycles.1 (hφ j)).2, linearCombination_zero_cochain, hB', map_add,
      map_add, map_sum, map_sum, map_zsmul, hφc, smul_zero, zero_add] at h1
    simp only [map_zsmul, hφl, hφd, smul_zero, Finset.sum_const_zero, zero_add, zsmul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    exact_mod_cast h1.symm
  simp only [hgd, zero_smul, Finset.sum_const_zero, add_zero] at hB'
  refine ⟨g none, fun h0 => hs ?_, fun i => -g (some (.inl i)), B, by
    simp only [neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add, hB']⟩
  rw [h0, zero_smul, zero_add] at hB'
  have h1 := eq_zero_of_boundary_eq_sum hO hφ hd hdual hφd (a := fun i => g (some (.inl i))) hB'
  rcases s with _ | i | i
  · exact h0
  · exact congrFun h1 i
  · exact hgd i

end MixedLemmas.HalfSolvable
