import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.FactorCommutators
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.PairCommutator

/-!
# The value of the commutator of two full twists in the completed core

The clasps of the first two and of the last two of three legs are products of the upper factor,
the square of the Cartan part and the lower one. The commutators of two factors other than the
Cartan parts lie in the completed core by their expansions in transmuted pairs and the
conjugations of the middle leg, so with those of a Cartan part and a factor the value and its
inverse lie in it.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.commutator_factors_mem`: two factors.
* `Canon.FormalQuantumGroup.IsStandardData.borromeanBead_mem`: the value and its inverse.
-/

noncomputable section

open scoped commutatorElement

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w)

/-- A factor has expansions in transmuted pairs of the mixed form, together with its inverse,
whose weights add up in finite fibres. -/
def HasFactorExpansions (x : (RootPower D.a d 2)ˣ) : Prop :=
  ∃ (g : (Fin w.length → ℕ) → I →₀ ℤ) (l r l' r' : (Fin w.length → ℕ) → FormalQuantumGroup D.a d),
    (∀ n, (l n ∈ mixedLattice D d w ∧ r n ∈ mixedLattice D d w) ∧
      (l' n ∈ mixedLattice D d w ∧ r' n ∈ mixedLattice D d w)) ∧
    (∀ γ, {p : (Fin w.length → ℕ) × (Fin w.length → ℕ) | g p.1 + g p.2 = γ}.Finite) ∧
    IsPairExpansion (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) g
      (fun n ↦ rootLeg D.a d 0 (l n)) (fun n ↦ rootLeg D.a d 0 (r n)) x ∧
    IsPairExpansion (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) g
      (fun n ↦ rootLeg D.a d 0 (l' n)) (fun n ↦ rootLeg D.a d 0 (r' n))
      (↑x⁻¹ : RootPower D.a d 2)

namespace IsStandardData

include h in
/-- The two factors of a clasp have such expansions. -/
theorem hasFactorExpansions :
    HasFactorExpansions (w := w) (upperClaspFactor h) ∧
      HasFactorExpansions (w := w) (lowerClaspFactor h) := by
  obtain ⟨l, r, hm, hx⟩ := h.exists_isPairExpansion_upperClaspFactor
  obtain ⟨l', r', hm', hx'⟩ := h.exists_isPairExpansion_upperClaspFactor_inv
  obtain ⟨a, b, ha, hy⟩ := h.exists_isPairExpansion_lowerClaspFactor
  obtain ⟨a', b', ha', hy'⟩ := h.exists_isPairExpansion_lowerClaspFactor_inv
  refine ⟨⟨fun n ↦ ∑ i, n i • D.wordRoot w i, l, r, l', r', fun n ↦ ⟨hm n, hm' n⟩,
    fun γ ↦ h.finite_sum_smul_wordRoot_add γ, hx, hx'⟩,
    ⟨fun n ↦ -∑ i, n i • D.wordRoot w i, a, b, a', b', fun n ↦ ⟨ha n, ha' n⟩, fun γ ↦ ?_, hy, hy'⟩⟩
  exact finite_neg_add (g := fun n : Fin w.length → ℕ ↦ ∑ i, n i • D.wordRoot w i)
    (g' := fun n : Fin w.length → ℕ ↦ ∑ i, n i • D.wordRoot w i)
    (fun δ ↦ h.finite_sum_smul_wordRoot_add δ) γ

include h in
/-- The commutator of a factor in the first two legs and one in the last two and its inverse lie
in the completed core. -/
theorem commutator_factors_mem {x y : (RootPower D.a d 2)ˣ}
    (hx : HasFactorExpansions (w := w) x) (hy : HasFactorExpansions (w := w) y)
    (hA : ∃ (Q : Type) (ν : Q → ℕ) (g : Q → I →₀ ℤ) (φ : Q → RootPower D.a d 1)
      (δ : Q → (I →₀ ℤ) → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1),
      IsSecondLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g φ δ x)
    (hB : ∃ (Q : Type) (ν : Q → ℕ) (g : Q → I →₀ ℤ) (η : Q → RootPower D.a d 1)
      (δ : Q → (I →₀ ℤ) → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1),
      IsFirstLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g η δ y) :
    ⁅Units.map (rootPlace D.a d firstPair).toMonoidHom x,
      Units.map (rootPlace D.a d lastPair).toMonoidHom y⁆ ∈ mixedUnits h 3 := by
  obtain ⟨gX, lX, rX, lX', rX', hmX, hfX, hx, hx'⟩ := hx
  obtain ⟨gY, lY, rY, lY', rY', hmY, hfY, hy, hy'⟩ := hy
  obtain ⟨QX, νX, wX, φ, δX, hA⟩ := hA
  obtain ⟨QY, νY, wY, η, δY, hB⟩ := hB
  have hU : ∀ (σ : Fin 2 ↪ Fin 3) {u v : FormalQuantumGroup D.a d},
      u ∈ mixedLattice D d w ∧ v ∈ mixedLattice D d w →
      rootPlace D.a d σ (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 u) *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 v)) ∈ mixedPowerSubring h 3 :=
    fun σ _ _ huv ↦ rootPlace_mem_mixedPower σ (pair_mem_mixedPower huv.1 huv.2)
  rw [mem_mixedUnits, commutatorElement_inv]
  exact ⟨commutator_mem_mixedCompletion h.isFiniteType h.coe_scaling (isRootWeight_evenMonomial h)
      (linearIndependent_braidedBasis_evenMonomial h _) (pbwScaleRoot_mem D)
      h.rootLeg_evenMonomial_mul_mem h.smul_rootLeg_evenMonomial_mul_mem
      (U := mixedPowerSubring h 3) hx hx' hy hy' hA hB hfX hfY
      (fun n ↦ hU _ (hmX n).1) (fun n ↦ hU _ (hmX n).2) (fun n ↦ hU _ (hmY n).1)
      fun n ↦ hU _ (hmY n).2,
    commutator_swap_mem_mixedCompletion h.isFiniteType h.coe_scaling (isRootWeight_evenMonomial h)
      (linearIndependent_braidedBasis_evenMonomial h _) (pbwScaleRoot_mem D)
      h.rootLeg_evenMonomial_mul_mem h.smul_rootLeg_evenMonomial_mul_mem
      (U := mixedPowerSubring h 3) hx hx' hy hy' hA hB hfX hfY
      (fun n ↦ hU _ (hmX n).1) (fun n ↦ hU _ (hmX n).2) (fun n ↦ hU _ (hmY n).1)
      fun n ↦ hU _ (hmY n).2⟩

variable
  (hA : ∀ x ∈ [upperClaspFactor h, lowerClaspFactor h], ∃ (Q : Type) (ν : Q → ℕ)
    (g : Q → I →₀ ℤ) (φ : Q → RootPower D.a d 1)
    (δ : Q → (I →₀ ℤ) → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1),
    IsSecondLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g φ δ x)
  (hB : ∀ y ∈ [upperClaspFactor h, lowerClaspFactor h], ∃ (Q : Type) (ν : Q → ℕ)
    (g : Q → I →₀ ℤ) (η : Q → RootPower D.a d 1)
    (δ : Q → (I →₀ ℤ) → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1),
    IsFirstLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g η δ y)
  (hC : ∀ y ∈ [upperClaspFactor h, lowerClaspFactor h],
    ⁅Units.map (rootPlace D.a d firstPair).toMonoidHom (cartanUnit D d ^ 2),
      Units.map (rootPlace D.a d lastPair).toMonoidHom y⁆ ∈ mixedUnits h 3)
  (hC' : ∀ x ∈ [upperClaspFactor h, lowerClaspFactor h],
    ⁅Units.map (rootPlace D.a d firstPair).toMonoidHom x,
      Units.map (rootPlace D.a d lastPair).toMonoidHom (cartanUnit D d ^ 2)⁆ ∈ mixedUnits h 3)

include hA hB hC hC' in
/-- The value on three legs of the commutator of the squared generators and its inverse lie in the
completion of the braided core that keeps track of the mixed form. -/
theorem borromeanBead_mem :
    (borromeanBead h : RootPower D.a d 3) ∈ evenMixedCompletion D d w 3 ∧
      ((borromeanBead h)⁻¹ : (RootPower D.a d 3)ˣ).val ∈ evenMixedCompletion D d w 3 := by
  obtain ⟨hU, hL⟩ := h.hasFactorExpansions
  have hexp : ∀ x ∈ [upperClaspFactor h, lowerClaspFactor h], HasFactorExpansions (w := w) x :=
    List.forall_mem_cons.2 ⟨hU, List.forall_mem_cons.2 ⟨hL, fun _ hx ↦ absurd hx List.not_mem_nil⟩⟩
  have hsplit : ∀ x ∈ [upperClaspFactor h, cartanUnit D d ^ 2, lowerClaspFactor h],
      x = cartanUnit D d ^ 2 ∨ x ∈ [upperClaspFactor h, lowerClaspFactor h] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  refine h.borromeanBead_mem_of_commutators fun x hx y hy hne ↦ ?_
  rcases hsplit x hx with rfl | hx
  · rcases hsplit y hy with rfl | hy
    · simp at hne
    · exact hC y hy
  · rcases hsplit y hy with rfl | hy
    · exact hC' x hx
    · exact h.commutator_factors_mem (hexp x hx) (hexp y hy) (hA x hx) (hB y hy)

end IsStandardData

end Canon.FormalQuantumGroup

end
