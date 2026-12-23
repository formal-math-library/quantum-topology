import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Pinning
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning

/-!
# Levi subgroups of opposite parabolic subgroups

A Levi subgroup lies in a parabolic subgroup and in the opposite one. Its Borel subgroup is its
meet with a Borel subgroup of each of them.

## Main results

* `MainEquivalence.exists_leviBorelTorus_eq`: a Borel subgroup of the opposite parabolic subgroup.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra RootPairing SatakeTheory.Parabolic

namespace MainEquivalence

/-- A base that is opposite to a given one at the roots with positive values of `l`, and agrees with
it at the roots with value zero. -/
theorem exists_base_opposite {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    {R : RootDatum ι X Y} [R.IsReduced] {m : X →+ ℤ} (hm : ∀ i, m (R.root i) ≠ 0) (l : X →+ ℤ) :
    ∃ (b : R.Base) (m' : X →+ ℤ), (∀ i, b.IsPos i ↔ 0 < m' (R.root i)) ∧
      (∀ i, m' (R.root i) ≠ 0) ∧ (∀ i, l (R.root i) = 0 → m' (R.root i) = m (R.root i)) ∧
        ∀ i, 0 < l (R.root i) → m' (R.root i) < 0 := by
  have := Fintype.ofFinite ι
  let N : ℤ := 1 + ∑ i, |m (R.root i)|
  have hN (i) : |m (R.root i)| < N := (Finset.single_le_sum (f := fun i ↦ |m (R.root i)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans_lt (by omega)
  let m' : X →+ ℤ := m - N • l
  have hm' (i) : m' (R.root i) = m (R.root i) - N * l (R.root i) := by simp [m']
  have h0 (i) : l (R.root i) = 0 → m' (R.root i) = m (R.root i) := fun h ↦ by rw [hm', h]; simp
  have hpos (i) (h : 0 < l (R.root i)) : m' (R.root i) < 0 := by
    rw [hm']
    have := (le_abs_self _).trans_lt (hN i)
    nlinarith [(abs_nonneg _).trans_lt (hN i)]
  have hneg' (f : X →+ ℤ) (i) : f (R.root (R.reflectionPerm i i)) = -f (R.root i) := by
    rw [root_reflectionPerm, reflection_apply_self, map_neg]
  have hne (i) : m' (R.root i) ≠ 0 := fun h ↦ by
    rcases lt_trichotomy (l (R.root i)) 0 with h' | h' | h'
    · have := hpos (R.reflectionPerm i i) (by rw [hneg']; omega)
      rw [hneg'] at this
      omega
    · exact hm i (h0 i h' ▸ h)
    · exact (hpos i h').ne h
  obtain ⟨b, hb⟩ := exists_base_isPos_iff (P := R) (S := {i | 0 < m' (R.root i)})
    (fun i hi j hj n hn ↦ by
      simp only [Set.mem_ofPred_eq] at hi hj ⊢
      rw [hn, map_add]
      exact add_pos hi hj) fun i ↦ by
      have := hne i
      simp only [Set.mem_ofPred_eq, hneg']
      omega
  exact ⟨b, m', hb, hne, h0, hpos⟩

variable {k H Λ ι Y : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [Finite ι] [AddCommGroup Y] {R : RootDatum ι Λ Y} [R.IsReduced]

/-- A Levi subgroup has the same Borel subgroup in common with a Borel subgroup of the opposite
parabolic subgroup. -/
theorem exists_leviBorelTorus_eq (hH : IsReductive k H) (P : BorelTorus k H Λ) (l : Λ →+ ℤ)
    (F : RootDecomposition P.torus R) : ∃ b : R.Base, (∀ i, b.IsPos i → l (R.root i) ≤ 0) ∧
      leviBorelTorus hH (F.toBorelTorus P.isMaximalTorus b) l = leviBorelTorus hH P l := by
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq (P := P)
  have hrad : P.radical = F.radicalIdeal b :=
    P.isUnipotentRadical.unique (by rw [hb]; exact F.isUnipotentRadical b)
  obtain ⟨m, hm⟩ := exists_regular b
  obtain ⟨b', m', hb', hne, h0, hpos⟩ := exists_base_opposite (R := R) (fun i ↦ (hm i).2) l
  have h₁ (i) : b.IsPos i ↔ 0 ≤ m (R.root i) := by
    have := hm i
    rw [this.1]
    omega
  have h₁' (i) : b'.IsPos i ↔ 0 ≤ m' (R.root i) := by
    have := hne i
    rw [hb']
    omega
  obtain ⟨c, hc⟩ := exists_leviBase R l b
  have h₂ (i : {i // l (R.root i) = 0}) :
      m' ((leviDatum R l).root i) = m ((leviDatum R l).root i) := h0 i.1 i.2
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have hB : (F.borelIdeal b').map (Ideal.Quotient.mk (fixedIdeal (innerAction P.torus) l)) =
      P.borel.map (Ideal.Quotient.mk (fixedIdeal (innerAction P.torus) l)) := by
    rw [hb, ← attractorIdeal_eq_borelIdeal F m h₁, ← attractorIdeal_eq_borelIdeal F m' h₁',
      map_attractorIdeal, map_attractorIdeal,
      attractorIdeal_eq_borelIdeal (leviDecomposition F l) m (b := c)
        fun i ↦ (hc i).trans (h₁ i.1), attractorIdeal_eq_borelIdeal (leviDecomposition F l) m'
          (b := c) fun i ↦ ((hc i).trans (h₁ i.1)).trans (by rw [h₂]; rfl)]
  have hU : (F.radicalIdeal b').map (Ideal.Quotient.mk (fixedIdeal (innerAction P.torus) l)) =
      P.radical.map (Ideal.Quotient.mk (fixedIdeal (innerAction P.torus) l)) := by
    rw [hrad, ← unipotentIdeal_eq_radicalIdeal F fun i ↦ (hm i).1,
      ← unipotentIdeal_eq_radicalIdeal F hb', map_unipotentIdeal, map_unipotentIdeal,
      unipotentIdeal_eq_radicalIdeal (leviDecomposition F l) (b := c)
        fun i ↦ (hc i).trans (hm i.1).1, unipotentIdeal_eq_radicalIdeal (leviDecomposition F l)
          (b := c) fun i ↦ ((hc i).trans (hm i.1).1).trans (by rw [h₂]; rfl)]
  refine ⟨b', fun i hi ↦ not_lt.1 fun h ↦ ((hb' i).1 hi).not_gt (hpos i h), ?_⟩
  unfold leviBorelTorus
  congr 1

end MainEquivalence

end
