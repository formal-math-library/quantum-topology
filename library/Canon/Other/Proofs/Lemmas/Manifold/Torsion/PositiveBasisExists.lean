import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularSingular
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Reversal

/-!
# Existence of positive bases

The homology of the real cellular complex of a finite CW complex has a basis that is positive for
a given homology orientation: the isomorphism with singular homology carries any basis to one of
the total real homology, so it is positive for some orientation, and changing the sign of one class
reverses its orientation.
-/

noncomputable section

namespace Canon.CellularChainComplex

open AlgebraicTopology CategoryTheory Module Topology

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [RelCWComplex.Finite (Set.univ : Set X)]
  {x : X} {P : MaximalAbelianCover X x}

/-- Every basis of the cellular homology is positive for some homology orientation. -/
theorem exists_orientation_isPositiveBasis (K : CellularChainComplex P)
    (hb : K.realComplex.HomologyBasis) :
    ∃ ω : HomologyOrientation X, K.IsPositiveBasis ω hb := by
  classical
  choose f hf using K.exists_homologyEquiv
  let L := K.realComplex.length
  have hbetti : ∀ i, L < i → K.realComplex.betti i = 0 := fun i hi ↦ by
    have := K.realComplex.rank_eq i
    rw [K.realComplex.rank_eq_zero i hi] at this
    omega
  let incl : (Σ i : Fin (L + 1), Fin (K.realComplex.betti i)) →
      Σ i : ℕ, Fin (K.realComplex.betti i) := fun p ↦ ⟨p.1, p.2⟩
  have hincl : Function.Bijective incl := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, j⟩ ⟨i', j'⟩ e
      simp only [incl, Sigma.mk.inj_iff] at e
      obtain rfl := Fin.ext e.1
      exact congrArg _ (eq_of_heq e.2)
    · rintro ⟨i, j⟩
      have hi : i < L + 1 := by
        by_contra hi
        have := hbetti i (by omega)
        exact (this ▸ j).elim0
      exact ⟨⟨⟨i, hi⟩, j⟩, rfl⟩
  let B := (DFinsupp.basis fun i : ℕ ↦ (hb i).map (f i)).reindex
    (Equiv.ofBijective incl hincl).symm
  have hN : ∑ i : Fin (L + 1), K.realComplex.betti i = finrank ℝ (TotalRealHomology X) :=
    ((finrank_eq_card_basis B).trans (by simp)).symm
  let b := B.reindex (finSigmaFinEquiv.trans (finCongr hN))
  refine ⟨b.orientation, hN, b, rfl, fun i j ↦ ?_⟩
  obtain ⟨z, hz⟩ := Submodule.mkQ_surjective _ (hb i j)
  refine ⟨z, f i (hb i j), hz, ?_, ?_⟩
  · exact hz ▸ hf i z
  · simp [b, B, incl, DFinsupp.basis, DirectSum.of]
    rfl

/-- Every homology orientation has a positive basis of the cellular homology. -/
theorem exists_isPositiveBasis (K : CellularChainComplex P) (ω : HomologyOrientation X) :
    ∃ hb : K.realComplex.HomologyBasis, K.IsPositiveBasis ω hb := by
  let hb : K.realComplex.HomologyBasis := fun i ↦ finBasis ℝ (K.realComplex.Homology i)
  obtain ⟨ω', h'⟩ := K.exists_orientation_isPositiveBasis hb
  obtain ⟨-, b, rfl, -⟩ := id h'
  rcases b.orientation_eq_or_eq_neg ω with h | h
  · exact ⟨hb, h ▸ h'⟩
  · obtain ⟨hb₂, h₂, -⟩ := K.exists_neg_positive h'
    exact ⟨hb₂, h ▸ h₂⟩

end Canon.CellularChainComplex

end
