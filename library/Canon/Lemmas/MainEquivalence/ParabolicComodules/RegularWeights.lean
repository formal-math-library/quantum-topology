import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.MainEquivalence.CasselmanShalika.SeparatingWeights
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellCharacters

/-!
# Regular dominant weights generate the weights

Let `l` be a dominant cocharacter of a maximal torus of a connected reductive group.  The weights
that are positive on the positive coroots and not negative on `l` generate all weights.

## Main results

* `MainEquivalence.exists_regularWeights`
-/

universe u

open HopfAlgebra LanglandsStatement SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **Regular dominant weights generate the weights**, also those on which a given dominant
cocharacter is not negative. -/
theorem exists_regularWeights (hH : IsReductive k H) (B : BorelTorus k H X) {l₀ l : X →+ ℤ}
    (hl₀ : B.IsDominant l₀) (h₀ : ∀ α ∈ B.positiveRoots, l₀ α ≠ 0) (hl : B.IsDominant l) :
    ∃ (m : ℕ) (μ : Fin (m + 1) → X), (∀ i, (∀ c ∈ B.positiveCoroots, 0 < c (μ i)) ∧ 0 ≤ l (μ i)) ∧
      Submodule.span ℤ (Set.range μ) = ⊤ := by
  obtain ⟨a, ha, -, -, ha'⟩ := exists_isDominantWeight_of_isDominant hH B hl₀
  have hpos (c) (hc : c ∈ B.positiveCoroots) : 0 < c a := by
    obtain ⟨α, hα, hc'⟩ := id hc
    exact (ha c hc).lt_of_ne' (mt (ha' α hα c hc').2 (h₀ α hα))
  obtain ⟨w, hw, hlw⟩ : ∃ w, B.IsDominantWeight w ∧
      ∀ y, ∀ m : ℕ, (l y).natAbs ≤ m → 0 ≤ l (y + m • w) := by
    rcases eq_or_ne l 0 with rfl | h
    · exact ⟨0, fun c _ => (map_zero c).ge, fun _ _ _ => le_rfl⟩
    · obtain ⟨w, hw, hlw⟩ := exists_isDominantWeight_pos hH B hl h
      refine ⟨w, hw, fun y m hm => ?_⟩
      have h₁ : (m : ℤ) ≤ m * l w := le_mul_of_one_le_right (Int.natCast_nonneg m) hlw
      rw [map_add, map_nsmul, nsmul_eq_mul]
      lia
  let S := {μ | (∀ c ∈ B.positiveCoroots, 0 < c μ) ∧ 0 ≤ l μ}
  have hS (x) : ∃ μ ∈ S, x + μ ∈ S := by
    let N : ℕ := 1 + ∑ c ∈ (finite_positiveCoroots B).toFinset, (c x).natAbs
    have hN (c) (hc : c ∈ B.positiveCoroots) : (c x).natAbs < N :=
      Nat.lt_one_add_iff.2 (Finset.single_le_sum (f := fun c : X →+ ℤ => (c x).natAbs)
        (fun _ _ => Nat.zero_le _) ((Set.Finite.mem_toFinset _).2 hc))
    let m := (l (N • a)).natAbs + (l (x + N • a)).natAbs
    have hc (c) (hc : c ∈ B.positiveCoroots) : (c x).natAbs < c (N • a + m • w) := by
      have h₁ : (N : ℤ) ≤ N * c a := le_mul_of_one_le_right (Int.natCast_nonneg N) (hpos c hc)
      have h₂ := nsmul_nonneg (hw c hc) m
      rw [map_add, map_nsmul, map_nsmul, nsmul_eq_mul]
      have := hN c hc
      lia
    refine ⟨N • a + m • w, ⟨fun c h => (Int.natCast_nonneg _).trans_lt (hc c h),
      hlw _ _ (Nat.le_add_right _ _)⟩, fun c h => ?_, ?_⟩
    · have := hc c h
      rw [map_add c x]
      lia
    · rw [← add_assoc]
      exact hlw _ _ (Nat.le_add_left _ _)
  obtain ⟨μ, hμ, -⟩ := hS 0
  have h : Submodule.span ℤ S = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨y, hy, hx⟩ := hS x
    exact add_sub_cancel_right x y ▸ sub_mem (Submodule.subset_span hx) (Submodule.subset_span hy)
  obtain ⟨s, hs, hs'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (IsNoetherian.noetherian (R := ℤ) _)
  refine ⟨s.card, Fin.cons μ fun i => s.equivFin.symm i,
    Fin.cases hμ fun i => hs (s.equivFin.symm i).2, top_le_iff.1 (h.ge.trans (hs'.le.trans
      (Submodule.span_mono fun x hx => ⟨(s.equivFin ⟨x, hx⟩).succ, ?_⟩)))⟩
  rw [Fin.cons_succ, Equiv.symm_apply_apply]

end MainEquivalence
