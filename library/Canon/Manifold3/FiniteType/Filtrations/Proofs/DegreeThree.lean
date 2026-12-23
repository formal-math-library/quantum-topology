import Canon.Manifold3.FiniteType.Filtrations.Statements
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.AsTransfer
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.DegreeComparison

/-!
# Ohtsuki's filtration in blocks of three: proof

## Main results

* `Manifold3.iSup_asFiltration_blocks_of_three_proved`
-/

noncomputable section

namespace Manifold3

/-- One step of a block of three lies in the last step of the block. -/
theorem asFiltration_le_three_mul_add_three {n d : ℕ} (hd : 3 * n + 1 ≤ d) :
    asFiltration ℚ d ≤ asFiltration ℚ (3 * n + 3) := by
  refine (Submodule.map_le_map_iff_of_injective
    (f := Finsupp.lmapDomain ℚ ℚ HomologySphereClass.otherEquiv)
    (Finsupp.mapDomain_injective HomologySphereClass.otherEquiv.injective) _ _).1 ?_
  rw [map_asFiltration_eq, map_asFiltration_eq]
  calc Canon.algebraicallySplitFiltration ℚ d
      ≤ Canon.algebraicallySplitFiltration ℚ (3 * n + 1) :=
        Canon.antitone_algebraicallySplitFiltration hd
    _ ≤ Canon.yGraphFiltration ℚ (2 * n + 1) :=
        Canon.algebraicallySplitFiltration_le_yGraphFiltration (by omega)
    _ = Canon.yGraphFiltration ℚ (2 * (n + 1)) :=
        Canon.yGraphFiltration_two_mul_add_one_eq n
    _ ≤ Canon.algebraicallySplitFiltration ℚ (3 * n + 3) :=
        (Canon.algebraicallySplitFiltration_three_mul_eq (n + 1)).ge

/-- The degree `3 n` by split links is spanned by finitely many elements and the degree
`3 n + 1`. -/
theorem exists_finite_asFiltration_three_mul_le (n : ℕ) :
    ∃ s : Set (HomologySphereClass →₀ ℚ), s.Finite ∧
      asFiltration ℚ (3 * n) ≤ Submodule.span ℚ s ⊔ asFiltration ℚ (3 * n + 1) := by
  have hinj := Finsupp.mapDomain_injective (M := ℚ) HomologySphereClass.otherEquiv.injective
  let T : Set (Equiv.Perm (Fin (2 * n) × Fin 3)) :=
    {τ | Function.Involutive τ ∧ ∀ a, τ a ≠ a}
  let g : (_ →₀ ℚ) → (HomologySphereClass →₀ ℚ) :=
    Finsupp.mapDomain HomologySphereClass.otherEquiv.symm
  refine ⟨g '' (Canon.BraidGroup.matchingBracket '' T), T.toFinite.image _ |>.image _, ?_⟩
  refine (Submodule.map_le_map_iff_of_injective
    (f := Finsupp.lmapDomain ℚ ℚ HomologySphereClass.otherEquiv) hinj _ _).1 ?_
  have hg : Finsupp.lmapDomain ℚ ℚ HomologySphereClass.otherEquiv ∘ g = id := funext fun x => by
    simp [g, ← Finsupp.mapDomain_comp]
  rw [Submodule.map_sup, Submodule.map_span, ← Set.image_comp, hg, Set.image_id,
    map_asFiltration_eq, map_asFiltration_eq, Canon.algebraicallySplitFiltration_three_mul_eq]
  refine (Canon.BraidGroup.yGraphFiltration_le_span_matchingBracket
    (Canon.BraidGroup.respectsWeight Canon.YGraphModel.insertionBrackets_subset_yGraphFiltration)
    (Canon.yGraphFiltration_le_span_insertionBrackets _)).trans (sup_le_sup_left ?_ _)
  calc Canon.yGraphFiltration ℚ (2 * n + 1)
      = Canon.yGraphFiltration ℚ (2 * (n + 1)) := Canon.yGraphFiltration_two_mul_add_one_eq n
    _ = Canon.algebraicallySplitFiltration ℚ (3 * (n + 1)) :=
        (Canon.algebraicallySplitFiltration_three_mul_eq (n + 1)).symm
    _ ≤ Canon.algebraicallySplitFiltration ℚ (3 * n + 1) :=
        Canon.antitone_algebraicallySplitFiltration (by omega)

/-- If finitely many vectors span `B` modulo `A`, then `B` is finite dimensional modulo `A`. -/
theorem finiteDimensional_quotient_comap_subtype {V : Type*} [AddCommGroup V] [Module ℚ V]
    {A B : Submodule ℚ V} {s : Set V} (hs : s.Finite) (hB : B ≤ Submodule.span ℚ s ⊔ A) :
    FiniteDimensional ℚ (↥B ⧸ A.comap B.subtype) := by
  have := FiniteDimensional.span_of_finite ℚ (hs.image A.mkQ)
  have hker : LinearMap.ker (A.mkQ.comp B.subtype) = A.comap B.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrange : LinearMap.range (A.mkQ.comp B.subtype) ≤ Submodule.span ℚ (A.mkQ '' s) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, ← Submodule.map_span]
    exact Submodule.map_le_iff_le_comap.2 (by rwa [Submodule.comap_map_mkQ, sup_comm])
  have := Submodule.finiteDimensional_of_le hrange
  exact (((A.comap B.subtype).quotEquivOfEq _ hker.symm).trans
    (A.mkQ.comp B.subtype).quotKerEquivRange).symm.finiteDimensional

/-- `F^O_{3n+2} = F^O_{3n+1} = F^O_{3n}` for Ohtsuki's filtration, whose graded pieces are finite
dimensional.

Route: the comparison with the Y-graph filtration (Habiro; Garoufalidis–Goussarov–Polyak): steps
`d` by split links lie in the steps `k` by Y-graphs with `3 k < 2 d + 3`
(`Canon.algebraicallySplitFiltration_le_yGraphFiltration`), the odd steps are trivial
(`Canon.yGraphFiltration_two_mul_add_one_eq`) and the step `2 n` by Y-graphs is the step `3 n` by
split links (`Canon.algebraicallySplitFiltration_three_mul_eq`); that step is spanned modulo the
next by the finitely many configurations of matchings
(`Canon.BraidGroup.yGraphFiltration_le_span_matchingBracket`). Departure: the source instead maps
diagrams onto the graded pieces (its Theorem 2) and kills the degrees not divisible by three by the
antisymmetry relation; and braid presentations replace clasper calculus.
`Manifold3.map_asFiltration_eq` moves the equality. -/
theorem iSup_asFiltration_blocks_of_three_proved (n : ℕ) :
    asFiltrationFrom ℚ (3 * n + 2 + 1) = asFiltrationFrom ℚ (3 * n + 1 + 1) ∧
      asFiltrationFrom ℚ (3 * n + 1 + 1) = asFiltrationFrom ℚ (3 * n + 1) ∧
      FiniteDimensional ℚ (↥(asFiltrationFrom ℚ n) ⧸
        (asFiltrationFrom ℚ (n + 1)).comap (asFiltrationFrom ℚ n).subtype) := by
  unfold asFiltrationFrom
  have key : ∀ m, ∀ k ≥ 3 * m + 1, k ≤ 3 * m + 3 →
      (⨆ j ≥ 3 * m + 3, asFiltration ℚ j) = ⨆ j ≥ k, asFiltration ℚ j := fun m k hk hk' =>
    le_antisymm (iSup₂_le fun j hj =>
      le_iSup₂ (f := fun i (_ : i ≥ k) => asFiltration ℚ i) j (hk'.trans hj))
      (iSup₂_le fun j hj => (asFiltration_le_three_mul_add_three (hk.trans hj)).trans
        (le_iSup₂ (f := fun i (_ : i ≥ 3 * m + 3) => asFiltration ℚ i) _ le_rfl))
  refine ⟨key n (3 * n + 2) (by omega) (by omega),
    (key n (3 * n + 2) (by omega) (by omega)).symm.trans (key n (3 * n + 1) le_rfl (by omega)), ?_⟩
  by_cases hn : 3 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    obtain ⟨s, hs, hle⟩ := exists_finite_asFiltration_three_mul_le m
    refine finiteDimensional_quotient_comap_subtype hs (iSup₂_le fun j hj => ?_)
    rcases eq_or_lt_of_le (hj : 3 * m ≤ j) with rfl | hj'
    · exact hle.trans (sup_le_sup_left
        (le_iSup₂ (f := fun i (_ : i ≥ 3 * m + 1) => asFiltration ℚ i) _ le_rfl) _)
    · exact (le_iSup₂ (f := fun i (_ : i ≥ 3 * m + 1) => asFiltration ℚ i) j hj').trans
        le_sup_right
  · refine finiteDimensional_quotient_comap_subtype Set.finite_empty (le_sup_of_le_right ?_)
    rw [← key (n / 3) (n + 1) (by omega) (by omega), ← key (n / 3) n (by omega) (by omega)]

end Manifold3
