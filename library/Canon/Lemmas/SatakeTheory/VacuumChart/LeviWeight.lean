import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.DominantWeight
import Canon.Lemmas.ClassicalLanglands.Representation.StableLine
import Canon.Lemmas.Comodule.RForm
import Canon.Lemmas.RootDatum.HighestWeight.IsolatedWeights
import Canon.Lemmas.SatakeTheory.VacuumChart.Coweight
import Canon.Lemmas.SatakeTheory.VacuumChart.IsolatedWeight

/-!
# Isolated weights for simple roots

## Main result

* `SatakeTheory.CoarseFunctor.exists_isIsolatedWeight`: for each simple root a representation has a
  weight that is isolated for the cocharacters that vanish exactly at the other simple roots.
-/

universe u

open HopfAlgebra (IsReductive Pinning TriangularFrame)

namespace SatakeTheory.CoarseFunctor

/-- For each simple root a representation has a weight, a sum of simple roots that contains this
one, that is isolated for the cocharacters that vanish exactly at the other simple roots. -/
theorem exists_isIsolatedWeight {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : IsReductive k H) (P : Pinning k H Λ) {α₀ : Λ}
    (hα₀ : α₀ ∈ P.simpleRoots) :
    ∃ (n : ℕ) (c : Fin n → Fin n → H) (ε f : Fin n → k) (a : Λ →₀ ℕ),
      (a.support : Set Λ) ⊆ P.simpleRoots ∧ a α₀ ≠ 0 ∧
        ∀ l : Λ →+ ℤ, l α₀ ≠ 0 → (∀ α ∈ P.simpleRoots, α ≠ α₀ → l α = 0) →
          IsIsolatedWeight P.torus l c (a.sum fun α n ↦ n • α) ε f := by
  obtain ⟨l₀, hl₀, hl₁⟩ := exists_coweight hG P hα₀
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hG.exists_rootDecomposition P.torus_surjective
    fun ξ hξ ↦ IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective
      P.isMaximalTorus hG hξ
  have := Fintype.ofFinite ι
  obtain ⟨b, T, hb, -, -⟩ := F.exists_triangularFrame_borelLie (P := P.toBorelTorus)
  rw [← hb.image_support] at hα₀ hl₁ ⊢
  obtain ⟨i₀, hi₀, rfl⟩ := hα₀
  have hl {l : Λ →+ ℤ} (h : ∀ α ∈ R.root '' b.support, α ≠ R.root i₀ → l α = 0) (i : b.support)
      (hi : i ≠ ⟨i₀, hi₀⟩) : l (R.root i) = 0 :=
    h _ ⟨i, i.2, rfl⟩ fun h ↦ hi (Subtype.ext (R.root.injective h))
  -- the weight and its representation
  obtain ⟨w, hw, hw₀⟩ := b.exists_rootSum_orthogonal (i₀ := ⟨i₀, hi₀⟩) hl₀ (hl hl₁)
  obtain ⟨i, hi⟩ := b.exists_pos_coroot'_rootSum (w := w) (by rintro rfl; simp at hw)
  obtain rfl := not_imp_comm.1 (hw₀ i) hi.ne'
  obtain ⟨V, hV, v, hv, hv0⟩ := TriangularFrame.exists_simple_of_dominant (F := T)
    (l := b.rootSum w) fun j hj ↦ by
      obtain rfl | h := eq_or_ne j i₀
      · exact hi.le
      · exact (hw₀ ⟨j, hj⟩ (Subtype.coe_ne_coe.1 h)).ge
  have hV := (TriangularFrame.simple_iff_isSimple (F := T)).1 hV
  let B := Module.finBasis k V
  obtain ⟨f, hf⟩ := exists_isWeightLine (FDComod.coact_basis V B) hv0 hv.mem fun ξ hξ ↦ by
    obtain rfl | ⟨-, h⟩ := (T.weightRep V).lowerSpan_component hv.mem le_rfl
      (hV.lowerSpan_eq_top hv hv0 ▸ Submodule.mem_top) hξ
    · exact ⟨0, zero_smul k v⟩
    · exact Submodule.mem_span_singleton.1 h
  obtain ⟨a, ha, hsum⟩ := Submodule.mem_span_set.1 (show b.rootSum w ∈
    Submodule.span ℕ (R.root '' b.support) from list_sum_mem fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact Submodule.subset_span ⟨i, i.2, rfl⟩)
  refine ⟨_, V.coeff B, B.repr v, f, a, ha, fun h ↦ hw.ne' ?_, fun l hl₀ hl₁ ↦ ?_⟩
  · rw [← hsum, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [map_nsmul, hl₁ α (ha hα) fun h' ↦ Finsupp.mem_support_iff.1 hα (h' ▸ h), nsmul_zero]
  · rw [hsum]
    refine ⟨hf, FDComod.isComatrix_coeff V B, fun ω hω h i j ↦ ?_⟩
    have h₀ := FDComod.act_weightFunctional_mem P.torus V ω (B j)
    rw [← T.weightRep_wt, hV.wt_eq_bot_of_apply_eq hv hv0 hw₀ hl₀ (hl hl₁) h hω,
      Submodule.mem_bot, FDComod.act_basis] at h₀
    exact Fintype.linearIndependent_iff.1 B.linearIndependent _ h₀ i

end SatakeTheory.CoarseFunctor
