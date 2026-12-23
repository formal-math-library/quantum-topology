import Canon.Lemmas.MainEquivalence.Parabolic.IntegralUnipotent
import Canon.Lemmas.MainEquivalence.Regular.ExistsRegularityTest

/-!
# Representations whose lowest part has a given weight

Let `l` be a dominant cocharacter and `χ` a dominant weight that is orthogonal to the simple roots
that `l` kills. The dual of the irreducible representation with highest weight `χ` has the line of
weight `-χ` as its lowest part for `l`. So the sums of its multiples with a faithful representation
are faithful representations whose lowest parts have the weights `β - N χ`.

## Main results

* `MainEquivalence.exists_isComatrix_lowest`: the dual representation.
* `MainEquivalence.exists_weightRep_sum_eq`: the faithful representations.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra RootPairing
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hH : IsReductive k H) (P : BorelTorus k H Λ) {l : Λ →+ ℤ}
  (hl : P.IsDominant l) {χ : Λ} (hχ : P.IsDominantWeight χ)
  (hχl : ∀ α ∈ P.simpleRoots, ∀ c, P.IsCoroot α c → l α = 0 → c χ = 0)

include hH hl hχ hχl

/-- **There is a representation whose lowest part** for a dominant cocharacter is a line of weight
`-χ`. -/
theorem exists_isComatrix_lowest :
    ∃ (d : ℕ) (c : Fin d → Fin d → H) (ν : Fin d → Λ) (i₀ : Fin d), FDComod.IsComatrix (k := k) c ∧
      (∀ i j, P.torus (c i j) = if i = j then AddMonoidAlgebra.single (ν i) 1 else 0) ∧
        ν i₀ = -χ ∧ ∀ i, i ≠ i₀ → -l χ < l (ν i) := by
  classical
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hH
  obtain ⟨V, hV, hVχ⟩ := BorelTorus.exists_simple_isHighestWeight D hχ
  obtain ⟨b, T, hb, hpos, hT⟩ := D.exists_triangularFrame_borelLie
  have := Fintype.ofFinite ι
  obtain ⟨v, hv, h0⟩ := (BorelTorus.isHighestWeight_iff hT).1 hVχ
  have hpos' (i : b.support) : R.root i ∈ P.positiveRoots :=
    hpos ▸ Set.mem_image_of_mem _ (b.isPos_of_mem_support i.2)
  have hlt (ν) (hν : ν ≠ χ) (hne : FDComod.weightSpace P.torus V ν ≠ ⊥) : l ν < l χ :=
    apply_lt_of_isSingular hv h0 (fun i => hl _ (hpos' i)) (fun i hi => by
      obtain ⟨p, hp⟩ := (T.weightRep V).opposite.exists_e_pow_eq_zero i v
      obtain ⟨m, hm, hfm⟩ :=
        (T.weightRep V).exists_nat_of_singular i hv.mem h0 (hv.e_eq_zero i) hp
      have h : R.coroot' i χ = 0 :=
        hχl _ (hb.image_support ▸ Set.mem_image_of_mem _ i.2) _ (hb.isCoroot i) hi
      obtain rfl : m = 0 := by omega
      simpa using hfm) hν hne
  have hrank : Module.finrank k (FDComod.weightSpace P.torus V χ) = 1 := by
    have h : FDComod.weightSpace P.torus V χ = k ∙ v := by
      refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hv.mem)
      rcases Base.WeightRep.lowerSpan_component hv.mem le_rfl ((TriangularFrame.simple_iff_isSimple
        (F := T).1 ‹Simple V›).lowerSpan_eq_top hv h0 ▸ Submodule.mem_top) hx with h | ⟨-, h⟩
      · exact h ▸ zero_mem _
      · exact h
    rw [h, finrank_span_singleton h0]
  obtain ⟨d, e, c, hc, hcT⟩ := FDComod.exists_isComatrix_weights P.torus V
  refine ⟨d, fun i j => antipode k (c j i), fun i => -(e.symm i).1, e ⟨χ, 0, by omega⟩,
    hc.transpose_antipode, fun i j => ?_, by simp, fun i hi => ?_⟩
  · rw [Hopf.bialgHom_antipode, hcT]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · obtain ⟨⟨ν, s⟩, rfl⟩ := e.surjective i
    have hs := s.2
    have hν : ν ≠ χ := by
      rintro rfl
      exact hi (congrArg (fun r => e ⟨ν, r⟩) (Fin.ext (by omega)))
    have := hlt ν hν fun h => by
      have : Module.finrank k (FDComod.weightSpace P.torus V ν) = 0 := by rw [h, finrank_bot]
      omega
    simpa using this

/-- **There are faithful representations whose lowest parts** for a dominant cocharacter have
determinants of weights `β - N χ`. -/
theorem exists_weightRep_sum_eq : ∃ β : Λ, ∀ N : ℕ, ∃ (r : ℕ) (V : HopfAlgebra.WeightRep P.torus r),
    ∑ i with l (V.χ i) < 1 - l χ, V.χ i = β - N • χ := by
  obtain ⟨d, c, ν, i₀, hc, hcν, h₀, hν⟩ := exists_isComatrix_lowest hH P hl hχ hχl
  obtain ⟨r₀, -, E, hE⟩ := exists_weightRep P.torus
  refine ⟨∑ i with l (E.χ i) < 1 - l χ, E.χ i, fun N => ?_⟩
  suffices h : ∃ (r : ℕ) (V : HopfAlgebra.WeightRep P.torus r),
      Algebra.adjoin k (Set.range fun p : Fin r × Fin r => V.c p.1 p.2) = ⊤ ∧
        ∑ i with l (V.χ i) < 1 - l χ, V.χ i = ∑ i with l (E.χ i) < 1 - l χ, E.χ i - N • χ by
    obtain ⟨r, V, -, h⟩ := h
    exact ⟨r, V, h⟩
  induction N with
  | zero => exact ⟨r₀, E, hE, by simp⟩
  | succ N ih =>
    obtain ⟨r, V, hV, h⟩ := ih
    obtain ⟨W, hW, hWχ⟩ := V.exists_sum hV hc hcν
    have hi : Finset.univ.filter (fun i => l (ν i) < 1 - l χ) = {i₀} := by
      ext i
      by_cases hi : i = i₀
      · simp [hi, h₀]
      · have := hν i hi
        simp [hi]
        omega
    refine ⟨_, W, hW, ?_⟩
    rw [Finset.sum_filter, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [hWχ, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_filter, ← Finset.sum_filter, h, hi, Finset.sum_singleton, h₀, succ_nsmul]
    abel

end MainEquivalence

end
