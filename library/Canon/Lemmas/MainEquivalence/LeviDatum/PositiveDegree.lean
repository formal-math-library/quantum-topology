import Canon.Lemmas.MainEquivalence.LeviDatum.RadicalCoroots

/-!
# The degree of a cocharacter that defines a Levi subgroup

Let a sum of coroots of radicals define a Levi subgroup, and let a cocharacter of the dual group
define the dual Levi subgroup.  Then their product is positive.

## Main results

* `MainEquivalence.apply_pos_of_isDual`
-/

noncomputable section

open HopfAlgebra MainEquivalence

universe u

/-- **The degree is positive**: a cocharacter of the dual group that defines the dual of the Levi
subgroup of a sum of coroots is positive at this sum. -/
theorem MainEquivalence.apply_pos_of_isDual {k H A Λ : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A]
    [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)] [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (hH : IsReductive k H) (hA : IsReductive k A) {P : Pinning k H Λ}
    {Pd : Pinning k A (Module.Dual ℤ Λ)} (hd : P.IsDual Pd) {μ : Module.Dual ℤ Λ}
    (hμ : P.IsDominant μ.toAddMonoidHom)
    (hμr : P.toBorelTorus.radicalCoroots μ.toAddMonoidHom = μ.toAddMonoidHom)
    {l : Module.Dual ℤ Λ →+ ℤ} (hl : Pd.IsDominant l)
    (hlμ : ∀ α ∈ Pd.positiveRoots, ∀ c, Pd.IsCoroot α c → (l α = 0 ↔ c μ = 0))
    {α : Module.Dual ℤ Λ} (hα : α ∈ Pd.positiveRoots) (h₀ : 0 < l α) : 0 < l μ := by
  have := hH.1
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hd
  have := Fintype.ofFinite ι
  obtain ⟨_, hpos⟩ := hR.isReduced_and_positiveRoots_eq hH
  obtain ⟨-, hposd⟩ := hRd.isReduced_and_positiveRoots_eq hA
  have key {j} (hj : b.IsPos j) : 0 < l (R.coroot j) ↔ 0 < μ (R.root j) := by
    have hj' := hposd ▸ Set.mem_image_of_mem R.flip.root (b.flip_isPos hj)
    have h₁ : 0 ≤ l (R.coroot j) := hl _ hj'
    have h₂ : 0 ≤ μ (R.root j) := hμ _ (hpos ▸ Set.mem_image_of_mem R.root hj)
    have h₃ : l (R.coroot j) = 0 ↔ μ (R.root j) = 0 :=
      (hlμ _ hj' _ (hRd.isCoroot j)).trans (Eq.congr_left (hev _ μ))
    omega
  have hμ' : μ = ∑ i with 0 < μ (R.root i), R.coroot i := by
    have h₁ := (BorelTorus.radicalCoroots_eq hH hμ hR).symm.trans hμr
    ext x
    exact (DFunLike.congr_fun h₁ x).symm.trans (hev x _)
  rw [hμ', map_sum]
  refine Finset.sum_pos (fun i hi => ?_) ?_
  · have h₁ : 0 < μ (R.root i) := (Finset.mem_filter.1 hi).2
    exact (key (isPos_of_apply_pos hpos hμ h₁)).2 h₁
  · obtain ⟨i, hi, rfl⟩ := hposd ▸ hα
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (key (b.flip.flip_isPos hi)).1 h₀⟩⟩

end
