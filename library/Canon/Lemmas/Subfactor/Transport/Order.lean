/-
The order of a von Neumann algebra along isomorphisms.
-/
import Canon.Lemmas.VonNeumann.DirectedSup
import Canon.Lemmas.VonNeumann.RadonNikodym

/-!
# Isomorphisms of von Neumann algebras preserve the order

A positive element of a von Neumann algebra has its square root in the algebra, so an isomorphism
carries positive elements to positive elements, and the supremum of a directed family to the
supremum of its image.

## Main results

* `VonNeumannAlgebra.starAlgEquiv_le_iff`: an isomorphism is an order isomorphism.
* `VonNeumannAlgebra.isLUB_starAlgEquiv`: it carries directed suprema to suprema.
-/

open scoped InnerProductSpace ComplexOrder

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {Q : VonNeumannAlgebra K}

/-- A star-isomorphism sends positive elements to positive elements. -/
theorem starAlgEquiv_nonneg (φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    {a : M.toStarSubalgebra} (ha : 0 ≤ (a : H →L[ℂ] H)) : 0 ≤ (φ a : K →L[ℂ] K) := by
  have h : star (⟨CFC.sqrt a.1, sqrt_mem M a.2⟩ : M.toStarSubalgebra) * ⟨_, sqrt_mem M a.2⟩ = a :=
    Subtype.ext <| (congrArg (· * CFC.sqrt a.1) (CFC.sqrt_nonneg a.1).isSelfAdjoint.star_eq).trans
      (CFC.sqrt_mul_sqrt_self _ ha)
  rw [← h, map_mul, map_star]
  exact star_mul_self_nonneg (φ ⟨_, sqrt_mem M a.2⟩ : K →L[ℂ] K)

/-- **A star-isomorphism of von Neumann algebras is an order isomorphism.** -/
theorem starAlgEquiv_le_iff (φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    (a b : M.toStarSubalgebra) :
    (φ a : K →L[ℂ] K) ≤ φ b ↔ (a : H →L[ℂ] H) ≤ b := by
  have key : ((φ b : K →L[ℂ] K) - φ a) = (φ (b - a) : K →L[ℂ] K) := by
    rw [_root_.map_sub]
    rfl
  rw [← sub_nonneg, key, ← sub_nonneg (a := (b : H →L[ℂ] H))]
  refine ⟨fun h => ?_, fun h => starAlgEquiv_nonneg φ h⟩
  have h' := starAlgEquiv_nonneg φ.symm h
  rwa [φ.symm_apply_apply] at h'

/-- A star-isomorphism is normal on directed families: it carries a supremum to the supremum. -/
theorem isLUB_starAlgEquiv (φ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra)
    {s : Set M.toStarSubalgebra} (hne : s.Nonempty)
    (hdir : DirectedOn (fun a b : M.toStarSubalgebra => (a : H →L[ℂ] H) ≤ b) s)
    {P : M.toStarSubalgebra} (hP : IsLUB (Subtype.val '' s) (P : H →L[ℂ] H)) :
    IsLUB ((fun a => (φ a : K →L[ℂ] K)) '' s) (φ P) := by
  have hne' : ((fun a => (φ a : K →L[ℂ] K)) '' s).Nonempty := hne.image _
  have hdir' : DirectedOn (· ≤ ·) ((fun a => (φ a : K →L[ℂ] K)) '' s) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := hdir a ha b hb
    exact ⟨_, ⟨c, hc, rfl⟩, (starAlgEquiv_le_iff φ a c).2 hac, (starAlgEquiv_le_iff φ b c).2 hbc⟩
  have hup : (φ P : K →L[ℂ] K) ∈ upperBounds ((fun a => (φ a : K →L[ℂ] K)) '' s) := by
    rintro _ ⟨a, ha, rfl⟩
    exact (starAlgEquiv_le_iff φ a P).2 (hP.1 ⟨a, ha, rfl⟩)
  obtain ⟨R, hR, -⟩ := exists_isLUB_and_tendsto_apply hne' hdir' ⟨_, hup⟩
  have hRQ : R ∈ Q := mem_of_isLUB Q (by rintro _ ⟨a, -, rfl⟩; exact (φ a).2) hne' hdir' hR
  obtain ⟨r, (hr : φ r = ⟨R, hRQ⟩)⟩ := φ.surjective ⟨R, hRQ⟩
  have hr' : (φ r : K →L[ℂ] K) = R := congrArg Subtype.val hr
  have hPr : (φ P : K →L[ℂ] K) ≤ φ r := by
    refine (starAlgEquiv_le_iff φ P r).2 (hP.2 ?_)
    rintro _ ⟨a, ha, rfl⟩
    exact (starAlgEquiv_le_iff φ a r).1 (hr' ▸ hR.1 ⟨a, ha, rfl⟩)
  rw [hr'] at hPr
  rwa [le_antisymm hPr (hR.2 hup)]

end VonNeumannAlgebra
