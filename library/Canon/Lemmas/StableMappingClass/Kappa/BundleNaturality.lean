/-
Kappa classes of bundles that map to a bundle of surfaces.
-/
import Canon.Lemmas.StableMappingClass.Kappa.CochainPower
import Canon.Lemmas.StableMappingClass.Kappa.FibreNaturality
import Canon.Lemmas.StableMappingClass.Kappa.Integral

/-!
# Naturality of the kappa classes of bundles

Let `p : B → G` have a closed surface group as kernel.  Over `φ : G' → G` an extension mapping to
it has as integral of the powers of the pulled back class the pull-back of the kappa classes of
`p`, times the degree on the fibre.

## Main results

* `StableMappingClass.IsKappaIntegral.eq_smul_map`, `eq_map`.
-/

open CategoryTheory groupCohomology

noncomputable section

namespace StableMappingClass

variable {G B G' B' : Type} [Group G] [Group B] [Group G'] [Group B'] {p : B →* G} {g i : ℕ}
  {ev : groupCohomology (Rep.trivial ℚ B ℚ) 2}
  {κ : groupCohomology (Rep.trivial ℚ G ℚ) (2 * i)} {p' : B' →* G'} {φ : G' →* G} {ψ : B' →* B}

/-- **Naturality with a degree**: if the pulled back Euler class has `c` times the Euler
characteristic as value, its power integrates to `c` times the pull-back of the kappa class. -/
theorem IsKappaIntegral.eq_smul_map (h : IsKappaIntegral p ev g i κ)
    (hp : Function.Surjective p) (hg : 2 ≤ g) (e : Surface.surfaceGroup g ≃* p.ker)
    (hψ : p.comp ψ = φ.comp p') {T' : ∀ n, (Fin n → G') → FibreChain ℚ G' B' (n + 2)} {c : ℚ}
    (hv' : IsFibreValue p'
      (groupCohomology.map (A := Rep.trivial ℚ B ℚ) (B := Rep.trivial ℚ B' ℚ) ψ (𝟙 _) 2 ev)
      (T' 0 ![]) (c * (2 - 2 * (g : ℚ))))
    {b' : groupCohomology (Rep.trivial ℚ G' ℚ) (2 * i)}
    (hb' : IsTransferIntegral p' T' (cupPow
      (groupCohomology.map (A := Rep.trivial ℚ B ℚ) (B := Rep.trivial ℚ B' ℚ) ψ (𝟙 _) 2 ev) i) b') :
    b' = c • groupCohomology.map (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ G' ℚ) φ (𝟙 _)
      (2 * i) κ := by
  obtain ⟨T, hv, hT⟩ := h
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup ℚ (by omega : 1 ≤ g) e
  have hr : (2 - 2 * (g : ℚ)) ≠ 0 := by
    intro h0
    have : (2 : ℚ) * g = ((2 : ℕ) : ℚ) := by push_cast; linarith
    have : 2 * g = 2 := by exact_mod_cast this
    omega
  refine IsTransferIntegral.map_eq hp e₂
    (fun j hj => isZero_groupHomology_surfaceGroup ℚ (by omega : 1 ≤ g) e _ hj) hψ hr hv hv' hT ?_
  exact (congrArg (fun a => IsTransferIntegral p' T' a b') (map_cupPow ψ ev i)).mpr hb'

/-- **Naturality**: the kappa class of a bundle mapping to `p` is the pull-back. -/
theorem IsKappaIntegral.eq_map (h : IsKappaIntegral p ev g i κ)
    (hp : Function.Surjective p) (hg : 2 ≤ g) (e : Surface.surfaceGroup g ≃* p.ker)
    (hψ : p.comp ψ = φ.comp p') {b' : groupCohomology (Rep.trivial ℚ G' ℚ) (2 * i)}
    (h' : IsKappaIntegral p'
      (groupCohomology.map (A := Rep.trivial ℚ B ℚ) (B := Rep.trivial ℚ B' ℚ) ψ (𝟙 _) 2 ev)
      g i b') :
    b' = groupCohomology.map (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ G' ℚ) φ (𝟙 _)
      (2 * i) κ := by
  obtain ⟨T', hv', hb'⟩ := h'
  exact (h.eq_smul_map hp hg e hψ (c := 1) (by rw [one_mul]; exact hv') hb').trans (one_smul _ _)

end StableMappingClass
