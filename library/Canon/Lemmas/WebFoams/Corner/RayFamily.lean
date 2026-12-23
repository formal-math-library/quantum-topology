/-
Families of quotient maps with the same singular rays.
-/
import Canon.Lemmas.WebFoams.Corner.SignedPermutation
import Canon.Lemmas.WebFoams.Seams.Chart

/-!
# Families of corner maps with the same singular rays

Two corner maps with the same singular rays differ by a signed permutation of the coordinates.  In
continuous families the permutation and the sign are locally constant.

## Main result

* `WebFoams.exists_isometry_of_rays`.
-/

open scoped ContDiff Topology
open Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebAtlas

noncomputable section

namespace WebFoams

theorem injective_cornerFrame : Function.Injective cornerFrame := fun i j h => by
  by_contra hij
  have := lorentz_cornerFrame i j
  rw [h, lorentz_cornerFrame, if_pos rfl, if_neg hij] at this
  norm_num at this

/-- Two families of quotient maps with the same singular rays differ by one isometry. -/
theorem exists_isometry_of_rays {L L' : ℝ → (ℝ × Coord 3) →L[ℝ] (ℝ × Coord 3)} {t : ℝ}
    (hL : IsLorentzFamilyAt L t) (hL' : IsLorentzFamilyAt L' t)
    (h : ∀ᶠ s in 𝓝 t, ∀ x : Coord 3, ¬ IsFree (Finset.univ : Finset (Fin 3)) x →
      ∃ y, ¬ IsFree (Finset.univ : Finset (Fin 3)) y ∧
        radial (L s) (corner x) = radial (L' s) (corner y)) :
    ∃ R : Coord 3 ≃ₗᵢ[ℝ] Coord 3, ∀ᶠ s in 𝓝 t, ∀ x,
      radial (L s) (corner x) = radial (L' s) (corner (R x)) := by
  have hex : ∀ᶠ s in 𝓝 t, ∃ (σ : Equiv.Perm (Fin 3)) (ε : ℤˣ),
      (∀ i, L s (cornerFrame i) = L' s (cornerFrame (σ i))) ∧
        L s (0, pt 0 1 0) = ε • L' s (0, pt 0 1 0) := by
    filter_upwards [hL, hL', h] with s h1 h2 h3
    exact exists_perm_cornerFrame h1.2.1 h1.2.2 h2.2.1 h2.2.2 h3
  have hc : ∀ v, ContinuousAt (fun s => L s v) t := fun v =>
    hL.self_of_nhds.1.continuousAt.clm_apply continuousAt_const
  have hc' : ∀ v, ContinuousAt (fun s => L' s v) t := fun v =>
    hL'.self_of_nhds.1.continuousAt.clm_apply continuousAt_const
  have hclosed : ∀ᶠ s in 𝓝 t, ∀ (σ : Equiv.Perm (Fin 3)) (ε : ℤˣ),
      ((∀ i, L s (cornerFrame i) = L' s (cornerFrame (σ i))) →
        ∀ i, L t (cornerFrame i) = L' t (cornerFrame (σ i))) ∧
      (L s (0, pt 0 1 0) = ε • L' s (0, pt 0 1 0) →
        L t (0, pt 0 1 0) = ε • L' t (0, pt 0 1 0)) := by
    have hne : ∀ {f g : ℝ → ℝ × Coord 3}, ContinuousAt f t → ContinuousAt g t →
        ∀ᶠ s in 𝓝 t, f s = g s → f t = g t := fun {f g} hf hg => by
      by_cases e : f t = g t
      · exact .of_forall fun _ _ => e
      · exact (hf.ne_iff_eventually_ne hg).1 e |>.mono fun s hs h => absurd h hs
    refine eventually_all.2 fun σ => eventually_all.2 fun ε => .and ?_ (hne (hc _) ?_)
    · filter_upwards [eventually_all.2 fun i => hne (hc (cornerFrame i)) (hc' (cornerFrame (σ i)))]
        with s hs h i using hs i (h i)
    · simp only [Units.smul_def]
      exact (hc' (0, pt 0 1 0)).const_smul (ε : ℤ)
  obtain ⟨σ, ε, hσ, hε⟩ := hex.self_of_nhds
  obtain ⟨R, hR⟩ := exists_signedPerm σ ε
  have hinj := injective_of_lorentz hL'.self_of_nhds.2.1
  refine ⟨R, ?_⟩
  filter_upwards [hex, hclosed] with s ⟨σ', ε', h1, h2⟩ h3
  obtain rfl : σ = σ' := Equiv.ext fun i => injective_cornerFrame <| hinj <|
    (hσ i).symm.trans ((h3 σ' ε').1 h1 i)
  obtain rfl : ε = ε' := by
    have h4 := hε.symm.trans ((h3 σ ε').2 h2)
    simp only [Units.smul_def, ← map_zsmul] at h4
    exact Units.ext (by simpa using congrArg (fun v : ℝ × Coord 3 => v.2 1) (hinj h4))
  exact hR _ _ h1 h2

end WebFoams
