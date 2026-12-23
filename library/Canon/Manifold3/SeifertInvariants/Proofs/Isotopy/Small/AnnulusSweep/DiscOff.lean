/-
An essential disc below a level off a set on the level.
-/
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandFlow
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.AnnulusSweep.RimPush

/-!
# Discs off a set on the level

A loop of a regular level, off a closed subset of the level and null below it, is null below it
off that subset: a null homotopy is pushed down along a band flow, less and less towards the
loop. So the loop theorem gives an essential disc of the lower side off the subset.

## Main results

* `Manifold3.SeifertIsotopy.isNullIn_compl_inter`
* `Manifold3.SeifertIsotopy.exists_essential_disc_off`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M]

/-- **A null homotopy pushed off the level.** -/
theorem isNullIn_compl_inter {h : M → ℝ} (hh : Continuous h) {Θ : ℝ → M → M} {t δ : ℝ}
    (hΘ : Thin.IsBandFlow h Θ t δ) {Γ : Set M} (hΓt : ∀ x ∈ Γ, h x = t)
    (d : C(Circle, {x | h x = t})) (hdΓ : ∀ ζ, (d ζ : M) ∉ Γ)
    (hd : IsNullIn {x | h x ≤ t} d) : IsNullIn (Γᶜ ∩ {x | h x ≤ t}) d := by
  intro ρ hρ
  have hδ := hΘ.pos
  obtain ⟨g, hg⟩ := (Circle.nullhomotopic_iff_exists_extension_closedBall _).1
    (hd ⟨fun ζ => ⟨d ζ, (d ζ).2.le⟩, by fun_prop⟩ fun ζ => rfl)
  have hgρ : ∀ ζ, (g (Circle.toClosedBall ζ) : M) = ρ ζ := fun ζ =>
    (congrArg Subtype.val (hg ζ)).trans (hρ ζ).symm
  let c : closedBall (0 : ℂ) 1 → ℝ := fun z =>
    δ / 2 * (1 - ‖(z : ℂ)‖) * max 0 (1 - |h (g z) - t| / δ)
  have hcc : Continuous c := by
    simp only [c]
    fun_prop
  have hc : ∀ z, 0 ≤ c z ∧ h (Θ (-c z) (g z)) = h (g z) - c z ∧
      (h (g z) = t → ‖(z : ℂ)‖ < 1 → 0 < c z) := fun z => by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have hle : h (g z) ≤ t := (g z).2
    have h0 : 0 ≤ c z := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_max_left _ _)
    refine ⟨h0, ?_, fun e hz1 => ?_⟩
    · rcases le_or_gt δ |h (g z) - t| with h' | h'
      · have hcz : c z = 0 := by
          have : max 0 (1 - |h (g z) - t| / δ) = 0 :=
            max_eq_left (by rw [sub_nonpos, le_div_iff₀ hδ]; linarith)
          simp [c, this]
        rw [hcz, neg_zero, hΘ.map_zero, sub_zero]
      · have hmax : max 0 (1 - |h (g z) - t| / δ) = 1 - |h (g z) - t| / δ :=
          max_eq_right (by rw [sub_nonneg, div_le_one hδ]; exact h'.le)
        have hle' : c z ≤ (δ - |h (g z) - t|) / 2 := by
          simp only [c, hmax]
          calc δ / 2 * (1 - ‖(z : ℂ)‖) * (1 - |h (g z) - t| / δ)
              ≤ δ / 2 * 1 * (1 - |h (g z) - t| / δ) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) ?_
                · linarith [norm_nonneg (z : ℂ)]
                · rw [sub_nonneg, div_le_one hδ]
                  exact h'.le
            _ = (δ - |h (g z) - t|) / 2 := by field_simp
        rw [abs_of_nonpos (by linarith)] at hle'
        rw [abs_lt] at h'
        rw [hΘ.height _ _ (abs_le.2 ⟨h'.1.le, by linarith⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩)]
        ring
    · simp only [c, e, sub_self, abs_zero, zero_div, sub_zero]
      rw [max_eq_right zero_le_one, mul_one]
      exact mul_pos (by linarith) (by linarith)
  refine (Circle.nullhomotopic_iff_exists_extension_closedBall _).2
    ⟨⟨fun z => ⟨Θ (-c z) (g z), ?_, ?_⟩, Continuous.subtype_mk (hΘ.continuous.comp
      (hcc.neg.prodMk (continuous_subtype_val.comp g.continuous))) _⟩, fun ζ => Subtype.ext ?_⟩
  · intro hmem
    have he : h (g z) - c z = t := (hc z).2.1.symm.trans (hΓt _ hmem)
    have hle : h (g z) ≤ t := (g z).2
    have hz : ‖(z : ℂ)‖ = 1 := by
      refine (mem_closedBall_zero_iff.1 z.2).eq_of_not_lt fun h' => ?_
      have := (hc z).2.2 (by linarith [(hc z).1]) h'
      linarith
    have hcz : c z = 0 := by simp [c, hz]
    rw [hcz, neg_zero, hΘ.map_zero, ← Circle.toClosedBall_ofNormOne z hz, hgρ, hρ] at hmem
    exact hdΓ _ hmem
  · show h (Θ (-c z) (g z)) ≤ t
    linarith [(hc z).1, (hc z).2.1, (g z).2.out]
  · show Θ (-c (Circle.toClosedBall ζ)) (g (Circle.toClosedBall ζ)) = (ρ ζ : M)
    have : c (Circle.toClosedBall ζ) = 0 := by simp [c, Circle.toClosedBall, Circle.norm_coe]
    rw [this, neg_zero, hΘ.map_zero, hgρ]

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **An essential disc below the level off the set.** -/
theorem exists_essential_disc_off {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {t : ℝ}
    (hreg : ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {Γ : Set M} (hΓ : IsClosed Γ)
    (hΓt : ∀ x ∈ Γ, h x = t) (d : C(Circle, {x | h x = t})) (hdΓ : ∀ ζ, (d ζ : M) ∉ Γ)
    (hdn : ¬d.Nullhomotopic) (hdlo : IsNullIn {x | h x ≤ t} d) :
    ∃ D, IsEssentialDiscRel (h ⁻¹' {t}) D ∧ D ⊆ h ⁻¹' Iic t ∧ Disjoint D Γ := by
  obtain ⟨Θ, δ, hΘ, -, -⟩ := Thin.exists_isBandFlow hh hreg
  obtain ⟨e, σ, he, heW, he0, hele, hσ, hσn⟩ := exists_thick_disc_below hh hΓ.isOpen_compl
    one_pos (fun x _ => hreg x) d hdΓ hdn (isNullIn_compl_inter hh.continuous hΘ hΓt d hdΓ hdlo)
  let f : closedBall (0 : ℂ) 1 → M := fun z => e ((z : ℂ), 0)
  have hfc : Continuous f := he.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  have hfi : Injective f := fun x y hxy => Subtype.ext (congrArg Prod.fst (he.injective hxy))
  have hpre : f ⁻¹' (h ⁻¹' {t}) = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
    Set.ext fun z => he0 _
  refine ⟨range f, ⟨⟨f, (hfc.isClosedEmbedding hfi).isEmbedding, rfl, hpre⟩, ?_⟩,
    range_subset_iff.2 fun z => (hele _).2 (mem_closedBall_zero_iff.1 z.2),
    disjoint_left.2 ?_⟩
  · rintro ⟨τ, hτ, hτr, hτn⟩
    refine hσn (Circle.nullhomotopic_of_range_eq hτ (σ.continuous.isClosedEmbedding
      fun x y hxy => ?_).isEmbedding ?_ hτn)
    · have e' := congrArg (fun u : {x | h x = t} => (u : M)) hxy
      simp only [hσ] at e'
      exact Subtype.ext (congrArg Prod.fst (he.injective e'))
    · refine hτr.trans ?_
      ext x
      constructor
      · rintro ⟨z, hz⟩
        have hz1 : ‖(z : ℂ)‖ = 1 := (he0 _).1 ((congrArg h hz).trans x.2)
        exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz1⟩, Subtype.ext ((hσ _).trans hz)⟩
      · rintro ⟨z, rfl⟩
        exact ⟨Circle.toClosedBall z, (hσ z).symm⟩
  · rintro _ ⟨z, rfl⟩
    exact (heW (mem_range_self _)).1

end Manifold3.SeifertIsotopy

end
