/-
Variations near the zeros of the perturbation, away from the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreMass
import Canon.Lemmas.SeibergWitten.VortexSurface.LargeSection
import Canon.Lemmas.SeibergWitten.VortexSurface.VariationParts

/-!
# Variations near the zeros of the perturbation, away from the curve

Near the zeros of a large perturbation, approximate solutions are near solutions on planes. Away
from these planes and from the curve the spinor is large, and the linearised equations bound
variations with the factor `ρ⁻¹`.

## Main result

* `SeibergWitten.VortexEnd.StillSet.exists_pathMean_smul_le_of_subset`
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Away from the planes and from the curve** the linearised equations bound variations with the
factor `ρ⁻¹`: there the points of the set are in the core, and the normal section is not small at
the others. -/
theorem StillSet.exists_pathMean_smul_le_of_subset
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {J ι : Type*}
    (N : StillSet he u J) {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e}
    {k m m' : ι → ℕ} {κ m₀ c r : ℝ} {f : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    (hκ : 0 < κ) (hf : IsProfile κ f) (hv : HasBoundedDerivs e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hμ : HasBoundedDerivs e μ) (hm₀ : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hσ : IsNormalSection he u v Ω σ P B) {θ : ℝ → Y → ℝ} (hθ : HasBoundedDerivs e θ) {K : Set Y}
    (hK : IsClosed K) (hθK : ∀ t y, θ t y ≠ 0 → y ∈ K)
    (hT : ∀ i, r ≤ (T i).radius ∧ Disjoint K ((T i).image (T i).radius))
    (hKi : K ∩ N.carrier ⊆ interior N.core) (hc : 0 < c)
    (hθσ : ∀ t y, θ t y ≠ 0 → y ∉ N.carrier → c ≤ ‖σ t y‖) :
    ∃ C ρ₀ : ℝ, ∀ {s ρ S l ε ε' M : ℝ} {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
      {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {A φ : ℝ → Y → ℍ[ℝ]} {U : ℝ → Y → SpinorPair},
      s = 1 ∨ s = -1 → ρ₀ ≤ ρ →
      IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε ε' M f σ P B a a' A φ → IsTestField univ U →
        ρ * pathMean e (fun t y => θ t y • U t y) ≤
          C * (pathMean e U + pathMean e (pathHessian he u s A φ U)) := by
  -- a function that is one at the points of the set, and zero outside of the core
  obtain ⟨η, hη0, hη1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    isOpen_interior.isClosed_compl (hK.inter N.isClosed_carrier)
    (disjoint_compl_left_iff_subset.2 hKi)
  have hmul {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
      HasBoundedDerivs e fun t y => g y * θ t y :=
    ((hasBoundedDerivs_const he hg).prodMk he hθ).comp he (Φ := fun p => p.1 * p.2) contDiff_mul
  have h1 := hmul η.contMDiff
  have h2 := hmul (contMDiff_const (c := 1).sub η.contMDiff)
  have h0 {t : ℝ} {y : Y} (h : (1 - η y) * θ t y ≠ 0) : y ∉ N.carrier := fun hy =>
    left_ne_zero_of_mul h (sub_eq_zero.2 (eventually_nhdsSet_iff_forall.1 hη1 y
      ⟨hθK t y (right_ne_zero_of_mul h), hy⟩).self_of_nhds.symm)
  obtain ⟨C₁, ρ₁, h3⟩ := N.exists_pathMean_smul_le hu hu0 hκ h1 fun t y h =>
    interior_subset (by_contra fun hy => left_ne_zero_of_mul h
      (eventually_nhdsSet_iff_forall.1 hη0 y hy).self_of_nhds)
  obtain ⟨C₂, ρ₂, h4⟩ := hσ.exists_pathMean_smul_le_of_strength hu hu0 hv hv1 hf hκ hμ hm₀ hμm hc h2
    fun t y h => hθσ t y (right_ne_zero_of_mul h) (h0 h)
  refine ⟨C₁ + C₂, max 0 (max ρ₁ ρ₂), fun {s ρ S l ε ε' M ν a a' A φ U} hs hρ hA hU => ?_⟩
  obtain ⟨hρ0, hρ₁, hρ₂⟩ : 0 ≤ ρ ∧ ρ₁ ≤ ρ ∧ ρ₂ ≤ ρ := by simpa using hρ
  have h5 := h3 s ρ A φ U hs hρ₁ hA.contMDiff_form hA.contMDiff_spinor hA.norm_sub_vacuum_le hU
  have h6 := h4 s ρ A φ U hs hρ₂ hA.contMDiff_form hA.contMDiff_spinor (fun t y h => by
    refine hA.norm_sub_le (t, y) (fun i => ?_) fun h7 => h0 h (interior_subset h7)
    have h8 {d : ℝ} (hd : d ≤ (T i).radius) : y ∉ (T i).image d := fun h9 =>
      disjoint_left.1 (hT i).2 (hθK t y (right_ne_zero_of_mul h))
        (image_mono (fun p hp => lt_of_lt_of_le hp hd) h9)
    have h9 := (T i).radius_pos
    exact ⟨fun _ => h8 (hT i).1, fun _ _ => h8 (by linarith), fun _ _ => h8 (by linarith)⟩) hU
  have hUi {q : ℝ → Y → ℝ} (hq : HasBoundedDerivs e q) : IsCompactPath fun t y => q t y • U t y :=
    (hU.smul_of_tsupport hq.contMDiff (subset_univ _)).isCompactPath
  have h7 := (hUi h1).pathMean_add_le he (hUi h2)
  have h8 : (fun t y => (η y * θ t y) • U t y + ((1 - η y) * θ t y) • U t y) =
      fun t y => θ t y • U t y := funext₂ fun t y => by module
  rw [h8] at h7
  nlinarith

end SeibergWitten.VortexEnd
