/-
The ends of a holomorphic curve with many sheets are regions with slow directions.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetFields
import Canon.Lemmas.SeibergWitten.VortexEnd.SheetSobolev
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeIntegrable
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeWeight
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.Mass
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowMono

/-!
# Regions with slow directions at the ends

Near an end of a holomorphic curve the solutions of the Seiberg-Witten equations change slowly along
the sheets of the curve, their spinor is large far from the sheets, and the linearised equations
control the derivatives of slow variations along the sheets, and their norm with exponent four. All
constants are uniform.

## Main result

* `SeibergWitten.VortexEnd.IsSheets.exists_isSlowRegion`: the ends as regions with slow directions.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e} {ν κ : ℝ}

/-- **An end with many sheets** is a region with slow directions. -/
theorem IsSheets.exists_isSlowRegion
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hκ : 0 < κ)
    (hT : T.IsAdapted he u v b₀) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {ς S₀ : ℝ}
    (hς : ς = 1 ∨ ς = -1) {m : ℕ} {a : Fin m → ℂ → ℂ}
    (ha : IsSheets T.period (ς * ν * T.period) S₀ a) : ∃ ε S₁ : ℝ, 0 < ε ∧ S₀ ≤ S₁ ∧ ∀ k₀ : ℝ,
      ∃ K ρ₀ : ℝ, ∀ (ρ k S d : ℝ) (g : ℂ → ℂ → ℝ), ρ₀ ≤ ρ → |k| ≤ k₀ → S₁ ≤ S → d < T.radius →
        exp (k * T.period * I) = exp (m * ν * T.period * I) →
        IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g →
        IsEndVortex κ ρ S (sheetPolynomial ρ a) g →
        ∃ (n : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ),
          IsSlowRegion he u (fun _ => v) n {q | S + 1 < ς * q.1 ∧ q.2 ∈ T.image d} K ρ A φ w ∧
          ∀ s p, S + 1 < ς * s → ‖p.2‖ < d →
            A s (T p) = tubeForm ν k ρ (fun b => g (ς * b)) s p ∧
            φ s (T p) = tubeSpinor κ ν k ρ (fun b => sheetPolynomial ρ a (ς * b))
              (fun b => g (ς * b)) s p ∧
            n s (T p) = tubePlane ρ (fun i b => a i (ς * b)) ν s p ∧
            w s (T p) = sheetDistance ρ a (endPoint ν ς s p).1 (endPoint ν ς s p).2 := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨hv', hvl⟩ := hasBoundedDerivs_const he hv
  have hv1' : ∀ (t : ℝ) y, (fun _ : ℝ => v) t y ⬝ᵥ (fun _ : ℝ => v) t y = 1 := fun _ => hv1
  obtain ⟨ε₁, S₁, hε₁, hS₁, h1⟩ := ha.exists_isSlowAlong hT hn hν hς hκ
  obtain ⟨ε₂, S₂, K₂, ρ₂, hε₂, hS₂, h2⟩ := ha.exists_isMassiveWeight hT hν hς hκ
  obtain ⟨K₃, S₃, hK₃, hS₃, h3⟩ := ha.exists_isNearlyIntegrable T.period_pos hT hν hς
  obtain ⟨C₄, S₄, hS₄, h4⟩ := ha.exists_pathFour_sq_le hu hu0 hT hν hς
  obtain ⟨C₅, hC₅, h5⟩ := exists_hasMass (he := he) (v := fun _ => v) hu hu0 hv'
    (fun k => hvl [k]) hv1'
  obtain ⟨C₆, hC₆, h6⟩ := IsNearlyIntegrable.exists_pathMean_planeDeriv_le he hv' hvl hv1' hu hu0
  refine ⟨min ε₁ ε₂, max (max S₁ S₂) (max S₃ S₄), lt_min hε₁ hε₂,
    hS₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun k₀ => ?_⟩
  obtain ⟨K₁, ρ₁, h1⟩ := h1 k₀
  obtain ⟨K, hK⟩ : ∃ K, K = max (max 1 K₁) K₃ := ⟨_, rfl⟩
  obtain ⟨⟨hK0, hK1⟩, hK3⟩ : (1 ≤ K ∧ K₁ ≤ K) ∧ K₃ ≤ K := by
    simpa only [max_le_iff] using hK.ge
  obtain ⟨M, hM⟩ : ∃ M, M = max (max (max K K₂) (max (C₆ * K) C₄)) (κ⁻¹ + 8 * K ^ 2 / κ ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨⟨⟨hM1, hM2⟩, hM3, hM4⟩, hM5⟩ : ((K ≤ M ∧ K₂ ≤ M) ∧ C₆ * K ≤ M ∧ C₄ ≤ M) ∧
      κ⁻¹ + 8 * K ^ 2 / κ ^ 2 ≤ M := by
    simpa only [max_le_iff] using hM.ge
  refine ⟨M, max (max ρ₁ ρ₂) (max 1 (C₅ * K / κ)), fun ρ k S d g hρ hk hS hd hk' hg hgv => ?_⟩
  simp only [max_le_iff] at hρ hS
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ4⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ3
  have ha' := ha.mono (hS₁.trans hS.1.1)
  obtain ⟨n, A, φ, w, hn', hA, hφ, hw, hf⟩ := ha'.exists_isSheetField hT hn hν hς hκ.le hρ0 hk' hg
    hgv hd (lt_add_one S)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set (ℝ × Y), Ω = {q | S + 1 < ς * q.1 ∧ q.2 ∈ T.image d} := ⟨_, rfl⟩
  have hΩ' (t : ℝ) (y : Y) (h : (t, y) ∈ Ω) : ∃ p, T p = y ∧ ‖p.2‖ < T.radius ∧ S + 1 < ς * t ∧
      IsSheetField T κ ν ς k ρ a g n A φ w t p := by
    rw [hΩ] at h
    obtain ⟨h7, p, hp, h8⟩ := h
    exact ⟨p, h8, lt_trans hp hd, h7, hf t p h7 hp⟩
  have r1 : IsSlowAlong he u (fun _ => v) n Ω K ρ A φ :=
    (h1 ρ k S g n A φ w Ω hρ1 hk hS.1.1 (hg.mono (min_le_left _ _)) hgv hA hΩ').mono subset_rfl hK1
      hρ0.le
  have r2 := h2 ρ k S g n A φ w Ω hρ2 hS.1.2 (hg.mono (min_le_right _ _)) hgv hΩ'
  have r3 : IsNearlyIntegrable e (fun _ => v) n Ω K w := by
    refine fun f hf t y hp j k => (h3 hρ3 (fun t y h => ?_) f hf t y hp j k).trans
      (mul_le_mul_of_nonneg_right hK3 (by positivity))
    obtain ⟨p, h7, h8, h9, h10⟩ := hΩ' t y h
    exact ⟨p, h7, h8, by linarith, h10.mono fun q hq => hq.2.2.1, h10.self_of_nhds.2.2.2⟩
  have hsum (V : ℝ → Y → SpinorPair) : 0 ≤ pathMean e (fun t y => slowValue (v y) (n t y)
      (direction he u y) (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) +
        (∑ i, pathMean e fun t y => w t y • VortexSurface.pathDeriv e V t y (unit i)) +
          pathMean e V :=
    add_nonneg (add_nonneg (pathMean_nonneg _) (Finset.sum_nonneg fun i _ => pathMean_nonneg _))
      (pathMean_nonneg _)
  refine ⟨n, A, φ, w, ?_, fun s p h7 h8 => (hf s p h7 h8).self_of_nhds⟩
  rw [← hΩ]
  refine ⟨hn', hA, hφ, hw, r1.mono subset_rfl hM1 hρ0.le, ?_, r2.mono subset_rfl hM2, ?_, ?_⟩
  · refine fun f hf => (h5 K κ ρ Ω A φ hK0 hκ hρ3 ?_ (fun t y h => ⟨hA.contMDiffAt,
      hφ.continuous.continuousAt, (r1.norm_le t y h).1, ?_⟩) f hf).trans
        (mul_le_mul_of_nonneg_right hM5 (by positivity))
    · rwa [div_le_iff₀' hκ] at hρ4
    · obtain ⟨p, rfl, h7, h8, h9⟩ := hΩ' t y h
      rw [(h9.pathDirac_eq_zero hT hn hν hς hκ h7 ha' hg hgv (by linarith) (by linarith)).2,
        norm_zero]
      positivity
  · exact fun V k hV hs => (h6 K ρ Ω n A φ w V hK0 hρ3 hn' hw r1 r3 hV hs k).trans
      (mul_le_mul_of_nonneg_right hM3 (hsum V))
  · refine fun V hV hs => (h4 ρ d (S + 1) n w V hρ3 hd.le (by linarith) (fun s p h7 h8 => ?_)
      (hΩ ▸ hV) hs).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM4 (hsum V))
        (add_nonneg (pathMeanOne_nonneg _) (mul_nonneg hρ0.le (pathMean_nonneg _))))
    exact (hf s p h7 h8).self_of_nhds.2.2

end SeibergWitten.VortexEnd
