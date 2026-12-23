/-
Frames along a map of a product of two manifolds, near an end of the strip.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockField
import Canon.Lemmas.FloerApplications.Signs.Triangle.StaticEnd
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeFill
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.PairReading

/-!
# Frames of a product near an end

Two maps of the strip converge at an end, and frames along them read in charts have limits there.
Then the frame along the image that the derivative of a smooth map of the product makes of them has
the limit that the derivative at the limit point makes of the limits.

## Main definitions

* `RefinedNotions.SignedNecks.splitMap`: a linear map of a product after maps of two summands.

## Main results

* `RefinedNotions.SignedNecks.endLimit_pair`: the limit.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis.Orientation FarFloer.Signs

noncomputable section

namespace RefinedNotions.SignedNecks

variable {d n m k : ℕ} (e : FibreSplitting d n m)

/-- The linear map `L` of a product after maps of the two summands. -/
def splitMap (L : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] (Fin k → ℂ))
    (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (B : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
    (Fin m → ℂ) →L[ℝ] (Fin k → ℂ) :=
  L.comp ((A.comp e.fst).prod (B.comp e.snd))

variable {e} {L : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] (Fin k → ℂ)}
  {A C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {B D : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}

/-- Its values. -/
theorem splitMap_apply (w : Fin m → ℂ) : splitMap e L A B w = L (A (e.fst w), B (e.snd w)) := rfl

/-- Block maps are absorbed. -/
theorem splitMap_comp_blockMap :
    (splitMap e L A B).comp (blockMap e C D) = splitMap e L (A.comp C) (B.comp D) := by
  ext w : 1
  show L (A (e.fst (blockMap e C D w)), B (e.snd (blockMap e C D w))) = _
  rw [fst_blockMap, snd_blockMap]
  rfl

/-- Limits at an end of maps of the summands. -/
theorem endLimit_splitMap {σ : ℤˣ} {L : ℝ × ℝ → (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] (Fin k → ℂ)}
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {B : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    {l : ℝ → (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] (Fin k → ℂ)}
    {a : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {b : ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    (hL : EndLimit L l σ) (hA : EndLimit A a σ) (hB : EndLimit B b σ) :
    EndLimit (fun p => splitMap e (L p) (A p) (B p)) (fun s => splitMap e (l s) (a s) (b s)) σ := by
  refine endLimit_clm_comp hL (((hA.prodMk hB).comp_contDiff
    (Φ := fun z : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) =>
      (z.1.comp e.fst).prod (z.2.comp e.snd)) ?_))
  exact (ContinuousLinearMap.prodₗᵢ ℝ : (_ × _) ≃ₗᵢ[ℝ] ((Fin m → ℂ) →L[ℝ] (Fin d → ℂ) ×
    (Fin n → ℂ))).contDiff.comp ((contDiff_fst.clm_comp contDiff_const).prodMk
      (contDiff_snd.clm_comp contDiff_const))

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y] [TopologicalSpace Z]
  [ChartedSpace (Fin k → ℂ) Z] {Φ : X × Y → Z} {x : X} {y : Y}

/-- A map that converges in the charts is eventually near its limit. -/
theorem exists_time_mem {f : ℝ × ℝ → X} {σ : ℤˣ} {R : ℝ}
    (hf : EndLimit (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) x (f p))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) x x) σ)
    (hs : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → f p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source)
    {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ T : ℝ, ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → f p ∈ U := by
  have h := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, Fin d → ℂ)) x).preimage_mem_nhds
    (by rwa [extChartAt_to_inv])
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 h
  obtain ⟨T, hT⟩ := hf.exists_norm_sub_le (half_pos hε)
  refine ⟨max T R, fun p hp hpT => ?_⟩
  have h1 := hsub (mem_ball_iff_norm.2 ((hT p hp ((le_max_left _ _).trans hpT)).trans_lt
    (half_lt_self hε)))
  rwa [mem_preimage, (extChartAt 𝓘(ℝ, Fin d → ℂ) x).left_inv
    (hs p hp ((le_max_right _ _).trans hpT))] at h1

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
  [IsManifold 𝓘(ℝ, Fin k → ℂ) ∞ Z]

/-- **The ends of frames of a product.** -/
theorem endLimit_pair {S : Set (X × Y)} (hS : IsOpen S) (hz : (x, y) ∈ S)
    (hΦ : ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin k → ℂ) ∞ Φ S)
    {f : ℝ × ℝ → X} {g : ℝ × ℝ → Y} {σ : ℤˣ} {R : ℝ}
    (hf : EndLimit (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) x (f p))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) x x) σ)
    (hfs : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → f p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source)
    (hg : EndLimit (fun p => extChartAt 𝓘(ℝ, Fin n → ℂ) y (g p))
      (fun _ => extChartAt 𝓘(ℝ, Fin n → ℂ) y y) σ)
    (hgs : ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → g p ∈ (extChartAt 𝓘(ℝ, Fin n → ℂ) y).source)
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {B : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    {a : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {b : ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
    (hA : EndLimit (fun p => (chartDeriv x (f p)).comp (A p)) a σ)
    (hB : EndLimit (fun p => (chartDeriv y (g p)).comp (B p)) b σ) :
    EndLimit (fun p => (chartDeriv (d := k) (Φ (x, y)) (Φ (f p, g p))).comp
      (splitMap e (pairDeriv Φ (f p, g p)) (A p) (B p)))
      (fun s => splitMap e (pairDeriv Φ (x, y)) (a s) (b s)) σ := by
  obtain ⟨Ψ, V, hV, hxy, hΨ, hd, hev⟩ := exists_pair_reading hS hz hΦ
  obtain ⟨U, hU, U', hU', hUU⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨T, hT⟩ := exists_time_mem hf hfs hU
  obtain ⟨T', hT'⟩ := exists_time_mem hg hgs hU'
  have hD : EndLimit (fun p => fderiv ℝ Ψ (extChartAt 𝓘(ℝ, Fin d → ℂ) x (f p),
      extChartAt 𝓘(ℝ, Fin n → ℂ) y (g p))) (fun _ => pairDeriv Φ (x, y)) σ :=
    ((hf.prodMk hg).comp (Φ := fun c => fderiv ℝ Ψ c.2) (V := Prod.snd ⁻¹' V)
      (hV.preimage continuous_snd)
      ((hΨ.fderiv_of_isOpen hV (m := ∞) (by simp)).comp contDiff_snd.contDiffOn fun c hc => hc.2)
      fun s _ => hxy).congr_limit fun s _ => hd
  refine (endLimit_splitMap (e := e) hD hA hB).congr (T₀ := max T T') fun p hp hpT => ?_
  ext w : 1
  exact hUU (mk_mem_prod (hT p hp ((le_max_left _ _).trans hpT))
    (hT' p hp ((le_max_right _ _).trans hpT))) _ _

end RefinedNotions.SignedNecks

end
