/-
A smooth map of a product of two manifolds read in charts.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic

/-!
# Maps of a product read in charts

The derivative of a map that is smooth at a point of a product of two manifolds is near the point,
in charts, that of a smooth map of the model spaces.

## Main results

* `RefinedNotions.SignedNecks.exists_pair_reading`: the map in charts.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis.Orientation

noncomputable section

namespace RefinedNotions.SignedNecks

variable {d n m : ℕ} {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace Y] [ChartedSpace (Fin n → ℂ) Y] [TopologicalSpace Z]
  [ChartedSpace (Fin m → ℂ) Z] {Φ : X × Y → Z} {z : X × Y}

/-- The derivative of a map of a product, as a map of the model spaces. -/
def pairDeriv (Φ : X × Y → Z) (q : X × Y) : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] (Fin m → ℂ) :=
  mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin m → ℂ) Φ q

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z]

/-- **A map of a product read in charts.** -/
theorem exists_pair_reading {S : Set (X × Y)} (hS : IsOpen S) (hz : z ∈ S)
    (hΦ : ContMDiffOn ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin m → ℂ) ∞ Φ S) :
    ∃ (Ψ : (Fin d → ℂ) × (Fin n → ℂ) → (Fin m → ℂ)) (V : Set ((Fin d → ℂ) × (Fin n → ℂ))),
      IsOpen V ∧
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z.1 z.1, extChartAt 𝓘(ℝ, Fin n → ℂ) z.2 z.2) ∈ V ∧
      ContDiffOn ℝ ∞ Ψ V ∧ pairDeriv Φ z =
        fderiv ℝ Ψ (extChartAt 𝓘(ℝ, Fin d → ℂ) z.1 z.1, extChartAt 𝓘(ℝ, Fin n → ℂ) z.2 z.2) ∧
      ∀ᶠ q in 𝓝 z, ∀ (v : Fin d → ℂ) (w : Fin n → ℂ),
        chartDeriv (Φ z) (Φ q) (pairDeriv Φ q (v, w)) =
          fderiv ℝ Ψ (extChartAt 𝓘(ℝ, Fin d → ℂ) z.1 q.1, extChartAt 𝓘(ℝ, Fin n → ℂ) z.2 q.2)
            (chartDeriv z.1 q.1 v, chartDeriv z.2 q.2 w) := by
  set I := (𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin n → ℂ)
  set ez := extChartAt I z with hez
  set ez' := extChartAt 𝓘(ℝ, Fin m → ℂ) (Φ z) with hez'
  have hprod : ∀ q : X × Y, ez q =
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z.1 q.1, extChartAt 𝓘(ℝ, Fin n → ℂ) z.2 q.2) := fun q => by
    rw [hez, extChartAt_prod]
    rfl
  have hr : range I = univ := by
    simp [I]
  have hsymm := contMDiffOn_extChartAt_symm (I := I) (n := ∞) z
  set V := ez.target ∩ ez.symm ⁻¹' (S ∩ Φ ⁻¹' ez'.source)
  have hV : IsOpen V := hsymm.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_target z)
    (hΦ.continuousOn.isOpen_inter_preimage hS (isOpen_extChartAt_source (Φ z)))
  have hzV : ez z ∈ V := ⟨mem_extChartAt_target z, by
    rw [mem_preimage, ez.left_inv (mem_extChartAt_source z)]
    exact ⟨hz, mem_extChartAt_source (Φ z)⟩⟩
  have hΨV : ContDiffOn ℝ ∞ (ez' ∘ Φ ∘ ez.symm) V :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := Φ z)).comp
      (hΦ.comp (hsymm.mono inter_subset_left) fun c hc => hc.2.1) fun c hc => by
        rw [← extChartAt_source 𝓘(ℝ, Fin m → ℂ)]
        exact hc.2.2)
  have hΨ : ContDiffAt ℝ ∞ (ez' ∘ Φ ∘ ez.symm) (ez z) := hΨV.contDiffAt (hV.mem_nhds hzV)
  replace hΦ := hΦ.contMDiffAt (hS.mem_nhds hz)
  refine ⟨ez' ∘ Φ ∘ ez.symm, V, hV, hprod z ▸ hzV, hΨV, ?_, ?_⟩
  · have h : MDifferentiableAt I 𝓘(ℝ, Fin m → ℂ) Φ z := hΦ.mdifferentiableAt (by simp)
    refine h.mfderiv.trans ?_
    show fderivWithin ℝ (ez' ∘ Φ ∘ ez.symm) (range I) (ez z) = _
    rw [hr, fderivWithin_univ, hprod]
  · have hev : ∀ᶠ q in 𝓝 z, ContMDiffAt I 𝓘(ℝ, Fin m → ℂ) 1 Φ q :=
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hΦ.of_le (by simp))
    have hΨev : ∀ᶠ q in 𝓝 z, ContDiffAt ℝ 1 (ez' ∘ Φ ∘ ez.symm) (ez q) :=
      (continuousAt_extChartAt z).eventually ((hΨ.of_le (by simp)).eventually (by simp))
    filter_upwards [hev, hΨev, extChartAt_source_mem_nhds (I := I) z,
      hΦ.continuousAt.eventually_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, Fin m → ℂ)) (Φ z))]
      with q hq hq' hqs hqs' v w
    have hqs₂ : q.1 ∈ (chartAt (Fin d → ℂ) z.1).source ∧
        q.2 ∈ (chartAt (Fin n → ℂ) z.2).source := by
      rw [extChartAt_prod] at hqs
      simpa using hqs
    have hd : MDifferentiableAt I 𝓘(ℝ, Fin m → ℂ) Φ q := hq.mdifferentiableAt (by simp)
    have hde : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) ez' (Φ q) :=
      mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, Fin m → ℂ)])
    have h₁ := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) hqs₂.1).hasMFDerivAt.comp q
      (hasMFDerivAt_fst (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin n → ℂ)) q)
    have h₂ := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin n → ℂ)) hqs₂.2).hasMFDerivAt.comp q
      (hasMFDerivAt_snd (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin n → ℂ)) q)
    have hdz : HasMFDerivAt I 𝓘(ℝ, (Fin d → ℂ) × (Fin n → ℂ)) (fun q : X × Y =>
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z.1 q.1, extChartAt 𝓘(ℝ, Fin n → ℂ) z.2 q.2)) q _ :=
      ⟨h₁.1.prodMk h₂.1, h₁.2.prodMk h₂.2⟩
    have hdΨ : HasMFDerivAt 𝓘(ℝ, (Fin d → ℂ) × (Fin n → ℂ)) 𝓘(ℝ, Fin m → ℂ)
        (ez' ∘ Φ ∘ ez.symm) (extChartAt 𝓘(ℝ, Fin d → ℂ) z.1 q.1,
          extChartAt 𝓘(ℝ, Fin n → ℂ) z.2 q.2) _ :=
      (hprod q ▸ (hq'.differentiableAt (by simp))).hasFDerivAt.hasMFDerivAt
    have e1 := (hde.hasMFDerivAt.comp q hd.hasMFDerivAt).mfderiv
    have e2 := (hdΨ.comp q hdz).mfderiv
    have e3 : (ez' ∘ Φ : X × Y → Fin m → ℂ) =ᶠ[𝓝 q] (ez' ∘ Φ ∘ ez.symm) ∘ fun q =>
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z.1 q.1, extChartAt 𝓘(ℝ, Fin n → ℂ) z.2 q.2) := by
      filter_upwards [(isOpen_extChartAt_source (I := I) z).mem_nhds hqs] with u hu
      have := congrArg (fun w => ez' (Φ w)) (ez.left_inv hu).symm
      rwa [hprod u] at this
    exact DFunLike.congr_fun (e1.symm.trans (e3.mfderiv_eq.trans e2)) (v, w)

end RefinedNotions.SignedNecks

end
