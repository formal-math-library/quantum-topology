/-
The velocities of the points of a tuple, for motions that are given point by point.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarFrames
import Canon.Lemmas.FloerAnalysis.GenericCurves.LinearFrame
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointVelocity

/-!
# Velocities of the points of a tuple

A motion of an unordered tuple that is given point by point moves each point with its velocity. If a
frame along a disc of tuples has this form, it gives the potential of the linearised equation.

## Main results

* `SeibergWitten.HeegaardPlug.pointVelocity_eq_fderiv`: the velocities.
* `SeibergWitten.HeegaardPlug.gaugePotential_eq`: the potential.
-/

open Complex Filter FloerAnalysis FloerAnalysis.BP FloerAnalysis.GenericCurves FloerAnalysis.TR
open FloerAnalysis.Orientation HeegaardFloer HeegaardFloer.ClassMaslov Metric Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {Tα Tβ : Set (SymmetricProductSpace S g)} {x y : SymmetricProductSpace S g}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}

/-- **The velocities of the points** of a tuple, in coordinates `P i` for each point. -/
theorem pointVelocity_eq_fderiv (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {q : (ℝ × ℝ) × (Fin g → ℂ)} (hq : q ∈ V) {P : Fin g → ℂ → S} {z w : Fin g → ℂ}
    (hP : ∀ i, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P i) (z i))
    (hqz : Φ q = SymmetricProductSpace.mk fun i => P i (z i)) {X : Fin g → ℂ}
    (hX : GLUB.fibreDeriv Φ q X = quotientDeriv SymmetricProductSpace.mk (fun i => P i (z i))
      fun i => discDeriv (P i) (z i) (w i)) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c : ℂ} {r : ℝ} (hc : closedBall c r ⊆ φ.target)
    (hqs : Φ q ∈ onePoint φ c r g) {i : Fin g}
    (hi : P i (z i) = φ.symm (c + coordinate φ c r (Φ q))) :
    pointVelocity Φ φ c r q X = fderiv ℝ (φ ∘ P i) (z i) (w i) := by
  have h1 := (contMDiffOn_coordinate hφ hc).contMDiffAt ((isOpen_onePoint hc).mem_nhds hqs)
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ c r) (Φ q) :=
    ContMDiffAt.mdifferentiableAt (n := ∞) ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩ (by simp)
  obtain ⟨t, ht, hs, hsr, ht'⟩ := exists_points_eq_cons_coordinate hqs hi
  -- the motion of the tuple
  have h3 (j : Fin g) : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => P j (z j + s • w j)) 0
      ((discDeriv (P j) (z j)).comp (ContinuousLinearMap.toSpanSingleton ℝ (w j))) := by
    have h4 : HasFDerivAt (fun s : ℝ => z j + s • w j)
        (ContinuousLinearMap.toSpanSingleton ℝ (w j)) 0 :=
      (ContinuousLinearMap.toSpanSingleton ℝ (w j)).hasFDerivAt.const_add _
    have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) (z j + (0 : ℝ) • w j) (discDeriv (P j) (z j)) := by
      rw [zero_smul, add_zero]
      exact (hP j).hasMFDerivAt
    exact h5.comp (0 : ℝ) h4.hasMFDerivAt
  have h4 := hasMFDerivAt_mk h3
  simp only [zero_smul, add_zero] at h4
  have h0 : SymmetricProductSpace.mk (fun j => P j (z j + (0 : ℝ) • w j)) = Φ q := by
    simp only [zero_smul, add_zero, hqz]
  obtain ⟨B, hB⟩ : ∃ B : (Fin g → ℂ) →L[ℝ] ℂ,
    HasMFDerivAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ c r) (Φ q) B := ⟨_, h2.hasMFDerivAt⟩
  have h5 : HasDerivAt (fun s : ℝ => coordinate φ c r
      (SymmetricProductSpace.mk fun j => P j (z j + s • w j))) (B (GLUB.fibreDeriv Φ q X)) 0 := by
    have h6 := HasMFDerivAt.comp (0 : ℝ) (g := coordinate φ c r) (g' := B) (by
      rw [h0]
      exact hB) h4
    have h7 : HasFDerivAt (fun s : ℝ => coordinate φ c r
      (SymmetricProductSpace.mk fun j => P j (z j + s • w j))) (B.comp
        (((quotientDeriv SymmetricProductSpace.mk fun i => P i (z i)).restrictScalars ℝ).comp
          (.pi fun j => (discDeriv (P j) (z j)).comp (.toSpanSingleton ℝ (w j))))) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 h6
    refine h7.hasDerivAt.congr_deriv ?_
    rw [hX]
    simp
  have h6 : HasFDerivAt (fun v => coordinate φ c r (Φ (q.1, v)))
      (B.comp (GLUB.fibreDeriv Φ q)) q.2 := by
    have h7 : HasFDerivAt (fun q => coordinate φ c r (Φ q)) (B.comp (GLUB.flatDeriv Φ q)) q :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hB.comp q ((h.contMDiffOn.contMDiffAt
        (h.isOpen_source.mem_nhds hq)).mdifferentiableAt (by simp)).hasMFDerivAt)
    exact HasFDerivAt.comp q.2 (f := fun v => (q.1, v)) h7 (hasFDerivAt_prodMk_right q.1 q.2)
  -- the point
  have h7 : ContinuousAt (fun s : ℝ => P i (z i + s • w i)) 0 := (h3 i).continuousAt
  have h8 : (fun s : ℝ => coordinate φ c r (SymmetricProductSpace.mk fun j => P j (z j + s • w j)))
      =ᶠ[𝓝 0] fun s => (φ ∘ P i) (z i + s • w i) - c := by
    have h8 : IsOpen {p | p ∈ φ.source ∧ ‖φ p - c‖ < r} :=
      (φ.continuousOn.sub continuousOn_const).norm.isOpen_inter_preimage φ.open_source isOpen_Iio
    filter_upwards [h4.continuousAt.eventually ((isOpen_onePoint hc).mem_nhds (h0.symm ▸ hqs :)),
      h7.eventually (h8.mem_nhds (by simpa only [zero_smul, add_zero] using ⟨hs, hsr⟩))]
      with s h9 h10
    exact coordinate_eq_of_mem h9 (mem_points_mk.2 ⟨i, rfl⟩) h10.1 h10.2
  have h9 : DifferentiableAt ℝ (φ ∘ P i) (z i) := by
    have h10 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (P i (z i)) := by
      have h11 := (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hs)
      exact ⟨h11.1, (h11.2.restrict_scalars ℝ).of_le le_top⟩
    exact ((h10.mdifferentiableAt (by simp)).comp (z i) (hP i)).differentiableAt
  have h10 : HasDerivAt (fun s : ℝ => (φ ∘ P i) (z i + s • w i) - c)
      (fderiv ℝ (φ ∘ P i) (z i) (w i)) 0 :=
    (h9.hasFDerivAt.comp_hasDerivAt_of_eq 0 (by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w i)).const_add (z i)) (by simp)).sub_const c
  rw [pointVelocity, h6.fderiv]
  exact h5.unique (h10.congr_of_eventuallyEq h8)

variable {a b : Fin g → Circle → S} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- **The potential of a disc** in a frame in which the point `i` of its tuples moves by the
component `i` only. -/
theorem gaugePotential_eq
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : ContDiffOn ℝ ∞ G strip) (hGu : ∀ q ∈ strip, Function.Bijective (G q))
    (hGI : ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q (I • v)) =
      I • GLUB.fibreDeriv Φ (q, CR.rep ξ q) (G q v)) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ} (hc : closedBall c' r ⊆ φ.target)
    {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1) (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g)
    {k : ℂ → ℂ} (hk : DifferentiableAt ℝ k ζ) {i : Fin g} (hkG : ∀ᶠ ζ : ℂ in 𝓝 ζ, ∀ v,
      pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (G (ζ.re, ζ.im) v) = k ζ * v i)
    (v : Fin g → ℂ) :
    k ζ * gaugePotential (Transverse.chartRep Φ (complexStructurePath _) (CR.rep ξ)) G
      (ζ.re, ζ.im) v i = (fderiv ℝ k ζ 1 + I * fderiv ℝ k ζ I) * v i := by
  have hΦ (q : ℝ × ℝ) (hq : q ∈ strip) : (GLUB.fibreDeriv Φ (q, CR.rep ξ q)).IsInvertible := by
    obtain ⟨⟨r, h1, h2⟩, -⟩ := hξ
    exact h.isInvertible _ (Transverse.mk_mem_source h hq ((h2 q).trans_lt h1))
  have hs : strip ∈ 𝓝 (ζ.re, ζ.im) := prod_mem_nhds (Icc_mem_nhds hζ.1 hζ.2) univ_mem
  have h1 := linearExpr_frame hG hGu hGI hΦ (b := fun _ => v) contDiff_const hs
  have h2 := dbar_pointVelocity h hhol hξ hφ hc (q := (ζ.re, ζ.im)) ⟨hζ, mem_univ _⟩ hq
    (η := fun q => G q v)
    ((hG.contDiffAt hs).differentiableAt (by simp) |>.clm_apply (differentiableAt_const v))
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, smul_zero, zero_add] at h1
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => k (equivRealProdCLM.symm q) * v i)
      ((ContinuousLinearMap.mul ℝ ℂ).flip (v i) ∘L fderiv ℝ k ζ ∘L
        (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) (ζ.re, ζ.im) := by
    have h4 : HasFDerivAt k (fderiv ℝ k ζ) (equivRealProdCLM.symm (ζ.re, ζ.im)) := by
      rw [show equivRealProdCLM.symm (ζ.re, ζ.im) = ζ from equivRealProdCLM.symm_apply_apply ζ]
      exact hk.hasFDerivAt
    exact ((ContinuousLinearMap.mul ℝ ℂ).flip (v i)).hasFDerivAt.comp (ζ.re, ζ.im)
      (h4.comp (ζ.re, ζ.im) equivRealProdCLM.symm.hasFDerivAt)
  have h4 : (fun q : ℝ × ℝ => pointVelocity Φ φ c' r (q, CR.rep ξ q) (G q v)) =ᶠ[𝓝 (ζ.re, ζ.im)]
      fun q : ℝ × ℝ => k (equivRealProdCLM.symm q) * v i := by
    have h5 : Tendsto (equivRealProdCLM.symm : ℝ × ℝ → ℂ) (𝓝 (ζ.re, ζ.im)) (𝓝 ζ) := by
      have h5 := equivRealProdCLM.symm.continuous.tendsto (ζ.re, ζ.im)
      rwa [show equivRealProdCLM.symm (ζ.re, ζ.im) = ζ from
        equivRealProdCLM.symm_apply_apply ζ] at h5
    filter_upwards [h5.eventually hkG] with q hq
    have h6 : ((equivRealProdCLM.symm q).re, (equivRealProdCLM.symm q).im) = q :=
      equivRealProdCLM.apply_symm_apply q
    rw [h6] at hq
    exact hq v
  dsimp only at h2
  rw [h1, h4.fderiv_eq, h3.fderiv, hkG.self_of_nhds] at h2
  rw [← h2]
  simp [equivRealProdCLM_symm_apply]
  ring

end SeibergWitten.HeegaardPlug
