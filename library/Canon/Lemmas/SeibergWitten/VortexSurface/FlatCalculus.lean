/-
Calculus on a part of a three-manifold with a flat frame.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatRegion

/-!
# Calculus in flat coordinates

The coordinates of a flat region are a local diffeomorphism. In these coordinates the gradient, the
Dirac operator and the self-dual curvature on the product of the line with the three-manifold are
those of flat space.

## Main results

* `SeibergWitten.VortexSurface.IsFlatRegion.isLocalDiffeomorphAt`: the coordinates.
* `SeibergWitten.VortexSurface.IsFlatRegion.contMDiffAt_of_steady`,
  `SeibergWitten.VortexSurface.IsFlatRegion.mdifferentiableAt_of_steady`: functions that do not
  depend on the time.
* `SeibergWitten.VortexSurface.IsFlatRegion.pathGradient_apply`,
  `SeibergWitten.VortexSurface.IsFlatRegion.pathDirac_apply`,
  `SeibergWitten.VortexSurface.IsFlatRegion.pathCurvature_apply`: the operators.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface.IsFlatRegion

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v m : Fin 3 → ℝ} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y}
  {p : ℝ × ℂ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {t : ℝ}
  (hf : IsFlatRegion e v m D f) (hp : p ∈ D)

include hf

/-- The complex structure of the planes. -/
theorem imQ_mul_imQ : imQ v * imQ m = imQ (v ⨯₃ m) := by
  rw [imQ_mul_imQ_eq, hf.dotProduct_eq_zero]
  simp

include hp

/-- The derivatives along the frame. -/
theorem frameDeriv_eq {g : Y → W} (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) g (f p)) (k : Fin 3) :
    frameDeriv e k g (f p) = v k • fderiv ℝ (fun q => g (f q)) p (1, 0) +
      m k • fderiv ℝ (fun q => g (f q)) p (0, 1) +
        (v ⨯₃ m) k • fderiv ℝ (fun q => g (f q)) p (0, I) := by
  rw [hf.frameDeriv_apply hp hg, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  refine congrArg _ (Prod.ext ?_ (Complex.ext ?_ ?_)) <;> simp

/-- The gradient. -/
theorem pathGradient_apply {g : ℝ → Y → ℝ}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (g t) (f p)) : pathGradient e g t (f p) =
      ((deriv (fun s => g s (f p)) t : ℝ) : ℍ[ℝ]) +
        fderiv ℝ (fun q => g t (f q)) p (1, 0) • imQ v +
        fderiv ℝ (fun q => g t (f q)) p (0, 1) • imQ m +
        fderiv ℝ (fun q => g t (f q)) p (0, I) • (imQ v * imQ m) := by
  have h1 (a b c : ℝ) : (imQ fun k => v k • a + m k • b + (v ⨯₃ m) k • c) =
      a • imQ v + b • imQ m + c • imQ (v ⨯₃ m) := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  simp only [pathGradient_eq, hf.frameDeriv_eq hp hg]
  rw [h1, hf.imQ_mul_imQ]
  abel

variable [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}

section Steady

include he

/-- The coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f p := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hf.isOpen.mem_nhds hp) fun q hq => hf.contMDiffAt hq) ?_
  exact (hf.isInvertible_mfderiv (he := he) hp).bijective

variable {g : ℝ → Y → W} {G : ℝ × ℂ → W} (h : ∀ᶠ q in 𝓝 p, ∀ s, g s (f q) = G q)

include h

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- Functions that do not depend on the time come from the coordinates. -/
private theorem exists_inverse : ∃ F : Y → ℝ × ℂ, F (f p) = p ∧
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ F (f p) ∧
      ∀ t, (fun q : ℝ × Y => g q.1 q.2) =ᶠ[𝓝 (t, f p)] fun q => G (F q.2) := by
  have h1 := hf.isLocalDiffeomorphAt (he := he) hp
  refine ⟨h1.localInverse, h1.localInverse_eventuallyEq_left.eq_of_nhds,
    h1.localInverse_contMDiffAt, fun t => ?_⟩
  have h2 : ∀ᶠ y in 𝓝 (f p), ∀ s, g s y = G (h1.localInverse y) := by
    rw [← h1.map_nhds_eq', eventually_map]
    filter_upwards [h, h1.localInverse_eventuallyEq_left] with q hq hq'
    exact fun s => (hq s).trans (congrArg G hq'.symm)
  exact (continuousAt_snd.eventually h2).mono fun q hq => hq q.1

/-- Functions that are smooth in the coordinates and do not depend on the time. -/
theorem contMDiffAt_of_steady (hG : ContDiffAt ℝ ∞ G p) (t : ℝ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun q : ℝ × Y => g q.1 q.2) (t, f p) := by
  obtain ⟨F, h1, h2, h3⟩ := hf.exists_inverse (he := he) hp h
  have h4 : ContMDiffAt (𝓡 3) 𝓘(ℝ, W) ∞ (fun y => G (F y)) (f p) :=
    ContDiffAt.comp_contMDiffAt (h1.symm ▸ hG) h2
  exact (h4.comp_of_eq contMDiffAt_snd rfl).congr_of_eventuallyEq (h3 t)

/-- Functions that are differentiable in the coordinates and do not depend on the time. -/
theorem mdifferentiableAt_of_steady (hG : DifferentiableAt ℝ G p) (t : ℝ) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun q : ℝ × Y => g q.1 q.2) (t, f p) := by
  obtain ⟨F, h1, h2, h3⟩ := hf.exists_inverse (he := he) hp h
  have h4 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) (fun y => G (F y)) (f p) :=
    MDifferentiableAt.comp (f p) (h1.symm ▸ hG.mdifferentiableAt) (h2.mdifferentiableAt (by simp))
  exact (MDifferentiableAt.comp (t, f p) (g := fun y => G (F y)) h4
    mdifferentiableAt_snd).congr_of_eventuallyEq (h3 t)

end Steady

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {n : Fin 3 → ℝ}
  (hn : ∀ q ∈ D, direction he u (f q) = n)

include hn

/-- The direction of the spinors is constant near the point. -/
theorem eventually_direction_eq : ∀ᶠ y in 𝓝 (f p), direction he u y = n := by
  rw [← (hf.isLocalDiffeomorphAt (he := he) hp).map_nhds_eq', eventually_map]
  exact eventually_of_mem (hf.isOpen.mem_nhds hp) hn

/-- **The Dirac operator.** -/
theorem pathDirac_apply {φ : ℝ → Y → ℍ[ℝ]}
    (hφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (φ t) (f p)) :
    pathDirac he u 0 φ t (f p) = deriv (fun s => φ s (f p)) t -
      (imQ v * fderiv ℝ (fun q => φ t (f q)) p (1, 0) +
        imQ m * fderiv ℝ (fun q => φ t (f q)) p (0, 1) +
        imQ v * imQ m * fderiv ℝ (fun q => φ t (f q)) p (0, I)) := by
  have h1 (k : Fin 3) : frameDeriv e k (fun y => imQ (direction he u y)) (f p) = 0 := by
    have h2 : (fun y => imQ (direction he u y)) =ᶠ[𝓝 (f p)] fun _ => imQ n :=
      (hf.eventually_direction_eq hp hn).mono fun y hy => congrArg imQ hy
    rw [frameDeriv, h2.mfderiv_eq, mfderiv_const]
    rfl
  have h3 (k : Fin 3) : spinCoeff he k (f p) = 0 := by
    ext <;> simp [spinCoeff, frameLeviCivitaCoeff, hf.structureFunction_eq_zero hp]
  have h4 (a b c : ℍ[ℝ]) : ∑ k : Fin 3, imQ (Pi.single k 1) *
      (v k • a + m k • b + (v ⨯₃ m) k • c) = imQ v * a + imQ m * b + imQ (v ⨯₃ m) * c := by
    rw [Fin.sum_univ_three]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  rw [pathDirac, hf.imQ_mul_imQ, ← h4]
  simp only [dirac, spinorDeriv, h1, h3, clifford, hf.frameDeriv_eq hp hφ]
  simp

/-- **The self-dual curvature.** -/
theorem pathCurvature_apply {P : ℝ → Y → ℍ[ℝ]} (hP : MDifferentiableAt
      (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => P q.1 q.2) (t, f p)) :
    pathCurvature he u P t (f p) = -(star (deriv (fun s => P s (f p)) t) +
      imQ v * star (fderiv ℝ (fun q => P t (f q)) p (1, 0)) +
      imQ m * star (fderiv ℝ (fun q => P t (f q)) p (0, 1)) +
      imQ v * imQ m * star (fderiv ℝ (fun q => P t (f q)) p (0, I))).im := by
  have h1 (k : Fin 3) : frameDeriv e k (direction he u) (f p) = 0 := by
    have h2 : direction he u =ᶠ[𝓝 (f p)] fun _ => n := hf.eventually_direction_eq hp hn
    rw [frameDeriv, h2.mfderiv_eq, mfderiv_const]
    rfl
  rw [pathCurvature_eq hP, hf.imQ_mul_imQ]
  simp only [areaComponent, h1, hf.structureFunction_eq_zero hp,
    hf.frameDeriv_eq hp (differentiableAt_and_mdifferentiableAt hP).2]
  generalize deriv (fun s => P s (f p)) t = a
  generalize fderiv ℝ (fun q => P t (f q)) p (1, 0) = b
  generalize fderiv ℝ (fun q => P t (f q)) p (0, 1) = c
  generalize fderiv ℝ (fun q => P t (f q)) p (0, I) = d
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, imPart] <;> ring

end SeibergWitten.VortexSurface.IsFlatRegion
