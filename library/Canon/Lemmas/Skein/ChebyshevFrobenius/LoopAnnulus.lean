/-
A simple closed curve of an oriented surface is the core of an annulus.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.ChebyshevFrobenius.Loop
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.Projections

/-!
# Annuli round simple closed curves

A parametrised smooth simple closed curve in the interior of an oriented surface is the centre
line of an embedded annulus of the surface (`Skein.KCF.exists_isBandFamily_of_isLoop`).  The
vertical band over the curve in the thickened surface extends to a map of `ℝ³` which is a local
diffeomorphism along the curve; its horizontal slice, projected to the surface, is a map of the
strip which is an immersion along the curve, and a thin strip round the centre line is embedded.
The orientation is needed: the centre line of a Möbius band is the core of no annulus.

## Main results

* `Skein.KCF.exists_isBandFamily_of_isLoop`: a simple closed curve of an oriented surface is the
  centre line of an embedded annulus.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The inclusion of the plane of the first and the third coordinate into `ℝ³`. -/
def sliceMap : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
      (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))

/-- The points of the plane of the first and the third coordinate. -/
theorem sliceMap_apply (v : ℝ × ℝ) : sliceMap v = !₂[v.1, 0, v.2] := by
  ext j
  fin_cases j <;> simp [sliceMap]

/-- **A simple closed curve is the core of an annulus.**  A parametrised smooth simple closed
curve in the interior of an oriented Hausdorff surface is the centre line of an embedded annulus
of the surface. -/
theorem exists_isBandFamily_of_isLoop [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) {γ : ℝ → S} (hγ : IsLoop I γ) :
    ∃ τ : ℝ × ℝ → S, IsBandFamily I (fun _ : Fin 1 => τ) ∧ ∀ t, τ (t, 0) = γ t := by
  have hE3 : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  -- the vertical band over the curve and its extension to `ℝ³`
  set b : ℝ × ℝ → S × ℝ := verticalBand γ (fun _ => 0) 1 with hb
  have hbF : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => b :=
    (isBandFamily_verticalBand_standard hγ.contMDiff hγ.periodic hγ.mfderiv_ne_zero
      hγ.eq_add_int hγ.isInteriorPoint).1
  obtain ⟨Ψ, hΨ, hΨper, hΨb, hΨo⟩ := CoreTube.exists_preservesAt_axis (thickenedOrientation o)
    hE3 (hbF.1 0) (hbF.2.1 0) (fun s => hbF.2.2.1 0 s 0 (by simp))
    (fun s => hbF.2.2.2.2 0 s 0 (by simp))
  -- the horizontal slice of the extension
  set τ₀ : ℝ × ℝ → S := fun p => (Ψ (sliceMap p)).1 with hτ₀
  have hcore : ∀ s, τ₀ (s, 0) = γ s := fun s => by
    simp only [hτ₀]
    rw [hΨb _ (by simp [sliceMap_apply])]
    simp [hb, sliceMap_apply]
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ τ₀ :=
    contMDiff_fst.comp (hΨ.comp sliceMap.contMDiff)
  have hgerm : IsBandGerm I fun _ : Fin 1 => τ₀ := by
    refine ⟨fun _ => hsm, fun _ s t => ?_, fun _ s => ?_, fun i j s s' h => ?_, fun _ s => ?_⟩
    · simp only [hτ₀]
      have e : sliceMap (s + 1, t) = sliceMap (s, t) + EuclideanSpace.single 0 1 := by
        rw [sliceMap_apply, sliceMap_apply]
        ext j
        fin_cases j <;> simp
      rw [e, hΨper]
    · -- the differential along the centre line
      set q₀ : EuclideanSpace ℝ (Fin 3) := sliceMap (s, 0) with hq₀
      have hq₀' : q₀ = !₂[s, 0, 0] := sliceMap_apply _
      have hq₀'' : CoreTube.planeMap (s, 0) = q₀ := by
        rw [hq₀', CoreTube.planeMap_apply]
      set A := mfderiv (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) Ψ q₀ with hA
      have hAinj : Injective A := by
        rw [hA, hq₀']
        exact injective_mfderiv_of_preservesAt (hΨo s)
      have hΨd : MDifferentiableAt (𝓡 3) (I.prod 𝓘(ℝ, ℝ)) Ψ q₀ :=
        hΨ.mdifferentiableAt (by simp)
      have h1 : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) I τ₀ (s, 0) v = (A (sliceMap v)).1 := by
        have hc1 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 3) (I'' := I.prod 𝓘(ℝ, ℝ))
          ((s, 0) : ℝ × ℝ) (g := Ψ) (f := sliceMap) hΨd
          sliceMap.differentiableAt.mdifferentiableAt
        have hc2 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I.prod 𝓘(ℝ, ℝ)) (I'' := I)
          ((s, 0) : ℝ × ℝ) (g := Prod.fst) (f := Ψ ∘ sliceMap) mdifferentiableAt_fst
          ((hΨ.comp sliceMap.contMDiff).mdifferentiableAt (by simp))
        intro v
        rw [show τ₀ = Prod.fst ∘ (Ψ ∘ sliceMap) from rfl, hc2, hc1, mfderiv_fst,
          mfderiv_eq_fderiv, sliceMap.fderiv]
        rfl
      have h2 : ∀ v : ℝ × ℝ, A (CoreTube.planeMap v) =
          (mfderiv 𝓘(ℝ, ℝ) I γ s v.1, v.2) := by
        have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 3) (I'' := I.prod 𝓘(ℝ, ℝ))
          ((s, 0) : ℝ × ℝ) (g := Ψ) (f := CoreTube.planeMap) (by rw [hq₀'']; exact hΨd)
          CoreTube.planeMap.differentiableAt.mdifferentiableAt
        have e : Ψ ∘ CoreTube.planeMap = b := funext fun p => by
          simp only [comp]
          rw [hΨb _ (by simp [CoreTube.planeMap_apply])]
          simp [CoreTube.planeMap_apply]
        have hv := mfderiv_verticalBand (I := I) (γ := γ) (h := fun _ => 0) 1
          (p := ((s, 0) : ℝ × ℝ)) (hγ.contMDiff.mdifferentiableAt (by simp))
          (differentiableAt_const _)
        rw [e, hq₀'', mfderiv_eq_fderiv, CoreTube.planeMap.fderiv] at hc
        intro v
        have h3 : A (CoreTube.planeMap v) =
            mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b (s, 0) v := by
          rw [hc]
          rfl
        rw [h3, hb, hv]
        simp only [deriv_const, zero_smul, zero_add, one_smul]
        rfl
      refine (injective_iff_map_eq_zero _).2 fun (v : ℝ × ℝ) hv => ?_
      rw [h1] at hv
      have h3 : A (sliceMap v) = A (CoreTube.planeMap (0, (A (sliceMap v)).2)) := by
        rw [h2]
        refine Prod.ext ?_ rfl
        exact hv.trans (ContinuousLinearMap.map_zero (mfderiv 𝓘(ℝ, ℝ) I γ s)).symm
      have h4 := hAinj h3
      rw [sliceMap_apply, CoreTube.planeMap_apply] at h4
      have h5 : v.1 = 0 := by
        simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h4
      have h6 : v.2 = 0 := by
        simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h4
      exact Prod.ext h5 h6
    · change τ₀ (s, 0) = τ₀ (s', 0) at h
      rw [hcore, hcore] at h
      exact ⟨Subsingleton.elim i j, hγ.eq_add_int s s' h⟩
    · change I.IsInteriorPoint (τ₀ (s, 0))
      rw [hcore]
      exact hγ.isInteriorPoint s
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isBandFamily_thinBand
    (Φ := fun _ (_ : Fin 1) => τ₀)
    (fun _ => hsm.comp (contMDiff_iff_contDiff.2 contDiff_snd)) (fun _ _ => hgerm)
  have h1 := hthin 0 (by simp) ε hε le_rfl
  refine ⟨thinBand ε (fun _ : Fin 1 => τ₀) 0, ?_, fun t => ?_⟩
  · have e : (fun _ : Fin 1 => thinBand ε (fun _ : Fin 1 => τ₀) 0) =
        thinBand ε fun _ : Fin 1 => τ₀ := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [e]
    exact h1
  · rw [thinBand_apply, mul_zero, hcore]

end Skein.KCF
