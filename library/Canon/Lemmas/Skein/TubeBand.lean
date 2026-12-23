/-
The bands of a tube of a link in a 3-manifold form a framed link.
-/
import Canon.Knot.Tube
import Canon.Skein.FramedLink

/-!
# The framed link of a tube

A tube `T` of a link in a 3-manifold gives each component its band: the annulus made of the
points `T i (s, t)` with `t` real and `|t| ≤ 1`, whose core is the component and whose edge
`t = 1` is the parallel of the component in the tube.  The bands of any set of components are a
family of bands, so that their union is a framed link.

## Main results

* `Knot.Tube.isBandFamily`: the bands of the components `ι j`, for an injective `ι`, with the
  circle coordinate rescaled to period `1`, are a family of bands.
* `Knot.Tube.bandSet_rescale`: the rescaling does not change the set swept out.
* `Knot.Tube.band`: the framed link made of the bands of the components `ι j`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The bands of the components `ι j` of a tube, for an injective `ι`, with the circle coordinate
rescaled to period `1`, are a family of bands: each is smooth with injective differential, and two
points of the bands coincide only in the same band at the same height and with circle
coordinates that differ by an integer. -/
theorem isBandFamily (T : Tube L) {m : ℕ} {ι : Fin m → Fin n} (hι : Function.Injective ι) :
    Skein.IsBandFamily (𝓡 3)
      fun (j : Fin m) (q : ℝ × ℝ) => T (ι j) (2 * Real.pi * q.1, (q.2 : ℂ)) := by
  let φ : ℝ × ℝ →L[ℝ] ℝ × ℂ :=
    ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hφ : ∀ q : ℝ × ℝ, φ q = (2 * Real.pi * q.1, (q.2 : ℂ)) := fun q => by simp [φ]
  have hφinj : Function.Injective φ := by
    intro q q' h
    rw [hφ, hφ, Prod.mk.injEq] at h
    have h1 : q.1 = q'.1 := mul_left_cancel₀ (by positivity) h.1
    exact Prod.ext h1 (Complex.ofReal_injective h.2)
  have hφs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ φ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact φ.contDiff.contMDiff
  have hφd : ∀ q v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) φ q v = φ v := by
    intro q v
    have h : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) φ q = fderiv ℝ φ q := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact mfderiv_eq_fderiv
    rw [h, φ.fderiv]
    rfl
  have hb : ∀ j : Fin m,
      (fun q : ℝ × ℝ => T (ι j) (2 * Real.pi * q.1, (q.2 : ℂ))) = T (ι j) ∘ φ :=
    fun j => funext fun q => by rw [Function.comp_apply, hφ]
  refine ⟨fun j => ?_, fun j s t => ?_, fun j s t _ => ?_, fun i j s t s' t' _ _ h => ?_,
    fun j s t _ => BoundarylessManifold.isInteriorPoint⟩
  · beta_reduce
    rw [hb]
    exact (T.contMDiff (ι j)).comp hφs
  · change T (ι j) (2 * Real.pi * (s + 1), (t : ℂ)) = T (ι j) (2 * Real.pi * s, (t : ℂ))
    rw [mul_add, mul_one, T.periodic]
  · beta_reduce
    rw [hb]
    have hfd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T (ι j)) (φ (s, t)) :=
      ((T.contMDiff (ι j)).mdifferentiable (by simp)) _
    have hed : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) φ (s, t) :=
      (hφs.mdifferentiable (by simp)) _
    rw [mfderiv_comp (s, t) hfd hed]
    intro v₁ v₂ hv
    have h2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T (ι j)) (φ (s, t)) (φ v₁) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T (ι j)) (φ (s, t)) (φ v₂) := by
      rw [← hφd (s, t) v₁, ← hφd (s, t) v₂]
      exact hv
    exact hφinj (T.mfderiv_injective (ι j) _ h2)
  · obtain ⟨hij, hw, k, hk⟩ := T.injective h
    refine ⟨hι hij, Complex.ofReal_injective hw, -k, ?_⟩
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have h1 : 2 * Real.pi * (s - s') = 2 * Real.pi * k := by linarith
    have h2 : s - s' = k := mul_left_cancel₀ hpi h1
    push_cast
    linarith

/-- Rescaling the circle coordinate does not change the set swept out by the bands of a tube. -/
theorem bandSet_rescale (T : Tube L) {m : ℕ} (ι : Fin m → Fin n) :
    Skein.bandSet (fun (j : Fin m) (q : ℝ × ℝ) => T (ι j) (2 * Real.pi * q.1, (q.2 : ℂ))) =
      Skein.bandSet fun (j : Fin m) (q : ℝ × ℝ) => T (ι j) (q.1, (q.2 : ℂ)) := by
  ext x
  simp only [Skein.bandSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, s, t, ht, rfl⟩
    exact ⟨j, 2 * Real.pi * s, t, ht, rfl⟩
  · rintro ⟨j, s, t, ht, rfl⟩
    refine ⟨j, s / (2 * Real.pi), t, ht, ?_⟩
    rw [mul_div_cancel₀ _ (by positivity)]

/-- The framed link made of the bands of the components `ι j` of a tube: the union of the annuli
made of the points `T (ι j) (s, t)` with `t` real and `|t| ≤ 1`.  The core of each annulus is a
component of the link, and its edge `t = 1` is the parallel of the component in the tube. -/
def band (T : Tube L) {m : ℕ} (ι : Fin m ↪ Fin n) : Skein.FramedLink (𝓡 3) M :=
  { isManifold := L.isManifold
    t2Space := L.t2Space
    carrier := Skein.bandSet fun (j : Fin m) (q : ℝ × ℝ) => T (ι j) (q.1, (q.2 : ℂ))
    exists_bands := ⟨m, _, T.isBandFamily ι.injective, (T.bandSet_rescale ι).symm⟩ }

end Knot.Tube
