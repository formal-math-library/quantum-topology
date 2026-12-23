/-
Charts of holomorphic curves that do not move.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartChange
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnique

/-!
# Charts at other times

If a field does not move, then a holomorphic curve for it can be moved in the time. If this moves a
curve into itself, then the coefficients of the linearised equation do not change.

## Main results

* `SeibergWitten.VortexSurface.IsSurfaceChart.add_time`: a chart at another time.
* `SeibergWitten.VortexSurface.IsSurfaceChart.eq_of_add`: **the equation along a curve that does not
  move.**
-/

open Manifold Set Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative of a map to the product, moved in the time. -/
private theorem mfderiv_add_time {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : W → ℝ × Y} {x : W} (hf : MDifferentiableAt 𝓘(ℝ, W) (𝓘(ℝ, ℝ).prod (𝓡 3)) f x) (r : ℝ)
    (a : W) :
    (mfderiv 𝓘(ℝ, W) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x => ((f x).1 + r, (f x).2)) x a :
      ℝ × EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, W) (𝓘(ℝ, ℝ).prod (𝓡 3)) f x a := by
  have h1 := (((hasFDerivAt_id (f x).1).add_const r).hasMFDerivAt.comp x
    ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (f x)).comp x hf.hasMFDerivAt)).prodMk
      ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (f x)).comp x hf.hasMFDerivAt)
  exact congrArg (· a) h1.mfderiv

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ} {K : ℝ}
  {U : Set ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}

/-- **A chart at another time**, for a field that does not move. -/
theorem IsSurfaceChart.add_time (h : IsSurfaceChart he (fun _ => v) K U F E A A' C) (r : ℝ) :
    IsSurfaceChart he (fun _ => v) K U (fun z => ((F z).1 + r, (F z).2)) E A A' C where
  isOpen := h.isOpen
  injOn z hz z' hz' hzz := by
    have h1 : (F z).1 + r = (F z').1 + r ∧ (F z).2 = (F z').2 := Prod.ext_iff.1 hzz
    exact h.injOn hz hz' (Prod.ext (add_right_cancel h1.1) h1.2)
  exists_isComplexChart z hz := by
    obtain ⟨N, G, J, hG, hzN, hN⟩ := h.exists_isComplexChart z hz
    have h1 (x : ℂ × ℂ) (hx : x ∈ N) (a : ℂ × ℂ) :=
      mfderiv_add_time (((hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hx)).mdifferentiableAt
        (by simp))) r a
    refine ⟨N, fun x => ((G x).1 + r, (G x).2), J, ⟨hG.isOpen, ?_, hG.contDiffOn, fun x hx a => ?_⟩,
      hzN, fun x hx => ?_⟩
    · have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
          fun p : ℝ × Y => (p.1 + r, p.2) :=
        ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
      exact h2.comp_contMDiffOn hG.contMDiffOn
    · exact (congrArg _ (h1 x hx a)).trans ((hG.leftMul_apply x hx a).trans (h1 x hx _).symm)
    · obtain ⟨h2, h3, h4, h5⟩ := hN x hx
      exact ⟨h2, congrArg (fun p : ℝ × Y => (p.1 + r, p.2)) h3, fun b => (h1 _ hx _).trans (h4 b),
        h5⟩
  norm_le z hz a b q hq := h.norm_le z hz a b q ((mfderiv_add_time
    ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)) r a).symm.trans
      hq)

/-- **The equation along a curve that does not move**: if the field, the points and the frame do not
move, then the equation does not, either. -/
theorem IsSurfaceChart.eq_of_add (h : IsSurfaceChart he (fun _ => v) K U F E A A' C) {z t : ℂ}
    {r : ℝ} (hz : z ∈ U) (hzt : z + t ∈ U)
    (hF : ∀ᶠ x in 𝓝 z, F (x + t) = ((F x).1 + r, (F x).2) ∧ E (x + t) = E x)
    (ha : ∃ a : ℂ, leftMul he v (F z).2 (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z a) :
    A (z + t) = A z ∧ A' (z + t) = A' z ∧ C (z + t) = C z := by
  have hK : 0 ≤ K := by
    obtain ⟨q, hq⟩ := surjective_tangentVector (he := he) (p := F z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ))
    have h1 := (h.norm_le z hz 1 0 q hq.symm).1
    by_contra! hK
    have h2 := mul_nonpos_of_nonpos_of_nonneg hK.le (norm_nonneg (q + E z 0))
    have h3 : (0 : ℝ) < ‖((1 : ℂ), (0 : ℂ))‖ := by simp
    linarith
  have h1 := (h.affine (τ := 1) (l := 1) (k := 1) (one_pow 2) one_pos t one_ne_zero hK (by simp)
    (by simp)).add_time (-r)
  have hw (x : ℂ) : t + (1 : ℝ) * reSign 1 x = x + t := by
    rw [reSign_apply]
    apply Complex.ext <;> simp [add_comm]
  simp only [hw] at h1
  obtain ⟨h2, h3, h4⟩ := h.eq_of_eventuallyEq h1 hz (by simpa [hw] using hzt)
    (hF.mono fun x hx => by simp [hx.1]) (hF.mono fun x hx => by ext1 b; simp [hx.2]) ha
  refine ⟨?_, ?_, ?_⟩ <;> ext1 b
  · simpa using congrArg (· b) h2
  · simpa using congrArg (· b) h3
  · simpa using congrArg (· b) h4

end SeibergWitten.VortexSurface
