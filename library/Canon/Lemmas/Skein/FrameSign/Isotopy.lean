/-
The frame sign of a family of bands does not change along an isotopy of bands.
-/
import Canon.Lemmas.Skein.FrameSign.Band

/-!
# Invariance of the frame sign under isotopy of bands

Along a smooth one-parameter family of families of bands in a parallelized manifold, the loops of
frames of the bands move by a homotopy of loops, so the frame sign of each band, and the product
of the signs, is the same at the two ends.

## Main results

* `Skein.FrameSign.continuous_tangent_slice`: the derivative of the slices of a map of three real
  variables, in a fixed direction of the plane, is continuous as a map to the tangent bundle.
* `Skein.FrameSign.bandLoop_eq_of_family`: the sign of the loop of frames of a band does not
  change in a smooth family of bands.
* `Skein.FrameSign.linkSignOf_eq_of_family`: the frame sign of a family of bands does not change
  along an isotopy of bands.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {τ : TangentBundle J M → Fin 3 → ℝ}

omit [IsManifold J ∞ M] in
/-- The derivative of a slice of a map of three real variables in the last two variables is a
value of the derivative of the map. -/
theorem mfderiv_slice {Φ : ℝ × ℝ × ℝ → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ Φ)
    (p : ℝ × ℝ × ℝ) (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun q : ℝ × ℝ => Φ (p.1, q)) p.2 w =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J Φ p ((0 : ℝ), w) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) J Φ (p.1, p.2) :=
    (hΦ.mdifferentiable (by simp)) _
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => ((p.1, q) : ℝ × ℝ × ℝ))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) p.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
  have h3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun q : ℝ × ℝ => ((p.1, q) : ℝ × ℝ × ℝ)) p.2 :=
    h2.differentiableAt.mdifferentiableAt
  have h4 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := J) p.2
    (f := fun q : ℝ × ℝ => ((p.1, q) : ℝ × ℝ × ℝ)) (g := Φ) h1 h3
  have h5 : (fun q : ℝ × ℝ => Φ (p.1, q)) = Φ ∘ fun q : ℝ × ℝ => ((p.1, q) : ℝ × ℝ × ℝ) := rfl
  rw [h5, h4, mfderiv_eq_fderiv, h2.fderiv]
  rfl

/-- For a smooth map `φ` of a normed space into a manifold, the tangent vector `dφ_x v` depends
continuously on the point `x` and the vector `v`, as a point of the tangent bundle. -/
theorem continuous_tangent {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {φ : E' → M}
    (hφ : ContMDiff 𝓘(ℝ, E') J ∞ φ) :
    Continuous fun p : E' × E' =>
      (⟨φ p.1, mfderiv 𝓘(ℝ, E') J φ p.1 p.2⟩ : TangentBundle J M) := by
  have h1 : Continuous (tangentMap 𝓘(ℝ, E') J φ) := hφ.continuous_tangentMap (by simp)
  have h2 : Continuous fun p : E' × E' => (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, E') E') :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E')).symm.continuous
  exact h1.comp h2

/-- For a smooth map `Φ` of three real variables into a manifold, the tangent vector
`∂ Φ (u, ·) / ∂ w` at `(s, t)`, the derivative of the slice at `u` in a fixed direction `w` of the
plane, depends continuously on `(u, s, t)` as a point of the tangent bundle. -/
theorem continuous_tangent_slice {Φ : ℝ × ℝ × ℝ → M} (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ Φ)
    (w : ℝ × ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ =>
      (⟨Φ p, mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun q : ℝ × ℝ => Φ (p.1, q)) p.2 w⟩ : TangentBundle J M) := by
  have h3 : Continuous fun p : ℝ × ℝ × ℝ =>
      (⟨Φ p, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J Φ p ((0 : ℝ), w)⟩ : TangentBundle J M) :=
    (continuous_tangent hΦ).comp (continuous_id.prodMk continuous_const)
  have h4 : (fun p : ℝ × ℝ × ℝ =>
      (⟨Φ p, mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun q : ℝ × ℝ => Φ (p.1, q)) p.2 w⟩ : TangentBundle J M)) =
        fun p => ⟨Φ p, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J Φ p ((0 : ℝ), w)⟩ := by
    funext p
    congr 1
    exact mfderiv_slice hΦ p w
  rw [h4]
  exact h3

/-- **The sign of the loop of frames of a band in a family.**  Let `Φ (u, s, t)` be smooth, and
for every `u` in `[0, 1]` let the slice `Φ (u, ·)` have period `1` in `s` and injective
differentials along the core `t = 0`.  Then the loops of frames of the slices at `u = 0` and at
`u = 1` have the same sign. -/
theorem bandLoop_eq_of_family (hτ : IsParallelization J τ) {Φ : ℝ × ℝ × ℝ → M}
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ Φ)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, Φ (u, s + 1, t) = Φ (u, s, t))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun q : ℝ × ℝ => Φ (u, q)) (s, 0))) :
    bandLoop J τ (fun q : ℝ × ℝ => Φ (0, q)) = bandLoop J τ (fun q : ℝ × ℝ => Φ (1, q)) := by
  have hslice : ∀ u : ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ fun q : ℝ × ℝ => Φ (u, q) := fun u =>
    hΦ.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hG : ContinuousOn
      (fun p : ℝ × ℝ => bandFrame J τ (fun q : ℝ × ℝ => Φ (p.2, q)) (p.1, 0))
      (uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1) := by
    have hc : Continuous fun p : ℝ × ℝ => ((p.2, p.1, (0 : ℝ)) : ℝ × ℝ × ℝ) := by fun_prop
    have h1 : Continuous fun p : ℝ × ℝ => τ ⟨Φ (p.2, p.1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun q : ℝ × ℝ => Φ (p.2, q)) (p.1, 0) (1, 0)⟩ :=
      hτ.continuous.comp ((continuous_tangent_slice hΦ (1, 0)).comp hc)
    have h2 : Continuous fun p : ℝ × ℝ => τ ⟨Φ (p.2, p.1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun q : ℝ × ℝ => Φ (p.2, q)) (p.1, 0) (0, 1)⟩ :=
      hτ.continuous.comp ((continuous_tangent_slice hΦ (0, 1)).comp hc)
    refine continuousOn_flagFrame_comp h1.continuousOn h2.continuousOn fun p hp => ?_
    have hu : p.2 ∈ Icc (0 : ℝ) 1 := by
      have := hp.2
      rwa [uIcc_of_le zero_le_one] at this
    exact hτ.cross_mfderiv_ne_zero (hinj p.2 hu p.1)
  have hab : ∀ u ∈ uIcc (0 : ℝ) 1,
      bandFrame J τ (fun q : ℝ × ℝ => Φ (u, q)) (0, 0) =
        bandFrame J τ (fun q : ℝ × ℝ => Φ (u, q)) (1, 0) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have h := bandFrame_add_one (τ := τ) (hslice u) (hper u hu) 0 0
    rw [zero_add] at h
    exact h.symm
  unfold bandLoop
  exact FundamentalGroup.segValue_eq_of_homotopy_loop (φ := spin) (η := spider)
    (G := fun p : ℝ × ℝ => bandFrame J τ (fun q : ℝ × ℝ => Φ (p.2, q)) (p.1, 0)) hG hab

/-- **The frame sign along an isotopy of bands.**  Let `F u`, for `u` in `[0, 1]`, be families of
bands in a parallelized manifold depending smoothly on `u`.  Then the families `F 0` and `F 1`
have the same frame sign. -/
theorem linkSignOf_eq_of_family (hτ : IsParallelization J τ) {n : ℕ}
    {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily J (F u)) :
    linkSignOf J τ (F 0) = linkSignOf J τ (F 1) := by
  unfold linkSignOf bandSign
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [bandLoop_eq_of_family hτ (hF i) (fun u hu s t => (hb u hu).2.1 i s t)
    fun u hu s => (hb u hu).2.2.1 i s 0 (by simp)]

end Skein.FrameSign
