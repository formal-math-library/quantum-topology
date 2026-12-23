/-
Increasing diffeomorphisms of the boundary line extend to the half-plane.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.HalfPlaneCollar
import Canon.Lemmas.Surface.PlaneMaps
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Extending a diffeomorphism of the boundary line

An increasing diffeomorphism of the boundary line of the half-plane is joined to the identity by
convex combinations.  Over the first coordinate they form a diffeomorphism of the half-plane that is
the identity away from the line.

## Main result

* `Surface.HalfPlanes.exists_lineExtension`
-/

open Set Function
open scoped Manifold ContDiff

namespace Surface.HalfPlanes

/-- **Extending a diffeomorphism of the boundary line.** -/
theorem exists_lineExtension {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ t, 0 < deriv τ t)
    (hs : Surjective τ) :
    ∃ G : EuclideanHalfSpace 2 → EuclideanHalfSpace 2, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ G ∧
      Bijective G ∧ (∀ p, (G p).1 0 = p.1 0) ∧ (∀ p, p.1 0 = 0 → (G p).1 1 = τ (p.1 1)) ∧
      ∀ p, 1 ≤ p.1 0 → G p = p := by
  have hmono := strictMono_of_deriv_pos hτ'
  let l := Real.smoothTransition
  have hl0 : ∀ v, 0 ≤ l v := Real.smoothTransition.nonneg
  have hl1 : ∀ v, l v ≤ 1 := Real.smoothTransition.le_one
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => (1 - l (z 0)) * τ (z 1) + l (z 0) * z 1
  let P : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_const.sub (hl.comp (P 0).contDiff)).mul (hτ.comp (P 1).contDiff)).add
      ((hl.comp (P 0).contDiff).mul (P 1).contDiff)
  let Γ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z => !₂[z 0, g z]
  have hΓ : ContDiff ℝ ∞ Γ := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact (P 0).contDiff
    · exact hg
  -- the differentials
  have hΓ' : ∀ z, Bijective (fderiv ℝ Γ z) := fun z => by
    have hD : HasFDerivAt Γ (fderiv ℝ Γ z) z := (hΓ.differentiable (by simp) z).hasFDerivAt
    have hlz : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => l (z 0)) (deriv l (z 0) • P 0) z :=
      HasDerivAt.comp_hasFDerivAt (h₂ := l) (f := P 0) z
        (hl.differentiable (by simp) (z 0)).hasDerivAt (P 0).hasFDerivAt
    have hτz : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => τ (z 1)) (deriv τ (z 1) • P 1) z :=
      HasDerivAt.comp_hasFDerivAt (h₂ := τ) (f := P 1) z
        (hτ.differentiable (by simp) (z 1)).hasDerivAt (P 1).hasFDerivAt
    have h0 := ((P 0).hasFDerivAt.comp z hD).unique (P 0).hasFDerivAt
    have h1 := ((P 1).hasFDerivAt.comp z hD).unique
      (((hlz.const_sub 1).mul hτz).add (hlz.mul (P 1).hasFDerivAt))
    have hinj : Injective (fderiv ℝ Γ z) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h2 : v 0 = 0 := (DFunLike.congr_fun h0 v).symm.trans (congrArg (P 0) hv)
      have h3 := (DFunLike.congr_fun h1 v).symm.trans (congrArg (P 1) hv)
      have h4 : ((1 - l (z 0)) * deriv τ (z 1) + l (z 0)) * v 1 = 0 := by
        simpa [P, h2, add_mul, mul_assoc] using h3
      have h5 : (1 - l (z 0)) * deriv τ (z 1) + l (z 0) ≠ 0 := by
        rcases (hl0 (z 0)).eq_or_lt with h | h
        · simpa [← h] using (hτ' (z 1)).ne'
        · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hl1 _)) (hτ' _).le) h).ne'
      ext i
      fin_cases i
      · exact h2
      · exact (mul_eq_zero.1 h4).resolve_left h5
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ Γ z).toLinearMap)).1 hinj⟩
  let G : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun p => ⟨Γ p.1, p.2⟩
  have hGΓ : ∀ y ∈ range (𝓡∂ 2), (𝓡∂ 2) (G ((𝓡∂ 2).symm y)) = Γ y := by
    rintro _ ⟨x, rfl⟩
    rw [(𝓡∂ 2).left_inv]
    rfl
  have hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G :=
    Manifold.contMDiff_modelSpace_iff.2 (hΓ.contDiffOn.congr hGΓ)
  have hgm : ∀ v, StrictMono fun s => (1 - l v) * τ s + l v * s := fun v s t hst => by
    rcases (hl0 v).eq_or_lt with h | h
    · simpa [← h] using hmono hst
    · have h1 := mul_lt_mul_of_pos_left hst h
      have h2 := mul_le_mul_of_nonneg_left (hmono hst).le (sub_nonneg.2 (hl1 v))
      exact add_lt_add_of_le_of_lt h2 h1
  refine ⟨G, fun p => ?_, ⟨fun p q h => ?_, fun p => ?_⟩, fun p => rfl, fun p hp => ?_,
    fun p hp => ?_⟩
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hG ?_
      (.of_forall fun q hq => ?_)
    · rw [(Manifold.mfderiv_modelSpace_of_eqOn hG.continuous.continuousAt
        (hΓ.differentiable (by simp) _) hGΓ).2]
      exact hΓ' _
    · rw [Manifold.HalfPlaneCollar.mem_boundary_iff] at hq ⊢
      exact hq
  · have h0 : (G p).1 0 = (G q).1 0 := by rw [h]
    have h1 : (G p).1 1 = (G q).1 1 := by rw [h]
    change p.1 0 = q.1 0 at h0
    change (1 - l (p.1 0)) * τ (p.1 1) + l (p.1 0) * p.1 1 =
      (1 - l (q.1 0)) * τ (q.1 1) + l (q.1 0) * q.1 1 at h1
    rw [h0] at h1
    have h2 := (hgm (q.1 0)).injective h1
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact h0
    · exact h2
  · obtain ⟨r, hr⟩ := hs (p.1 1)
    have hc : ContinuousOn (fun s => (1 - l (p.1 0)) * τ s + l (p.1 0) * s) (uIcc r (p.1 1)) :=
      ((continuous_const.mul hτ.continuous).add (continuous_const.mul continuous_id)).continuousOn
    obtain ⟨s, -, hs'⟩ : p.1 1 ∈ (fun s => (1 - l (p.1 0)) * τ s + l (p.1 0) * s) ''
        uIcc r (p.1 1) := by
      refine intermediate_value_uIcc hc (mem_uIcc.2 ?_)
      have h1 := hl0 (p.1 0)
      have h2 := sub_nonneg.2 (hl1 (p.1 0))
      simp only [hr]
      rcases le_total r (p.1 1) with h | h
      · have h3 := mul_le_mul_of_nonneg_left h h1
        have h4 := mul_le_mul_of_nonneg_left (hr ▸ hmono.monotone h) h2
        exact Or.inl ⟨by linarith, by linarith⟩
      · have h3 := mul_le_mul_of_nonneg_left h h1
        have h4 := mul_le_mul_of_nonneg_left (hr ▸ hmono.monotone h) h2
        exact Or.inr ⟨by linarith, by linarith⟩
    refine ⟨⟨!₂[p.1 0, s], p.2⟩, Subtype.ext ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact hs'
  · change (1 - l (p.1 0)) * τ (p.1 1) + l (p.1 0) * p.1 1 = _
    rw [hp, show l 0 = 0 from Real.smoothTransition.zero]
    ring
  · refine Subtype.ext ?_
    ext i
    fin_cases i
    · rfl
    · change (1 - l (p.1 0)) * τ (p.1 1) + l (p.1 0) * p.1 1 = _
      rw [show l (p.1 0) = 1 from Real.smoothTransition.one_of_one_le hp]
      simp

end Surface.HalfPlanes
