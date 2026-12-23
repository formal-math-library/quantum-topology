/-
The one-form of a manifold with a Heegaard plug, outside the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Outside
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedField

/-!
# The one-form outside the plug

The one-form of a realisation does not depend on the handles. On the whole image of the sphere
without the middle of the box it is that of the ellipsoid.

## Main results

* `SeibergWitten.HeegaardPlug.Realisation.form_eq`: all realisations have the same one-form.
* `SeibergWitten.HeegaardPlug.Realisation.pullback_outer`: it comes from the ellipsoid.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s u : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β} {thin thin' : Set (S × ℝ)}

/-- The one-form does not depend on the handles. -/
theorem Realisation.form_eq (R : Realisation E P u thin) (R' : Realisation E P u thin') :
    R.form = R'.form := by
  funext x
  refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
  have h1 : (![v] : Fin 1 → TangentSpace (𝓡 3) x) = fun _ => v := by
    funext i
    fin_cases i
    rfl
  rw [h1]
  by_cases hx : x ∈ core β P.outer
  · exact (R.form_core x hx v).trans (R'.form_core x hx v).symm
  · rw [core, notMem_compl_iff] at hx
    obtain ⟨x', hx', rfl⟩ := hx
    have h2 : x' ∈ P.outer.source := by
      rw [P.outer_source]
      exact fun h => hx' (image_mono (prod_mono (closedBall_subset_closedBall (by norm_num))
        (Icc_subset_Icc (by norm_num) (by norm_num))) h)
    obtain ⟨w, rfl⟩ := P.isSmoothChart_outer.mdifferentiable.mfderiv_surjective h2 v
    exact (R.form_outer x' hx' w).trans (R'.form_outer x' hx' w).symm

omit [IsManifold (𝓡 3) ∞ X] in
/-- The time near the border of the plug. -/
theorem Plug.mfderiv_time_outer (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β)
    (hβs : cylinder 1 0 3 ⊆ β.source) (P : Plug o ι a b c μ β) {p : ℂ × ℝ}
    (hp : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) (v : ℂ × ℝ) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time (P.outer (β p))
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) p v)) = v.2 := by
  have h1 : β p ∈ P.outer.source := by
    rw [P.outer_source]
    rintro ⟨q, hq, h⟩
    have hsub : cylinder (1 / 2) (1 / 2) (5 / 2) ⊆ cylinder 1 0 3 :=
      prod_mono (closedBall_subset_closedBall (by norm_num))
        (Icc_subset_Icc (by norm_num) (by norm_num))
    exact hp.2 (β.injOn (hβs (hsub hq)) (hβs hp.1) h ▸ hq)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) p :=
    (P.isSmoothChart_outer.mdifferentiable.mdifferentiableAt h1).comp p
      (hβ.mdifferentiable.mdifferentiableAt (hβs hp.1))
  have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.time ((P.outer ∘ β) p) :=
    P.contMDiff_time.mdifferentiableAt (by simp)
  have h4 : DifferentiableAt ℝ (P.time ∘ P.outer ∘ β) p :=
    mdifferentiableAt_iff_differentiableAt.1 (h3.comp p h2)
  have h5 : UniqueDiffWithinAt ℝ (cylinder 1 0 3) p := by
    refine uniqueDiffWithinAt_convex ((convex_closedBall _ _).prod (convex_Icc _ _))
      ⟨(0, 1), mem_interior.2 ⟨ball 0 1 ×ˢ Ioo 0 3, prod_mono ball_subset_closedBall
        Ioo_subset_Icc_self, isOpen_ball.prod isOpen_Ioo, by simp, by norm_num⟩⟩
      (subset_closure hp.1)
  have h6 : IsClosed (cylinder (1 / 2) (1 / 2) (5 / 2)) := isClosed_closedBall.prod isClosed_Icc
  have h7 : HasFDerivWithinAt (P.time ∘ P.outer ∘ β) (ContinuousLinearMap.snd ℝ ℂ ℝ)
      (cylinder 1 0 3) p := by
    refine hasFDerivWithinAt_snd.congr_of_eventuallyEq ?_ (P.time_outer p hp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h6.isOpen_compl.mem_nhds hp.2)]
      with q hq hq' using P.time_outer q ⟨hq, hq'⟩
  have h8 : fderiv ℝ (P.time ∘ P.outer ∘ β) p v = v.2 := by
    rw [h5.eq h4.hasFDerivAt.hasFDerivWithinAt h7]
    rfl
  rw [← mfderiv_eq_fderiv, mfderiv_comp p h3 h2] at h8
  exact h8

/-- On the image of the sphere the one-form is that of the ellipsoid. -/
theorem Realisation.pullback_outer (R : Realisation E P (s ^ 2 / (4 * π)) thin) (hs : 0 < s)
    (hs1 : s < 1 / 8) (hβ : E.IsBox s β) {x : X} (hx : x ∈ P.outer.source) :
    pullback (𝓡 3) (𝓡 3) P.outer R.form x = E.form x := by
  have hβs := hβ.cylinder_subset hs hs1
  refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
  have h0 : pullback (𝓡 3) (𝓡 3) P.outer R.form x ![v] =
      R.form (P.outer x) fun _ => mfderiv (𝓡 3) (𝓡 3) P.outer x v := by
    rw [pullback_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  have h0' : E.form x ![v] = E.form x fun _ => v := by
    congr 1
    funext i
    fin_cases i
    rfl
  rw [h0, h0']
  by_cases hxb : x ∈ β '' cylinder 1 0 3
  · obtain ⟨p, hp, rfl⟩ := hxb
    have hp' : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2) :=
      ⟨hp, fun h => by
        rw [P.outer_source] at hx
        exact hx ⟨p, h, rfl⟩⟩
    have hps := hβs hp
    obtain ⟨w, rfl⟩ := hβ.isSmoothChart.mdifferentiable.mfderiv_surjective hps v
    have h1 := mfderiv_comp p (P.isSmoothChart_outer.mdifferentiable.mdifferentiableAt hx)
      (hβ.isSmoothChart.mdifferentiable.mdifferentiableAt hps)
    have hc : P.outer (β p) ∈ core β P.outer := by
      rintro ⟨y, hy, hyp⟩
      have hys : y ∈ P.outer.source := by
        rw [P.outer_source]
        exact fun h => hy (image_mono (prod_mono (closedBall_subset_closedBall (by norm_num))
          (Icc_subset_Icc (by norm_num) (by norm_num))) h)
      exact hy (P.outer.injOn hys hx hyp ▸ mem_image_of_mem β hp)
    have h2 := (R.form_core _ hc (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) p w)).trans
      (congrArg₂ (· + ·) (P.mfderiv_time_outer hβ.isSmoothChart hβs hp' w)
        (congrArg (s ^ 2 / (4 * π) * ·) (P.form_outer p hp' w)))
    rw [h1] at h2
    refine h2.trans ?_
    have h3 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β p w =
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) E.line (1 / 2 + s * p.1, p.2)
          ((s * w.1, w.2) : ℂ × ℝ) := by
      let A (p : ℂ × ℝ) : ℂ × ℝ := (1 / 2 + s * p.1, p.2)
      have hA : HasFDerivAt A (((ContinuousLinearMap.mul ℝ ℂ (s : ℂ)) ∘L .fst ℝ ℂ ℝ).prod
          (.snd ℝ ℂ ℝ)) p :=
        ((((ContinuousLinearMap.mul ℝ ℂ (s : ℂ)) ∘L .fst ℝ ℂ ℝ).hasFDerivAt).const_add _).prodMk
          hasFDerivAt_snd
      have hE : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) E.line (A p) := by
        have h := E.contMDiff_line.mdifferentiableAt (by simp) (x := A p)
        rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      have hβA : β =ᶠ[𝓝 p] E.line ∘ A :=
        Filter.eventually_of_mem (β.open_source.mem_nhds hps) hβ.apply
      rw [hβA.mfderiv_eq, mfderiv_comp p hE hA.differentiableAt.mdifferentiableAt,
        mfderiv_eq_fderiv, hA.fderiv, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      rfl
    have h4 : β p = E.line (1 / 2 + s * p.1, p.2) := hβ.apply p hps
    rw [h3]
    have h5 := E.form_line (s * p.1) ?_ p.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      (s * w.1, w.2)
    · rw [← h4] at h5
      refine Eq.trans ?_ h5.symm
      change w.2 + s ^ 2 / (4 * π) * ((conj p.1 * w.1).im / 2) =
        w.2 + (conj (s * p.1) * (s * w.1)).im / (8 * π)
      have h6 : conj (s * p.1) * (s * w.1) = ((s ^ 2 : ℝ) : ℂ) * (conj p.1 * w.1) := by
        rw [map_mul, conj_ofReal]
        push_cast
        ring
      rw [h6, im_ofReal_mul]
      ring
    · have h6 := mem_closedBall_zero_iff.1 hp.1
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le]
      nlinarith
  · exact R.form_outer x hxb v

end SeibergWitten.HeegaardPlug
