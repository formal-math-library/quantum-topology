/-
Lemmas only: the index of a disc in a lens.
-/
import Canon.Lemmas.FloerAnalysis.CLS.LensIndex
import Canon.Lemmas.RefinedNotions.OpenBookClass.LensDisc

/-!
# The index of a disc in a lens

The band of the meridian is an immersed disc on the strip, so the disc of the symmetric product that
moves one point through the lens and keeps the others has index one.

## Main results

* `RefinedNotions.OpenBookClass.isImmersedDisc_band`: the band.
* `RefinedNotions.OpenBookClass.IsLensDisc.hasMaslovIndex`: the index.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.MovingPoint HeegaardFloer
open Manifold3
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d}

/-- The band of the meridian is an immersed disc. -/
theorem isImmersedDisc_band :
    IsImmersedDisc (fun z : ℂ => F.band F.μ (z.re, z.im)) {z | |z.im| < 1} := by
  set e : ℂ →L[ℝ] ℝ × ℝ := (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)
  have he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ e := e.contDiff.contMDiff
  refine ⟨isOpen_lt Complex.continuous_im.abs continuous_const,
    ((F.isBand F.μ).contMDiff.comp he).contMDiffOn, fun z hz => ?_⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.band F.μ) (e z) :=
    (F.isBand F.μ).contMDiff.mdifferentiable (by simp) _
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) e z e := e.hasMFDerivAt
  have h3 := (h1.hasMFDerivAt.comp z h2).mfderiv
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => F.band F.μ (z.re, z.im)) z
  have h4 : ∀ v : ℂ, L v = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.band F.μ) (z.re, z.im) (e v) :=
    fun v => DFunLike.congr_fun h3 v
  have h5 := F.band_pos F.μ (z.re, z.im) hz
  have h6 : L.det = signedArea (L 1) (L Complex.I) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, signedArea]
    ring
  refine lt_of_lt_of_eq ?_ h6.symm
  rw [h4, h4]
  simpa [e] using h5

variable [RiemannSurface S] [Nonempty S] {n k : ℕ} {w : ℂ → ℝ × ℝ} {σ : Fin d → Circle}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **The index of a lens disc is one.** -/
theorem IsLensDisc.hasMaslovIndex (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n)
    (hw : IsLensDisc F n (F.turnsAt (σ F.μ) k) w)
    (hu : ∀ z, u z = SymmetricProductSpace.mk
      (update (fun j => F.wound (bumpShift n) j (σ j)) F.μ (F.band F.μ (w z)))) :
    HasMaslovIndex SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.wound (bumpShift n))
      (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j))
      (SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.returnTuple n σ k j)) u 1 := by
  obtain ⟨e, he⟩ := hσ
  have hf := isShift_bumpShift n
  set v := F.turnsAt (σ F.μ) k with hv
  have hvn : v ∈ Ioo (0 : ℝ) n := F.turnsAt_mem_Ioo (he F.μ) hk
  have hn : 0 < n := by exact_mod_cast hvn.1.trans hvn.2
  obtain ⟨hf1, hf2⟩ := fallHeight_spec hvn
  obtain ⟨hr1, hr2⟩ := returnHeight_spec hvn
  have hW := F.isCurveFamily_wound hf
  set P : Fin d → S := fun j => F.wound (bumpShift n) j (σ j) with hP
  set ψ : ℂ → S := fun z => F.band F.μ (z.re, z.im)
  set h : ℂ → ℂ := fun z => ⟨(w z).1, (w z).2⟩
  have him : ∀ z ∈ closedBall (0 : ℂ) 1, |(w z).2| < 1 := fun z hz => by
    have hm := (hw.mem hvn hz).1
    exact abs_lt.2 ⟨by linarith [hm.1, hf1.1], by linarith [hm.2, hr1.2]⟩
  -- the tuples, in the order of the lower circles
  have hup : ∀ q, SymmetricProductSpace.mk (update (P ∘ e.symm) (e F.μ) q) =
      SymmetricProductSpace.mk (update P F.μ q) := fun q =>
    ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨e.symm, by
      rw [update_comp_equiv, Equiv.symm_symm]⟩).symm
  have hM : IsMovingPoint ψ {z | |z.im| < 1} h (P ∘ e.symm) (e F.μ) u := by
    refine ⟨isImmersedDisc_band, ?_, fun z hz => him z hz, fun z hz => ?_, fun z hz => ?_⟩
    · have h1 : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous
      exact h1.comp_continuousOn hw.continuousOn
    · rw [hup, diskExtension, dif_pos hz, hu ⟨z, hz⟩]
    · have h1 : update (P ∘ e.symm) (e F.μ) (ψ (h z)) = update P F.μ (ψ (h z)) ∘ e.symm := by
        rw [update_comp_equiv, Equiv.symm_symm]
      have hne : ∀ j, j ≠ F.μ → P j ≠ ψ (h z) := fun j hj hp => by
        obtain ⟨s, hs⟩ := Circle.exp_surjective (σ j)
        change F.wound (bumpShift n) j (σ j) = _ at hp
        rw [← hs, F.wound_exp _ hj] at hp
        exact hj (F.band_disjoint _ _ _ _ ((translateHeight_spec.2.2 s).trans_lt (by norm_num))
          (him z hz) hp)
      rw [h1]
      refine Injective.comp (fun i j hij => ?_) e.symm.injective
      rcases eq_or_ne i F.μ with hi | hi <;> rcases eq_or_ne j F.μ with hj | hj
      · rw [hi, hj]
      · exact absurd (by simpa [hi, hj] using hij.symm) (hne j hj)
      · exact absurd (by simpa [hi, hj] using hij) (hne i hi)
      · by_contra hc
        exact disjoint_left.1 (hW.disjoint hc) ⟨σ i, rfl⟩
          ⟨σ j, by simpa [hi, hj] using hij.symm⟩
  have hc : F.s₀ - 2 * π * v ∈ F.level F.μ (e F.μ) := by
    have := (F.level_add_mul (-k)).2 (F.core_self_mem_iff.1 (he F.μ))
    rw [hv, F.sub_turnsAt]
    push_cast at this
    simpa [sub_eq_add_neg] using this
  have hd : ∀ t, deriv (fun t => F.s₀ + bumpShift n t) t = -(2 * π * deriv (bumpTurns n) t) :=
    fun t => by rw [deriv_const_add, deriv_bumpShift]
  have hend : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → |(w z).2| < 1 → bumpTurns n (w z).2 = v →
      update P F.μ (ψ (h z)) =
        fun j => F.wound (bumpShift n) j (update σ F.μ (Circle.exp (w z).2) j) :=
    fun z hz hz' ht h0 => by
      funext j
      rcases eq_or_ne j F.μ with rfl | hj
      · rw [update_self, update_self, F.wound_self_exp _ ht, bumpShift, h0, ← sub_eq_add_neg]
        exact congrArg (F.band F.μ) (Prod.ext (hw.right z hz hz') rfl)
      · rw [update_of_ne hj, update_of_ne hj]
  have hμ := hasMaslovIndex_lens F.isCurveFamily_lower hW hM e
    (fun i hi => ⟨(F.wound_mem_iff _ fun h => hi (by rw [← h, e.apply_symm_apply])).2
      (by simpa using he (e.symm i)), σ (e.symm i), rfl⟩)
    (contDiff_const.add (hf.contDiff.of_le (by simp)) : ContDiff ℝ 1 fun t => F.s₀ + bumpShift n t)
    (fun t ht => ((F.isRadial F.μ).mem_iff _ (_, t) ht).2 hc)
    (fun t ht => by
      rw [Equiv.symm_apply_apply]
      exact ⟨_, F.wound_self_exp _ ht⟩)
    (fun z hz => him z (sphere_subset_closedBall hz)) hw.right hw.left
    (by
      simp only [h, hw.bot, hd]
      exact neg_neg_of_pos (mul_pos Real.two_pi_pos (deriv_bumpTurns_pos hn hf1)))
    (by
      simp only [h, hw.top, hd]
      exact neg_pos.2 (mul_neg_of_pos_of_neg Real.two_pi_pos (deriv_bumpTurns_neg hn hr1)))
  have h1 := hend (-Complex.I) (by simp) (by simp) (him _ (by simp)) (hw.bot ▸ hf2)
  have h2 := hend Complex.I (by simp) (by simp) (him _ (by simp)) (hw.top ▸ hr2)
  rw [hup, hup, h1, h2, hw.bot, hw.top] at hμ
  exact hμ

end RefinedNotions.OpenBookClass

end
