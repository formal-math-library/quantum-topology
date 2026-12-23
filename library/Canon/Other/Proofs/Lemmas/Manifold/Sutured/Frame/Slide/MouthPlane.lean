import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SheetDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Plane coordinates about a mouth

A mouth, the part of a regular level where a second function independent of it at its zeros is
non-negative, is homeomorphic to the closed disc. It then lies in a smooth plane in the level as
the unit disc, with the zeros of the second function on the unit circle. A third function
independent of both at a point of the circle is there regular along the circle.

## Main results

* `Canon.Sutured.exists_mouthPlane`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A vector killed by an onto map of space to three numbers is zero. -/
private theorem eq_zero_of_surjective {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ}
    (hL : Surjective L) {w : EuclideanSpace ℝ (Fin 3)} (hw : L w = 0) : w = 0 :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (by simp [Module.finrank_prod])).2 hL (hw.trans (map_zero L).symm)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SecondCountableTopology N]

/-- **The plane of a mouth.** -/
theorem exists_mouthPlane {h k : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hdh : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hhk : ∀ x, h x = 0 → k x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, k y)) x))
    (m : {x | h x = 0 ∧ 0 ≤ k x} ≃ₜ closedBall (0 : ℂ) 1) :
    ∃ j : ℂ → N, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j ∧ Injective j ∧ (∀ z, h (j z) = 0) ∧
      (∀ z, ∃ L : N → ℂ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ L (j z) ∧ ∀ᶠ v in 𝓝 z, L (j v) = v) ∧
      (∀ z, (0 ≤ k (j z) ↔ ‖z‖ ≤ 1) ∧ (k (j z) = 0 ↔ ‖z‖ = 1)) ∧
      (∀ x, h x = 0 → 0 ≤ k x → ∃ z, j z = x) ∧
      ∀ q : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q → ∀ u : ℂ, ‖u‖ = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (h y, k y, q y)) (j u)) →
        fderiv ℝ (q ∘ j) u (u * Complex.I) ≠ 0 := by
  classical
  let g : ℂ → N := fun z => m.symm (if hz : z ∈ closedBall (0 : ℂ) 1 then ⟨z, hz⟩ else
    ⟨0, mem_closedBall_self zero_le_one⟩)
  have hg0 : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), g z = m.symm ⟨z, hz⟩ := fun z hz => by
    simp only [g, dif_pos hz]
  have hg : IsDiscMap g := by
    refine ⟨continuousOn_iff_continuous_domRestrict.2 ?_, fun z hz w hw hzw => ?_⟩
    · exact (continuous_subtype_val.comp m.symm.continuous).congr fun z => (hg0 z z.2).symm
    · rw [hg0 z hz, hg0 w hw] at hzw
      exact congrArg Subtype.val (m.symm.injective (Subtype.ext hzw))
  obtain ⟨k₀, d, hk₀, hk₀i, hk₀O, hleft, hd, hdk⟩ := Chartwise.exists_plane_of_levelDisc
    isOpen_univ hh (fun x _ => hdh x) hg fun z hz => by
      rw [hg0 z hz]
      exact ⟨mem_univ _, (m.symm ⟨z, hz⟩).2.1⟩
  set q₀ : ℂ → ℝ := k ∘ k₀
  have hq₀ : ContDiff ℝ ∞ q₀ := contMDiff_iff_contDiff.1 (hk.comp hk₀)
  have hnn : ∀ w, 0 ≤ q₀ w ↔ w ∈ d '' closedBall 0 1 := fun w => by
    refine ⟨fun hw => ?_, ?_⟩
    · set u := m ⟨k₀ w, (hk₀O w).2, hw⟩
      exact ⟨u, u.2, hk₀i (by rw [hdk _ u.2, hg0 _ u.2]; simp [u])⟩
    · rintro ⟨z, hz, rfl⟩
      show 0 ≤ k (k₀ (d z))
      rw [hdk z hz, hg0 z hz]
      exact (m.symm ⟨z, hz⟩).2.2
  have hreg : ∀ w, q₀ w = 0 → fderiv ℝ q₀ w ≠ 0 := fun w hw => by
    obtain ⟨L, hL, hLk⟩ := hleft w
    exact Chartwise.fderiv_comp_plane_ne_zero hk₀ hk₀O hh hk hL hLk (hhk _ (hk₀O w).2 hw)
  have hin : ∀ z ∈ ball (0 : ℂ) 1, q₀ (d z) ≠ 0 := fun z hz h0 => by
    refine hreg _ h0 (IsLocalMin.fderiv_eq_zero ?_)
    filter_upwards [(hd.isOpen_image_ball hasPlaneCharts_plane).mem_nhds (mem_image_of_mem d hz)]
      with v hv
    exact h0.trans_le ((hnn v).2 (image_mono ball_subset_closedBall hv))
  have hrim : ∀ z ∈ sphere (0 : ℂ) 1, q₀ (d z) = 0 := fun z hz => by
    by_contra hne
    have hpos : 0 < q₀ (d z) :=
      ((hnn _).2 (mem_image_of_mem d (sphere_subset_closedBall hz))).lt_of_ne' hne
    obtain ⟨v, hv, hvz⟩ := hd.interior_image_subset hasPlaneCharts_plane
      (interior_maximal (fun w (hw : 0 < q₀ w) => (hnn w).1 hw.le)
        (isOpen_lt continuous_const hq₀.continuous) hpos)
    exact disjoint_left.1 sphere_disjoint_ball hz
      (hd.injOn (ball_subset_closedBall hv) (sphere_subset_closedBall hz) hvz ▸ hv)
  obtain ⟨Γ, hΓs, hΓc⟩ := Chartwise.exists_diffeomorph_disc hq₀ hd hrim
    fun z hz => hreg _ (hrim z hz)
  have hball : ∀ z, 0 ≤ q₀ (Γ z) ↔ ‖z‖ ≤ 1 := fun z => by
    rw [hnn, ← hΓc, (EquivLike.injective Γ).mem_set_image, mem_closedBall_zero_iff]
  have hsph : ∀ z, q₀ (Γ z) = 0 ↔ ‖z‖ = 1 := fun z => by
    refine ⟨fun h0 => ?_, fun hz => ?_⟩
    · obtain ⟨v, hv, hvz⟩ := (hnn _).1 h0.ge
      have hvs : v ∈ sphere (0 : ℂ) 1 := by
        rw [← ball_union_sphere] at hv
        exact hv.resolve_left fun hvb => hin v hvb (hvz.symm ▸ h0)
      rw [← mem_sphere_zero_iff_norm, ← (EquivLike.injective Γ).mem_set_image, hΓs]
      exact ⟨v, hvs, hvz⟩
    · obtain ⟨v, hv, hvz⟩ := hΓs.subset (mem_image_of_mem Γ (mem_sphere_zero_iff_norm.2 hz))
      exact hvz ▸ hrim v hv
  refine ⟨fun z => k₀ (Γ z), hk₀.comp Γ.contMDiff, hk₀i.comp (EquivLike.injective Γ),
    fun z => (hk₀O _).2,
    fun z => ?_, fun z => ⟨hball z, hsph z⟩, fun x hx0 hxk => ?_, fun q hq u hu hs hzero => ?_⟩
  · obtain ⟨L, hL, hLk⟩ := hleft (Γ z)
    refine ⟨Γ.symm ∘ L, Γ.symm.contMDiff.contMDiffAt.comp _ hL, ?_⟩
    filter_upwards [(Γ.continuous.tendsto z).eventually hLk] with v hv
    exact (congrArg Γ.symm hv).trans (Γ.symm_apply_apply v)
  · set u := m ⟨x, hx0, hxk⟩
    refine ⟨Γ.symm (d u), ?_⟩
    show k₀ (Γ (Γ.symm _)) = x
    rw [Γ.apply_symm_apply, hdk _ u.2, hg0 _ u.2]
    simp [u]
  -- along the circle the first two functions stand still
  set j : ℂ → N := fun z => k₀ (Γ z)
  have hj : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j := hk₀.comp Γ.contMDiff
  obtain ⟨L, hL, hLj⟩ : ∃ L : N → ℂ, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ L (j u) ∧
      ∀ᶠ v in 𝓝 u, Γ.symm (L (j v)) = v := by
    obtain ⟨L, hL, hLk⟩ := hleft (Γ u)
    refine ⟨L, hL, ?_⟩
    filter_upwards [(Γ.continuous.tendsto u).eventually hLk] with v hv
    exact (congrArg Γ.symm hv).trans (Γ.symm_apply_apply v)
  let T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) j u
  let c : ℝ → ℂ := fun θ => u * Complex.exp (θ * Complex.I)
  have hc : HasDerivAt c (u * Complex.I) 0 := by
    simpa [c] using ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
      ).const_mul u)
  have hjd : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) j u T :=
    (hj.mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      fderiv ℝ (f ∘ j) u (u * Complex.I) =
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (j u) (T (u * Complex.I))) := fun {f} hf => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp u (hf.mdifferentiableAt (by simp))
      (hj.mdifferentiableAt (by simp))]
    rfl
  have hstill : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → (∀ θ, f (j (c θ)) = 0) →
      fderiv ℝ (f ∘ j) u (u * Complex.I) = 0 := fun {f} hf hf0 => by
    have hfd : DifferentiableAt ℝ (f ∘ j) u :=
      (contMDiff_iff_contDiff.1 (hf.comp hj)).differentiable (by simp) u
    have h1 := hfd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc (by simp [c])
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun θ => (hf0 θ).symm)).unique
      (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hcn : ∀ θ, ‖c θ‖ = 1 := fun θ => by simp [c, hu]
  have hT0 : T (u * Complex.I) = 0 := by
    refine eq_zero_of_surjective hs ?_
    have hd1 := hh.mdifferentiableAt (x := j u) (n := ∞) (by simp)
    have hd2 := hk.mdifferentiableAt (x := j u) (n := ∞) (by simp)
    have hd3 := hq.mdifferentiableAt (x := j u) (n := ∞) (by simp)
    refine (mfderiv_pair_apply hd1 (hd2.prodMk_space hd3) _).trans (Prod.ext ?_
      ((mfderiv_pair_apply hd2 hd3 _).trans (Prod.ext ?_ ?_)))
    · exact (hcomp hh).symm.trans (hstill hh fun θ => (hk₀O _).2)
    · exact (hcomp hk).symm.trans (hstill hk fun θ => (hsph _).2 (hcn θ))
    · exact (hcomp hq).symm.trans hzero
  have hid : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun v => v) u
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (Γ.symm ∘ L) (j u)).comp T) :=
    (((Γ.symm.contMDiff.contMDiffAt.comp _ hL).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp u hjd).congr_of_eventuallyEq (hLj.mono fun v hv => hv.symm)
  have hzero' := DFunLike.congr_fun (hid.mfderiv.symm.trans mfderiv_id) (u * Complex.I)
  have h2 : u * Complex.I = 0 := hzero'.symm.trans
    ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (Γ.symm ∘ L) (j u)) hT0).trans (map_zero _))
  simp [Complex.I_ne_zero] at h2
  simp [h2] at hu

end Canon.Sutured

end
