/-
Smooth representatives of dual surfaces.
-/
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Surface.ChiMinusSmoothModel
import Canon.Lemmas.Topology.CircleClass
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.InteriorBand
import Canon.Manifold3.ThurstonNormOfHom
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel

/-!
# Smooth representatives of dual surfaces

A compact surface dual to a class of a compact smooth three-manifold, a fibre of a continuous
map to the circle near which the map is a product, is homeomorphic to the regular fibre over `1`
of a smooth map to the circle in the same class, regular on the boundary too.  The product is
made a local diffeomorphism on a band by an isotopy and the map is its collapse around the
circle.

## Main results

* `Manifold3.IsDualSurface.exists_smooth`
-/

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  {F : Type} [TopologicalSpace F] [CompactSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

omit [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N] in
/-- The collapse of an embedded product that is a local diffeomorphism on the band is a smooth
map to the circle; its fibre over `1` is the middle of the product, and it is regular there along
vectors tangent to the boundary. -/
theorem contMDiff_collapseCircle_and_regular {σ : ℝ → ℝ} (hσ : IsSaturatingProfile σ)
    (hσs : ContDiff ℝ ∞ σ) (hσ0 : ∀ u, |u| ≤ 1 / 2 → σ u = u) (hσabs : ∀ u, |σ u| ≤ 1)
    (hσz : ∀ u, σ u = 0 ↔ u = 0) {e : F × ℝ → N} (he : IsOpenEmbedding e)
    (hreg : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1,
      IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ e (x, t)) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (collapseCircle σ e y : ℂ)) ∧
    {y | collapseCircle σ e y = 1} = range (fun a => e (a, 0)) ∧
    ∀ y, collapseCircle σ e y = 1 → ∃ v : EuclideanSpace ℝ (Fin 3),
      (y ∈ (𝓡∂ 3).boundary N → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun z => (collapseCircle σ e z : ℂ).im) y v ≠ 0 := by
  have hB : IsClosed (e '' (univ ×ˢ Icc (-1) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image he.continuous).isClosed
  have hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (collapseCircle σ e y : ℂ)) := fun y => by
    by_cases hy : y ∈ e '' (univ ×ˢ Icc (-1) 1)
    · obtain ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩ := hy
      refine (hreg x t ht).contMDiffAt_comp_iff_o.1 ?_
      rw [show (fun y => (collapseCircle σ e y : ℂ)) ∘ e =
          (fun s : ℝ => (Circle.exp (π * σ s) : ℂ)) ∘ Prod.snd from
        funext fun p => congrArg Subtype.val (collapseCircle_apply he.injective p)]
      have h : ContDiff ℝ ∞ fun s : ℝ => (Circle.exp (π * σ s) : ℂ) := by
        simp only [Circle.coe_exp]
        exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hσs)).mul contDiff_const).cexp
      exact h.contMDiff.contMDiffAt.comp _ contMDiffAt_snd
    · refine (contMDiffAt_const (c := (Circle.exp π : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hB.isOpen_compl.mem_nhds hy] with z hz
      exact congrArg Subtype.val (collapseCircle_of_notMem_band hσ he.injective hz)
  have hfib : {y | collapseCircle σ e y = 1} = range (fun a => e (a, 0)) := by
    ext y
    constructor
    · intro (hy : collapseCircle σ e y = 1)
      by_cases hr : y ∈ range e
      · obtain ⟨⟨a, t⟩, rfl⟩ := hr
        rw [collapseCircle_apply he.injective, Circle.exp_eq_one] at hy
        obtain ⟨m, hm⟩ := hy
        have hσm : σ t = 2 * m := by
          have := mul_left_cancel₀ Real.pi_ne_zero (hm.trans (show (m : ℝ) * (2 * π) =
            π * (2 * m) by ring))
          exact this
        have hm0 : m = 0 := by
          have h := hσabs t
          rw [hσm, abs_le] at h
          have h1 : (m : ℝ) < 1 := by linarith [h.2]
          have h2 : (-1 : ℝ) < m := by linarith [h.1]
          have h1' : m < 1 := by exact_mod_cast h1
          have h2' : -1 < m := by exact_mod_cast h2
          omega
        exact ⟨a, congrArg e (Prod.ext rfl ((hσz t).1 (by simp [hσm, hm0])).symm)⟩
      · rw [collapseCircle_of_notMem hr] at hy
        exact absurd hy Circle.exp_pi_ne_one
    · rintro ⟨a, rfl⟩
      show collapseCircle σ e (e (a, 0)) = 1
      rw [collapseCircle_apply he.injective, hσ0 0 (by norm_num), mul_zero, Circle.exp_zero]
  refine ⟨hs, hfib, fun y hy => ?_⟩
  obtain ⟨a, rfl⟩ := hfib.subset hy
  let γ : ℝ → N := fun t => e (a, t)
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) γ 0 :=
    ((hreg a 0 (by norm_num)).contMDiffAt.comp 0
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) γ 0 (1 : ℝ), fun hb => Manifold.mfderiv_apply_zero_eq_zero hγ
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ))) hb 1, ?_⟩
  have him : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun z => (collapseCircle σ e z : ℂ).im) (γ 0) :=
    (Complex.imCLM.contMDiff.contMDiffAt.comp _ (hs _)).mdifferentiableAt (by simp)
  have hd : HasDerivAt (fun t : ℝ => (collapseCircle σ e (γ t) : ℂ).im) π 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Real.sin (π * t)) π 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul π).sin
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds
      (show (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) by norm_num)] with t ht
    show ((collapseCircle σ e (e (a, t)) : Circle) : ℂ).im = _
    rw [collapseCircle_apply he.injective, hσ0 t (abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩),
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  intro h0
  have hc := congrArg (fun L => L (1 : ℝ))
    (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 3) (I'' := 𝓘(ℝ, ℝ)) (0 : ℝ) him hγ)
  rw [mfderiv_eq_fderiv] at hc
  have : deriv ((fun z => (collapseCircle σ e z : ℂ).im) ∘ γ) 0 = π := hd.deriv
  exact Real.pi_ne_zero (this.symm.trans ((fderiv_apply_one_eq_deriv ..).symm.trans
    (hc.trans h0)))

/-- **Smoothing dual surfaces.**  A dual surface of a class of a compact smooth three-manifold
is homeomorphic to the fibre over `1` of a smooth map to the circle that induces the class and
is regular over `1`, on the boundary as well. -/
theorem IsDualSurface.exists_smooth {x₀ : N}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {S : Set N} (hS : IsDualSurface φ S) {c : ℕ}
    (hc : Surface.HasChiMinus S c) :
    ∃ f : C(N, Circle), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ)) ∧
      (∀ x, f x = 1 → ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary N → v 0 = 0) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => (f y : ℂ).im) x v ≠ 0) ∧
      (∀ γ : FundamentalGroup N x₀,
        Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) ∧
      Nonempty ({x | f x = 1} ≃ₜ S) ∧ Surface.HasChiMinus {x | f x = 1} c := by
  obtain ⟨f, p, U, h, hU, hp, -, hh, hφ⟩ := hS
  obtain ⟨σ, hσs, hσ0, hσ1, hσm1, hσabs, -, hσz⟩ := Canon.exists_signProfile
  have hσ : IsSaturatingProfile σ := ⟨hσs.continuous, hσ1, hσm1⟩
  obtain ⟨F, _, _, _, _, _, ⟨θ⟩⟩ := hc.exists_smoothModel
  obtain ⟨e₀, he₀, g, hg, hfg⟩ := exists_collapseCircle_homotopic hσ f hU hp h hh
  let Θ : F × ℝ ≃ₜ S × ℝ := θ.prodCongr (Homeomorph.refl ℝ)
  have he : IsOpenEmbedding (e₀ ∘ Θ) := he₀.comp Θ.isOpenEmbedding
  have hsame : ⇑g = collapseCircle σ (e₀ ∘ Θ) := by
    rw [hg]
    funext y
    by_cases hy : y ∈ range e₀
    · obtain ⟨q, rfl⟩ := hy
      obtain ⟨q, rfl⟩ := Θ.surjective q
      rw [collapseCircle_apply he₀.injective]
      exact (collapseCircle_apply (σ := σ) he.injective q).symm
    · rw [collapseCircle_of_notMem hy, collapseCircle_of_notMem]
      exact fun ⟨q, hq⟩ => hy ⟨Θ q, hq⟩
  obtain ⟨e, he', hreg, hhom⟩ := exists_regular_band hσ he
  let F₁ : C(N, Circle) := ⟨collapseCircle σ e, continuous_collapseCircle hσ he'⟩
  have hfF : f.Homotopic F₁ := hfg.trans
    ((show g = ⟨_, continuous_collapseCircle hσ he⟩ from ContinuousMap.ext (congrFun hsame)) ▸ hhom)
  obtain ⟨hs, hfib, hv⟩ :=
    contMDiff_collapseCircle_and_regular hσ hσs hσ0 hσabs hσz he' hreg
  have ψ : {x | F₁ x = 1} ≃ₜ S := ((Homeomorph.setCongr hfib).trans
    (he'.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.symm).trans θ
  refine ⟨F₁, hs, hv, fun γ => ?_, ⟨ψ⟩, hc.of_homeomorph ψ.symm⟩
  rw [← hφ γ]
  exact (Circle.ofAdd_round_monodromy_exp (F₁ x₀) _).trans
    ((Circle.fundamentalGroupEquiv_map_eq_of_homotopic hfF x₀ γ).symm.trans
      (Circle.ofAdd_round_monodromy_exp (f x₀) _).symm)

end Manifold3
