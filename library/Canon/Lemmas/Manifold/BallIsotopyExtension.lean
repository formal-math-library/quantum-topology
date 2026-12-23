/-
Isotopies of the closed unit ball extended to diffeomorphisms of the space.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Isotopies of the closed ball

A smooth family `ψ s` of maps of the closed unit ball of a Euclidean space, with injective
differentials and bijective for `s ∈ [0, 1]`, which starts at the identity, extends at time `1`
to an orientation-preserving diffeomorphism of the whole space.  The family extends smoothly
across the sphere by Seeley's theorem and is then followed by an isotopy with compact support.

## Main results

* `Manifold.exists_contDiff_eqOn_univ_prod_closedBall`: smooth extension across the sphere.
* `Manifold.exists_diffeomorph_eqOn_closedBall_of_isotopy`: the diffeomorphism.
-/

open Set Function Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

/-- A family smooth on `ℝ × closedBall 0 1`, up to the sphere, extends to a smooth family on the
whole space. -/
theorem exists_contDiff_eqOn_univ_prod_closedBall {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ closedBall 0 1)) :
    ∃ g : ℝ × E → F, ContDiff ℝ ∞ g ∧ EqOn g f (univ ×ˢ closedBall 0 1) := by
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local
    (I := 𝓘(ℝ, ℝ × E)) (f := f) (isClosed_univ.prod isClosed_closedBall) fun p hp => by
    by_cases h : ‖p.2‖ < 1
    · refine ⟨univ ×ˢ ball (0 : E) 1,
        (isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, mem_ball_zero_iff.2 h⟩, f,
        contMDiffOn_iff_contDiffOn.2 (hf.mono ?_), fun x _ => rfl⟩
      exact prod_mono_right ball_subset_closedBall
    · have h1 : ‖p.2‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hp.2) (not_lt.1 h)
      set ρ : ℝ × E → ℝ := fun q => 1 - ‖q.2‖ ^ 2 with hρdef
      have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub (contDiff_snd.norm_sq ℝ)
      have hd : fderiv ℝ ρ p (0, p.2) ≠ 0 := by
        have hd' : HasFDerivAt ρ
            (-((2 : ℝ) • ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)))) p := by
          refine HasFDerivAt.const_sub ?_ 1
          simpa [two_smul] using (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).norm_sq
        rw [hd'.fderiv]
        simp [h1]
      have hset : ∀ q : ℝ × E, 0 ≤ ρ q ↔ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : E) 1 := fun q => by
        simp [hρdef, sq_le_one_iff₀ (norm_nonneg _)]
      obtain ⟨g, O, hO, hpO, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_of_regular
        isOpen_univ (mem_univ p) hρ.contDiffOn hd (f := f) (U := univ) Filter.univ_mem
        (hf.mono fun q hq => (hset q).1 hq.2)
      exact ⟨O, hO.mem_nhds hpO, g, contMDiffOn_iff_contDiffOn.2 hg,
        fun q hq => hgf q hq.1 ((hset q).2 hq.2)⟩
  exact ⟨g, contMDiff_iff_contDiff.1 hg, hgf⟩

/-- **An isotopy of the closed ball extends.**  If `ψ` is a family of maps of the closed unit
ball, smooth up to the sphere, that starts at the identity and consists for `s ∈ [0, 1]` of
bijections with injective differentials, then an orientation-preserving diffeomorphism of the
space agrees on the ball with `ψ 1` and maps the ball onto itself. -/
theorem exists_diffeomorph_eqOn_closedBall_of_isotopy {n : ℕ}
    {ψ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hψ : ContDiffOn ℝ ∞ (uncurry ψ) (univ ×ˢ closedBall 0 1))
    (h0 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ψ 0 x = x)
    (hbij : ∀ s ∈ Icc (0 : ℝ) 1, BijOn (ψ s) (closedBall 0 1) (closedBall 0 1))
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      Injective (fderivWithin ℝ (ψ s) (closedBall 0 1) x)) :
    ∃ f : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n),
      EqOn f (ψ 1) (closedBall 0 1) ∧ f '' closedBall 0 1 = closedBall 0 1 ∧
        (Orientation.euclidean n).Preserves (Orientation.euclidean n) f := by
  obtain ⟨g, hg, hgψ⟩ := exists_contDiff_eqOn_univ_prod_closedBall hψ
  let φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun s x => g (s, x) - g (0, x) + x
  have hφ : ContDiff ℝ ∞ (uncurry φ) := by
    show ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin n) => g (p.1, p.2) - g (0, p.2) + p.2
    exact ((hg.comp (contDiff_fst.prodMk contDiff_snd)).sub
      (hg.comp (contDiff_const.prodMk contDiff_snd))).add contDiff_snd
  have hφψ : ∀ s, EqOn (φ s) (ψ s) (closedBall 0 1) := fun s x hx => by
    have a : g (s, x) = ψ s x := hgψ (mem_prod.2 ⟨mem_univ s, hx⟩)
    have b : g (0, x) = ψ 0 x := hgψ (mem_prod.2 ⟨mem_univ 0, hx⟩)
    simp [φ, a, b, h0 x hx]
  have hφd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      Bijective (fderiv ℝ (φ s) x) := fun s hs x hx => by
    have hd : DifferentiableAt ℝ (φ s) x :=
      (hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    have hu : UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) x :=
      uniqueDiffWithinAt_convex (convex_closedBall _ _)
        ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ (subset_closure hx)
    have he : fderivWithin ℝ (ψ s) (closedBall 0 1) x = fderiv ℝ (φ s) x := by
      rw [← fderivWithin_congr (hφψ s) (hφψ s hx)]
      exact hd.fderivWithin hu
    have hi : Injective (fderiv ℝ (φ s) x) := he ▸ hder s hs x hx
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ (φ s) x).toLinearMap) hi⟩
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hag⟩ := exists_supportedFamily_extending
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) isOpen_univ (subset_univ _)
    (O := ball 0 2) (V := ∅) hφ.contDiffOn (fun y _ => by simp [φ]) isOpen_ball isOpen_empty
    (fun s y hy => hy.1.elim)
    (fun s hs => (hbij s hs).injOn.congr (hφψ s).symm) hφd
    fun s hs y hy => Or.inl
      (closedBall_subset_ball (by norm_num) (hφψ s hy ▸ (hbij s hs).mapsTo hy))
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let f : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n) :=
    { toEquiv := ⟨Θ 1, Θ' 1, fun x => (hinv 1 x).1, fun x => (hinv 1 x).2⟩
      contMDiff_toFun := contMDiff_iff_contDiff.2 (hΘ.contDiff 1)
      contMDiff_invFun := contMDiff_iff_contDiff.2 (hΘ'.contDiff 1) }
  have hfψ : EqOn f (ψ 1) (closedBall 0 1) := fun x hx => by
    show Θ 1 x = ψ 1 x
    rw [hag.self_of_nhdsSet x hx 1, hτ1, hφψ 1 hx]
  refine ⟨f, hfψ, hfψ.image_eq.trans (hbij 1 ⟨zero_le_one, le_rfl⟩).image_eq, fun x => ?_⟩
  exact Orientation.preservesAt_ofModel_of_det_pos _ (hΘ.det_fderiv_pos 1 x)

end Manifold

end
