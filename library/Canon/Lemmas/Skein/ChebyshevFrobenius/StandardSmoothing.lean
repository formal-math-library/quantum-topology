/-
The merged band of the standard `0`-smoothing of a crossing, from the plane model.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlaneBandImage
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlaneModelBands
import Canon.Lemmas.Skein.ChebyshevFrobenius.StandardStair
import Canon.Lemmas.Skein.StripBands

/-!
# The band of the standard smoothing of a crossing

Two bands of a family which cross in a ball as the two strands of the standard crossing are
merged by the `0`-smoothing of the crossing.  This file shows that the merged band is the image
of the standard staircase `Skein.KCF.stair 8 1 (1/16)` of the plane under the plane model
`Skein.KCF.planeModel` of the crossing.  (The `∞`-smoothing is the `0`-smoothing of the mirror
image of the crossing, `Skein.KCF.IsPlaneData.mirror`.)

The staircase of half-width `1/16` fills the two strips of the plane model up to their edges,
where the plane model is not smooth as a map of the plane.  The band is therefore built from
local pieces on the closed strip (`Skein.exists_isBandFamily_of_local_strip`): near every
cross-section the closed ribbon stays in one window of the model, where the model is the ball
after an affine map, or in one of the two strips, where it is a band of the family after a
reparametrisation.

## Main results

* `Skein.KCF.IsPlaneData.exists_isBandFamily_planeModel_comp`: the plane model after a ribbon of
  the plane whose closed strip stays locally in one piece of the model is a band.
* `Skein.KCF.IsPlaneData.exists_standard_zero`: the band of the standard `0`-smoothing.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.Punctured

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {S₁ S₂ : ℝ → ℝ}

/-- **The band of a ribbon of the plane under the plane model.**  Let `G` be a smooth map of the
plane with injective derivative whose closed strip `|t| ≤ 1` lies in the closed region of the
plane model, is invariant under `s ↦ s + 1` modulo the lattice, is injective modulo the lattice
up to the period, and stays, near every value of the lengthwise variable, in one closed window
or in one of the two closed strips away from the centre of the window.  Then the plane model
after `G`, on the closed strip, is a band of `M`.  The ribbon may fill the strips of the model up
to their edges, where the plane model is not smooth. -/
theorem IsPlaneData.exists_isBandFamily_planeModel_comp
    (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {G : ℝ × ℝ → ℝ × ℝ}
    (hG : ContDiff ℝ ∞ G) (hGd : ∀ p, Function.Injective (fderiv ℝ G p))
    (hper : ∀ s t, G (s + 1, t) - G (s, t) ∈ lattice)
    (hinj : ∀ p p' : ℝ × ℝ, |p.2| ≤ 1 → |p'.2| ≤ 1 → G p - G p' ∈ lattice →
      p.2 = p'.2 ∧ ∃ k : ℤ, p'.1 = p.1 + k)
    (hdom : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → G p ∈ planeDomain)
    (hloc : ∀ s₀ : ℝ, ∃ U ∈ 𝓝 s₀,
      (∃ kx ky : ℤ, ∀ s ∈ U, ∀ t : ℝ, |t| ≤ 1 →
        |(G (s, t)).1 - 1 / 2 - kx| ≤ 5 / 16 ∧ |(G (s, t)).2 - 1 / 2 - ky| ≤ 5 / 16) ∨
      (∃ ky : ℤ, ∀ s ∈ U, ∀ t : ℝ, |t| ≤ 1 →
        1 / 8 ≤ |offHalf (G (s, t)).1| ∧ |(G (s, t)).2 - 1 / 2 - ky| ≤ 1 / 32) ∨
      (∃ kx : ℤ, ∀ s ∈ U, ∀ t : ℝ, |t| ≤ 1 →
        |(G (s, t)).1 - 1 / 2 - kx| ≤ 1 / 32 ∧ 1 / 8 ≤ |offHalf (G (s, t)).2|)) :
    ∃ β : ℝ × ℝ → M, IsBandFamily I (fun _ : Fin 1 => β) ∧
      ∀ s t, |t| ≤ 1 → β (s, t) = planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (G (s, t)) := by
  have habs : ∀ {e a : ℝ}, |e| = 1 → |a| ≤ 1 / 32 → |32 * e * a| ≤ 1 := fun {e a} he ha => by
    rw [abs_mul, abs_mul, he, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith
  have hlocF : ∀ (_ : Fin 1) (s t : ℝ), |t| ≤ 1 → ∃ O ∈ 𝓝 ((s, t) : ℝ × ℝ), ∃ R : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ R O ∧
      (∀ q ∈ O, |q.2| ≤ 1 → planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (G q) = R q) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I R (s, t)) := by
    intro _ s t ht
    obtain ⟨U, hU, hcases⟩ := hloc s
    have hO : Prod.fst ⁻¹' U ∈ 𝓝 ((s, t) : ℝ × ℝ) :=
      continuous_fst.continuousAt.preimage_mem_nhds hU
    have hs : s ∈ U := mem_of_mem_nhds hU
    rcases hcases with ⟨kx, ky, hw⟩ | ⟨ky, ha⟩ | ⟨kx, ha⟩
    · -- near a window the model is the ball after an affine map
      have hW := contDiff_windowPlane (1 / 2 + kx) (1 / 2 + ky)
      refine ⟨_, hO, fun p => φ !₂[8 * ((G p).1 - (1 / 2 + kx)), 8 * ((G p).2 - (1 / 2 + ky)), 0],
        (h.crossing.ball.1.comp (hW.comp hG).contMDiff).contMDiffOn, fun q hq hq2 => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := hw q.1 hq q.2 hq2
        have ex := offHalf_eq kx (x := (G q).1) (a := (G q).1 - 1 / 2 - kx) (by ring)
          (h1.trans_lt (by norm_num))
        have ey := offHalf_eq ky (x := (G q).2) (a := (G q).2 - 1 / 2 - ky) (by ring)
          (h2.trans_lt (by norm_num))
        rw [planeModel_of_window φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (by rwa [ex]) (by rwa [ey]), ex, ey,
          sub_sub, sub_sub]
      · exact (contMDiffAt_injective_mfderiv_of_eventuallyEq_comp (G := G)
          (ψ := fun q : ℝ × ℝ => φ !₂[8 * (q.1 - (1 / 2 + kx)), 8 * (q.2 - (1 / 2 + ky)), 0])
          (h.crossing.ball.1.comp hW.contMDiff).contMDiffAt
          (StripSurgery.injective_mfderiv_comp_of_isOrientedBall h.crossing.ball
            (hW.differentiable (by simp) _) (injective_fderiv_windowPlane _ _ _))
          hG (hGd _) (Filter.EventuallyEq.refl _ _)).2
    · -- near the first strip the model is the first band reparametrised
      refine ⟨_, hO, fun p => b i₁ (S₁ (G p).1, 32 * e₁ * ((G p).2 - (1 / 2 + ky))),
        ((h.contMDiff_first (1 / 2 + ky)).comp hG.contMDiff).contMDiffOn, fun q hq hq2 => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := ha q.1 hq q.2 hq2
        have ey := offHalf_eq ky (x := (G q).2) (a := (G q).2 - 1 / 2 - ky) (by ring)
          (h2.trans_lt (by norm_num))
        rw [h.planeModel_of_first h1 (by rwa [ey]), ey, sub_sub]
      · obtain ⟨-, h2⟩ := ha s hs t ht
        exact (contMDiffAt_injective_mfderiv_of_eventuallyEq_comp (G := G)
          (ψ := fun q : ℝ × ℝ => b i₁ (S₁ q.1, 32 * e₁ * (q.2 - (1 / 2 + ky))))
          (h.contMDiff_first _).contMDiffAt
          (h.injective_mfderiv_first (habs h.crossing.sign₁ (by rwa [← sub_sub])))
          hG (hGd _) (Filter.EventuallyEq.refl _ _)).2
    · -- near the second strip the model is the second band reparametrised
      refine ⟨_, hO, fun p => b i₂ (S₂ (G p).2, 32 * e₂ * ((G p).1 - (1 / 2 + kx))),
        ((h.contMDiff_second (1 / 2 + kx)).comp hG.contMDiff).contMDiffOn, fun q hq hq2 => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := ha q.1 hq q.2 hq2
        have ex := offHalf_eq kx (x := (G q).1) (a := (G q).1 - 1 / 2 - kx) (by ring)
          (h1.trans_lt (by norm_num))
        rw [h.planeModel_of_second (by rwa [ex]) h2, ex, sub_sub]
      · obtain ⟨h1, -⟩ := ha s hs t ht
        exact (contMDiffAt_injective_mfderiv_of_eventuallyEq_comp (G := G)
          (ψ := fun q : ℝ × ℝ => b i₂ (S₂ q.2, 32 * e₂ * (q.1 - (1 / 2 + kx))))
          (h.contMDiff_second _).contMDiffAt
          (h.injective_mfderiv_second (habs h.crossing.sign₂ (by rwa [← sub_sub])))
          hG (hGd _) (Filter.EventuallyEq.refl _ _)).2
  obtain ⟨β, hβ, hβF⟩ := Skein.exists_isBandFamily_of_local_strip (I := I)
    (fun _ : Fin 1 => fun p => planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (G p))
    (fun _ s t _ => h.planeModel_eq_of_sub_mem (hper s t))
    (fun _ s t ht => h.isInteriorPoint_planeModel (hdom (s, t) ht)) hlocF
    (fun i j s t s' t' ht ht' heq => by
      have hl := (h.planeModel_eq_iff (hdom (s, t) ht) (hdom (s', t') ht')).1 heq
      obtain ⟨h1, h2⟩ := hinj (s, t) (s', t') ht ht' hl
      exact ⟨Subsingleton.elim i j, h1, h2⟩)
  refine ⟨β 0, ?_, fun s t ht => hβF 0 s t ht⟩
  have e : β = fun _ : Fin 1 => β 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [← e]
  exact hβ

/-- **The band of the standard `0`-smoothing.**  The merged band of the standard `0`-smoothing of
a crossing is the image of the standard staircase of half-width `1/16` under the plane model: a
band `β` of `M` which is that image on the closed strip and which sweeps out, with the other
bands of the family, the set of the smoothing. -/
theorem IsPlaneData.exists_standard_zero (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) :
    ∃ β : ℝ × ℝ → M, IsBandFamily I (fun _ : Fin 1 => β) ∧
      (∀ s t, |t| ≤ 1 →
        β (s, t) = planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ (stair 8 1 (1 / 16) (s, t))) ∧
      bandSet (fun _ : Fin 1 => β) ∪ ⋃ i ∈ ({i₁, i₂}ᶜ : Set (Fin n)), band b i =
        smoothingSet φ b zeroSmoothing := by
  have h8 : (8 : ℝ) ≤ 8 := le_rfl
  have hθ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlt : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → |1 / 16 * p.2| < 1 / 8 := fun p hp => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
    linarith
  obtain ⟨β, hβ, hval⟩ := h.exists_isBandFamily_planeModel_comp
    (contDiff_stair (by norm_num) 1 (1 / 16))
    (injective_fderiv_stair (by norm_num) 1 (by norm_num))
    (fun s t => by
      rw [stair_add_one, add_sub_cancel_left]
      exact Cover.mem_lattice_iff_exists.2 ⟨1, 1, by simp, by simp⟩)
    (fun p p' hp hp' hl => by
      obtain ⟨h1, h2⟩ := stair_sub_mem_lattice h8 hθ (hlt p hp) (hlt p' hp') hl
      exact ⟨mul_left_cancel₀ (by norm_num) h1, h2⟩)
    (fun p hp => planeBand_subset_planeDomain _ (stair_mem_planeBand hp))
    exists_nhds_stair_cases
  refine ⟨β, hβ, hval, ?_⟩
  rw [← h.image_planeBand isFlatPicture_zeroSmoothing]
  congr 1
  ext P
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    exact ⟨_, stair_mem_planeBand (p := (s, t)) ht, (hval s t ht).symm⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hl⟩ := exists_stair_sub_mem_lattice hq
    exact ⟨0, p.1, p.2, hp, (hval p.1 p.2 hp).trans (h.planeModel_eq_of_sub_mem hl)⟩

end Skein.KCF
