/-
A closed band of the thickened plane that is vertically transverse to each of two rays, but not
to both at once.
-/
import Canon.Skein.TangleLift
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.MixedBand.Band
import Canon.Lemmas.Topology.AnnulusEdges

/-!
# A closed band that is vertically transverse to two rays, but not to both at once

Vertical transversality of a stated tangle to a subset of the surface
(`Skein.StatedTangle.IsVerticallyTransverse`) asks for a parametrisation of the tangle by bands
that runs upwards through the vertical segments of the bands over the subset.  For a family of
subsets, `Skein.StatedTangle.IsJointlyVerticallyTransverse` asks for one parametrisation that
serves for all of them.  This file shows that this is more than vertical transversality to each
member of the family.

The example is a closed band in the thickened plane `(ℝ × ℝ) × ℝ`: the band of half-width `1 / 2`
along the unit circle at height `0` whose field makes one full turn about the circle.  Over the
point `(1, 0)` the band is a vertical segment which its parametrisation runs through upwards,
over the point `(-1, 0)` it is a vertical segment run through downwards, and it meets the first
axis nowhere else.  Turning the band over gives a parametrisation that is upwards over
`(-1, 0)`, so the band is vertically transverse to the ray of the positive reals and to the ray
of the negative reals.  It is not vertically transverse to both at once: two parametrisations
of an embedded annulus have the same two edges (`AnnulusCore.exists_boundary_lifts`), and the
upper ends of the two segments lie on different edges.

## Main definitions and results

The band and the rays are defined in `Canon.Lemmas.Skein.MixedBand.Band`.

* `Skein.MixedBand.isVerticallyTransverse_ray`: the tangle is vertically transverse to each ray.
* `Skein.MixedBand.not_isJointlyVerticallyTransverse`: it is not vertically transverse to the
  two rays at once.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein.MixedBand

/-- The band in the direction of `δ` times the turning field crosses the ray of sign `δ`
vertically and transversally, upwards. -/
theorem isVerticalCrossing_ribbon {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) {i : Fin 1} {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (-1 : ℝ) 1) (h : (ribbon δ i p).1 ∈ ray δ) :
    IsVerticalCrossing 𝓘(ℝ, ℝ × ℝ) (ray δ) (ribbon δ i) p := by
  obtain ⟨t, s⟩ := p
  obtain ⟨h0, hc⟩ := sin_cos_of_ribbon_mem_ray hδ hδ hp h
  have hδδ : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hδ0 : δ ≠ 0 := by rcases hδ with rfl | rfl <;> norm_num
  refine ⟨fun s' _ => ?_, fun s₁ _ s₂ _ h12 => ?_, ?_⟩
  · simp only [ribbon_apply, h0, hc, mul_zero, add_zero]
  · have e : ∀ x : ℝ, δ * x / 2 * δ = x / 2 := fun x => by linear_combination (x / 2) * hδδ
    simp only [ribbon_apply, hc, e]
    linarith
  · refine ⟨{z | 0 < δ * z.1}, ?_, Prod.snd, contDiff_snd.contMDiff.contMDiffOn, ?_,
      δ * (2 * π), mul_ne_zero hδ0 (by positivity), ?_⟩
    · refine IsOpen.mem_nhds (isOpen_lt continuous_const (continuous_const.mul continuous_fst)) ?_
      simp only [ribbon_apply, h0, hc, mul_zero, add_zero, one_mul, mem_ofPred_eq, hδδ]
      norm_num
    · ext z
      simp only [ray, mem_inter_iff, mem_ofPred_eq]
      tauto
    · have hu : HasDerivAt (fun t' : ℝ => 2 * π * t') (2 * π) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * π)
      have hsin := hu.sin
      have h2 := ((hsin.const_mul (δ * s / 2)).const_add 1).mul hsin
      have hfun : (Prod.snd ∘ fun t' => (ribbon δ i (t', s)).1) =
          fun t' => (1 + δ * s / 2 * sin (2 * π * t')) * sin (2 * π * t') := by
        funext t'
        simp only [Function.comp_apply, ribbon_apply]
      rw [hfun]
      exact h2.congr_deriv (by rw [h0, hc]; ring)

/-- **The band is vertically transverse to each of the two rays.**  Over the ray of the positive
reals its own parametrisation runs through the vertical segment upwards; over the ray of the
negative reals the parametrisation with the opposite field does. -/
theorem isVerticallyTransverse_ray {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    tangle.IsVerticallyTransverse (ray δ) := by
  refine ⟨1, 0, ribbon δ, fun j => j.elim0, fun j => j.elim0,
    isTangleParam_of_isBandFamily (isBandFamily_ribbon hδ) _, ?_, fun i p hp h => ?_,
    fun j => j.elim0, fun p hp q hq hpc hqc hpq => ?_⟩
  · refine Prod.ext ?_ (funext fun l => (bandEnds_fin_zero _ _ l).symm)
    rw [bandSystemSet_fin_zero_right, bandSet_ribbon hδ, ← bandSet_ribbon (Or.inl rfl)]
    rfl
  · exact isVerticalCrossing_ribbon hδ hp h
  · exact Prod.ext ((eq_of_mem_bandSet_of_mem_ray hδ hp hpc).1.trans
      (eq_of_mem_bandSet_of_mem_ray hδ hq hqc).1.symm) hpq

/-- No parametrisation of the band runs upwards through a vertical segment over the point
`(δ, 0)` that starts at the highest point of the band over it. -/
theorem false_of_isVerticalCrossing_top {n : ℕ} {cl : Fin n → ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (hset : bandSet cl = bandSet (ribbon 1)) {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) {j : Fin n} {u : ℝ}
    (hpt : cl j (u, -1) = ((δ, 0), 1 / 2))
    (hcross : IsVerticalCrossing 𝓘(ℝ, ℝ × ℝ) (ray δ) (cl j) (u, -1)) : False := by
  obtain ⟨hv, hmono, -⟩ := hcross
  have h1 : (cl j (u, 1)).1 = (δ, 0) := by
    rw [hv 1 (by norm_num), hpt]
  have h2 : (cl j (u, -1)).2 < (cl j (u, 1)).2 :=
    hmono (by norm_num) (by norm_num) (by norm_num)
  have hq : cl j (u, 1) ∈ bandSet (ribbon 1) := by
    rw [← hset]
    exact ⟨j, u, 1, by norm_num, rfl⟩
  have h3 := (eq_of_mem_bandSet_of_mem_ray hδ hq (by rw [h1]; exact mem_ray_self hδ)).2
  rw [hpt] at h2
  exact absurd ((le_abs_self _).trans h3) (not_le.2 h2)

/-- **The band is not vertically transverse to the two rays at once.**  A parametrisation of the
band has the same two edges as its own parametrisation, and the upper end of the vertical
segment over `(1, 0)` and that of the vertical segment over `(-1, 0)` lie on different
edges. -/
theorem not_isJointlyVerticallyTransverse :
    ¬ tangle.IsJointlyVerticallyTransverse ![ray 1, ray (-1)] := by
  rintro ⟨n, m, cl, a, σ, hpar, hT, hk⟩
  have hb := isBandFamily_ribbon (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  have hT1 : bandSet (ribbon 1) = bandSystemSet cl a := congrArg Prod.fst hT
  obtain rfl : m = 0 := by
    by_contra hm
    have j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
    have hmem : a j (0, 0) ∈ bandSet (ribbon 1) := by
      rw [hT1]
      exact Or.inr (mem_iUnion.2 ⟨j, (0, 0), h00, rfl⟩)
    obtain ⟨i, s, t, ht, hst⟩ := hmem
    have hint := hb.2.2.2.2 i s t ht
    rw [hst] at hint
    exact ((𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint
      ((hpar.1.2.2.2.2.1 j (0, 0) h00).2 (Or.inl rfl))
  have hset : bandSet cl = bandSet (ribbon 1) := by
    rw [hT1, bandSystemSet_fin_zero_right]
  have hcl : IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) cl := hpar.1.1
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv (C := Skein.band (ribbon 1)) (D := Skein.band cl)
    hb.isConnected_band (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band
    hcl.isConnected_band (fun i => (hcl.isCompact_band i).isClosed) hcl.pairwise_disjoint_band
    (by rw [← bandSet_eq_iUnion, ← bandSet_eq_iUnion, hset])
  have hr : range (hb.annulus 0) = range (hcl.annulus (e 0)) := by
    rw [hb.range_annulus, hcl.range_annulus]
    exact he 0
  obtain ⟨h, hh⟩ := AnnulusCore.exists_transition (hb.annulus 0) (hcl.annulus (e 0))
    (hcl.annulus_injective (e 0)) hr.le
  obtain ⟨h', hh'⟩ := AnnulusCore.exists_transition (hcl.annulus (e 0)) (hb.annulus 0)
    (hb.annulus_injective 0) hr.ge
  have h₁ : ∀ x, h' (h x) = x := fun x => hb.annulus_injective 0 (by rw [hh', hh])
  have h₂ : ∀ x, h (h' x) = x := fun x => hcl.annulus_injective (e 0) (by rw [hh, hh'])
  obtain ⟨τ, d, θp, θm, hτ, -, -, -, -, -, hp, hm⟩ := AnnulusCore.exists_boundary_lifts h₁ h₂
  have h1mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hm1mem : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rcases hτ with rfl | rfl
  · have hpt : cl (e 0) (θm (1 / 2), -1) = ((-1, 0), 1 / 2) := by
      have := hh (AnnulusCore.point (1 / 2, -1))
      rw [hm, AnnulusCore.point_of_mem _ hm1mem, AnnulusCore.point_of_mem _ hm1mem,
        hcl.annulus_exp, hb.annulus_exp] at this
      rw [this, ribbon_apply]
      have e2 : 2 * π * (1 / 2) = π := by ring
      rw [e2, sin_pi, cos_pi]
      norm_num
    exact false_of_isVerticalCrossing_top hset (Or.inr rfl) hpt
      ((hk 1).1 (e 0) (θm (1 / 2), -1) hm1mem (by rw [hpt]; exact mem_ray_self (Or.inr rfl)))
  · have hpt : cl (e 0) (θp 0, -1) = ((1, 0), 1 / 2) := by
      have := hh (AnnulusCore.point (0, 1))
      rw [hp, AnnulusCore.point_of_mem _ hm1mem, AnnulusCore.point_of_mem _ h1mem,
        hcl.annulus_exp, hb.annulus_exp] at this
      rw [this, ribbon_apply]
      rw [mul_zero, sin_zero, cos_zero]
      norm_num
    exact false_of_isVerticalCrossing_top hset (Or.inl rfl) hpt
      ((hk 0).1 (e 0) (θp 0, -1) hm1mem (by rw [hpt]; exact mem_ray_self (Or.inl rfl)))

/-- **Vertical transversality to each subset of a family does not give vertical transversality
to all of them at once.**  There are a stated tangle of the plane and two rays such that the
tangle is vertically transverse to each ray, but not to both with one parametrisation. -/
theorem exists_isVerticallyTransverse_and_not_isJointlyVerticallyTransverse :
    ∃ (T : StatedSurfaceTangle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (c : Fin 2 → Set (ℝ × ℝ)),
      (∀ k, T.IsVerticallyTransverse (c k)) ∧ ¬ T.IsJointlyVerticallyTransverse c := by
  refine ⟨tangle, ![ray 1, ray (-1)], fun k => ?_, not_isJointlyVerticallyTransverse⟩
  fin_cases k
  · exact isVerticallyTransverse_ray (Or.inl rfl)
  · exact isVerticallyTransverse_ray (Or.inr rfl)

end Skein.MixedBand
