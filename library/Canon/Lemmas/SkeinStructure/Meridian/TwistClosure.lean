/-
Twisted closed braids.
-/
import Canon.Lemmas.Braid.BraidedFamily
import Canon.Lemmas.SkeinStructure.Meridian.RotatedLoop
import Canon.Lemmas.SkeinStructure.Meridian.SpunBands
import Canon.Lemmas.SkeinStructure.Meridian.TwistMap

/-!
# Twisted closed braids

The twist with `j` turns of the solid torus carries the closed braid of a braid on `n` strands to
`a ^ (-j n)` times the closed braid of the braid followed by `-j` full twists: after a translation
across the annulus its cores are a turned closed braid, and its bands turn about their cores.

## Main results

* `SkeinStructure.Meridian.annulusTwist_closure`: the value of a twist on a closed braid.
-/

noncomputable section

namespace SkeinStructure.Meridian

open Homfly Homfly.LoopBands Homfly.FramedAnnulus Skein Braid Braid.ClosedBraid Set
open scoped Manifold ContDiff Real

/-- Moving across the annulus. -/
def acrossShift (c : ℝ) (x : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  ((x.1.1, x.1.2 + c), x.2)

/-- Moving across the annulus is smooth. -/
theorem contMDiff_acrossShift (c : ℝ) :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (acrossShift c) :=
  ((contMDiff_fst.comp contMDiff_fst).prodMk
    ((contMDiff_snd.comp contMDiff_fst).add contMDiff_const)).prodMk contMDiff_snd

/-- Moving across the annulus preserves the orientation. -/
theorem preserves_acrossShift (c : ℝ) :
    (thickenedOrientation annulusOrientation).Preserves (thickenedOrientation annulusOrientation)
      (acrossShift c) := by
  intro x
  obtain ⟨q, rfl⟩ := (Lens.hasSmoothSections_solidCover (one_ne_zero (α := ℝ))).surjective x
  set v : EuclideanSpace ℝ (Fin 3) := !₂[0, c, 0] with hv
  have hfun : acrossShift c ∘ Lens.solidCover 1 = Lens.solidCover 1 ∘ fun p => p + v := by
    funext p
    simp [acrossShift, Lens.solidCover_apply, hv]
  have hd : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => p + v)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) q :=
    (hasFDerivAt_id q).add_const v
  have hsolid := Lens.contMDiff_solidCover 1
  refine Manifold.Orientation.PreservesAt.of_comp_right
    (Lens.preserves_solidCover one_pos q) ?_ ((contMDiff_acrossShift c).mdifferentiableAt (by simp))
    (hsolid.mdifferentiableAt (by simp))
  rw [hfun]
  refine Manifold.Orientation.PreservesAt.comp (Lens.preserves_solidCover one_pos _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    (hsolid.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  rw [hd.fderiv]
  simp [ContinuousLinearMap.det]

variable {R : Type*} [CommRing R]

/-- **The twist of a closed braid.** -/
theorem annulusTwist_closure (a : Rˣ) (z δ : R) (j : ℤ) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    ∃ w' : List (Fin (n - 1) × Bool),
      BraidGroup.mk n (FreeGroup.mk w') =
        BraidGroup.mk n (FreeGroup.mk w) * (garside n ^ 2) ^ (-j) ∧
      annulusTwist (a : R) z δ j (FramedAnnulus.closure (a : R) z δ w) =
        ((a ^ (-j * n) : Rˣ) : R) • FramedAnnulus.closure (a : R) z δ w' := by
  rcases n with _ | m
  · refine ⟨w, (BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)).elim _ _, ?_⟩
    have hsub : IsEmpty (Fin (numCycles (strandPerm w))) := ⟨fun c => (cycleMin _ c).elim0⟩
    rw [FramedAnnulus.closure, annulusTwist, FramedSkein.map_mk, Nat.cast_zero, mul_zero, zpow_zero,
      Units.val_one, one_smul]
    exact FramedSkein.mk_congr _ _ _ _
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) isEmptyElim)
  obtain ⟨C, hC⟩ := exists_isFarCentre w
  obtain ⟨w', hw', hclass⟩ := exists_wordClass_eq_turned w hC j
  refine ⟨w', hw', ?_⟩
  set ρ := strandPerm w
  have hbase : IsBase ρ (cycleMin ρ) := existsUnique_sameCycle_cycleMin ρ
  have hloop := isConfLoop_turned hC j
  obtain ⟨ε, hε⟩ := exists_isTubeWidth hloop
  set F : ℝ → (Circle × ℝ) × ℝ → (Circle × ℝ) × ℝ := fun u x =>
    acrossShift (-(u * C)) (twistMap j (acrossShift (u * C) x)) with hF
  have hFpres : ∀ u, (thickenedOrientation annulusOrientation).Preserves
      (thickenedOrientation annulusOrientation) (F u) := fun u =>
    fun x => Manifold.Orientation.PreservesAt.comp (preserves_acrossShift _ _)
      (Manifold.Orientation.PreservesAt.comp (preserves_twistMap j _) (preserves_acrossShift _ x)
        ((contMDiff_twistMap j).mdifferentiableAt (by simp))
        ((contMDiff_acrossShift _).mdifferentiableAt (by simp)))
      ((contMDiff_acrossShift _).mdifferentiableAt (by simp))
      (((contMDiff_twistMap j).comp (contMDiff_acrossShift _)).mdifferentiableAt (by simp))
  set K : Fin (numCycles ρ) → ℤ := fun c => -j * Function.minimalPeriod ρ (cycleMin ρ c) with hK
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ((Circle × ℝ) × ℝ) => F q.1 q.2 := by
    have hu : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × ((Circle × ℝ) × ℝ) => q.1 * C := contMDiff_fst.mul contMDiff_const
    have h1 := (contMDiff_twistMap j).comp
      (((contMDiff_fst.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
        ((contMDiff_snd.comp (contMDiff_fst.comp contMDiff_snd)).add hu)).prodMk
        (contMDiff_snd.comp contMDiff_snd))
    exact ((contMDiff_fst.comp (contMDiff_fst.comp h1)).prodMk
      ((contMDiff_snd.comp (contMDiff_fst.comp h1)).add hu.neg)).prodMk (contMDiff_snd.comp h1)
  have hFinj : ∀ u, Function.Injective (F u) := fun u => by
    have hs : ∀ c, Function.Injective (acrossShift c) := fun c x y h => by
      simpa [acrossShift, Prod.ext_iff] using h
    exact (hs _).comp ((injective_twistMap j).comp (hs _))
  have hFu : ∀ u, ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (F u) := fun u =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hb := isBandFamily_braidBands w
  have hΦ : ∀ u, IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun c p => F u (braidBands w c p) := fun u =>
    hb.comp_of_preserves (hFu u) (hFinj u) (hFpres u)
  have hF0 : (fun c p => F 0 (braidBands w c p)) = fun c p => twistMap j (braidBands w c p) := by
    funext c p
    simp [hF, acrossShift]
  have hmove : OrientedLinkClass.mk _ (hb.comp_of_preserves (contMDiff_twistMap j)
      (injective_twistMap j) (preserves_twistMap j)) = OrientedLinkClass.mk _ (hΦ 1) :=
    Quotient.sound (Relation.EqvGen.rel _ _
      ⟨fun u c p => F u (braidBands w c p), Equiv.refl _, fun _ => 1,
        fun c => hsm.comp ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).contMDiff.prodMk
          ((hb.1 c).comp contDiff_snd.contMDiff)),
        fun u _ => hΦ u, fun _ => abs_one, hF0, fun c s t => by simp⟩)
  have hend : ∀ c (p : ℝ × ℝ), F 1 (braidBands w c p) = nearPoint ρ
      (fun a θ => (turnedPos C (j * θ) (strandPos w a θ)).1)
      (fun a θ => (turnedPos C (j * θ) (strandPos w a θ)).2) (cycleMin ρ c) p.1
      (8⁻¹ * p.2 * Real.cos (K c * (2 * π) * p.1),
        8⁻¹ * p.2 * Real.sin (K c * (2 * π) * p.1)) := by
    intro c p
    set k := cycleMin ρ c
    set θ := angle ρ k p.1 with hθ
    have hl : ((Circle.exp θ ^ (-j) : Circle) : ℂ) =
        Complex.exp (((-(j * θ) : ℝ) : ℂ) * Complex.I) := by
      rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
      push_cast
      ring_nf
    have hAK : (K c : ℝ) * (2 * π) * p.1 = -(j * θ) := by
      simp only [hK, hθ, angle, k]
      push_cast
      ring
    have hband : braidBands w c p =
        ((Circle.exp θ, -(strandPos w k θ).1 + 8⁻¹ * p.2), (strandPos w k θ).2) := rfl
    simp only [hF, hband, acrossShift, twistMap, nearPoint, ← hθ, hl, hAK, turnedPos,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    exact Prod.ext (Prod.ext rfl (by ring)) (by ring)
  have hspun := mk_eq_spunBand hloop hε hbase K (by norm_num : (0 : ℝ) < 8⁻¹) (hΦ 1) hend
  rw [FramedAnnulus.closure, annulusTwist, FramedSkein.map_mk]
  refine (FramedSkein.mk_congr _ _ _ _ (hmove.trans hspun)).trans ?_
  rw [mk_spunBand hloop hε hbase K]
  have hsum : ∑ c, K c = -j * ((m + 1 : ℕ) : ℤ) := by
    simp only [hK, ← Finset.mul_sum, ← Nat.cast_sum, sum_minimalPeriod ρ _ hbase]
  rw [hsum, FramedAnnulus.closure]
  congr 1
  refine FramedSkein.mk_congr _ _ _ _ ((mk_band_eq_spunBand hloop hε hbase).symm.trans ?_)
  exact hclass.trans (mk_band_eq_wordClass w').symm

end SkeinStructure.Meridian
