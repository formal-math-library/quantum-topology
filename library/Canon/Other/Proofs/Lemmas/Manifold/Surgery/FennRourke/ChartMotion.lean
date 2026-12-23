import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube
import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Plane motions in a chart of space

A motion of the plane with compact support, cut off in the height, becomes in a chart of space an
ambient isotopy that near height zero keeps the height, so that vertical vectors stay vertical.

## Main results

* `Canon.Slide.exists_ambientIsotopy_chartMotion`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Slide

open UnknotTube

/-- A map of the plane acting on space at each height. -/
def planeLift (f : ℂ → ℂ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  point (f (horiz q)) (q 2)

/-- A lifted map keeps the height. -/
theorem planeLift_apply_two (f : ℂ → ℂ) (q : EuclideanSpace ℝ (Fin 3)) :
    planeLift f q 2 = q 2 := by simp [planeLift]

/-- Lifting the identity gives the identity. -/
theorem planeLift_of_eq {f : ℂ → ℂ} {q : EuclideanSpace ℝ (Fin 3)}
    (h : f (horiz q) = horiz q) : planeLift f q = q := by
  rw [planeLift, h, point_horiz]

/-- A cutoff of the height that is `1` up to `h / 2` and vanishes from `h` on. -/
def heightStep (h z : ℝ) : ℝ := Real.smoothTransition ((4 - 4 * (z / h) ^ 2) / 3)

/-- The cutoff is `1` up to half the height. -/
theorem heightStep_of_le {h z : ℝ} (hh : 0 < h) (hz : |z| ≤ h / 2) : heightStep h z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : (z / h) ^ 2 ≤ 1 / 4 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg z, sq_abs z]
  linarith

/-- The cutoff vanishes from the height on. -/
theorem heightStep_of_ge {h z : ℝ} (hh : 0 < h) (hz : h ≤ |z|) : heightStep h z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 1 ≤ (z / h) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg z, sq_abs z]
  linarith

/-- A smooth family of plane maps lifts to a smooth family of space maps, at a rate that depends
on the height. -/
theorem contDiff_planeLift {F : ℝ → ℂ → ℂ} (hF : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 p.2)
    (h : ℝ) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      planeLift (F (p.1 * heightStep h (p.2 2))) p.2 := by
  have hz : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 2 :=
    (contDiff_coord 2).comp contDiff_snd
  have hr : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      p.1 * heightStep h (p.2 2) := contDiff_fst.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul ((hz.div_const h).pow 2))).div_const 3))
  exact contDiff_point.comp
    ((hF.comp (hr.prodMk (contDiff_horiz.comp contDiff_snd))).prodMk hz)

/-- A plane motion supported in a compact set, cut off at height `h`, acts in a chart of space as
an ambient isotopy supported in the slab over the set. Up to height `h / 2` it keeps the height
and carries the vertical vectors of the chart to vertical vectors. -/
theorem exists_ambientIsotopy_chartMotion
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : ContDiff ℝ ∞ φ)
    (hinj : Injective φ) (hd : ∀ q, Injective (fderiv ℝ φ q))
    (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hT : ∀ s, ∀ x ∉ K, T.toFun s x = x) {h : ℝ} (hh : 0 < h) :
    ∃ θ : AmbientIsotopy,
      (∀ s x, x ∉ φ '' {q | horiz q ∈ K ∧ |q 2| ≤ h} → θ.toFun s x = x) ∧
      (∀ s q, |q 2| ≤ h / 2 → θ.toFun s (φ q) = φ (planeLift (T.toFun s) q)) ∧
      ∀ s q, |q 2| < h / 2 → fderiv ℝ (θ.toFun s) (φ q) (fderiv ℝ φ q (EuclideanSpace.single 2 1)) =
        fderiv ℝ φ (planeLift (T.toFun s) q) (EuclideanSpace.single 2 1) := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hd' : ∀ q, Bijective (fderiv ℝ φ q) := fun q =>
    ⟨hd q, (fderiv ℝ φ q).toLinearMap.injective_iff_surjective.1 (hd q)⟩
  have hφo : IsOpenEmbedding φ := by
    refine .of_continuous_injective_isOpenMap hφ.continuous hinj ?_
    refine isOpenMap_iff_nhds_le.2 fun q => ?_
    exact ((hφ.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.2 (hd' q).2)).ge
  have hTc : ContDiff ℝ ∞ fun p : ℝ × ℂ => T.toFun p.1 p.2 := by
    have h := T.contMDiff_toFun
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h
  have hTi : ContDiff ℝ ∞ fun p : ℝ × ℂ => T.invFun p.1 p.2 := by
    have h := T.contMDiff_invFun
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h
  let g : (ℝ → ℂ → ℂ) → ℝ → E → E := fun F s q => planeLift (F (s * heightStep h (q 2))) q
  have hgs : ∀ F : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) → ∀ s,
      ContDiff ℝ ∞ (g F s) := fun F hF s =>
    (contDiff_planeLift hF h).comp (contDiff_const.prodMk contDiff_id)
  let G : ℝ → E ≃ₘ⟮𝓡 3, 𝓡 3⟯ E := fun s =>
    { toFun := g T.toFun s
      invFun := g T.invFun s
      left_inv := fun q => by
        simp only [g, planeLift_apply_two]
        rw [show planeLift (T.invFun (s * heightStep h (q 2)))
          (planeLift (T.toFun (s * heightStep h (q 2))) q) = planeLift
            (T.invFun (s * heightStep h (q 2)) ∘ T.toFun (s * heightStep h (q 2))) q by
          simp [planeLift]]
        exact planeLift_of_eq (T.left_inv _ _)
      right_inv := fun q => by
        simp only [g, planeLift_apply_two]
        rw [show planeLift (T.toFun (s * heightStep h (q 2)))
          (planeLift (T.invFun (s * heightStep h (q 2))) q) = planeLift
            (T.toFun (s * heightStep h (q 2)) ∘ T.invFun (s * heightStep h (q 2))) q by
          simp [planeLift]]
        exact planeLift_of_eq (T.right_inv _ _)
      contMDiff_toFun := contMDiff_iff_contDiff.2 (hgs _ hTc s)
      contMDiff_invFun := contMDiff_iff_contDiff.2 (hgs _ hTi s) }
  let C : Set E := {q | horiz q ∈ K ∧ |q 2| ≤ h}
  have hC : IsCompact C := by
    refine (congrArg IsCompact (?_ : _ = C)).mp
      ((hK.prod (isCompact_Icc (a := -h) (b := h))).image contDiff_point.continuous)
    ext q
    exact ⟨fun ⟨⟨w, z⟩, ⟨hw, hz⟩, e⟩ => e ▸ ⟨by simpa using hw, by simpa using abs_le.2 hz⟩,
      fun ⟨hq, hz⟩ => ⟨(horiz q, q 2), ⟨hq, abs_le.1 hz⟩, point_horiz q⟩⟩
  have hGC : ∀ s q, q ∉ C → G s q = q := fun s q hq => by
    show planeLift (T.toFun (s * heightStep h (q 2))) q = q
    refine planeLift_of_eq ?_
    by_cases hx : horiz q ∈ K
    · rw [heightStep_of_ge hh (le_of_lt (lt_of_not_ge fun hz => hq ⟨hx, hz⟩)), mul_zero, T.zero]
    · exact hT _ _ hx
  have hG0 : ∀ q, G 0 q = q := fun q =>
    planeLift_of_eq (by rw [zero_mul, T.zero])
  obtain ⟨Φ, hΦs, hΦin, hΦid, hΦout⟩ := exists_diffeomorph_extend (I := 𝓡 3) (F := E)
    (J := 𝓡 3) (P := ℝ) hφo hφ.contMDiff (fun q => by rw [mfderiv_eq_fderiv]; exact hd' q)
    (g := fun s => G s)
    (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact contMDiff_iff_contDiff.2 (contDiff_planeLift hTc h))
    (fun s => (G s).bijective)
    (fun s p => bijective_differential (E := E) (F := E) ((G s).isLocalDiffeomorph p) (by simp))
    hC hGC
  obtain ⟨Φ', hΦ's, hΦ'in, -, hΦ'out⟩ := exists_diffeomorph_extend (I := 𝓡 3) (F := E)
    (J := 𝓡 3) (P := ℝ) hφo hφ.contMDiff (fun q => by rw [mfderiv_eq_fderiv]; exact hd' q)
    (g := fun s => (G s).symm)
    (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact contMDiff_iff_contDiff.2 (contDiff_planeLift hTi h))
    (fun s => (G s).symm.bijective)
    (fun s p => bijective_differential (E := E) (F := E) ((G s).symm.isLocalDiffeomorph p)
      (by simp))
    hC (fun s q hq => (congrArg (G s).symm (hGC s q hq)).symm.trans ((G s).symm_apply_apply q))
  have hΦΦ : ∀ s x, Φ s (Φ' s x) = x := fun s x => by
    by_cases hx : x ∈ φ '' C
    · obtain ⟨q, -, rfl⟩ := hx
      rw [hΦ'in, hΦin, (G s).apply_symm_apply]
    · rw [hΦ'out s x hx, hΦout s x hx]
  let θ : AmbientIsotopy :=
    { toFun := fun s => Φ s
      invFun := fun s => Φ' s
      smooth := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hΦs
        exact hΦs
      smooth_inv := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hΦ's
        exact hΦ's
      left_inv := fun s x => (Φ s).injective (hΦΦ s _)
      right_inv := hΦΦ
      map_zero := fun x => hΦid 0 (funext hG0) x }
  have hmove : ∀ s q, |q 2| ≤ h / 2 → θ.toFun s (φ q) = φ (planeLift (T.toFun s) q) :=
    fun s q hq => by
      show Φ s (φ q) = _
      rw [hΦin]
      show φ (planeLift (T.toFun (s * heightStep h (q 2))) q) = _
      rw [heightStep_of_le hh hq, mul_one]
  refine ⟨θ, hΦout, hmove, fun s q hq => ?_⟩
  have hθd : DifferentiableAt ℝ (θ.toFun s) (φ q) :=
    ((Φ s).contMDiff.contDiff.differentiable (by simp)) _
  have hl : HasDerivAt (fun t : ℝ => q + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 2 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add q
  have hr : HasDerivAt (fun t : ℝ => planeLift (T.toFun s) q +
      t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (EuclideanSpace.single 2 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (planeLift (T.toFun s) q)
  have h₁ := (hφ.differentiable (by simp) (q + (0 : ℝ) • EuclideanSpace.single 2 1)).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) hl
  have h₂ := (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hr
  rw [zero_smul, add_zero] at h₁ h₂
  have h₃ := hθd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h₁ (by simp)
  refine h₃.unique (h₂.congr_of_eventuallyEq ?_)
  have hnhds : ∀ᶠ t : ℝ in 𝓝 0, |q 2 + t| ≤ h / 2 :=
    ((continuous_abs.comp (continuous_const.add continuous_id)).continuousAt.eventually
      (eventually_le_nhds (show |q 2 + 0| < h / 2 by simpa using hq)))
  filter_upwards [hnhds] with t ht
  show θ.toFun s (φ (q + t • _)) = φ (_ + t • _)
  rw [hmove s _ (by simpa using ht)]
  congr 1
  ext i
  fin_cases i <;> simp [planeLift, horiz, point]

end Canon.Slide
