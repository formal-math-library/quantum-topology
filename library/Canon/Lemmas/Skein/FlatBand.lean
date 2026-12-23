/-
Bands lying in a surface and vertical bands over their cores.
-/
import Canon.Lemmas.Skein.VerticalBandFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Flat bands and vertical bands

A family of bands in a surface `F` (pairwise disjoint embedded annuli in `F`) gives two framed
links in the thickened surface `F × ℝ`: the flat one, made of the same annuli at height `0`, and
the vertical one, made of the vertical bands over the core curves.  The first is the usual picture
of a curve with the framing parallel to the surface, the second is the curve with the vertical
framing.  Tilting the annuli about their cores joins the two by an isotopy of bands.

## Main results

* `Skein.isBandFamily_tilt`: the annuli of a band family in `F`, tilted by an angle `a` about
  their cores, form a band family in `F × ℝ`.
* `Skein.bandSet_tilt_zero`, `Skein.bandSet_tilt_pi_div_two`: the sets swept out for the angles
  `0` and `π / 2`.
* `Skein.FramedLink.bandIsotopic_flat_vertical`: the flat link and the vertical link are joined
  by an isotopy of bands.
-/

open scoped Manifold ContDiff Real
open Set Real

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The band `τ` of the surface `F`, tilted by the angle `a` about its core: the point `(t, s)`
goes to the point of `F × ℝ` over `τ (t, s cos a)` at height `s sin a`. -/
noncomputable def tilt (τ : ℝ × ℝ → F) (a : ℝ) (p : ℝ × ℝ) : F × ℝ :=
  (τ (p.1, p.2 * cos a), p.2 * sin a)

/-- The tilted band is smooth in the angle and the point of the plane together. -/
theorem contMDiff_tilt {τ : ℝ × ℝ → F} (hτ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ τ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => tilt τ q.1 q.2 := by
  unfold tilt
  refine ContMDiff.prodMk ?_ ?_
  · exact hτ.comp (contMDiff_iff_contDiff.2 (by fun_prop))
  · exact contMDiff_iff_contDiff.2 (by fun_prop)

/-- The differential of a tilted band is injective wherever the differential of the band is. -/
theorem injective_mfderiv_tilt {τ : ℝ × ℝ → F} (hτ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ τ) (a : ℝ)
    {p : ℝ × ℝ}
    (hp : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I τ (p.1, p.2 * cos a))) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (tilt τ a) p) := by
  -- the two linear maps of the plane involved
  let Λ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (cos a • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let ℓ : ℝ × ℝ →L[ℝ] ℝ := sin a • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hΛ : ∀ q : ℝ × ℝ, Λ q = (q.1, q.2 * cos a) := fun q => by
    simp [Λ, mul_comm]
  have hℓ : ∀ q : ℝ × ℝ, ℓ q = q.2 * sin a := fun q => by
    simp [ℓ, mul_comm]
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => τ (Λ q)) p :=
    (hτ.mdifferentiableAt (by simp)).comp p Λ.differentiableAt.mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => ℓ q) p :=
    ℓ.differentiableAt.mdifferentiableAt
  have hfun : tilt τ a = fun q : ℝ × ℝ => (τ (Λ q), ℓ q) := by
    funext q
    simp only [tilt, hΛ, hℓ]
  have key : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (τ (Λ q), ℓ q)) p = _ :=
    mfderiv_prodMk h1 h2
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => τ (Λ q)) p =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I τ (Λ p)).comp Λ := by
    have := mfderiv_comp p (hτ.mdifferentiableAt (by simp) : MDifferentiableAt _ _ τ (Λ p))
      (Λ.differentiableAt.mdifferentiableAt : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Λ p)
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at this
    exact this
  have e2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => ℓ q) p = ℓ := by
    rw [mfderiv_eq_fderiv]
    exact ℓ.fderiv
  rw [hfun, key, e1, e2]
  intro (v : ℝ × ℝ) (v' : ℝ × ℝ) hvv'
  have hv1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I τ (Λ p) (Λ v) = mfderiv 𝓘(ℝ, ℝ × ℝ) I τ (Λ p) (Λ v') :=
    congrArg Prod.fst hvv'
  have hv2 : ℓ v = ℓ v' := congrArg Prod.snd hvv'
  rw [hΛ p] at hv1
  have hv3 : Λ v = Λ v' := hp hv1
  rw [hΛ, hΛ, Prod.mk.injEq] at hv3
  rw [hℓ, hℓ] at hv2
  have hcs := cos_sq_add_sin_sq a
  have h4 : v.2 = v'.2 := by
    have : (v.2 - v'.2) * (cos a ^ 2 + sin a ^ 2) = 0 := by
      linear_combination cos a * hv3.2 + sin a * hv2
    rw [hcs, mul_one] at this
    exact sub_eq_zero.1 this
  exact Prod.ext hv3.1 h4

/-- The annuli of a band family in the surface `F`, tilted by the angle `a` about their cores,
form a band family in `F × ℝ`. -/
theorem isBandFamily_tilt {n : ℕ} {τ : Fin n → ℝ × ℝ → F} (hτ : IsBandFamily I τ) (a : ℝ) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => tilt (τ i) a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hτ
  have hc : ∀ {t : ℝ}, |t| ≤ 1 → |t * cos a| ≤ 1 := fun {t} ht => by
    rw [abs_mul]
    exact mul_le_one₀ ht (abs_nonneg _) (abs_cos_le_one a)
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' he => ?_,
    fun i s t ht => isInteriorPoint_prod_real_iff.2 (h5 i s _ (hc ht))⟩
  · exact (contMDiff_tilt (h1 i)).comp (contMDiff_iff_contDiff.2
      (contDiff_const.prodMk contDiff_id) :
        ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ => (a, p))
  · simp only [tilt, h2 i s]
  · exact injective_mfderiv_tilt (h1 i) a (h3 i s _ (hc ht))
  · have e1 : τ i (s, t * cos a) = τ j (s', t' * cos a) := congrArg Prod.fst he
    have e2 : t * sin a = t' * sin a := congrArg Prod.snd he
    obtain ⟨hij, hx, hk⟩ := h4 i j s _ s' _ (hc ht) (hc ht') e1
    refine ⟨hij, ?_, hk⟩
    have hcs := cos_sq_add_sin_sq a
    have : (t - t') * (cos a ^ 2 + sin a ^ 2) = 0 := by
      linear_combination cos a * hx + sin a * e2
    rw [hcs, mul_one] at this
    exact sub_eq_zero.1 this

omit [TopologicalSpace F] in
/-- For the angle `0` the tilted bands sweep out the flat link: the bands of the surface, at
height `0`. -/
theorem bandSet_tilt_zero {n : ℕ} (τ : Fin n → ℝ × ℝ → F) :
    bandSet (fun i => tilt (τ i) 0) = bandSet τ ×ˢ {0} := by
  ext ⟨x, y⟩
  simp only [bandSet, tilt, cos_zero, sin_zero, mul_one, mul_zero, mem_ofPred_eq, Prod.mk.injEq,
    mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨i, s, t, ht, rfl, rfl⟩
    exact ⟨⟨i, s, t, ht, rfl⟩, rfl⟩
  · rintro ⟨⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, rfl, rfl⟩

omit [TopologicalSpace F] in
/-- For the angle `π / 2` the tilted bands sweep out the vertical link over the cores of the
bands: the product of the union of the core curves with the interval `[-1, 1]` of heights. -/
theorem bandSet_tilt_pi_div_two {n : ℕ} (τ : Fin n → ℝ × ℝ → F) :
    bandSet (fun i => tilt (τ i) (π / 2)) =
      (⋃ i, range fun t : ℝ => τ i (t, 0)) ×ˢ Icc (-1 : ℝ) 1 := by
  ext ⟨x, y⟩
  simp only [bandSet, tilt, cos_pi_div_two, sin_pi_div_two, mul_one, mul_zero, mem_ofPred_eq,
    Prod.mk.injEq, mem_prod, mem_iUnion, mem_range, mem_Icc]
  constructor
  · rintro ⟨i, s, t, ht, rfl, rfl⟩
    exact ⟨⟨i, s, rfl⟩, abs_le.1 ht⟩
  · rintro ⟨⟨i, s, rfl⟩, hy⟩
    exact ⟨i, s, y, abs_le.2 hy, rfl, rfl⟩

/-- **Flat and vertical framing agree.**  Let `τ` be a family of bands in the surface `F`.  The
framed link of `F × ℝ` made of these bands at height `0` and the framed link made of the vertical
bands of heights `[-1, 1]` over their core curves `t ↦ τ i (t, 0)` are joined by an isotopy of
bands. -/
theorem FramedLink.bandIsotopic_flat_vertical {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {n : ℕ} {τ : Fin n → ℝ × ℝ → F} (hτ : IsBandFamily I τ)
    (hL : (L : Set (F × ℝ)) = bandSet τ ×ˢ {0})
    (hL' : (L' : Set (F × ℝ)) = (⋃ i, range fun t : ℝ => τ i (t, 0)) ×ˢ Icc (-1 : ℝ) 1) :
    L.BandIsotopic L' := by
  refine ⟨n, fun u i => tilt (τ i) (u * (π / 2)), fun i => ?_,
    fun u _ => isBandFamily_tilt hτ _, ?_, ?_⟩
  · exact (contMDiff_tilt (hτ.1 i)).comp (contMDiff_iff_contDiff.2 (by fun_prop) :
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        fun q : ℝ × ℝ × ℝ => (q.1 * (π / 2), q.2))
  · rw [hL, ← bandSet_tilt_zero]
    simp only [zero_mul]
  · rw [hL', ← bandSet_tilt_pi_div_two]
    simp only [one_mul]

end Skein
