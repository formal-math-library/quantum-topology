/-
Loops of a surface in its skein algebra: one band, one component.
-/
import Canon.Surface.SmoothLoop
import Canon.Lemmas.Surface.SmoothLoop
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.TorusSlopeBand
import Canon.Lemmas.Knot.Reparam

/-!
# The class of a loop of a surface

A loop `C` in the interior of a surface `S` (`Surface.IsSmoothLoop`) carries the vertical band
`C × [-1, 1]`, a framed link of the thickened surface with one component.  Its class in the
skein module is `Skein.curveClass`, and the augmentation of the skein module, defined when
`A ^ 3 = -1`, sends it to `A + A⁻¹`.  The curves of coprime slopes of the torus are loops.

## Main results

* `Skein.exists_framedLink_of_isSmoothLoop`: the vertical band over a loop is a framed link
  with one component.
* `Skein.augmentation_curveClass_of_isSmoothLoop`: the augmentation of the class of a loop.
* `Skein.isSmoothLoop_torusCurve`: the curve of a coprime slope of the torus is a loop.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [T2Space S]

/-- A loop of a surface is the image of a knot of the surface. -/
theorem exists_link_of_isSmoothLoop {C : Set S} (h : Surface.IsSmoothLoop I C) :
    ∃ K : Knot.Link I S 1, K.carrier = C := by
  obtain ⟨γ, hsm, hper, hd, hinj, hr⟩ := h.exists_periodic
  refine ⟨⟨fun _ => γ, fun _ => hsm, fun _ => hper, fun _ => hd,
    fun i j s t hst => ⟨Subsingleton.elim i j, hinj s t hst⟩⟩, ?_⟩
  show (⋃ _ : Fin 1, range γ) = C
  rw [iUnion_const, hr]

/-- A loop of a surface is connected. -/
theorem isConnected_of_isSmoothLoop {C : Set S} (h : Surface.IsSmoothLoop I C) :
    IsConnected C := by
  obtain ⟨γ, hsm, -, -, rfl⟩ := h
  exact isConnected_range hsm.continuous

/-- The vertical band over a loop in the interior of a surface is a framed link of the thickened
surface, and it has one component. -/
theorem exists_framedLink_of_isSmoothLoop {C : Set S} (h : Surface.IsSmoothLoop I C)
    (hint : ∀ x ∈ C, I.IsInteriorPoint x) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      (L : Set (S × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1 ∧ L.numComponentsB = 1 := by
  obtain ⟨K, rfl⟩ := exists_link_of_isSmoothLoop h
  obtain ⟨L, hL⟩ := exists_framedLink_carrier_prod_Icc K
    (fun i t => hint _ (mem_iUnion.2 ⟨i, mem_range_self t⟩)) (a := -1) (b := 1) (by norm_num)
  refine ⟨L, hL, ?_⟩
  unfold FramedLink.numComponentsB
  rw [hL]
  have hconn : IsConnected (K.carrier ×ˢ Icc (-1 : ℝ) 1) :=
    (isConnected_of_isSmoothLoop h).prod (isConnected_Icc (by norm_num))
  have : ConnectedSpace (K.carrier ×ˢ Icc (-1 : ℝ) 1 : Set (S × ℝ)) :=
    isConnected_iff_connectedSpace.1 hconn
  exact Nat.card_unique

variable [FiniteDimensional ℝ E] (o : Manifold.Orientation I S) (R : Type*) [CommRing R]
  (A : Rˣ)

/-- The class of a loop in the interior of a surface is the class of a framed link with one
component. -/
theorem exists_mk_eq_curveClass_of_isSmoothLoop {C : Set S} (h : Surface.IsSmoothLoop I C)
    (hint : ∀ x ∈ C, I.IsInteriorPoint x) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), L.numComponentsB = 1 ∧
      curveClass o R A C = SkeinModule.mk (thickenedOrientation o) R A L := by
  obtain ⟨L, hL, h1⟩ := exists_framedLink_of_isSmoothLoop h hint
  exact ⟨L, h1, curveClass_eq_mk_of_coe_eq o R A hL⟩

/-- If `A ^ 3 = -1`, the augmentation of the skein module of a surface sends the class of a loop
in the interior of the surface to `A + A⁻¹`. -/
theorem augmentation_curveClass_of_isSmoothLoop (hA : (A : R) ^ 3 = -1) {C : Set S}
    (h : Surface.IsSmoothLoop I C) (hint : ∀ x ∈ C, I.IsInteriorPoint x) :
    SkeinModule.augmentation (thickenedOrientation o) R A hA (curveClass o R A C) =
      (A : R) + ((A⁻¹ : Rˣ) : R) := by
  obtain ⟨L, h1, hL⟩ := exists_mk_eq_curveClass_of_isSmoothLoop o R A h hint
  rw [hL, SkeinModule.augmentation_mk, h1, pow_one]

/-- The curve of a coprime slope `(p, q)` of the torus is a loop. -/
theorem isSmoothLoop_torusCurve {p q : ℤ} (h : IsCoprime p q) :
    Surface.IsSmoothLoop ((𝓡 1).prod (𝓡 1)) (torusCurve p q) := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  set c : ℝ := 1 / (2 * Real.pi) with hc
  have hc0 : c ≠ 0 := by positivity
  set γ : ℝ → Circle × Circle := fun t => Torus.slopeParam p q (c * t) with hγ
  have hscale : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => c * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hsm : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ γ :=
    (Torus.contMDiff_slopeParam p q).comp hscale
  have hrange : range γ = torusCurve p q := by
    rw [← range_slopeParam_eq_torusCurve]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨c * t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t / c, by simp only [hγ]; rw [mul_div_cancel₀ _ hc0]⟩
  rw [← hrange]
  refine Surface.isSmoothLoop_range_of_periodic hsm (fun t => ?_) (fun t => ?_)
    (fun s t hst => ?_)
  · show Torus.slopeParam p q (c * (t + 2 * Real.pi)) = Torus.slopeParam p q (c * t)
    have e : c * (t + 2 * Real.pi) = c * t + 1 := by
      rw [hc]
      field_simp
    rw [e]
    exact Torus.periodic_slopeParam p q _
  · have hd : HasDerivAt (fun s : ℝ => c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    refine Knot.Link.mfderiv_comp_reparam_ne_zero (Torus.contMDiff_slopeParam p q)
      (contDiff_const.mul contDiff_id) ?_ (Torus.mfderiv_slopeParam_ne_zero hne _)
    have hd' : deriv (fun s : ℝ => c * id s) t = c := hd.deriv
    rw [hd']
    exact hc0
  · obtain ⟨k, hk⟩ := (Torus.slopeParam_eq_iff h).1 hst
    refine ⟨-k, ?_⟩
    have hk' : c * t - c * s = k := by linarith
    have e : s - t = -(c * t - c * s) * (2 * Real.pi) := by
      rw [hc]
      field_simp
      ring
    rw [e, hk']
    push_cast
    ring

end Skein
