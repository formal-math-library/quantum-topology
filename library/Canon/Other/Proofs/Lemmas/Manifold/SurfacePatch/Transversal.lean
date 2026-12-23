import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Cut
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Circles transverse to the edge of a region

Almost every circle of a patch meets the edge of a region transversally, hence in finitely many
points, and stays transverse to the edges of the capped sides of a chord.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric MeasureTheory

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S Ω C : Set V}

/-- The squared radius in the coordinates of `φ₁`, along the real axis of `χ`. -/
def radiusSq (φ₁ χ : SurfacePatch S) (t : ℝ) : ℝ := Complex.normSq (φ₁.inv (χ t))

/-- The circle of radius `r` of a patch is transverse to `C`: along every patch that has `C` as
real axis at a meeting point, the radius has non-zero derivative. -/
def IsTransversal (C : Set V) (φ₁ : SurfacePatch S) (r : ℝ) : Prop :=
  ∀ x ∈ C ∩ φ₁ '' sphere 0 r, ∀ χ : SurfacePatch S, χ 0 = x →
    (∀ᶠ z in 𝓝 (0 : ℂ), χ z ∈ C ↔ z.im = 0) → deriv (radiusSq φ₁ χ) 0 ≠ 0

variable {φ₁ : SurfacePatch S} {r : ℝ}

lemma IsTransversal.of_eventually {C' : Set V} (h : IsTransversal C φ₁ r)
    (hsub : C' ∩ φ₁ '' sphere 0 r ⊆ C)
    (heq : ∀ x ∈ C' ∩ φ₁ '' sphere 0 r, ∀ᶠ y in 𝓝[S] x, y ∈ C' ↔ y ∈ C) :
    IsTransversal C' φ₁ r := fun x hx χ hχ0 hχ => h x ⟨hsub hx, hx.2⟩ χ hχ0 <| by
  have ht : Tendsto χ (𝓝 0) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hχ0 ▸ χ.continuous.continuousAt, Eventually.of_forall χ.mem⟩
  filter_upwards [hχ, ht.eventually (heq x hx)] with z h1 h2
  exact h2.symm.trans h1

variable [FiniteDimensional ℝ V]

lemma differentiableAt_radiusSq (χ : SurfacePatch S) {t : ℝ} (ht : χ t ∈ range φ₁) :
    DifferentiableAt ℝ (radiusSq φ₁ χ) t := by
  have hev : ∀ᶠ z in 𝓝 (t : ℂ), χ z ∈ range φ₁ :=
    (tendsto_nhdsWithin_iff.2 ⟨χ.continuous.continuousAt, Eventually.of_forall χ.mem⟩).eventually
      (φ₁.range_mem_nhdsWithin ht)
  have h := ((φ₁.contDiffAt_inv_comp χ.contDiff.contDiffAt hev).differentiableAt (by simp)).comp t
    Complex.ofRealCLM.differentiableAt
  show DifferentiableAt ℝ (fun u : ℝ => Complex.normSq (φ₁.inv (χ u))) t
  simp only [Complex.normSq_apply]
  have hre := Complex.reCLM.differentiableAt.comp t h
  have him := Complex.imCLM.differentiableAt.comp t h
  exact (hre.mul hre).add (him.mul him)

namespace IsRegion

variable (h : IsRegion S Ω C)
include h

/-- Almost every radius between `1` and `2` gives a transverse circle. -/
theorem exists_transversal (φ₁ : SurfacePatch S) :
    ∃ r ∈ Ioo (1 : ℝ) 2, IsTransversal C φ₁ r := by
  choose χ hχ0 hχ using h.exists_patch
  choose O hO hOeq using fun x hx => (χ x hx).exists_open_range
  obtain ⟨T, hT⟩ := h.isCompact_boundary.elim_finite_subcover (fun x : C => O x x.2)
    (fun x => hO x x.2) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, ((hOeq x hx).subset ⟨0, hχ0 x hx⟩).2⟩
  set bad : Set ℝ := ⋃ x ∈ T, radiusSq φ₁ (χ x x.2) ''
    {t : ℝ | HasDerivAt (radiusSq φ₁ (χ x x.2)) 0 t}
  have hbad : volume bad = 0 := (measure_biUnion_null_iff T.countable_toSet).2 fun x _ =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
      (fun t ht => by simpa using (HasDerivAt.hasFDerivAt ht).hasFDerivWithinAt)
      (fun t _ => by simp [ContinuousLinearMap.det])
  obtain ⟨q, hq, hqbad⟩ : ∃ q ∈ Ioo (1 : ℝ) 4, q ∉ bad := by
    by_contra hall
    push Not at hall
    have := measure_mono (μ := volume) hall
    rw [hbad, nonpos_iff_eq_zero, Real.volume_Ioo] at this
    norm_num at this
  refine ⟨√q, ⟨?_, ?_⟩, fun y hy ψ hψ0 hψ hd => hqbad ?_⟩
  · rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hq.1
  · rw [Real.sqrt_lt' two_pos]
    linarith [hq.2]
  have hyC := hy.1
  obtain ⟨w, hw, hwy⟩ := hy.2
  obtain ⟨x, hxT, hxy⟩ := mem_iUnion₂.1 (hT hyC)
  obtain ⟨z₀, rfl⟩ := (hOeq x x.2).symm.subset ⟨h.subset (h.boundary_subset hyC), hxy⟩
  obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ : ℝ, ρ = z₀.re ∧ (ρ : ℂ) = z₀ :=
    ⟨z₀.re, rfl, Complex.ext (by simp) (by simp [((hχ x x.2 z₀).2.1 hyC)])⟩
  refine mem_biUnion hxT ⟨ρ, ?_, ?_⟩
  · have hval : χ x x.2 ρ ∈ range φ₁ := ⟨w, hwy⟩
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ψ z ∈ range (χ x x.2) :=
      (tendsto_nhdsWithin_iff.2 ⟨ψ.continuous.continuousAt,
        Eventually.of_forall ψ.mem⟩).eventually
        ((χ x x.2).range_mem_nhdsWithin (hψ0.symm ▸ mem_range_self _))
    have hb := (χ x x.2).contDiffAt_inv_comp ψ.contDiff.contDiffAt hev
    have hbd : HasDerivAt (fun t : ℝ => (χ x x.2).inv (ψ t))
        (fderiv ℝ ((χ x x.2).inv ∘ ψ) 0 1) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := (χ x x.2).inv ∘ ψ) (0 : ℝ)
        (by simpa using (hb.differentiableAt (by simp)).hasFDerivAt) Complex.ofRealCLM.hasDerivAt
    set a : ℝ → ℝ := fun t => ((χ x x.2).inv (ψ t)).re
    have hreal : ∀ᶠ t : ℝ in 𝓝 0, ((χ x x.2).inv (ψ t)).im = 0 ∧ χ x x.2 (a t) = ψ t := by
      have htend : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) :=
        Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
      filter_upwards [htend.eventually hψ, htend.eventually hev] with t h1 h2
      have him : ((χ x x.2).inv (ψ t)).im = 0 := by
        rw [← (hχ x x.2 _).2, (χ x x.2).apply_inv h2]
        exact h1.2 (by simp)
      refine ⟨him, ?_⟩
      rw [show (a t : ℂ) = (χ x x.2).inv (ψ t) from Complex.ext (by simp [a]) (by simp [him]),
        (χ x x.2).apply_inv h2]
    set d := fderiv ℝ ((χ x x.2).inv ∘ ψ) 0 1
    have hdim : d.im = 0 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hbd).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hreal.mono fun t ht => ht.1))
    have hd0 : d ≠ 0 := fun h0 => one_ne_zero ((χ x x.2).injective_fderiv_inv_comp
      ψ.contDiff.contDiffAt hev (ψ.injective_fderiv 0) (h0.trans (map_zero _).symm))
    have ha : HasDerivAt a d.re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hbd
    have ha0 : a 0 = ρ := by simp [a, hψ0, (χ x x.2).inv_apply]
    have hg := ((differentiableAt_radiusSq (χ x x.2) hval).hasDerivAt)
    have hcomp : HasDerivAt (radiusSq φ₁ ψ) (deriv (radiusSq φ₁ (χ x x.2)) ρ * d.re) 0 := by
      refine (HasDerivAt.comp (h₂ := radiusSq φ₁ (χ x x.2)) (0 : ℝ)
        (by rwa [ha0]) ha).congr_of_eventuallyEq ?_
      filter_upwards [hreal] with t ht
      simp [radiusSq, ht.2]
    rw [hcomp.deriv, mul_eq_zero] at hd
    show HasDerivAt (radiusSq φ₁ (χ x x.2)) 0 ρ
    rwa [← hd.resolve_right fun h0 => hd0 (Complex.ext h0 hdim)]
  · rw [radiusSq, ← hwy, φ₁.inv_apply, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hw,
      Real.sq_sqrt (by linarith [hq.1])]

/-- A transverse circle meets the edge in finitely many points. -/
theorem finite_inter_of_transversal (ht : IsTransversal C φ₁ r) :
    (C ∩ φ₁ '' sphere 0 r).Finite := by
  have hK : IsCompact (C ∩ φ₁ '' sphere 0 r) :=
    h.isCompact_boundary.inter_right ((isCompact_sphere _ _).image φ₁.continuous).isClosed
  have hiso : ∀ x ∈ C ∩ φ₁ '' sphere 0 r,
      ∀ᶠ y in 𝓝[S] x, y ∈ C ∩ φ₁ '' sphere 0 r → y = x := by
    rintro x hx
    obtain ⟨χ, hχ0, hχ⟩ := h.exists_patch x hx.1
    have hne := ht x hx χ hχ0 (Eventually.of_forall fun z => (hχ z).2)
    have hx1 : x ∈ range φ₁ := image_subset_range _ _ hx.2
    have hd := (differentiableAt_radiusSq (φ₁ := φ₁) (t := 0) χ
      (by simpa [hχ0] using hx1)).hasDerivAt
    obtain ⟨w, hw, hwx⟩ := hx.2
    have hval : radiusSq φ₁ χ 0 = r ^ 2 := by
      simp [radiusSq, hχ0, ← hwx, φ₁.inv_apply, Complex.normSq_eq_norm_sq,
        mem_sphere_zero_iff_norm.1 hw]
    have hev := hd.eventually_ne hne (c := r ^ 2)
    rw [nhdsWithin, eventually_inf_principal] at hev
    have htend : Tendsto (fun y => (χ.inv y).re) (𝓝[S] x) (𝓝 0) := by
      have hxr : x ∈ range χ := ⟨0, hχ0⟩
      have hc := (χ.continuousOn_inv x hxr).mono_of_mem_nhdsWithin (χ.range_mem_nhdsWithin hxr)
      have h1 := Complex.continuous_re.continuousAt.tendsto.comp hc.tendsto
      rwa [show (χ.inv x).re = 0 by rw [← hχ0, χ.inv_apply]; simp] at h1
    filter_upwards [χ.range_mem_nhdsWithin ⟨0, hχ0⟩, htend.eventually hev] with y hyr hy hyK
    obtain ⟨z, rfl⟩ := hyr
    have him := (hχ z).2.1 hyK.1
    rw [χ.inv_apply] at hy
    by_cases h0 : z.re = 0
    · rw [show z = 0 from Complex.ext (by simp [h0]) (by simp [him]), hχ0]
    · obtain ⟨w', hw', hw'z⟩ := hyK.2
      refine absurd ?_ (hy h0)
      rw [radiusSq, show (z.re : ℂ) = z from Complex.ext (by simp) (by simp [him]), ← hw'z,
        φ₁.inv_apply, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hw']
  refine hK.finite (isDiscrete_iff_discreteTopology.2
    (discreteTopology_subtype_iff.2 fun x hx => ?_))
  rw [← empty_mem_iff_bot, mem_inf_principal]
  filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 (hiso x hx)),
    self_mem_nhdsWithin] with y hy hne hyK
  exact hne (hy (h.subset (h.boundary_subset hyK.1)) hyK)

end IsRegion

end Canon
