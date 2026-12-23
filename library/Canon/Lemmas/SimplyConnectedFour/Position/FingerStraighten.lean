/-
A segment which ends transversally on a surface, straightened.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.SimplyConnectedFour.Position.FingerShift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Straightening at the end of a segment

A closed subset `S` of `ℂ × ℂ` meets the segment `[0, 1]` of the real axis of the first factor in
its end only, and near it is a surface transversal to the axis.  An open embedding of `ℂ × ℂ` onto
a thin neighbourhood of the segment carries the plane `x = 1, z = 0` to all of `S` there, keeps
`z₁ = 0`, and near that plane is a product of increasing maps of the coordinates up to a rotation
of the second factor: turn until the surface is a graph over `(y, w)`, then shear by the graph,
faded out along the axis.

## Main results

* `SimplyConnectedFour.Finger.exists_turn`: the turn.
* `SimplyConnectedFour.Finger.exists_straightening`: the open embedding.
-/

open Set Real Metric Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace SimplyConnectedFour.Finger

/-- The coordinates `(y, w)`. -/
def sideCoords : ℂ × ℂ →L[ℝ] ℂ :=
  ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight (1 : ℂ)) +
    ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight Complex.I)

theorem sideCoords_apply (p : ℂ × ℂ) : sideCoords p = ⟨p.1.im, p.2.im⟩ := by
  simp [sideCoords, Complex.ext_iff]

/-- Fading in along the axis. -/
def fade (x : ℝ) : ℝ := smoothTransition (4 * x - 2)

theorem contDiff_fade : ContDiff ℝ ∞ fade :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem fade_of_le {x : ℝ} (h : x ≤ 1 / 2) : fade x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem fade_of_le' {x : ℝ} (h : 3 / 4 ≤ x) : fade x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The turn of `y` towards `z` along the axis. -/
def turnYZ (σ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (⟨p.1.re, Real.cos (σ * fade p.1.re * (π / 2)) * p.1.im -
      Real.sin (σ * fade p.1.re * (π / 2)) * p.2.re⟩,
    ⟨Real.sin (σ * fade p.1.re * (π / 2)) * p.1.im +
      Real.cos (σ * fade p.1.re * (π / 2)) * p.2.re, p.2.im⟩)

theorem contDiff_turnYZ (σ : ℝ) : ContDiff ℝ ∞ (turnYZ σ) := by
  have hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hz : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hw : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have ha : ContDiff ℝ ∞ fun p : ℂ × ℂ => σ * fade p.1.re * (π / 2) :=
    (contDiff_const.mul (contDiff_fade.comp hx)).mul contDiff_const
  exact (Complex.equivRealProdCLM.symm.contDiff.comp
      (hx.prodMk ((ha.cos.mul hy).sub (ha.sin.mul hz)))).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp (((ha.sin.mul hy).add (ha.cos.mul hz)).prodMk hw))

theorem turnYZ_neg (σ : ℝ) (p : ℂ × ℂ) : turnYZ (-σ) (turnYZ σ p) = p := by
  have h := Real.cos_sq_add_sin_sq (σ * fade p.1.re * (π / 2))
  simp only [turnYZ, neg_mul, Real.cos_neg, Real.sin_neg]
  refine Prod.ext (Complex.ext rfl ?_) (Complex.ext ?_ rfl)
  · linear_combination p.1.im * h
  · linear_combination p.2.re * h

/-- **The turn.**  For a plane transversal to the axis at its end there is a diffeomorphism which
fixes the axis, keeps `x`, is a rotation of the second factor for `x < 1/2`, and carries the
coordinates `(y, w)` to coordinates on the plane. -/
theorem exists_turn (T : ℂ →L[ℝ] ℂ × ℂ) (hT : Function.Injective T)
    (hex : ((1, 0) : ℂ × ℂ) ∉ range T) :
    ∃ (R R' : ℂ × ℂ → ℂ × ℂ) (u : ℂ), ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ R' ∧
      (∀ p, R' (R p) = p) ∧ (∀ p, R (R' p) = p) ∧ (∀ x : ℝ, R ((x : ℂ), 0) = ((x : ℂ), 0)) ∧
      (∀ p, (R p).1.re = p.1.re) ∧ ‖u‖ = 1 ∧ (∀ p, p.1.re < 1 / 2 → R p = (p.1, u * p.2)) ∧
      Function.Injective fun ζ => sideCoords (fderiv ℝ R' (1, 0) (T ζ)) := by
  set a := T 1
  set b := T Complex.I
  have hζ : ∀ ζ : ℂ, T ζ = ζ.re • a + ζ.im • b := fun ζ => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  have hpair : ∀ (π₁ π₂ : ℂ × ℂ →L[ℝ] ℝ), π₁ a * π₂ b - π₂ a * π₁ b ≠ 0 →
      ∀ ζ, π₁ (T ζ) = 0 → π₂ (T ζ) = 0 → ζ = 0 := fun π₁ π₂ hd ζ h1 h2 => by
    rw [hζ, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1 h2
    refine Complex.ext (mul_left_cancel₀ hd ?_) (mul_left_cancel₀ hd ?_) <;>
      simp only [Complex.zero_re, Complex.zero_im, mul_zero]
    · linear_combination (π₂ b) * h1 - (π₁ b) * h2
    · linear_combination (π₁ a) * h2 - (π₂ a) * h1
  have hinj : ∀ (L : ℂ × ℂ →L[ℝ] ℂ), (∀ ζ, L (T ζ) = 0 → ζ = 0) →
      Function.Injective fun ζ => L (T ζ) := fun L hL ζ η h => sub_eq_zero.1 <| hL _ <| by
    rw [map_sub, map_sub]
    exact sub_eq_zero.2 h
  let cy : ℂ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let cz : ℂ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let cw : ℂ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  by_cases h1 : cy a * cw b - cw a * cy b ≠ 0
  · refine ⟨id, id, 1, contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, by simp, fun p _ => by simp, ?_⟩
    simp only [fderiv_id, ContinuousLinearMap.coe_id', id_eq]
    refine hinj sideCoords fun ζ h => hpair cy cw h1 ζ ?_ ?_
    · exact congrArg Complex.re ((sideCoords_apply _).symm.trans h)
    · exact congrArg Complex.im ((sideCoords_apply _).symm.trans h)
  by_cases h2 : cy a * cz b - cz a * cy b ≠ 0
  · let L : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      ((ContinuousLinearMap.mul ℝ ℂ (-Complex.I)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
    refine ⟨fun p => (p.1, Complex.I * p.2), L, Complex.I,
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd), L.contDiff, fun p => ?_, fun p => ?_,
      fun x => by simp, fun _ => rfl, by simp, fun p _ => rfl, ?_⟩
    · simp [L, ← mul_assoc]
    · simp [L, ← mul_assoc]
    simp only [L.fderiv]
    refine hinj (sideCoords.comp L) fun ζ h => hpair cy cz h2 ζ ?_ ?_
    · simpa [L, sideCoords_apply, cy] using congrArg Complex.re h
    · simpa [L, sideCoords_apply, cz] using congrArg Complex.im h
  have h3 : cz a * cw b - cw a * cz b ≠ 0 := by
    intro h3
    push Not at h1 h2
    have key : ∀ ζ : ℂ, cy (T ζ) = 0 → cz (T ζ) = 0 → cw (T ζ) = 0 → ζ = 0 := fun ζ hy hz hw => by
      by_contra h0
      have e : T ζ = (((T ζ).1.re : ℂ), 0) :=
        Prod.ext (Complex.ext rfl hy) (Complex.ext hz hw)
      by_cases hx : (T ζ).1.re = 0
      · exact h0 (hT (by rw [e, hx, map_zero]; rfl))
      · refine hex ⟨(T ζ).1.re⁻¹ • ζ, ?_⟩
        rw [map_smul, e]
        simp [Complex.real_smul, hx]
    have hcoef : ∀ (c : ℂ × ℂ →L[ℝ] ℝ) (s t : ℝ),
        c (T ⟨s, t⟩) = s * c a + t * c b := fun c s t => by
      simp [hζ]
    by_cases ay : cy a = 0
    · by_cases az : cz a = 0
      · by_cases aw : cw a = 0
        · exact one_ne_zero (key 1 ay az aw)
        · have := key ⟨-cw b, cw a⟩ (by rw [hcoef]; linear_combination -h1)
            (by rw [hcoef]; linear_combination -h3) (by rw [hcoef]; ring)
          exact aw (congrArg Complex.im this)
      · have := key ⟨-cz b, cz a⟩ (by rw [hcoef]; linear_combination -h2)
          (by rw [hcoef]; ring) (by rw [hcoef]; linear_combination h3)
        exact az (congrArg Complex.im this)
    · have := key ⟨-cy b, cy a⟩ (by rw [hcoef]; ring) (by rw [hcoef]; linear_combination h2)
        (by rw [hcoef]; linear_combination h1)
      exact ay (congrArg Complex.im this)
  let L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight (1 : ℂ)) +
      cz.smulRight Complex.I).prod ((-cy).smulRight (1 : ℂ) + cw.smulRight Complex.I)
  refine ⟨turnYZ 1, turnYZ (-1), 1, contDiff_turnYZ 1, contDiff_turnYZ _, turnYZ_neg 1,
    fun p => by simpa using turnYZ_neg (-1) p, fun x => ?_, fun _ => rfl, by simp, fun p hp => ?_,
    ?_⟩
  · refine Prod.ext (Complex.ext rfl ?_) (Complex.ext ?_ rfl) <;> simp [turnYZ]
  · refine Prod.ext (Complex.ext rfl ?_) (Complex.ext ?_ ?_) <;>
      simp [turnYZ, fade_of_le hp.le]
  have hev : turnYZ (-1) =ᶠ[𝓝 ((1, 0) : ℂ × ℂ)] L := by
    filter_upwards [(isOpen_lt continuous_const
      (Complex.continuous_re.comp continuous_fst)).mem_nhds
      (show (3 / 4 : ℝ) < ((1, 0) : ℂ × ℂ).1.re by norm_num)] with p hp
    have hf : fade p.1.re = 1 := fade_of_le' (le_of_lt hp)
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [L, cy, cz, cw, turnYZ, hf, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [hev.fderiv_eq, L.fderiv]
  refine hinj (sideCoords.comp L) fun ζ h => hpair cz cw h3 ζ ?_ ?_
  · simpa [L, sideCoords_apply, cz, cy, cw] using congrArg Complex.re h
  · simpa [L, sideCoords_apply, cz, cy, cw] using congrArg Complex.im h

/-- A surface through `(1, 0)` with coordinates `(y, w)` is a graph there. -/
theorem exists_graph {Ψ : ℂ → ℂ × ℂ} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) (hΨ0 : Ψ 0 = (1, 0))
    (hinj : Function.Injective fun ζ => sideCoords (fderiv ℝ Ψ 0 ζ)) {S : Set (ℂ × ℂ)}
    (hΨS : Ψ '' U ⊆ S) (hnhds : ∀ V ∈ 𝓝 (0 : ℂ), Ψ '' V ∈ 𝓝[S] ((1, 0) : ℂ × ℂ)) :
    ∃ (g h : ℂ → ℝ) (D : Set ℂ) (O : Set (ℂ × ℂ)), IsOpen D ∧ 0 ∈ D ∧ ContDiffOn ℝ ∞ g D ∧
      ContDiffOn ℝ ∞ h D ∧ g 0 = 0 ∧ h 0 = 0 ∧ IsOpen O ∧ ((1, 0) : ℂ × ℂ) ∈ O ∧
      ∀ p ∈ O, sideCoords p ∈ D ∧
        (p ∈ S ↔ p.1.re = 1 + g (sideCoords p) ∧ p.2.re = h (sideCoords p)) := by
  set φ : ℂ → ℂ := fun ζ => sideCoords (Ψ ζ)
  have hφ : ContDiffOn ℝ ∞ φ U := sideCoords.contDiff.comp_contDiffOn hΨ
  have hd : HasFDerivAt φ (sideCoords.comp (fderiv ℝ Ψ 0)) 0 :=
    sideCoords.hasFDerivAt.comp 0
      (((hΨ.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt)
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ 0) := by
    rw [mfderiv_eq_fderiv, hd.fderiv]
    exact ⟨hinj, LinearMap.surjective_of_injective
      (f := (sideCoords.comp (fderiv ℝ Ψ 0) : ℂ →L[ℝ] ℂ).toLinearMap) hinj⟩
  obtain ⟨e, he0, he⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hU.mem_nhds h0) fun y hy =>
      contMDiffAt_iff_contDiffAt.2 (hφ.contDiffAt (hU.mem_nhds hy))) hbij
  obtain ⟨ι, hι, hιm, hιl, hιr⟩ : ∃ ι : ℂ → ℂ, ContDiffOn ℝ ∞ ι e.target ∧
      MapsTo ι e.target e.source ∧ (∀ ζ ∈ e.source, ι (φ ζ) = ζ) ∧ ∀ ξ ∈ e.target, φ (ι ξ) = ξ :=
    ⟨e.symm.toPartialEquiv, contMDiffOn_iff_contDiffOn.1 e.symm.contMDiffOn_toFun,
      fun _ hξ => e.map_target hξ, fun ζ hζ => by rw [he hζ]; exact e.left_inv hζ,
      fun ξ hξ => (he (e.map_target hξ)).trans (e.right_inv hξ)⟩
  set V := U ∩ e.source
  have hV : IsOpen V := hU.inter e.open_source
  set D := e.target ∩ ι ⁻¹' U
  have hD : IsOpen D := hι.continuousOn.isOpen_inter_preimage e.open_target hU
  have hφ0 : φ 0 = 0 := by simp [φ, hΨ0, sideCoords_apply, Complex.ext_iff]
  have hι0 : ι 0 = 0 := by
    conv_lhs => rw [← hφ0]
    exact hιl 0 he0
  have h0D : (0 : ℂ) ∈ D :=
    ⟨hφ0 ▸ (he he0).symm ▸ e.map_source he0, by rw [mem_preimage, hι0]; exact h0⟩
  have hΨD : ContDiffOn ℝ ∞ (fun ξ => Ψ (ι ξ)) D :=
    hΨ.comp (hι.mono inter_subset_left) fun ξ hξ => hξ.2
  obtain ⟨O, hO, h1O, hOS⟩ := mem_nhdsWithin.1 (hnhds V (hV.mem_nhds ⟨h0, he0⟩))
  refine ⟨fun ξ => (Ψ (ι ξ)).1.re - 1, fun ξ => (Ψ (ι ξ)).2.re, D,
    O ∩ sideCoords ⁻¹' D, hD, h0D, ?_, ?_, by simp [hι0, hΨ0], by simp [hι0, hΨ0],
    hO.inter (hD.preimage sideCoords.continuous),
    ⟨h1O, by rwa [mem_preimage, show sideCoords ((1, 0) : ℂ × ℂ) = 0 by
      simp [sideCoords_apply, Complex.ext_iff]]⟩, fun p hp => ⟨hp.2, ?_, ?_⟩⟩
  · exact (Complex.reCLM.contDiff.comp_contDiffOn
      (contDiff_fst.comp_contDiffOn hΨD)).sub contDiffOn_const
  · exact Complex.reCLM.contDiff.comp_contDiffOn (contDiff_snd.comp_contDiffOn hΨD)
  · intro hpS
    obtain ⟨ζ, hζ, rfl⟩ := hOS ⟨hp.1, hpS⟩
    have : ι (sideCoords (Ψ ζ)) = ζ := hιl ζ hζ.2
    simp [this]
  · rintro ⟨hx, hz⟩
    have hmem := hp.2
    have hsc : sideCoords (Ψ (ι (sideCoords p))) = sideCoords p := hιr _ hmem.1
    refine hΨS ⟨ι (sideCoords p), hmem.2, Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)⟩
    · simp only [hx]
      ring
    · have := congrArg Complex.re hsc
      simpa [sideCoords_apply] using this
    · simp only [hz]
    · have := congrArg Complex.im hsc
      simpa [sideCoords_apply] using this

/-- The shear by a graph, faded in along the axis. -/
def graphShear (g h : ℂ → ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 + (fade p.1.re * g (sideCoords p) : ℝ), p.2 + (fade p.1.re * h (sideCoords p) : ℝ))

/-- An increasing map of the line onto `(-δ, 1 + δ)` fixing `0` and `1`. -/
theorem exists_axisSquash {δ : ℝ} (hδ : 0 < δ) : ∃ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ ∧
    (∀ x, 0 < deriv ξ x) ∧ (∀ x, ξ x ∈ Ioo (-δ) (1 + δ)) ∧ ξ 0 = 0 ∧ ξ 1 = 1 ∧
      ξ (1 / 2) = 1 / 2 := by
  set θ : ℝ := π / (2 * (1 + δ))
  have hθ : 0 < θ := by positivity
  have hθ' : θ < π / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  set c : ℝ := 2 * Real.tan θ
  have hc : 0 < c := mul_pos two_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hθ hθ')
  have hA : Real.arctan (c / 2) = θ := by
    rw [show c / 2 = Real.tan θ by ring, Real.arctan_tan (by linarith) hθ']
  refine ⟨fun x => 1 / 2 + Real.arctan (c * (x - 1 / 2)) / (2 * θ), ?_, fun x => ?_, fun x => ?_,
    ?_, ?_, by simp⟩
  · exact contDiff_const.add ((Real.contDiff_arctan.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _)
  · have h := ((((hasDerivAt_id x).sub_const (1 / 2)).const_mul c).arctan.div_const
      (2 * θ)).const_add (1 / 2)
    simp only [id_eq] at h
    rw [h.deriv]
    positivity
  · have h1 := Real.arctan_lt_pi_div_two (c * (x - 1 / 2))
    have h2 := Real.neg_pi_div_two_lt_arctan (c * (x - 1 / 2))
    have e : π / 2 = θ * (1 + δ) := by
      simp only [θ]
      field_simp
    have hlo : -(1 / 2 + δ / 2) < Real.arctan (c * (x - 1 / 2)) / (2 * θ) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hhi : Real.arctan (c * (x - 1 / 2)) / (2 * θ) < 1 / 2 + δ / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  · beta_reduce
    rw [show c * (0 - 1 / 2) = -(c / 2) by ring, Real.arctan_neg, hA]
    field_simp
    ring
  · beta_reduce
    rw [show c * (1 - 1 / 2) = c / 2 by ring, hA]
    field_simp
    ring

/-- **The straightening.** -/
theorem exists_straightening {S : Set (ℂ × ℂ)} (hS : IsClosed S)
    (hseg : ∀ x ∈ Icc (0 : ℝ) 1, ((((x : ℂ), 0) : ℂ × ℂ) ∈ S ↔ x = 1)) {Ψ : ℂ → ℂ × ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (hΨ : ContDiffOn ℝ ∞ Ψ U) (hΨ0 : Ψ 0 = (1, 0))
    (hinj : Function.Injective (fderiv ℝ Ψ 0))
    (hex : ((1, 0) : ℂ × ℂ) ∉ range (fderiv ℝ Ψ 0)) (hΨS : Ψ '' U ⊆ S)
    (hnhds : ∀ V ∈ 𝓝 (0 : ℂ), Ψ '' V ∈ 𝓝[S] ((1, 0) : ℂ × ℂ)) :
    ∃ (G : ℂ × ℂ → ℂ × ℂ) (a b c : ℝ → ℝ) (u : ℂ),
      IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ G ∧ Function.Injective G ∧
      G ⁻¹' S = plane ∧ (∀ p, (G p).1 = 0 ↔ p.1 = 0) ∧
      StrictMono a ∧ StrictMono b ∧ StrictMono c ∧ a 0 = 0 ∧ a 1 = 1 ∧ b 0 = 0 ∧ c 0 = 0 ∧
      (∀ x : ℝ, G ((x : ℂ), 0) = ((a x : ℂ), 0)) ∧ ‖u‖ = 1 ∧
      ∀ p, p.1.re < 1 / 2 → G p = (⟨a p.1.re, b p.1.im⟩, u * ⟨c p.2.re, c p.2.im⟩) := by
  obtain ⟨R, R', u, hR, hR', hR'R, hRR', hRaxis, hRre, hu, hRprod, hRinj⟩ :=
    exists_turn (fderiv ℝ Ψ 0) hinj hex
  set S₁ := R ⁻¹' S
  have hS₁ : IsClosed S₁ := hS.preimage hR.continuous
  have hR1 : R' (1, 0) = (1, 0) :=
    (congrArg R' (show ((1, 0) : ℂ × ℂ) = R (1, 0) by simpa using (hRaxis 1).symm)).trans
      (hR'R _)
  have hd1 : fderiv ℝ (R' ∘ Ψ) 0 = (fderiv ℝ R' (1, 0)).comp (fderiv ℝ Ψ 0) := by
    rw [fderiv_comp 0 (hR'.differentiable (by simp) _)
      ((hΨ.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp)), hΨ0]
  obtain ⟨g, h, D, O, hD, h0D, hg, hh, hg0, hh0, hO, h1O, hOiff⟩ := exists_graph hU h0
    (Ψ := R' ∘ Ψ) (hR'.comp_contDiffOn hΨ) (by simp [hΨ0, hR1]) (by rw [hd1]; exact hRinj)
    (S := S₁) (by
      rintro _ ⟨ζ, hζ, rfl⟩
      show R (R' (Ψ ζ)) ∈ S
      rw [hRR']
      exact hΨS ⟨ζ, hζ, rfl⟩)
    (fun V hV => by
      obtain ⟨W, hW, h1W, hWS⟩ := mem_nhdsWithin.1 (hnhds V hV)
      refine mem_nhdsWithin.2 ⟨R ⁻¹' W, hW.preimage hR.continuous, ?_, fun p hp => ?_⟩
      · show R (1, 0) ∈ W
        have := hRaxis 1
        rw [Complex.ofReal_one] at this
        rwa [this]
      · obtain ⟨ζ, hζ, he⟩ := hWS ⟨hp.1, hp.2⟩
        exact ⟨ζ, hζ, by rw [Function.comp_apply, he, hR'R]⟩)
  -- a bound for the shear
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 2)
    ((contDiff_fade.continuous_deriv (by simp)).continuousOn)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  obtain ⟨r, hr, hrD⟩ : ∃ r > 0, ball (0 : ℂ) r ⊆ D ∩ {ξ | (M + 1) * |g ξ| < 1} := by
    refine Metric.mem_nhds_iff.1 (inter_mem (hD.mem_nhds h0D) ?_)
    have hc : ContinuousAt g 0 := (hg.continuousOn.continuousAt (hD.mem_nhds h0D))
    exact (continuousAt_const.mul hc.abs).eventually_lt continuousAt_const (by simp [hg0])
  set Dom : Set (ℂ × ℂ) := sideCoords ⁻¹' ball 0 r
  have hDom : IsOpen Dom := isOpen_ball.preimage sideCoords.continuous
  have hG₃ : ContDiffOn ℝ ∞ (graphShear g h) Dom := by
    have hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => fade p.1.re :=
      contDiff_fade.comp (Complex.reCLM.contDiff.comp contDiff_fst)
    have hcomp : ∀ {k : ℂ → ℝ}, ContDiffOn ℝ ∞ k D →
        ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => ((fade p.1.re * k (sideCoords p) : ℝ) : ℂ)) Dom :=
      fun {k} hk => Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hx.contDiffOn.mul (hk.comp sideCoords.contDiff.contDiffOn fun p hp => (hrD hp).1))
    exact (contDiff_fst.contDiffOn.add (hcomp hg)).prodMk (contDiff_snd.contDiffOn.add (hcomp hh))
  have hmono : ∀ ξ ∈ ball (0 : ℂ) r,
      StrictMonoOn (fun x => x + fade x * g ξ) (Icc (-1) 2) := fun ξ hξ => by
    have hd : ∀ x, HasDerivAt (fun x => x + fade x * g ξ) (1 + deriv fade x * g ξ) x := fun x =>
      (hasDerivAt_id x).add (((contDiff_fade.differentiable (by simp)) x).hasDerivAt.mul_const _)
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [(hd x).deriv]
    rw [interior_Icc] at hx
    have h1 := hM x (Ioo_subset_Icc_self hx)
    rw [Real.norm_eq_abs] at h1
    have h2 : (M + 1) * |g ξ| < 1 := (hrD hξ).2
    have h3 : |deriv fade x * g ξ| ≤ M * |g ξ| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    nlinarith [neg_abs_le (deriv fade x * g ξ), abs_nonneg (g ξ)]
  -- the axis
  have hax : ∀ x : ℝ, graphShear g h ((x : ℂ), 0) = ((x : ℂ), 0) := fun x => by
    have : sideCoords ((x : ℂ), 0) = 0 := by simp [sideCoords_apply, Complex.ext_iff]
    simp [graphShear, this, hg0, hh0]
  have hcx : Continuous fun x : ℝ => (((x : ℂ), 0) : ℂ × ℂ) := by fun_prop
  have hS0 : ∀ x : ℝ, (((x : ℂ), 0) : ℂ × ℂ) ∈ S₁ ↔ (((x : ℂ), 0) : ℂ × ℂ) ∈ S := fun x => by
    show R _ ∈ S ↔ _
    rw [hRaxis]
  obtain ⟨η, hη, hη0, hη1⟩ : ∃ η > 0, (∀ x ∈ ball (0 : ℝ) η, (((x : ℂ), 0) : ℂ × ℂ) ∉ S₁) ∧
      ∀ x ∈ ball (1 : ℝ) η, (((x : ℂ), 0) : ℂ × ℂ) ∈ O := by
    obtain ⟨η₀, h₀, hb₀⟩ := Metric.mem_nhds_iff.1 ((hS₁.isOpen_compl.preimage hcx).mem_nhds
      (x := (0 : ℝ)) fun hc => zero_ne_one ((hseg 0 (left_mem_Icc.2 zero_le_one)).1
        ((hS0 0).1 hc)))
    obtain ⟨η₁, h₁, hb₁⟩ := Metric.mem_nhds_iff.1 ((hO.preimage hcx).mem_nhds (x := (1 : ℝ))
      (by simpa using h1O))
    exact ⟨min η₀ η₁, lt_min h₀ h₁,
      fun x hx => hb₀ (ball_subset_ball (min_le_left _ _) hx),
      fun x hx => hb₁ (ball_subset_ball (min_le_right _ _) hx)⟩
  set δ := min (η / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδη : δ ≤ η / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  -- where the graph is all of `S₁`, and `x = 1` only where it is known to be the graph
  set W := (Dom ∩ graphShear g h ⁻¹' (S₁ᶜ ∪ O)) ∩
    ({p | p.1.re ≠ 1} ∪ Dom ∩ graphShear g h ⁻¹' O)
  have hW : IsOpen W :=
    (hG₃.continuousOn.isOpen_inter_preimage hDom (hS₁.isOpen_compl.union hO)).inter
      ((isOpen_ne_fun (Complex.continuous_re.comp continuous_fst) continuous_const).union
        (hG₃.continuousOn.isOpen_inter_preimage hDom hO))
  obtain ⟨ρ, hρ, hρW⟩ := (isCompact_Icc.image hcx).exists_thickening_subset_open hW
    (show (fun x : ℝ => (((x : ℂ), 0) : ℂ × ℂ)) '' Icc (-δ) (1 + δ) ⊆ W by
      rintro _ ⟨x, hx, rfl⟩
      have hxD : (((x : ℂ), 0) : ℂ × ℂ) ∈ Dom := by
        show sideCoords _ ∈ ball (0 : ℂ) r
        rw [show sideCoords ((x : ℂ), 0) = 0 by simp [sideCoords_apply, Complex.ext_iff]]
        exact mem_ball_self hr
      refine ⟨⟨hxD, ?_⟩, (em (x = 1)).elim (fun h1 => Or.inr ⟨hxD, ?_⟩) fun h1 => Or.inl h1⟩
      swap
      · beta_reduce
        rw [mem_preimage, hax]
        exact hη1 x (by rw [h1]; exact mem_ball_self hη)
      beta_reduce
      rw [mem_preimage, hax]
      by_cases hS' : (((x : ℂ), 0) : ℂ × ℂ) ∈ S₁
      · refine Or.inr (hη1 x ?_)
        rw [mem_ball, dist_eq]
        rcases lt_or_ge x 0 with hn | hn
        · refine absurd hS' (hη0 x ?_)
          rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hn]
          linarith [hx.1]
        rcases le_or_gt x 1 with hp | hp
        · rw [(hseg x ⟨hn, hp⟩).1 ((hS0 x).1 hS')]
          simpa using hη
        · rw [abs_of_pos (by linarith)]
          linarith [hx.2]
      · exact Or.inl hS')
  set ε := ρ / 8
  have hε : 0 < ε := by positivity
  obtain ⟨ξ, hξ, hξd, hξm, hξ0, hξ1, hξh⟩ := exists_axisSquash hδ
  set sq : ℝ → ℝ := fun t => ε * Real.arctan t
  have hsq : ContDiff ℝ ∞ sq := contDiff_const.mul Real.contDiff_arctan
  have hsqd : ∀ t, 0 < deriv sq t := fun t => by
    rw [((Real.hasDerivAt_arctan t).const_mul ε).deriv]
    positivity
  have hξs := strictMono_of_deriv_pos hξd
  have hsqs := strictMono_of_deriv_pos hsqd
  have hsq0 : sq 0 = 0 := by simp [sq]
  have hsqb : ∀ t, |sq t| < 2 * ε := fun t => by
    have h1 := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
    rw [show sq t = ε * Real.arctan t from rfl, abs_mul, abs_of_pos hε]
    nlinarith [Real.pi_le_four]
  set μ : ℂ × ℂ → ℂ × ℂ := fun p =>
    (⟨ξ p.1.re, sq p.1.im⟩, ⟨sq p.2.re, sq p.2.im⟩)
  have hμ : ContDiff ℝ ∞ μ := by
    have hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    have hz : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have hw : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    exact (Complex.equivRealProdCLM.symm.contDiff.comp
        ((hξ.comp hx).prodMk (hsq.comp hy))).prodMk
      (Complex.equivRealProdCLM.symm.contDiff.comp ((hsq.comp hz).prodMk (hsq.comp hw)))
  have hμW : ∀ p, μ p ∈ W := fun p => hρW <| mem_thickening_iff.2 ⟨((ξ p.1.re : ℂ), 0),
    mem_image_of_mem _ (Ioo_subset_Icc_self (hξm _)), by
      rw [dist_eq_norm, Prod.norm_def]
      have h2 : ‖(⟨sq p.2.re, sq p.2.im⟩ : ℂ)‖ ≤ |sq p.2.re| + |sq p.2.im| :=
        Complex.norm_le_abs_re_add_abs_im _
      have hερ : ε = ρ / 8 := rfl
      have h1 := Complex.norm_le_abs_re_add_abs_im ((⟨ξ p.1.re, sq p.1.im⟩ : ℂ) - ξ p.1.re)
      simp only [Complex.sub_re, Complex.ofReal_re, sub_self, abs_zero, zero_add, Complex.sub_im,
        Complex.ofReal_im, sub_zero] at h1
      refine max_lt ?_ ?_
      · show ‖(⟨ξ p.1.re, sq p.1.im⟩ : ℂ) - ξ p.1.re‖ < ρ
        linarith [hsqb p.1.im]
      · show ‖(⟨sq p.2.re, sq p.2.im⟩ : ℂ) - 0‖ < ρ
        rw [sub_zero]
        linarith [hsqb p.2.re, hsqb p.2.im, h2]⟩
  have hx12 : ∀ p : ℂ × ℂ, ξ p.1.re ∈ Icc (-1 : ℝ) 2 := fun p =>
    ⟨by linarith [(hξm p.1.re).1], by linarith [(hξm p.1.re).2]⟩
  set G := fun p => R (graphShear g h (μ p))
  have hre : ∀ p, (graphShear g h (μ p)).1.re =
      ξ p.1.re + fade (ξ p.1.re) * g (sideCoords (μ p)) := fun p => by simp [graphShear, μ]
  have hball : ∀ p, sideCoords (μ p) ∈ ball (0 : ℂ) r := fun p => (hμW p).1.1
  have hside : ∀ p, sideCoords (graphShear g h (μ p)) = sideCoords (μ p) := fun p => by
    simp [graphShear, sideCoords_apply]
  have hcd : ContDiff ℝ ∞ G := hR.comp (contDiffOn_univ.1
    (hG₃.comp hμ.contDiffOn fun p _ => (hμW p).1.1))
  have hGinj : Function.Injective G := by
    intro p q hpq
    have e := (hR'R _).symm.trans ((congrArg R' hpq).trans (hR'R _))
    have es := congrArg sideCoords e
    rw [hside, hside] at es
    have ex := congrArg (fun p : ℂ × ℂ => p.1.re) e
    simp only [hre] at ex
    rw [es] at ex
    have exx := (hmono _ (hball q)).injOn (hx12 p) (hx12 q) ex
    rw [sideCoords_apply, sideCoords_apply, Complex.ext_iff] at es
    obtain ⟨ey, ew⟩ : sq p.1.im = sq q.1.im ∧ sq p.2.im = sq q.2.im := es
    have ez : sq p.2.re = sq q.2.re := by
      have := congrArg (fun p : ℂ × ℂ => p.2.re) e
      simpa [graphShear, μ, exx, ey, ew, sideCoords_apply] using this
    exact Prod.ext (Complex.ext (hξs.injective exx) (hsqs.injective ey))
      (Complex.ext (hsqs.injective ez) (hsqs.injective ew))
  refine ⟨G, ξ, sq, sq, u, fun p => ?_, hGinj, Set.ext fun p => ?_, fun p => ?_, hξs, hsqs, hsqs,
    hξ0, hξ1, hsq0, hsq0, fun x => ?_, hu, fun p hp => ?_⟩
  · -- the differential has no kernel
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y =>
        contMDiffAt_iff_contDiffAt.2 hcd.contDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    suffices hker : ∀ v, fderiv ℝ G p v = 0 → v = 0 by
      have hi : Function.Injective (fderiv ℝ G p) := fun v w hvw =>
        sub_eq_zero.1 (hker _ (by rw [map_sub, hvw, sub_self]))
      exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ G p).toLinearMap) hi⟩
    intro v hv
    have hQ : DifferentiableAt ℝ (fun q => graphShear g h (μ q)) p :=
      ((contDiffOn_univ.1 (hG₃.comp hμ.contDiffOn fun p _ => (hμW p).1.1)).differentiable
        (by simp)) p
    have hQv : fderiv ℝ (fun q => graphShear g h (μ q)) p v = 0 := by
      have e : (fun q => graphShear g h (μ q)) = R' ∘ G := funext fun q => (hR'R _).symm
      rw [e, fderiv_comp p (hR'.differentiable (by simp) _) ((hcd.differentiable (by simp)) p)]
      simp [hv]
    -- read off one coordinate after another
    have key : ∀ L : ℂ × ℂ →L[ℝ] ℝ, ∀ d : ℂ × ℂ →L[ℝ] ℝ,
        HasFDerivAt (fun q => L (graphShear g h (μ q))) d p → d v = 0 := fun L d hd => by
      rw [hd.unique (L.hasFDerivAt.comp p hQ.hasFDerivAt)]
      simp [hQv]
    have hc : ∀ (k : ℝ → ℝ) (L : ℂ × ℂ →L[ℝ] ℝ), ContDiff ℝ ∞ k →
        HasFDerivAt (fun q => k (L q)) (deriv k (L p) • L) p := fun k L hk =>
      ((hk.differentiable (by simp)) (L p)).hasDerivAt.comp_hasFDerivAt p L.hasFDerivAt
    let cx : ℂ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
    let cy : ℂ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
    let cz : ℂ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
    let cw : ℂ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
    have vy : cy v = 0 := by
      have := key cy _ ((hc sq cy hsq).congr_of_eventuallyEq
        (Eventually.of_forall fun q => by simp [cy, graphShear, μ]))
      simpa [(hsqd _).ne'] using this
    have vw : cw v = 0 := by
      have := key cw _ ((hc sq cw hsq).congr_of_eventuallyEq
        (Eventually.of_forall fun q => by simp [cw, graphShear, μ]))
      simpa [(hsqd _).ne'] using this
    -- the coordinate `s` of the base and its derivative along `v`
    let s : ℂ × ℂ → ℂ := fun q => ⟨sq (cy q), sq (cw q)⟩
    have hs : HasFDerivAt s ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
        ((deriv sq (cy p) • cy).prod (deriv sq (cw p) • cw))) p :=
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp p
        ((hc sq cy hsq).prodMk (hc sq cw hsq))
    have hs0 : ((deriv sq (cy p) • cy).prod (deriv sq (cw p) • cw)) v = 0 :=
      Prod.ext (by simp [vy]) (by simp [vw])
    have hsp : s p ∈ D := by
      have : sideCoords (μ p) = s p := by simp [s, sideCoords_apply, cy, cw, μ]
      exact this ▸ (hrD (hball p)).1
    have hgk : ∀ k : ℂ → ℝ, ContDiffOn ℝ ∞ k D →
        HasFDerivAt (fun q => fade (ξ (cx q)) * k (s q))
          (fade (ξ (cx p)) • ((fderiv ℝ k (s p)).comp
            ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
              ((deriv sq (cy p) • cy).prod (deriv sq (cw p) • cw)))) +
            k (s p) • (deriv (fade ∘ ξ) (cx p) • cx)) p := fun k hk =>
      (hc (fade ∘ ξ) cx (contDiff_fade.comp hξ)).mul
        ((((hk.contDiffAt (hD.mem_nhds hsp)).differentiableAt (by simp)).hasFDerivAt).comp p hs)
    have vx : cx v = 0 := by
      have := key cx _ (((hc ξ cx hξ).add (hgk g hg)).congr_of_eventuallyEq
        (Eventually.of_forall fun q => by simp [cx, cy, cw, s, graphShear, μ, sideCoords_apply]))
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hs0,
        map_zero, mul_zero, zero_add] at this
      have hd : deriv (fade ∘ ξ) (cx p) = deriv fade (ξ (cx p)) * deriv ξ (cx p) :=
        deriv_comp _ ((contDiff_fade.differentiable (by simp)) _)
          ((hξ.differentiable (by simp)) _)
      rw [hd] at this
      have hne : deriv ξ (cx p) * (1 + g (s p) * deriv fade (ξ (cx p))) ≠ 0 := by
        refine mul_ne_zero (hξd _).ne' (ne_of_gt ?_)
        have h1 := hM _ (hx12 p)
        rw [Real.norm_eq_abs] at h1
        have h2 : (M + 1) * |g (s p)| < 1 := by
          have : sideCoords (μ p) = s p := by simp [s, sideCoords_apply, cy, cw, μ]
          exact this ▸ (hrD (hball p)).2
        have h3 : |g (s p) * deriv fade (ξ p.1.re)| ≤ |g (s p)| * M := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        show 0 < 1 + g (s p) * deriv fade (ξ p.1.re)
        nlinarith [neg_abs_le (g (s p) * deriv fade (ξ p.1.re)), abs_nonneg (g (s p))]
      exact (mul_eq_zero.1 (show deriv ξ (cx p) * (1 + g (s p) * deriv fade (ξ (cx p))) * cx v = 0
        by linear_combination this)).resolve_left hne
    have vz : cz v = 0 := by
      have := key cz _ (((hc sq cz hsq).add (hgk h hh)).congr_of_eventuallyEq
        (Eventually.of_forall fun q => by
          simp [cx, cy, cz, cw, s, graphShear, μ, sideCoords_apply]))
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hs0,
        map_zero, mul_zero, vx, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (hsqd _).ne'
    exact Prod.ext (Complex.ext vx vy) (Complex.ext vz vw)
  · have hmemS : graphShear g h (μ p) ∈ S₁ ↔ ξ p.1.re = 1 ∧ sq p.2.re = 0 := by
      have hmono' := hmono _ (hball p)
      constructor
      · intro hp
        have hp' := ((hOiff _ (((hμW p).1.2).resolve_left fun hn => hn hp)).2).1 hp
        rw [hside, hre] at hp'
        have h1 : ξ p.1.re = 1 := hmono'.injOn (hx12 p) ⟨by norm_num, by norm_num⟩
          (by simpa [fade_of_le' (show (3 / 4 : ℝ) ≤ 1 by norm_num)] using hp'.1)
        exact ⟨h1, by simpa [graphShear, μ, h1, fade_of_le' (show (3 / 4 : ℝ) ≤ 1 by norm_num)]
          using hp'.2⟩
      · rintro ⟨h1, h2⟩
        have hf : fade 1 = 1 := fade_of_le' (by norm_num)
        have hmem : graphShear g h (μ p) ∈ O :=
          ((hμW p).2.resolve_left fun hne => hne h1).2
        refine ((hOiff _ hmem).2).2 ?_
        rw [hside]
        exact ⟨by simp [graphShear, μ, h1, hf], by simp [graphShear, μ, h1, h2, hf]⟩
    show R (graphShear g h (μ p)) ∈ S ↔ _
    rw [show (R (graphShear g h (μ p)) ∈ S) = (graphShear g h (μ p) ∈ S₁) from rfl, hmemS]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hsqs.injective (h2.trans hsq0.symm), hξs.injective (h1.trans hξ1.symm)⟩
    · rintro ⟨hz, hx⟩
      exact ⟨by rw [hx, hξ1], by rw [hz, hsq0]⟩
  · have hmono' := hmono _ (hball p)
    constructor
    · intro hp
      have h1 : ξ p.1.re + fade (ξ p.1.re) * g (sideCoords (μ p)) = 0 := by
        rw [← hre, ← hRre]
        exact (congrArg Complex.re hp :)
      have h2 : ξ p.1.re = 0 := hmono'.injOn (hx12 p) ⟨by norm_num, by norm_num⟩
        (by simpa [fade_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)] using h1)
      have h3 : p.1.re = 0 := hξs.injective (h2.trans hξ0.symm)
      have hG : G p = (⟨0, sq p.1.im⟩, u * ⟨sq p.2.re, sq p.2.im⟩) := by
        show R _ = _
        rw [hRprod _ (by rw [hre, h2, fade_of_le (by norm_num)]; norm_num)]
        simp [graphShear, μ, h2, fade_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      rw [hG] at hp
      exact Complex.ext h3 (hsqs.injective ((congrArg Complex.im hp).trans hsq0.symm))
    · intro hp
      have h2 : ξ p.1.re = 0 := by rw [hp, Complex.zero_re, hξ0]
      show (R _).1 = 0
      rw [hRprod _ (by rw [hre, h2, fade_of_le (by norm_num)]; norm_num)]
      simp [graphShear, μ, hp, hξ0, hsq0, fade_of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num),
        Complex.ext_iff]
  · show R (graphShear g h (μ ((x : ℂ), 0))) = _
    rw [show μ ((x : ℂ), 0) = ((ξ x : ℂ), 0) by simp [μ, hsq0, Complex.ext_iff], hax, hRaxis]
  · have h1 : ξ p.1.re < 1 / 2 := hξh ▸ hξs hp
    show R _ = _
    rw [hRprod _ (by rw [hre, fade_of_le h1.le]; simpa using h1)]
    simp [graphShear, μ, fade_of_le h1.le]

end SimplyConnectedFour.Finger
