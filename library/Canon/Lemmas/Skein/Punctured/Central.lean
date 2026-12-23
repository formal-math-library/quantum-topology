/-
The class of the loop round the puncture is central.
-/
import Canon.Lemmas.Skein.Punctured.Cover
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.ModuleLift
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The class of the loop round the puncture is central

The loop round the puncture of the once-punctured torus is the image of the circle of radius
`1 / (2π)` about the origin of the plane.  Shrinking the radius moves the loop through simple
closed curves, so its class in the skein algebra is the class of the image of every circle of
radius less than `1 / 2`.  A framed link of the thickened surface is compact, so it lies over a
compact part of the surface, which misses the images of all small enough circles.  Hence the
class of the loop commutes with the class of every framed link, and these classes span the skein
algebra.

## Main results

* `Skein.Punctured.punctureClass_eq_mk_punctureLink`: the class of the loop round the puncture
  is the class of the vertical band over the image of a circle of radius less than `1 / 2`.
* `Skein.Punctured.punctureClass_mem_center`: the class of the loop round the puncture is
  central in the skein algebra.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- The circle of radius `r` about the origin of the plane, run through with period `2π`. -/
def punctureCircle (r t : ℝ) : ℝ × ℝ :=
  r • (Real.cos t, Real.sin t)

/-- The circles about the origin depend smoothly on the radius and on the angle together. -/
theorem contDiff_punctureCircle {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => punctureCircle (ρ p.1) p.2 :=
  (hρ.comp contDiff_fst).smul
    ((Real.contDiff_cos.comp contDiff_snd).prodMk (Real.contDiff_sin.comp contDiff_snd))

/-- A circle about the origin is a smooth curve. -/
theorem contDiff_punctureCircle_right (r : ℝ) : ContDiff ℝ ∞ (punctureCircle r) :=
  (Real.contDiff_cos.prodMk Real.contDiff_sin).const_smul r

/-- A circle about the origin has period `2π`. -/
theorem punctureCircle_add_two_pi (r t : ℝ) :
    punctureCircle r (t + 2 * Real.pi) = punctureCircle r t := by
  rw [punctureCircle, punctureCircle, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of a circle of positive radius about the origin vanishes nowhere. -/
theorem deriv_punctureCircle_ne_zero {r : ℝ} (h0 : 0 < r) (t : ℝ) :
    deriv (punctureCircle r) t ≠ 0 := by
  have h : HasDerivAt (punctureCircle r) (r • (-Real.sin t, Real.cos t)) t :=
    HasDerivAt.const_smul r (HasDerivAt.prodMk (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t))
  rw [h.deriv]
  intro h'
  have h1 : r * -Real.sin t = 0 := congrArg Prod.fst h'
  have h2 : r * Real.cos t = 0 := congrArg Prod.snd h'
  have h3 : Real.sin t = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h h0.ne'
    · exact neg_eq_zero.1 h
  have h4 : Real.cos t = 0 := (mul_eq_zero.1 h2).resolve_left h0.ne'
  have h5 := Real.sin_sq_add_cos_sq t
  rw [h3, h4] at h5
  norm_num at h5

/-- A circle of radius less than `1` about the origin does not meet the lattice. -/
theorem punctureCircle_notMem_lattice {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (t : ℝ) :
    punctureCircle r t ∉ lattice := by
  rintro ⟨⟨m, n⟩, h⟩
  have hm : (m : ℝ) = r * Real.cos t := congrArg Prod.fst h
  have hn : (n : ℝ) = r * Real.sin t := congrArg Prod.snd h
  have hm0 : m = 0 := by
    have : |(m : ℝ)| < 1 := by
      rw [hm, abs_mul, abs_of_pos h0]
      nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.cos t)]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  have hn0 : n = 0 := by
    have : |(n : ℝ)| < 1 := by
      rw [hn, abs_mul, abs_of_pos h0]
      nlinarith [Real.abs_sin_le_one t, abs_nonneg (Real.sin t)]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hm0, Int.cast_zero] at hm
  rw [hn0, Int.cast_zero] at hn
  have h3 : Real.cos t = 0 := (mul_eq_zero.1 hm.symm).resolve_left h0.ne'
  have h4 : Real.sin t = 0 := (mul_eq_zero.1 hn.symm).resolve_left h0.ne'
  have h5 := Real.sin_sq_add_cos_sq t
  rw [h3, h4] at h5
  norm_num at h5

/-- Two points of a circle of radius less than `1 / 2` about the origin differ by a lattice
vector only if their angles differ by a multiple of `2π`. -/
theorem exists_sub_eq_of_punctureCircle_sub_mem {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 2) {s t : ℝ}
    (h : punctureCircle r s - punctureCircle r t ∈ lattice) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨⟨m, n⟩, h⟩ := h
  have hm : (m : ℝ) = r * Real.cos s - r * Real.cos t := congrArg Prod.fst h
  have hn : (n : ℝ) = r * Real.sin s - r * Real.sin t := congrArg Prod.snd h
  have hm0 : m = 0 := by
    have : |(m : ℝ)| < 1 := by
      rw [hm, abs_lt]
      constructor <;> nlinarith [Real.neg_one_le_cos s, Real.cos_le_one s, Real.neg_one_le_cos t,
        Real.cos_le_one t]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  have hn0 : n = 0 := by
    have : |(n : ℝ)| < 1 := by
      rw [hn, abs_lt]
      constructor <;> nlinarith [Real.neg_one_le_sin s, Real.sin_le_one s, Real.neg_one_le_sin t,
        Real.sin_le_one t]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hm0, Int.cast_zero, ← mul_sub] at hm
  rw [hn0, Int.cast_zero, ← mul_sub] at hn
  have h3 : Real.cos s = Real.cos t :=
    sub_eq_zero.1 ((mul_eq_zero.1 hm.symm).resolve_left h0.ne')
  have h4 : Real.sin s = Real.sin t :=
    sub_eq_zero.1 ((mul_eq_zero.1 hn.symm).resolve_left h0.ne')
  have h5 : Real.cos (s - t) = 1 := by
    rw [Real.cos_sub, h3, h4]
    nlinarith [Real.sin_sq_add_cos_sq t]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h5
  exact ⟨k, hk.symm⟩

/-- The image in the punctured torus of the circle of radius `r` about the origin, for
`0 < r < 1 / 2`: a link with one component. -/
def punctureLink {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 2) :
    Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1 where
  toFun _ t := proj (punctureCircle r t)
  contMDiff' _ := contMDiff_proj_comp (contDiff_punctureCircle_right r).contMDiff
    (punctureCircle_notMem_lattice h0 (by linarith))
  periodic' _ t := congrArg proj (punctureCircle_add_two_pi r t)
  mfderiv_ne_zero' _ t h := by
    have hinj := (injective_mfderiv_proj_comp_iff (contDiff_punctureCircle_right r)
      (punctureCircle_notMem_lattice h0 (by linarith)) t).2 (deriv_punctureCircle_ne_zero h0 t)
    rw [h] at hinj
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (hinj (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) rfl)
  injective' i j s t h := ⟨Subsingleton.elim i j, exists_sub_eq_of_punctureCircle_sub_mem h0 h1
    ((proj_eq_proj_iff (punctureCircle_notMem_lattice h0 (by linarith) s)
      (punctureCircle_notMem_lattice h0 (by linarith) t)).1 h)⟩

/-- The link `Skein.Punctured.punctureLink` covers the image of the circle. -/
theorem carrier_punctureLink {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 2) :
    (punctureLink h0 h1).carrier = range fun t => proj (punctureCircle r t) := by
  unfold Knot.Link.carrier
  exact iUnion_const (ι := Fin 1) (range fun t => proj (punctureCircle r t))

/-- The loop round the puncture covers the image of the circle of radius `1 / (2π)`. -/
theorem pSet_punctureLoop :
    pSet ![punctureLoop] = range fun t => proj (punctureCircle (1 / (2 * Real.pi)) t) := by
  have h : (fun s => proj (punctureLoop s)) =
      (fun t => proj (punctureCircle (1 / (2 * Real.pi)) t)) ∘ fun s => 2 * Real.pi * s := rfl
  have hs : Function.Surjective fun s : ℝ => 2 * Real.pi * s :=
    mul_left_surjective₀ (by positivity)
  simp only [pSet, Matrix.cons_val_fin_one]
  rw [iUnion_const, h, hs.range_comp]

/-- A smooth path of radii from `1 / (2π)` to `r`, which stays between the two. -/
def punctureRadius (r u : ℝ) : ℝ :=
  (1 - Real.smoothTransition u) * (1 / (2 * Real.pi)) + Real.smoothTransition u * r

/-- The path of radii is smooth. -/
theorem contDiff_punctureRadius (r : ℝ) : ContDiff ℝ ∞ (punctureRadius r) :=
  ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
    (Real.smoothTransition.contDiff.mul contDiff_const)

/-- The path of radii starts at `1 / (2π)`. -/
theorem punctureRadius_zero (r : ℝ) : punctureRadius r 0 = 1 / (2 * Real.pi) := by
  simp [punctureRadius]

/-- The path of radii ends at `r`. -/
theorem punctureRadius_one (r : ℝ) : punctureRadius r 1 = r := by
  simp [punctureRadius]

/-- The path of radii to a radius between `0` and `1 / 2` stays between `0` and `1 / 2`. -/
theorem punctureRadius_mem_Ioo {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 2) (u : ℝ) :
    punctureRadius r u ∈ Ioo (0 : ℝ) (1 / 2) := by
  have ha : 1 / (2 * Real.pi) ∈ Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.two_le_pi]
  exact convex_Ioo (0 : ℝ) (1 / 2) ha ⟨h0, h1⟩
    (sub_nonneg.2 (Real.smoothTransition.le_one u)) (Real.smoothTransition.nonneg u) (by ring)

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of the loop round the puncture is the class of the vertical band over the image of
any circle of radius less than `1 / 2` about the origin. -/
theorem punctureClass_eq_mk_punctureLink {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 2) :
    punctureClass o' R A = SkeinModule.mk (thickenedOrientation o') R A
      (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        ((punctureLink h0 h1).carrier ×ˢ Icc (-1 : ℝ) 1)) := by
  have hρ := punctureRadius_mem_Ioo h0 h1
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun p : ℝ × ℝ => punctureCircle (punctureRadius r p.1) p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_punctureCircle (contDiff_punctureRadius r)).contMDiff
  have key := SkeinModule.mk_ofSet_eq_of_link_family (thickenedOrientation o') R A
    (Φ := fun u => punctureLink (hρ u).1 (hρ u).2)
    (fun _ => contMDiff_proj_comp hsm fun p =>
      punctureCircle_notMem_lattice (hρ p.1).1 (by linarith [(hρ p.1).2]) p.2)
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) (a := -1) (b := 1) (by norm_num)
  rw [carrier_punctureLink, carrier_punctureLink, punctureRadius_zero, punctureRadius_one,
    ← pSet_punctureLoop] at key
  rw [carrier_punctureLink, punctureClass, pClass_eq_mk_ofSet]
  exact key

/-- A framed link of the thickened punctured torus stays away from the puncture: the part of the
surface under it misses the images of all small enough circles about the origin. -/
theorem exists_forall_proj_punctureCircle_notMem
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)) :
    ∃ ε > 0, ∀ r, 0 < r → r < ε → ∀ t,
      proj (punctureCircle r t) ∉ Prod.fst '' (L : Set (Surface.puncturedTorus × ℝ)) := by
  set K : Set (Circle × Circle) :=
    Subtype.val '' (Prod.fst '' (L : Set (Surface.puncturedTorus × ℝ)))
  have hKc : IsCompact K := (L.isCompact_coe.image continuous_fst).image continuous_subtype_val
  have h1K : (1 : Circle × Circle) ∉ K := by
    rintro ⟨x, -, hx⟩
    exact x.2 hx
  have hcont : Continuous pexp :=
    (SmoothCover.contMDiff_torus (n := 0)).continuous.comp (continuous_const_smul _)
  have hp0 : pexp 0 = 1 := by
    simp [pexp, SmoothCover.torus_apply, Prod.one_eq_mk]
  have hnhds : pexp ⁻¹' Kᶜ ∈ nhds (0 : ℝ × ℝ) :=
    (hKc.isClosed.isOpen_compl.preimage hcont).mem_nhds (by simpa [hp0] using h1K)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨min ε 1, lt_min hε one_pos, fun r h0 hr t => ?_⟩
  have hnl := punctureCircle_notMem_lattice h0 (hr.trans_le (min_le_right _ _)) t
  have hmem : punctureCircle r t ∈ Metric.ball (0 : ℝ × ℝ) ε := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    refine max_lt ?_ ?_
    · calc ‖r * Real.cos t‖ ≤ r := by
            rw [norm_mul, Real.norm_of_nonneg h0.le]
            exact mul_le_of_le_one_right h0.le (Real.abs_cos_le_one t)
        _ < ε := hr.trans_le (min_le_left _ _)
    · calc ‖r * Real.sin t‖ ≤ r := by
            rw [norm_mul, Real.norm_of_nonneg h0.le]
            exact mul_le_of_le_one_right h0.le (Real.abs_sin_le_one t)
        _ < ε := hr.trans_le (min_le_left _ _)
  have hne : pexp (punctureCircle r t) ∈ Surface.puncturedTorus := by
    intro h
    rw [← hp0, pexp, pexp, SmoothCover.torus_eq_iff] at h
    obtain ⟨m, k, hm, hk⟩ := h
    refine hnl ⟨(m, k), Prod.ext ?_ ?_⟩
    · have : 2 * Real.pi * (punctureCircle r t).1 = m * (2 * Real.pi) := by simpa using hm
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      change (m : ℝ) = (punctureCircle r t).1
      exact mul_right_cancel₀ hpi (by linarith)
    · have : 2 * Real.pi * (punctureCircle r t).2 = k * (2 * Real.pi) := by simpa using hk
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      change (k : ℝ) = (punctureCircle r t).2
      exact mul_right_cancel₀ hpi (by linarith)
  intro hx
  have hval : (proj (punctureCircle r t) : Circle × Circle) = pexp (punctureCircle r t) := by
    rw [proj, dif_pos hne]
  exact hball hmem (hval ▸ mem_image_of_mem _ hx)

set_option maxSynthPendingDepth 3 in
/-- The class of the loop round the puncture is central. -/
theorem punctureClass_mem_center :
    punctureClass o' R A ∈ Subalgebra.center R (SkeinAlgebra o' R A) := by
  rw [Subalgebra.mem_center_iff]
  intro b
  have hb : b ∈ Submodule.span R (range (SkeinModule.mk (thickenedOrientation o') R A)) := by
    rw [SkeinModule.span_range_mk]
    exact Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, rfl⟩ := hx
    obtain ⟨ε, hε, h⟩ := exists_forall_proj_punctureCircle_notMem L
    have h0 : 0 < min (ε / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
    have h1 : min (ε / 2) (1 / 4) < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    have h2 : min (ε / 2) (1 / 4) < ε := (min_le_left _ _).trans_lt (by linarith)
    rw [punctureClass_eq_mk_punctureLink o' R A h0 h1]
    refine (SkeinAlgebra.commute_mk_of_disjoint o' R A (disjoint_left.2 fun x hx hx' => ?_)).eq
    have hx'' := ((image_mono (FramedLink.coe_ofSet_subset _)).trans
      (fst_image_prod_subset _ _)) hx'
    rw [carrier_punctureLink] at hx''
    obtain ⟨t, rfl⟩ := hx''
    exact h _ h0 h2 t hx
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

end Skein.Punctured
