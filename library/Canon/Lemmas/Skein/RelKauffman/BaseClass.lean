/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.StandardRectangles
import Canon.Lemmas.Skein.RelKauffman.GatedGerm
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.QuotientModule
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Box
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.RectIsotopy
import Canon.Lemmas.Skein.RelKauffman.BaseArcs
import Canon.Lemmas.Skein.RelKauffman.CanonBand

/-!
# The class of a gated family with standard bands

The cut of a gated family whose arcs are standard bands, and whose bands without window lie in
a box below them, has in the quotient module of the cylinder a class which is a multiple of the
class of the standard rectangles of a matching: the matching of the framed points by the arcs.

## Main definitions

* `Skein.RelKauffmanCylinder.IsEndDiffeo`: the diffeomorphisms of the rectangle
  `[0, 1] × [-1, 1]` which keep the two ends, or exchange them and turn them over.

## Main results

* `Skein.RelKauffmanCylinder.relIsotopic_arcSet_profile`: making the rectangles of a relative
  link thinner gives an isotopic relative link.
* `Skein.RelKauffmanCylinder.isRelLinkParam_comp_endDiffeo`: the rectangles of a relative link
  may be renumbered and reparametrised.
* `Skein.RelKauffmanCylinder.IsGated.exists_arc_param`: an arc of a gated family with standard
  bands is a standard rectangle, reparametrised lengthwise and made thinner.
* `Skein.RelKauffmanCylinder.exists_smul_of_isCanonForm`: the class of a gated family with
  standard bands.
-/

open scoped Manifold ContDiff Topology

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

/-- Rectangles that agree on the rectangle `[0, 1] × [-1, 1]` sweep out the same set. -/
private theorem arcSet_congr {m : ℕ} {a a' : Fin m → ℝ × ℝ → E3}
    (h : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p = a' j p) : arcSet a = arcSet a' := by
  ext x
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨j, s, t, hs0, hs1, ht, (h j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩).symm⟩
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    exact ⟨j, s, t, hs0, hs1, ht, h j (s, t) ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩⟩

/-! ### Thinner rectangles -/

/-- The width of the `u`-th member of the family which makes a rectangle thinner by the profile
`P`: the convex combination of `1` and `P y`, the weight running smoothly from `0` to `1` while
`u` runs from `0` to `1`, and staying there outside. -/
def profileWidth (P : ℝ → ℝ) (u y : ℝ) : ℝ := 1 - Real.smoothTransition u * (1 - P y)

/-- At the time `0` the width is `1`. -/
theorem profileWidth_zero (P : ℝ → ℝ) (y : ℝ) : profileWidth P 0 y = 1 := by
  rw [profileWidth, Real.smoothTransition.zero, zero_mul, sub_zero]

/-- At the time `1` the width is the profile. -/
theorem profileWidth_one (P : ℝ → ℝ) (y : ℝ) : profileWidth P 1 y = P y := by
  rw [profileWidth, Real.smoothTransition.one, one_mul, sub_sub_cancel]

/-- Where the profile is `1`, the width is `1` at all times. -/
theorem profileWidth_of_eq_one {P : ℝ → ℝ} {y : ℝ} (h : P y = 1) (u : ℝ) :
    profileWidth P u y = 1 := by
  rw [profileWidth, h, sub_self, mul_zero, sub_zero]

/-- If the profile has its values in `(0, 1]`, so has the width at all times. -/
theorem profileWidth_mem {P : ℝ → ℝ} (hP : ∀ y, 0 < P y ∧ P y ≤ 1) (u y : ℝ) :
    0 < profileWidth P u y ∧ profileWidth P u y ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg u
  have h1 := Real.smoothTransition.le_one u
  obtain ⟨hp0, hp1⟩ := hP y
  rw [profileWidth]
  constructor <;> nlinarith

/-- The width is smooth in the time and the parameter. -/
theorem contDiff_profileWidth {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => profileWidth P q.1 q.2 :=
  contDiff_const.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (contDiff_const.sub (hP.comp contDiff_snd)))

/-- Making the rectangle `[0, 1] × [-1, 1]` thinner by a width in `(0, 1]` maps it into
itself. -/
theorem mk_mul_mem_rect {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    (p.1, c * p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨h1, by nlinarith, by nlinarith⟩

/-- The map `(y, t) ↦ (y, c(y) t)` of the plane has injective derivative where the width `c`
does not vanish. -/
theorem injective_fderiv_mk_mul {c : ℝ → ℝ} (hc : Differentiable ℝ c) {p : ℝ × ℝ}
    (hp : c p.1 ≠ 0) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => (q.1, c q.1 * q.2)) p) := by
  have hf : Differentiable ℝ fun q : ℝ × ℝ => c q.1 * q.2 :=
    (hc.comp differentiable_fst).mul differentiable_snd
  refine RectIsotopy.injective_fderiv_prodMk_fst (hf p) ?_
  have h1 := RectIsotopy.hasDerivAt_comp_mk_right (hf p)
  have h2 : HasDerivAt (fun t : ℝ => c p.1 * t) (c p.1) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul (c p.1)
  rw [h1.unique h2]
  exact hp

/-- **Thinner rectangles.**  If the rectangles of a parametrisation of a relative link of the
cylinder are made thinner by widths `c j y` in `(0, 1]` which are `1` at both ends, the result is
a parametrisation of a relative link with the same annuli and the same framed points. -/
theorem isRelLinkParam_mk_mul {k n m : ℕ} {ξ : Fin k → ℝ → E3} {b : Fin n → ℝ × ℝ → E3}
    {a : Fin m → ℝ × ℝ → E3} (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) {c : Fin m → ℝ → ℝ}
    (hc : ∀ j, ContDiff ℝ ∞ (c j)) (hc01 : ∀ j y, 0 < c j y ∧ c j y ≤ 1)
    (hc0 : ∀ j, c j 0 = 1) (hc1 : ∀ j, c j 1 = 1) :
    IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b fun j (p : ℝ × ℝ) => a j (p.1, c j p.1 * p.2) := by
  have hmaps : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (p.1, c j p.1 * p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun j p hp =>
    mk_mul_mem_rect (hc01 j p.1).1 (hc01 j p.1).2 hp
  have hρ : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, c j q.1 * q.2) := fun j =>
    contDiff_fst.prodMk (((hc j).comp contDiff_fst).mul contDiff_snd)
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  obtain ⟨hb, hbi, hsm, hder, hinj, hba, hN, hends, hall⟩ := id h
  refine ⟨hb, hbi, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' heq => ?_,
    fun i j s t ht p hp => hba i j s t ht _ (hmaps j p hp), fun j p hp => hN j _ (hmaps j p hp),
    fun j => ?_, fun i => ?_⟩
  · exact contMDiffOn_iff_contDiffOn.2
      ((contMDiffOn_iff_contDiffOn.1 (hsm j)).comp (hρ j).contDiffOn (hmaps j))
  · rw [mfderivWithin_eq_fderivWithin]
    have h1 : HasFDerivWithinAt (fun p : ℝ × ℝ => a j (p.1, c j p.1 * p.2))
        ((fderivWithin ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (p.1, c j p.1 * p.2)).comp
          (fderiv ℝ (fun q : ℝ × ℝ => (q.1, c j q.1 * q.2)) p))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      (((contMDiffOn_iff_contDiffOn.1 (hsm j)).differentiableOn (by simp)) _
        (hmaps j p hp)).hasFDerivWithinAt.comp p
        (((hρ j).differentiable (by simp)) p).hasFDerivAt.hasFDerivWithinAt (hmaps j)
    rw [h1.fderivWithin (huniq p hp)]
    have h2 := hder j _ (hmaps j p hp)
    rw [mfderivWithin_eq_fderivWithin] at h2
    exact h2.comp (injective_fderiv_mk_mul ((hc j).differentiable (by simp))
      (hc01 j p.1).1.ne')
  · obtain ⟨hj, h3⟩ := hinj j j' _ (hmaps j p hp) _ (hmaps j' p' hp') heq
    subst hj
    have h4 : p.1 = p'.1 := (Prod.mk.inj h3).1
    have h5 : c j p.1 * p.2 = c j p'.1 * p'.2 := (Prod.mk.inj h3).2
    rw [← h4] at h5
    exact ⟨rfl, Prod.ext h4 (mul_left_cancel₀ (hc01 j p.1).1.ne' h5)⟩
  · obtain ⟨i, i', hii⟩ := hends j
    refine ⟨i, i', fun t ht => ?_⟩
    show a j (0, c j 0 * t) = ξ i (-t) ∧ a j (1, c j 1 * t) = ξ i' t
    rw [hc0, hc1, one_mul]
    exact hii t ht
  · obtain ⟨j, hj⟩ := hall i
    refine ⟨j, ?_⟩
    show a j (0, c j 0 * 0) = ξ i 0 ∨ a j (1, c j 1 * 0) = ξ i 0
    rw [mul_zero, mul_zero]
    exact hj

/-- **Thinner rectangles are isotopic.**  If the rectangles of a relative link without
annuli are made thinner by smooth profiles with values in `(0, 1]` which are `1` at both ends, the
result is an isotopic relative link: the widths `(1 - u) + u P j y` join the two. -/
theorem relIsotopic_arcSet_profile {k m : ℕ} {ξ : Fin k → ℝ → E3} {b : Fin m → ℝ × ℝ → E3}
    (hb : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (fun i : Fin 0 => i.elim0) b) {P : Fin m → ℝ → ℝ}
    (hP : ∀ j, ContDiff ℝ ∞ (P j)) (hP01 : ∀ j y, 0 < P j y ∧ P j y ≤ 1)
    (hP0 : ∀ j, P j 0 = 1) (hP1 : ∀ j, P j 1 = 1) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ (arcSet b)
      (arcSet fun j (p : ℝ × ℝ) => b j (p.1, P j p.1 * p.2)) := by
  have hband : bandSet (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ × ℝ → E3) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  refine ⟨0, m, fun _ i => i.elim0,
    fun u j (p : ℝ × ℝ) => b j (p.1, profileWidth (P j) u p.1 * p.2), fun i => i.elim0,
    fun j => ?_, fun u _ => ?_, ?_, ?_⟩
  · have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        (q.2.1, profileWidth (P j) q.1 q.2.1 * q.2.2) :=
      (contDiff_fst.comp contDiff_snd).prodMk
        (((contDiff_profileWidth (hP j)).comp
          (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul
          (contDiff_snd.comp contDiff_snd))
    exact ((contMDiffOn_iff_contDiffOn.1 (hb.2.2.1 j)).comp hρ.contDiffOn fun q hq =>
      mk_mul_mem_rect (profileWidth_mem (hP01 j) q.1 q.2.1).1
        (profileWidth_mem (hP01 j) q.1 q.2.1).2 hq.2).contMDiffOn
  · exact isRelLinkParam_mk_mul hb
      (fun j => (contDiff_profileWidth (hP j)).comp (contDiff_const.prodMk contDiff_id))
      (fun j y => profileWidth_mem (hP01 j) u y)
      (fun j => profileWidth_of_eq_one (hP0 j) u) fun j => profileWidth_of_eq_one (hP1 j) u
  · rw [hband, Set.empty_union]
    congr 1
    funext j p
    show b j p = b j (p.1, profileWidth (P j) 0 p.1 * p.2)
    rw [profileWidth_zero, one_mul]
  · rw [hband, Set.empty_union]
    congr 1
    funext j p
    show b j (p.1, P j p.1 * p.2) = b j (p.1, profileWidth (P j) 1 p.1 * p.2)
    rw [profileWidth_one]

/-! ### The standard framed points -/

section StdPts

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ}

/-- The standard framed points are smooth curves. -/
theorem contDiff_stdPts (θ : Fin (2 * n) → ℝ) (w : ℝ) (i : Fin (2 * n)) :
    ContDiff ℝ ∞ (stdPts θ w i) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simp only [stdPts, collar, Fin.zero_eta, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero]
    fun_prop
  · simp only [stdPts, collar, Fin.mk_one, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    fun_prop
  · simpa [stdPts, collar] using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (1 / 2 : ℝ))

/-- Two points of standard framed points coincide only if they are the same point of the same
framed point. -/
theorem IsStdAngles.stdPts_inj (hθ : IsStdAngles θ w) {i j : Fin (2 * n)} {t t' : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (h : stdPts θ w i t = stdPts θ w j t') : i = j ∧ t = t' := by
  have e0 := congrArg (fun p : E3 => p 0) h
  have e1 := congrArg (fun p : E3 => p 1) h
  simp only [stdPts, collar_apply_zero, collar_apply_one, one_mul] at e0 e1
  obtain ⟨z, hz⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj e0 e1)
  have hw := hθ.pos
  have hπ := Real.pi_pos
  have h1 : w * (t - t') ≤ 2 * w := by nlinarith [ht.2, ht'.1]
  have h2 : -(2 * w) ≤ w * (t - t') := by nlinarith [ht.1, ht'.2]
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exfalso
    have h3 := hθ.gap i j hlt
    have h4 := hθ.wrap i j
    have h5 : (-1 : ℝ) < z := by nlinarith
    have h6 : (z : ℝ) < 0 := by nlinarith
    have h7 : (-1 : ℤ) < z := by exact_mod_cast h5
    have h8 : z < 0 := by exact_mod_cast h6
    omega
  · subst heq
    refine ⟨rfl, ?_⟩
    have h4 := hθ.wrap i i
    have h5 : (-1 : ℝ) < z := by nlinarith
    have h6 : (z : ℝ) < 1 := by nlinarith
    have h7 : (-1 : ℤ) < z := by exact_mod_cast h5
    have h8 : z < 1 := by exact_mod_cast h6
    have h9 : z = 0 := by omega
    rw [h9, Int.cast_zero, mul_zero] at hz
    have h10 : w * (t - t') = 0 := by linarith
    rcases mul_eq_zero.1 h10 with h11 | h11
    · exact absurd h11 hw.ne'
    · linarith
  · exfalso
    have h3 := hθ.gap j i hgt
    have h4 := hθ.wrap j i
    have h5 : (0 : ℝ) < z := by nlinarith
    have h6 : (z : ℝ) < 1 := by nlinarith
    have h7 : (0 : ℤ) < z := by exact_mod_cast h5
    have h8 : z < 1 := by exact_mod_cast h6
    omega

/-- The standard framed points are framed points of the cylinder. -/
theorem isFramedPoints_stdPts (hθ : IsStdAngles θ w) :
    IsFramedPoints 𝓘(ℝ, E3) cyl (stdPts θ w) := by
  refine ⟨fun i => (contDiff_stdPts θ w i).contMDiff.contMDiffOn, fun i t ht h0 => ?_,
    fun i j t ht t' ht' h => hθ.stdPts_inj ht ht' h,
    fun i t _ => (mem_regionBoundary_cyl_iff (stdPts_mem_cyl θ w i t)).2
      (stdPts_notMem_interior_cyl θ w i t)⟩
  have hd : DifferentiableAt ℝ (stdPts θ w i) t :=
    ((contDiff_stdPts θ w i).differentiable (by simp)).differentiableAt
  rw [mfderivWithin_eq_fderivWithin,
    hd.fderivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) t ht)] at h0
  have hf : HasDerivAt (stdPts θ w i) 0 t := by
    have := hd.hasDerivAt
    rwa [← fderiv_apply_one_eq_deriv, h0] at this
  have hc := (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hf
  have hs := (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hf
  have hin : HasDerivAt (fun t : ℝ => θ i + w * t) w t := by
    simpa using ((hasDerivAt_id t).const_mul w).const_add (θ i)
  have hc' : HasDerivAt (fun t : ℝ => Real.cos (θ i + w * t)) (-Real.sin (θ i + w * t) * w) t :=
    (Real.hasDerivAt_cos _).comp t hin
  have hs' : HasDerivAt (fun t : ℝ => Real.sin (θ i + w * t)) (Real.cos (θ i + w * t) * w) t :=
    (Real.hasDerivAt_sin _).comp t hin
  have hc2 : HasDerivAt (fun t : ℝ => Real.cos (θ i + w * t)) 0 t := by
    have e : ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) ∘ stdPts θ w i) =
        fun t : ℝ => Real.cos (θ i + w * t) := by
      funext s
      simp [stdPts]
    rw [e] at hc
    simpa using hc
  have hs2 : HasDerivAt (fun t : ℝ => Real.sin (θ i + w * t)) 0 t := by
    have e : ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) ∘ stdPts θ w i) =
        fun t : ℝ => Real.sin (θ i + w * t) := by
      funext s
      simp [stdPts]
    rw [e] at hs
    simpa using hs
  have k1 := hc'.unique hc2
  have k2 := hs'.unique hs2
  have hw := hθ.pos
  have k3 : Real.sin (θ i + w * t) = 0 := by
    rcases mul_eq_zero.1 k1 with h | h
    · simpa using h
    · exact absurd h hw.ne'
  have k4 : Real.cos (θ i + w * t) = 0 := by
    rcases mul_eq_zero.1 k2 with h | h
    · exact h
    · exact absurd h hw.ne'
  have k5 := Real.cos_sq_add_sin_sq (θ i + w * t)
  rw [k3, k4] at k5
  norm_num at k5

end StdPts

/-! ### Reparametrisation of the rectangles of a relative link -/

section Reparam

/-- A smooth bijection of the rectangle `[0, 1] × [-1, 1]` onto itself, with injective
derivative, which either keeps the two ends pointwise, or exchanges them and turns them
over. -/
structure IsEndDiffeo (ρ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- A bijection of the rectangle. -/
  bijOn : BijOn ρ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  /-- Smooth on the rectangle. -/
  contDiffOn : ContDiffOn ℝ ∞ ρ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  /-- With injective derivative. -/
  injective : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    Function.Injective (fderivWithin ℝ ρ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p)
  /-- The two ends are kept, or exchanged and turned over. -/
  ends : (∀ t ∈ Icc (-1 : ℝ) 1, ρ (0, t) = (0, t) ∧ ρ (1, t) = (1, t)) ∨
    ∀ t ∈ Icc (-1 : ℝ) 1, ρ (0, t) = (1, -t) ∧ ρ (1, t) = (0, -t)

/-- A diffeomorphism of the rectangle which keeps or exchanges the ends maps exactly the points
of the two ends to points of the two ends. -/
theorem IsEndDiffeo.fst_eq_iff {ρ : ℝ × ℝ → ℝ × ℝ} (hρ : IsEndDiffeo ρ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ((ρ p).1 = 0 ∨ (ρ p).1 = 1) ↔ (p.1 = 0 ∨ p.1 = 1) := by
  have hq := hρ.bijOn.mapsTo hp
  have hneg : -(ρ p).2 ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hq.2.2, neg_le.2 hq.2.1⟩
  have hnegp : -p.2 ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hp.2.2, neg_le.2 hp.2.1⟩
  have h0 : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have h1 : ∀ t ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩
  rcases hρ.ends with he | he
  · constructor
    · rintro (h | h)
      · left
        have h2 : ρ p = ρ (0, (ρ p).2) := by
          rw [(he _ hq.2).1]
          exact Prod.ext h rfl
        exact congrArg Prod.fst (hρ.bijOn.injOn hp (h0 _ hq.2) h2)
      · right
        have h2 : ρ p = ρ (1, (ρ p).2) := by
          rw [(he _ hq.2).2]
          exact Prod.ext h rfl
        exact congrArg Prod.fst (hρ.bijOn.injOn hp (h1 _ hq.2) h2)
    · rintro (h | h)
      · left
        have h2 : p = (0, p.2) := Prod.ext h rfl
        rw [h2, (he _ hp.2).1]
      · right
        have h2 : p = (1, p.2) := Prod.ext h rfl
        rw [h2, (he _ hp.2).2]
  · constructor
    · rintro (h | h)
      · right
        have h2 : ρ p = ρ (1, -(ρ p).2) := by
          rw [(he _ hneg).2, neg_neg]
          exact Prod.ext h rfl
        exact congrArg Prod.fst (hρ.bijOn.injOn hp (h1 _ hneg) h2)
      · left
        have h2 : ρ p = ρ (0, -(ρ p).2) := by
          rw [(he _ hneg).1, neg_neg]
          exact Prod.ext h rfl
        exact congrArg Prod.fst (hρ.bijOn.injOn hp (h0 _ hneg) h2)
    · rintro (h | h)
      · right
        have h2 : p = (0, p.2) := Prod.ext h rfl
        rw [h2, (he _ hp.2).1]
      · left
        have h2 : p = (1, p.2) := Prod.ext h rfl
        rw [h2, (he _ hp.2).2]

/-- **Reparametrised rectangles.**  If the rectangles of a parametrisation of a relative link
without annuli are smooth maps of the plane, then renumbering them and composing each with a
diffeomorphism of the rectangle which keeps the two ends, or exchanges them and turns them over,
gives a parametrisation of a relative link again. -/
theorem isRelLinkParam_comp_endDiffeo {N : Set E3} {k m m' : ℕ} {ξ : Fin k → ℝ → E3}
    {a : Fin m → ℝ × ℝ → E3}
    (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ (fun i : Fin 0 => i.elim0) a)
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) {π : Fin m' → Fin m} (hπ : Function.Bijective π)
    {ρ : Fin m' → ℝ × ℝ → ℝ × ℝ} (hρ : ∀ j, IsEndDiffeo (ρ j)) :
    IsRelLinkParam 𝓘(ℝ, E3) N ξ (fun i : Fin 0 => i.elim0) fun j p => a (π j) (ρ j p) := by
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hmaps : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ρ j p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun j p hp => (hρ j).bijOn.mapsTo hp
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨hb, hbi, -, hder, hinj, -, hN, hends, hall⟩ := id h
  refine ⟨hb, hbi, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' heq => ?_,
    fun i => i.elim0, fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · exact contMDiffOn_iff_contDiffOn.2 ((ha (π j)).comp_contDiffOn (hρ j).contDiffOn)
  · rw [mfderivWithin_eq_fderivWithin]
    have hd : DifferentiableAt ℝ (a (π j)) (ρ j p) :=
      ((ha (π j)).differentiable (by simp)).differentiableAt
    have h1 : HasFDerivWithinAt (fun p => a (π j) (ρ j p))
        ((fderiv ℝ (a (π j)) (ρ j p)).comp
          (fderivWithin ℝ (ρ j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      hd.hasFDerivAt.comp_hasFDerivWithinAt p
        (((hρ j).contDiffOn.differentiableOn (by simp)) p hp).hasFDerivWithinAt
    rw [h1.fderivWithin (huniq p hp)]
    have h2 := hder (π j) _ (hmaps j p hp)
    rw [mfderivWithin_eq_fderivWithin, hd.fderivWithin (huniq _ (hmaps j p hp))] at h2
    exact h2.comp ((hρ j).injective p hp)
  · obtain ⟨hj, h3⟩ := hinj (π j) (π j') _ (hmaps j p hp) _ (hmaps j' p' hp') heq
    have hjj : j = j' := hπ.1 hj
    subst hjj
    exact ⟨rfl, (hρ j).bijOn.injOn hp hp' h3⟩
  · exact ⟨(hN (π j) _ (hmaps j p hp)).1,
      (hN (π j) _ (hmaps j p hp)).2.trans ((hρ j).fst_eq_iff hp)⟩
  · obtain ⟨i, i', hii⟩ := hends (π j)
    rcases (hρ j).ends with he | he
    · refine ⟨i, i', fun t ht => ?_⟩
      show a (π j) (ρ j (0, t)) = ξ i (-t) ∧ a (π j) (ρ j (1, t)) = ξ i' t
      rw [(he t ht).1, (he t ht).2]
      exact hii t ht
    · refine ⟨i', i, fun t ht => ?_⟩
      have hnt : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.2 ht.1⟩
      show a (π j) (ρ j (0, t)) = ξ i' (-t) ∧ a (π j) (ρ j (1, t)) = ξ i t
      rw [(he t ht).1, (he t ht).2]
      refine ⟨(hii (-t) hnt).2, ?_⟩
      have := (hii (-t) hnt).1
      rwa [neg_neg] at this
  · obtain ⟨j₀, hj₀⟩ := hall i
    obtain ⟨j, rfl⟩ := hπ.2 j₀
    refine ⟨j, ?_⟩
    show a (π j) (ρ j (0, 0)) = ξ i 0 ∨ a (π j) (ρ j (1, 0)) = ξ i 0
    rcases (hρ j).ends with he | he
    · rw [(he 0 h00).1, (he 0 h00).2]
      exact hj₀
    · rw [(he 0 h00).1, (he 0 h00).2, neg_zero]
      exact hj₀.symm

/-- Renumbering rectangles and composing them with bijections of the rectangle
`[0, 1] × [-1, 1]` does not change the set that they sweep out. -/
theorem arcSet_comp_endDiffeo {m m' : ℕ} (a : Fin m → ℝ × ℝ → E3) {π : Fin m' → Fin m}
    (hπ : Function.Surjective π) {ρ : Fin m' → ℝ × ℝ → ℝ × ℝ} (hρ : ∀ j, IsEndDiffeo (ρ j)) :
    arcSet (fun j p => a (π j) (ρ j p)) = arcSet a := by
  ext x
  constructor
  · rintro ⟨j, s, t, hs0, hs1, ht, rfl⟩
    have hq := (hρ j).bijOn.mapsTo (show ((s, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from
      ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩)
    exact ⟨π j, (ρ j (s, t)).1, (ρ j (s, t)).2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
  · rintro ⟨j₀, s, t, hs0, hs1, ht, rfl⟩
    obtain ⟨j, rfl⟩ := hπ j₀
    obtain ⟨p, hp, hpe⟩ := (hρ j).bijOn.surjOn
      (show ((s, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩)
    refine ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, ?_⟩
    show a (π j) (ρ j (p.1, p.2)) = a (π j) (s, t)
    rw [hpe]

/-- **A lengthwise diffeomorphism of the rectangle.**  A smooth function on `[0, 1]` whose
derivative does not vanish and which keeps the two ends of the interval (`e = 1`), or exchanges
them (`e = -1`), gives the diffeomorphism `(y, t) ↦ (φ y, e t)` of the rectangle. -/
theorem isEndDiffeo_of_deriv_pos {φ : ℝ → ℝ} {e : ℝ} (hφ : ContDiffOn ℝ ∞ φ (Icc (0 : ℝ) 1))
    (hd : ∀ y ∈ Icc (0 : ℝ) 1, 0 < e * derivWithin φ (Icc (0 : ℝ) 1) y)
    (he : (e = 1 ∧ φ 0 = 0 ∧ φ 1 = 1) ∨ (e = -1 ∧ φ 0 = 1 ∧ φ 1 = 0)) :
    IsEndDiffeo fun p : ℝ × ℝ => (φ p.1, e * p.2) := by
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) := hφ.continuousOn
  have he0 : e ≠ 0 := by
    rcases he with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  -- the function `e φ` is strictly increasing
  have hmono : StrictMonoOn (fun y => e * φ y) (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_const.mul hcont) ?_
    intro y hy
    rw [interior_Icc] at hy
    have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hda : DifferentiableAt ℝ φ y :=
      ((hφ.differentiableOn (by simp)) y hy').differentiableAt (Icc_mem_nhds hy.1 hy.2)
    have h1 : deriv (fun y => e * φ y) y = e * deriv φ y := deriv_const_mul e hda
    rw [h1, ← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
    exact hd y hy'
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_, fun p hp => ?_, ?_⟩
  · rcases he with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩
    · have hm : StrictMonoOn φ (Icc (0 : ℝ) 1) := by simpa using hmono
      refine ⟨fun p hp => ⟨⟨?_, ?_⟩, by simpa using hp.2⟩, fun p hp q hq hpq => ?_,
        fun q hq => ?_⟩
      · rw [← h0]
        exact hm.monotoneOn h01 hp.1 hp.1.1
      · rw [← h1]
        exact hm.monotoneOn hp.1 h11 hp.1.2
      · have e1 := congrArg Prod.fst hpq
        have e2 := congrArg Prod.snd hpq
        simp only [one_mul] at e1 e2
        exact Prod.ext (hm.injOn hp.1 hq.1 e1) e2
      · have hiv := intermediate_value_Icc (zero_le_one' ℝ) hcont
        rw [h0, h1] at hiv
        obtain ⟨y, hy, hye⟩ := hiv hq.1
        exact ⟨(y, q.2), ⟨hy, hq.2⟩, Prod.ext hye (by simp)⟩
    · have hm : StrictAntiOn φ (Icc (0 : ℝ) 1) := by
        intro y hy y' hy' hyy
        have := hmono hy hy' hyy
        simp only [neg_mul, one_mul, neg_lt_neg_iff] at this
        exact this
      refine ⟨fun p hp => ⟨⟨?_, ?_⟩, ?_⟩, fun p hp q hq hpq => ?_, fun q hq => ?_⟩
      · rw [← h1]
        exact hm.antitoneOn hp.1 h11 hp.1.2
      · rw [← h0]
        exact hm.antitoneOn h01 hp.1 hp.1.1
      · simp only [neg_mul, one_mul]
        exact ⟨neg_le_neg hp.2.2, neg_le.2 hp.2.1⟩
      · have e1 := congrArg Prod.fst hpq
        have e2 := congrArg Prod.snd hpq
        simp only [neg_mul, one_mul, neg_inj] at e1 e2
        exact Prod.ext (hm.injOn hp.1 hq.1 e1) e2
      · have hiv := intermediate_value_Icc' (zero_le_one' ℝ) hcont
        rw [h0, h1] at hiv
        obtain ⟨y, hy, hye⟩ := hiv hq.1
        exact ⟨(y, -q.2), ⟨hy, ⟨neg_le_neg hq.2.2, neg_le.2 hq.2.1⟩⟩,
          Prod.ext hye (by simp)⟩
  · exact (hφ.comp contDiff_fst.contDiffOn fun p hp => hp.1).prodMk
      (contDiff_const.mul contDiff_snd).contDiffOn
  · have h1 : HasFDerivWithinAt (fun q : ℝ × ℝ => (φ q.1, e * q.2))
        ((derivWithin φ (Icc (0 : ℝ) 1) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p := by
      have hφd : HasDerivWithinAt φ (derivWithin φ (Icc (0 : ℝ) 1) p.1) (Icc (0 : ℝ) 1) p.1 :=
        ((hφ.differentiableOn (by simp)) p.1 hp.1).hasDerivWithinAt
      have h2 : HasFDerivWithinAt (fun q : ℝ × ℝ => φ q.1)
          (derivWithin φ (Icc (0 : ℝ) 1) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
          (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
        hφd.comp_hasFDerivWithinAt p hasFDerivWithinAt_fst fun q hq => hq.1
      exact h2.prodMk (hasFDerivAt_snd.const_mul e).hasFDerivWithinAt
    rw [h1.fderivWithin (huniq p hp)]
    have hd0 : derivWithin φ (Icc (0 : ℝ) 1) p.1 ≠ 0 := fun h0 => by
      have := hd p.1 hp.1
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
    intro v v' hvv
    have e1 := congrArg Prod.fst hvv
    have e2 := congrArg Prod.snd hvv
    simp only [ContinuousLinearMap.prod_apply, _root_.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at e1 e2
    exact Prod.ext (mul_left_cancel₀ hd0 e1) (mul_left_cancel₀ he0 e2)
  · rcases he with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩
    · left
      intro t _
      simp [h0, h1]
    · right
      intro t _
      simp [h0, h1]

end Reparam

/-! ### The coordinate of the standard band along an arc -/

section ArcCoord

/-- The derivative of an affine function. -/
theorem hasDerivAt_const_add_const_mul (α β x : ℝ) : HasDerivAt (fun s : ℝ => α + β * s) β x := by
  simpa using ((hasDerivAt_id x).const_mul β).const_add α

/-- The cores of a standard band between two different directions, at a coordinate up to `1/16`
and at a coordinate from `15/16` on, are different points. -/
theorem canonBand_core_ne {θa θb w : ℝ} {n g : ℕ} {γ γ' : ℝ → ℝ} (hab : θa < θb)
    (hba : θb < θa + 2 * Real.pi) {τ τ' : ℝ} (h : τ ≤ 1 / 16) (h' : 15 / 16 ≤ τ') :
    canonBand θa θb w n g γ (τ, 0) ≠ canonBand θa θb w n g γ' (τ', 0) := by
  intro he
  rw [canonBand_of_le h, canonBand_of_ge h'] at he
  have e0 := congrArg (fun p : E3 => p 0) he
  have e1 := congrArg (fun p : E3 => p 1) he
  simp only [mul_zero, sub_zero, add_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at e0 e1
  have h2 := (polar_inj (r := 5 / 8 - τ) (r' := τ' - 3 / 8) (by linarith) (by linarith)
    (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos]) e0 e1).2
  linarith

/-- **The coordinate of the standard band along an arc.**  Let a band `P` be, along the
parameter interval `[a, a + l]`, a lengthwise piece of smaller width of a standard band: with
the coordinate of the standard band given by the distance from the two ends on the two end
pieces, of the lengths `3/8 c` and `3/8 c'`, and by the height `Hf` in between, where the
heights on the end pieces are those of the standard band and the height is strictly monotone in
between.  Then the arc is the standard band, made thinner, in the coordinate `-3/8 + 7/4 φ y`
at the parameter `a + l y`, for a smooth function `φ` on `[0, 1]` with nowhere vanishing
derivative which runs from `0` to `1` if `sgn = 1`, and from `1` to `0` if `sgn = -1`. -/
theorem exists_arc_coord {θa θb w : ℝ} {n g : ℕ} {Γ : ℝ → ℝ} (hab : θa < θb)
    (hba : θb < θa + 2 * Real.pi) {P : ℝ × ℝ → E3} {Hf lamf : ℝ → ℝ} (hHf : ContDiff ℝ ∞ Hf)
    {a l c c' sgn : ℝ} (hc : 0 < c) (hc' : 0 < c') (hl : 0 < l) (hsgn : sgn = 1 ∨ sgn = -1)
    (C1 : ∀ d ∈ Icc (0 : ℝ) (3 / 8), ∀ t, |t| ≤ 1 → P (a + c * d, t) =
      canonBand θa θb w n g Γ (1 / 2 + sgn * (d - 7 / 8), sgn * lamf (a + c * d) * t))
    (C2 : ∀ d ∈ Icc (0 : ℝ) (3 / 8), ∀ t, |t| ≤ 1 → P (a + l - c' * d, t) =
      canonBand θa θb w n g Γ (1 / 2 + sgn * (7 / 8 - d), sgn * lamf (a + l - c' * d) * t))
    (C3 : ∀ s ∈ Icc (a + 3 / 8 * c) (a + l - 3 / 8 * c'), ∀ t, |t| ≤ 1 → P (s, t) =
      canonBand θa θb w n g Γ ((Hf s - slabLevel n g) / slabStep n, sgn * lamf s * t))
    (L1 : ∀ d ∈ Icc (0 : ℝ) (3 / 8), Hf (a + c * d) = canonHeight n g (1 / 2 + sgn * (d - 7 / 8)))
    (L2 : ∀ d ∈ Icc (0 : ℝ) (3 / 8),
      Hf (a + l - c' * d) = canonHeight n g (1 / 2 + sgn * (7 / 8 - d)))
    (L3 : ∀ s ∈ Icc (a + 3 / 8 * c) (a + l - 3 / 8 * c'), 0 < sgn * deriv Hf s) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Icc (0 : ℝ) 1) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, 0 < sgn * derivWithin φ (Icc (0 : ℝ) 1) y) ∧
      φ 0 = (1 - sgn) / 2 ∧ φ 1 = (1 + sgn) / 2 ∧
      ∀ y ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ 1 → P (a + l * y, t) =
        canonBand θa θb w n g Γ (-(3 / 8) + 7 / 4 * φ y, sgn * lamf (a + l * y) * t) := by
  have hη := slabStep_pos n
  have hss : sgn * sgn = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
  have hcd : ∀ s : ℝ, a + c * ((s - a) / c) = s := fun s => by
    have : c * ((s - a) / c) = s - a := by field_simp
    rw [this]
    ring
  have hcd' : ∀ s : ℝ, a + l - c' * ((a + l - s) / c') = s := fun s => by
    have : c' * ((a + l - s) / c') = a + l - s := by field_simp
    rw [this]
    ring
  -- the two end pieces do not meet
  have hpq : a + 3 / 8 * c < a + l - 3 / 8 * c' := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨s, hs1, hs2, hs3, hs4⟩ : ∃ s, a ≤ s ∧ s ≤ a + 3 / 8 * c ∧
        a + l - 3 / 8 * c' ≤ s ∧ s ≤ a + l :=
      ⟨max a (a + l - 3 / 8 * c'), le_max_left _ _, max_le (by nlinarith) hcon,
        le_max_right _ _, max_le (by linarith) (by nlinarith)⟩
    have hd1 : (s - a) / c ∈ Icc (0 : ℝ) (3 / 8) :=
      ⟨div_nonneg (by linarith) hc.le, by rw [div_le_iff₀ hc]; linarith⟩
    have hd2 : (a + l - s) / c' ∈ Icc (0 : ℝ) (3 / 8) :=
      ⟨div_nonneg (by linarith) hc'.le, by rw [div_le_iff₀ hc']; linarith⟩
    have e1 := C1 _ hd1 0 (by simp)
    have e2 := C2 _ hd2 0 (by simp)
    rw [hcd, mul_zero] at e1
    rw [hcd', mul_zero] at e2
    rw [e1] at e2
    rcases hsgn with h | h
    · rw [h] at e2
      exact canonBand_core_ne hab hba (by linarith [hd1.2]) (by linarith [hd2.2]) e2
    · rw [h] at e2
      exact canonBand_core_ne hab hba (by linarith [hd2.2]) (by linarith [hd1.2]) e2.symm
  obtain ⟨p, hp⟩ : ∃ p, p = a + 3 / 8 * c := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = a + l - 3 / 8 * c' := ⟨_, rfl⟩
  rw [← hp, ← hq] at C3 L3 hpq
  -- the coordinate
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ → ℝ, τ = fun s =>
      if s ≤ p then 1 / 2 + sgn * ((s - a) / c - 7 / 8)
      else if s ≤ q then (Hf s - slabLevel n g) / slabStep n
      else 1 / 2 + sgn * (7 / 8 - (a + l - s) / c') := ⟨_, rfl⟩
  have T1 : ∀ s, s ≤ p → τ s = 1 / 2 + sgn * ((s - a) / c - 7 / 8) := fun s hs => by
    rw [hτdef]
    exact if_pos hs
  have T2 : ∀ s, p < s → s ≤ q → τ s = (Hf s - slabLevel n g) / slabStep n := fun s hs hs' => by
    rw [hτdef]
    simp only
    rw [if_neg (not_le.2 hs), if_pos hs']
  have T3 : ∀ s, q < s → τ s = 1 / 2 + sgn * (7 / 8 - (a + l - s) / c') := fun s hs => by
    rw [hτdef]
    simp only
    rw [if_neg (not_le.2 (hpq.trans hs)), if_neg (not_le.2 hs)]
  -- on the overlaps the height gives the coordinate of the end pieces
  have AG1 : ∀ s, a + 11 / 32 * c ≤ s → s ≤ p →
      (Hf s - slabLevel n g) / slabStep n = 1 / 2 + sgn * ((s - a) / c - 7 / 8) := by
    intro s hs hs'
    have hd0 : 11 / 32 ≤ (s - a) / c := by rw [le_div_iff₀ hc]; linarith
    have hd1 : (s - a) / c ≤ 3 / 8 := by rw [div_le_iff₀ hc]; linarith
    have e := L1 _ ⟨by linarith, hd1⟩
    rw [hcd] at e
    rw [e, canonHeight_of_mem n g (by rcases hsgn with h | h <;> rw [h] <;> linarith)
      (by rcases hsgn with h | h <;> rw [h] <;> linarith)]
    field_simp
    ring
  have AG2 : ∀ s, q ≤ s → s ≤ a + l - 11 / 32 * c' →
      (Hf s - slabLevel n g) / slabStep n = 1 / 2 + sgn * (7 / 8 - (a + l - s) / c') := by
    intro s hs hs'
    have hd0 : 11 / 32 ≤ (a + l - s) / c' := by rw [le_div_iff₀ hc']; linarith
    have hd1 : (a + l - s) / c' ≤ 3 / 8 := by rw [div_le_iff₀ hc']; linarith
    have e := L2 _ ⟨by linarith, hd1⟩
    rw [hcd'] at e
    rw [e, canonHeight_of_mem n g (by rcases hsgn with h | h <;> rw [h] <;> linarith)
      (by rcases hsgn with h | h <;> rw [h] <;> linarith)]
    field_simp
    ring
  have Tmid : ∀ s, a + 11 / 32 * c < s → s < a + l - 11 / 32 * c' →
      τ s = (Hf s - slabLevel n g) / slabStep n := by
    intro s hs hs'
    rcases le_or_gt s p with h | h
    · rw [T1 s h, AG1 s hs.le h]
    · rcases le_or_gt s q with h' | h'
      · exact T2 s h h'
      · rw [T3 s h', AG2 s h'.le hs'.le]
  -- the band in the coordinate
  have Rep : ∀ s ∈ Icc a (a + l), ∀ t, |t| ≤ 1 →
      P (s, t) = canonBand θa θb w n g Γ (τ s, sgn * lamf s * t) := by
    intro s hs t ht
    rcases le_or_gt s p with h | h
    · rw [T1 s h]
      have e := C1 ((s - a) / c) ⟨div_nonneg (by linarith [hs.1]) hc.le,
        by rw [div_le_iff₀ hc]; linarith⟩ t ht
      rwa [hcd] at e
    · rcases le_or_gt s q with h' | h'
      · rw [T2 s h h']
        exact C3 s ⟨h.le, h'⟩ t ht
      · rw [T3 s h']
        have e := C2 ((a + l - s) / c') ⟨div_nonneg (by linarith [hs.2]) hc'.le,
          by rw [div_le_iff₀ hc']; linarith⟩ t ht
        rwa [hcd'] at e
  -- the coordinate is locally a smooth function with nonvanishing derivative
  have Loc : ∀ x ∈ Icc a (a + l), ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ᶠ s in 𝓝 x, τ s = f s) ∧
      0 < sgn * deriv f x := by
    intro x hx
    rcases lt_or_ge x p with h | h
    · refine ⟨fun s => (1 / 2 - sgn * (a / c + 7 / 8)) + sgn / c * s, by fun_prop, ?_, ?_⟩
      · filter_upwards [Iio_mem_nhds h] with s hs
        rw [T1 s (le_of_lt hs)]
        field_simp
        ring
      · rw [(hasDerivAt_const_add_const_mul _ _ x).deriv, ← mul_div_assoc, hss]
        positivity
    rcases le_or_gt x q with h' | h'
    · refine ⟨fun s => (Hf s - slabLevel n g) / slabStep n,
        (hHf.sub contDiff_const).div_const _, ?_, ?_⟩
      · filter_upwards [Ioo_mem_nhds (show a + 11 / 32 * c < x by linarith)
          (show x < a + l - 11 / 32 * c' by linarith)] with s hs
        exact Tmid s hs.1 hs.2
      · have hd : HasDerivAt (fun s => (Hf s - slabLevel n g) / slabStep n)
            (deriv Hf x / slabStep n) x :=
          (((hHf.differentiable (by simp)).differentiableAt.hasDerivAt).sub_const _).div_const _
        rw [hd.deriv, ← mul_div_assoc]
        exact div_pos (L3 x ⟨h, h'⟩) hη
    · refine ⟨fun s => (1 / 2 + sgn * (7 / 8 - (a + l) / c')) + sgn / c' * s, by fun_prop, ?_, ?_⟩
      · filter_upwards [Ioi_mem_nhds h'] with s hs
        rw [T3 s hs]
        field_simp
        ring
      · rw [(hasDerivAt_const_add_const_mul _ _ x).deriv, ← mul_div_assoc, hss]
        positivity
  -- the reparametrisation
  have hmem : ∀ y ∈ Icc (0 : ℝ) 1, a + l * y ∈ Icc a (a + l) := fun y hy =>
    ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  have hloc : ∀ y ∈ Icc (0 : ℝ) 1, ∃ g' : ℝ, 0 < sgn * g' ∧
      ContDiffAt ℝ ∞ (fun y => 4 / 7 * (τ (a + l * y) + 3 / 8)) y ∧
      HasDerivAt (fun y => 4 / 7 * (τ (a + l * y) + 3 / 8)) g' y := by
    intro y hy
    obtain ⟨f, hf, hev, hd⟩ := Loc _ (hmem y hy)
    have hca : ContinuousAt (fun y : ℝ => a + l * y) y := by fun_prop
    have hev' : (fun y => 4 / 7 * (τ (a + l * y) + 3 / 8)) =ᶠ[𝓝 y]
        fun y => 4 / 7 * (f (a + l * y) + 3 / 8) := by
      filter_upwards [hca.eventually hev] with y' hy'
      rw [hy']
    have hg : ContDiff ℝ ∞ fun y : ℝ => 4 / 7 * (f (a + l * y) + 3 / 8) := by fun_prop
    have hfx : HasDerivAt f (deriv f (a + l * y)) (a + l * y) :=
      (hf.differentiable (by simp)).differentiableAt.hasDerivAt
    have hgd : HasDerivAt (fun y : ℝ => 4 / 7 * (f (a + l * y) + 3 / 8))
        (4 / 7 * (deriv f (a + l * y) * l)) y :=
      ((hfx.comp y (hasDerivAt_const_add_const_mul a l y)).add_const (3 / 8)).const_mul (4 / 7)
    refine ⟨4 / 7 * (deriv f (a + l * y) * l), ?_, hg.contDiffAt.congr_of_eventuallyEq hev',
      hgd.congr_of_eventuallyEq hev'⟩
    have : sgn * (4 / 7 * (deriv f (a + l * y) * l)) = 4 / 7 * l * (sgn * deriv f (a + l * y)) := by
      ring
    rw [this]
    positivity
  refine ⟨fun y => 4 / 7 * (τ (a + l * y) + 3 / 8), fun y hy => ?_, fun y hy => ?_, ?_, ?_,
    fun y hy t ht => ?_⟩
  · obtain ⟨g', -, h1, -⟩ := hloc y hy
    exact h1.contDiffWithinAt
  · obtain ⟨g', h0, -, h2⟩ := hloc y hy
    rw [h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)]
    exact h0
  · simp only [mul_zero, add_zero]
    rw [T1 a (by rw [hp]; nlinarith), sub_self, zero_div]
    ring
  · simp only [mul_one]
    rw [T3 (a + l) (by rw [hq]; nlinarith), sub_self, zero_div]
    ring
  · have e := Rep _ (hmem y hy) t ht
    rw [e]
    congr 2
    ring

end ArcCoord

/-! ### The arcs of a gated family with standard bands -/

section ArcParam

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-- The coordinate of the standard band at the distance `d` from the lateral surface, on the
side where the arc begins. -/
theorem endCoord_entry (cW : Fin n → ℝ) (j j' : Fin n) (d : ℝ) :
    endCoord (entryGate cW j < exitGate cW j') d = 1 / 2 + arcSign cW j j' * (d - 7 / 8) := by
  rcases arc_cases cW j j' with ⟨h, -, -, hs⟩ | ⟨h, -, -, hs⟩
  · rw [hs, endCoord_of_pos h]
    ring
  · rw [hs, endCoord_of_neg (not_lt.2 h.le)]
    ring

/-- The coordinate of the standard band at the distance `d` from the lateral surface, on the
side where the arc ends. -/
theorem endCoord_exit (cW : Fin n → ℝ) (j j' : Fin n) (d : ℝ) :
    endCoord (exitGate cW j' < entryGate cW j) d = 1 / 2 + arcSign cW j j' * (7 / 8 - d) := by
  rcases arc_cases cW j j' with ⟨h, -, -, hs⟩ | ⟨h, -, -, hs⟩
  · rw [hs, endCoord_of_neg (not_lt.2 h.le)]
    ring
  · rw [hs, endCoord_of_pos h]
    ring

/-- **An arc of a gated family with standard bands is a standard rectangle**, made thinner and
reparametrised lengthwise: the `j`-th rectangle of the cut is, at the parameter `y`, the
standard band of the two framed points of the arc at the coordinate `-3/8 + 7/4 φ y`, of the
width `lam j`, for a smooth function `φ` on `[0, 1]` with nowhere vanishing derivative which
runs from `0` to `1` if the arc begins at its smaller framed point, and from `1` to `0`
otherwise.  The width is `1` at both ends of the arc. -/
theorem IsGated.exists_arc_param (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {H : Fin k → ℝ → ℝ} (hH : IsLayering iW tW cW H)
    {K : Fin n → ℤ} {lam : Fin n → ℝ → ℝ} (hlam : ∀ j s, 0 < lam j s ∧ lam j s ≤ 1)
    {j j' : Fin n} {m : ℤ} (harc : IsArc iW tW cW j j' m)
    (hform : (∀ d ∈ Icc (0 : ℝ) (3 / 8), ∀ t, |t| ≤ 1 →
        Ψ (iW j) (entryAt tW cW j + |cW j| * d, t) =
          canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j')
            (canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) (K j))
            (endCoord (entryGate cW j < exitGate cW j') d,
              arcSign cW j j' * lam j (entryAt tW cW j + |cW j| * d) * t)) ∧
      (∀ d ∈ Icc (0 : ℝ) (3 / 8), ∀ t, |t| ≤ 1 →
        Ψ (iW j) (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d,
            t) =
          canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j')
            (canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) (K j))
            (endCoord (exitGate cW j' < entryGate cW j) d,
              arcSign cW j j' * lam j (entryAt tW cW j +
                arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW j'| * d) * t)) ∧
      ∀ s ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j'), ∀ t, |t| ≤ 1 →
        Ψ (iW j) (s, t) =
          canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j')
            (canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) (K j))
            ((H (iW j) s - slabLevel n (arcLo cW j j')) / slabStep n,
              arcSign cW j j' * lam j s * t)) :
    ∃ φ : ℝ → ℝ, ContDiffOn ℝ ∞ φ (Icc (0 : ℝ) 1) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, 0 < arcSign cW j j' * derivWithin φ (Icc (0 : ℝ) 1) y) ∧
      ((arcSign cW j j' = 1 ∧ φ 0 = 0 ∧ φ 1 = 1) ∨
        (arcSign cW j j' = -1 ∧ φ 0 = 1 ∧ φ 1 = 0)) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ 1 → cutArcs iW tW cW Ψ j (y, t) =
        canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j')
          (canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) (K j))
          (-(3 / 8) + 7 / 4 * φ y, arcSign cW j j' *
            (lam j (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j * y) * t))) ∧
      lam j (entryAt tW cW j) = 1 ∧
      lam j (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j) = 1 := by
  obtain ⟨h1, h2, h3⟩ := hform
  obtain ⟨l1, l2, l3⟩ := hH.2.2.2.2 j j' m harc
  have hlohi := arcLo_lt_arcHi cW j j'
  have hw := hθ.pos
  have hab : θ (arcLo cW j j') < θ (arcHi cW j j') := by linarith [hθ.gap _ _ hlohi]
  have hba : θ (arcHi cW j j') < θ (arcLo cW j j') + 2 * Real.pi := by
    linarith [hθ.wrap (arcLo cW j j') (arcHi cW j j')]
  have hsgn : arcSign cW j j' = 1 ∨ arcSign cW j j' = -1 := by
    rcases arc_cases cW j j' with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨φ, hφ, hφd, hφ0, hφ1, hrep⟩ := exists_arc_coord (w := w) (n := n)
    (g := arcLo cW j j') (Γ := canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) (K j)) hab hba
    (P := Ψ (iW j)) (Hf := H (iW j)) (lamf := lam j) (hH.1 (iW j)) (a := entryAt tW cW j)
    (l := arcLen iW (entryAt tW cW) (exitAt tW cW) j) (c := |cW j|) (c' := |cW j'|)
    (sgn := arcSign cW j j') (abs_pos.2 (hg.cW_ne_zero j)) (abs_pos.2 (hg.cW_ne_zero j'))
    ((hg.isGapFamily hσ).arcLen_pos j) hsgn
    (fun d hd t ht => by rw [h1 d hd t ht, endCoord_entry])
    (fun d hd t ht => by rw [h2 d hd t ht, endCoord_exit])
    h3
    (fun d hd => by rw [l1 d hd, endCoord_entry])
    (fun d hd => by rw [l2 d hd, endCoord_exit])
    l3
  have hrep' : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ 1 → cutArcs iW tW cW Ψ j (y, t) =
      canonBand (θ (arcLo cW j j')) (θ (arcHi cW j j')) w n (arcLo cW j j')
        (canonTwist (θ (arcLo cW j j')) (θ (arcHi cW j j')) (K j))
        (-(3 / 8) + 7 / 4 * φ y, arcSign cW j j' *
          (lam j (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j * y) * t)) :=
    fun y hy t ht => by
      rw [← mul_assoc]
      exact hrep y hy t ht
  have h11 : |(1 : ℝ)| ≤ 1 := by simp
  refine ⟨φ, hφ, hφd, ?_, hrep', ?_, ?_⟩
  · rcases hsgn with h | h
    · left
      rw [h] at hφ0 hφ1
      exact ⟨h, by rw [hφ0]; norm_num, by rw [hφ1]; norm_num⟩
    · right
      rw [h] at hφ0 hφ1
      exact ⟨h, by rw [hφ0]; norm_num, by rw [hφ1]; norm_num⟩
  · have e := hrep' 0 ⟨le_rfl, zero_le_one⟩ 1 h11
    rw [hg.cutArcs_zero hσ j h11, mul_zero, add_zero, mul_one, hφ0] at e
    have hl := hlam j (entryAt tW cW j)
    rcases arc_cases cW j j' with ⟨-, hlo, hhi, hs⟩ | ⟨-, hlo, hhi, hs⟩
    · rw [hs] at e
      have e' : (-(3 / 8) + 7 / 4 * ((1 - 1) / 2) : ℝ) = -(3 / 8) := by norm_num
      rw [e', one_mul, canonBand_start, hlo] at e
      have := (hθ.stdPts_inj (t := -1) (t' := -lam j (entryAt tW cW j)) (by norm_num)
        ⟨by linarith [hl.2], by linarith [hl.1]⟩ e).2
      linarith
    · rw [hs] at e
      have e' : (-(3 / 8) + 7 / 4 * ((1 - -1) / 2) : ℝ) = 11 / 8 := by norm_num
      rw [e', canonBand_finish, hhi] at e
      have := (hθ.stdPts_inj (t := -1) (t' := -1 * lam j (entryAt tW cW j)) (by norm_num)
        ⟨by linarith [hl.2], by linarith [hl.1]⟩ e).2
      linarith
  · have e := hrep' 1 ⟨zero_le_one, le_rfl⟩ 1 h11
    rw [hg.cutArcs_one hσ harc.1 harc.2 h11] at e
    simp only [mul_one] at e
    rw [hφ1] at e
    have hl := hlam j (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j)
    rcases arc_cases cW j j' with ⟨-, hlo, hhi, hs⟩ | ⟨-, hlo, hhi, hs⟩
    · rw [hs] at e
      have e' : (-(3 / 8) + 7 / 4 * ((1 + 1) / 2) : ℝ) = 11 / 8 := by norm_num
      rw [e', one_mul, canonBand_finish, hhi] at e
      have := (hθ.stdPts_inj (t := 1)
        (t' := lam j (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j))
        (by norm_num) ⟨by linarith [hl.1], hl.2⟩ e).2
      linarith
    · rw [hs] at e
      have e' : (-(3 / 8) + 7 / 4 * ((1 + -1) / 2) : ℝ) = -(3 / 8) := by norm_num
      rw [e', canonBand_start, hlo] at e
      have := (hθ.stdPts_inj (t := 1)
        (t' := -(-1 * lam j (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j)))
        (by norm_num) ⟨by linarith [hl.1], by linarith [hl.2]⟩ e).2
      linarith

end ArcParam

/-! ### The class of a gated family with standard bands -/

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

section Module

variable {R : Type*} [CommRing R] (a x : Rˣ)

/-- **The class of a gated family with standard bands** is a multiple of the class of the
standard link of rectangles of its matching, with some twist angles.

The rectangles of the cut are the standard rectangles of the matching of the arcs, with the
standard twist angles, reparametrised lengthwise (`IsGated.exists_arc_param`,
`isRelLinkParam_comp_endDiffeo`) and made thinner (`relIsotopic_arcSet_profile`).  The annuli of
the cut lie in a box below the rectangles, and `exists_smul_of_box` removes them. -/
theorem exists_smul_of_isCanonForm (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {H : Fin k → ℝ → ℝ} (hH : IsLayering iW tW cW H)
    (hbox : IsBoxed iW Ψ) (hform : IsCanonForm θ w iW tW cW H Ψ) :
    ∃ (m : Matching n) (γ : Fin (2 * n) → ℝ → ℝ)
      (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g)) (r : R),
      qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
          ⟨bandSet Ψ ∩ cyl, hg.isRelLink hσ⟩ =
        r • qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
          ⟨arcSet (modelArcs θ w m γ),
            isRelLink_arcSet (isRelLinkParam_modelArcs hθ m hγ)⟩ := by
  obtain ⟨K, lam, hlamsm, hlam, hcf⟩ := hform
  have hgap := hg.isGapFamily hσ
  -- the arcs: the arc after the window `j` ends at the window `ν j`
  obtain ⟨ν, μ, hνμ⟩ := hgap.exists_next
  have harc : ∀ j, IsArc iW tW cW j (ν j) (μ j) := hνμ
  choose φ hφ hφd hφe hrep hlam0 hlam1 using fun j =>
    hg.exists_arc_param hθ hσ hH hlam (harc j) (hcf j (ν j) (μ j) (harc j))
  -- the matching and the twist angles
  have hlo_inj := arcLo_injective cW ν
  have hMlo : ∀ j, (arcMatching cW ν).1 (arcLo cW j (ν j)) = arcHi cW j (ν j) :=
    arcMatching_arcLo cW ν
  let Kg : Fin (2 * n) → ℤ := fun g =>
    if h : ∃ j, arcLo cW j (ν j) = g then K h.choose else 0
  have hKg : ∀ j, Kg (arcLo cW j (ν j)) = K j := fun j => by
    have h : ∃ j', arcLo cW j' (ν j') = arcLo cW j (ν j) := ⟨j, rfl⟩
    simp only [Kg, dif_pos h]
    exact congrArg K (hlo_inj h.choose_spec)
  let γ : Fin (2 * n) → ℝ → ℝ := fun g =>
    canonTwist (θ g) (θ ((arcMatching cW ν).1 g)) (Kg g)
  have hγ : ∀ g, g < (arcMatching cW ν).1 g →
      IsTwistAngle (θ g) (θ ((arcMatching cW ν).1 g)) (γ g) :=
    fun g _ => isTwistAngle_canonTwist _ _ _
  have hγsm : ∀ g, ContDiff ℝ ∞ (γ g) := fun g => contDiff_canonTwist _ _ _
  -- the numbering of the pairs of the matching, and of the arcs
  obtain ⟨-, -, hpsurj⟩ := Classical.choose_spec (exists_pairs (arcMatching cW ν))
  choose π hπ using fun j => hpsurj (arcLo cW j (ν j))
    (by rw [hMlo]; exact arcLo_lt_arcHi cW j (ν j))
  have hπ' : ∀ j, pairLo (arcMatching cW ν) (π j) = arcLo cW j (ν j) := hπ
  have hπinj : Function.Injective π := fun j₁ j₂ h =>
    hlo_inj (by simp only; rw [← hπ' j₁, ← hπ' j₂, h])
  have hπbij : Function.Bijective π := ⟨hπinj, Finite.injective_iff_surjective.1 hπinj⟩
  have hmodel : ∀ j p, modelArcs θ w (arcMatching cW ν) γ (π j) p =
      canonBand (θ (arcLo cW j (ν j))) (θ (arcHi cW j (ν j))) w n (arcLo cW j (ν j))
        (canonTwist (θ (arcLo cW j (ν j))) (θ (arcHi cW j (ν j))) (K j))
        (-(3 / 8) + 7 / 4 * p.1, p.2) := fun j p => by
    simp only [modelArcs, γ, hπ' j, hMlo j, hKg j]
  -- the standard rectangles, reparametrised lengthwise
  have hρ : ∀ j, IsEndDiffeo fun p : ℝ × ℝ => (φ j p.1, arcSign cW j (ν j) * p.2) :=
    fun j => isEndDiffeo_of_deriv_pos (hφ j) (hφd j) (hφe j)
  have hA := isRelLinkParam_comp_endDiffeo (isRelLinkParam_modelArcs hθ (arcMatching cW ν) hγ)
    (contDiff_modelArcs θ w (arcMatching cW ν) hγsm) hπbij hρ
  have hAset := arcSet_comp_endDiffeo (modelArcs θ w (arcMatching cW ν) γ) hπbij.2 hρ
  -- ... and made thinner: the rectangles of the cut
  have hW := relIsotopic_arcSet_profile hA
    (P := fun j y => lam j (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j * y))
    (fun j => (hlamsm j).comp (by fun_prop)) (fun j y => hlam j _)
    (fun j => by simp only [mul_zero, add_zero]; exact hlam0 j)
    (fun j => by simp only [mul_one]; exact hlam1 j)
  have hthin : (arcSet fun j (p : ℝ × ℝ) => modelArcs θ w (arcMatching cW ν) γ (π j)
      (φ j p.1, arcSign cW j (ν j) *
        (lam j (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j * p.1) * p.2))) =
      arcSet (cutArcs iW tW cW Ψ) := by
    refine arcSet_congr fun j p hp => ?_
    rw [hmodel]
    exact (hrep j p.1 hp.1 p.2 (abs_le.2 hp.2)).symm
  have hW' : Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl (stdPts θ w)
      (arcSet (modelArcs θ w (arcMatching cW ν) γ)) (arcSet (cutArcs iW tW cW Ψ)) := by
    rw [← hAset, ← hthin]
    exact hW
  -- the annuli of the cut lie in a box which the rectangles do not meet
  have hcut := hg.isRelLinkParam_cut hσ
  have hband0 : bandSet (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ × ℝ → E3) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  have hcut0 : IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) (fun i : Fin 0 => i.elim0)
      (cutArcs iW tW cW Ψ) := by
    obtain ⟨-, -, h3, h4, h5, -, h7, h8, h9⟩ := hcut
    exact ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0, h3, h4, h5, fun i => i.elim0, h7, h8, h9⟩
  have hin : ∀ i s t, |t| ≤ 1 →
      cutBands iW Ψ i (s, t) 0 ^ 2 + cutBands iW Ψ i (s, t) 1 ^ 2 < (7 / 8 : ℝ) ^ 2 ∧
        (1 / 16 : ℝ) < cutBands iW Ψ i (s, t) 2 ∧ cutBands iW Ψ i (s, t) 2 < 7 / 16 := by
    intro i s t ht
    have hne : ∀ l, iW l ≠ cutIdx iW i := cutIdx_ne iW i
    have har : Ψ (cutIdx iW i) (s, t) ∈ arena :=
      hg.inner _ s t ht (by rintro ⟨l, -, -, hl, -⟩; exact hne l hl)
    exact ⟨har.1, hbox _ hne s t ht⟩
  have hout : ∀ p ∈ bandSet (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ × ℝ → E3) ∪
      arcSet (cutArcs iW tW cW Ψ),
      ¬ (p 0 ^ 2 + p 1 ^ 2 ≤ (7 / 8 : ℝ) ^ 2 ∧ (1 / 16 : ℝ) ≤ p 2 ∧ p 2 ≤ 7 / 16) := by
    rintro p (⟨i, -⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
    · exact i.elim0
    · rintro ⟨-, -, h⟩
      rw [hrep j s ⟨hs0, hs1⟩ t ht, canonBand_apply_two] at h
      linarith [half_le_canonHeight n (arcLo cW j (ν j)) (-(3 / 8) + 7 / 4 * φ j s)]
  have hL0 : Directed.IsRelLink 𝓘(ℝ, E3) cyl (stdPts θ w)
      (bandSet (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ × ℝ → E3) ∪
        arcSet (cutArcs iW tW cW Ψ)) := ⟨0, n, _, _, hcut0, rfl⟩
  have hset : bandSet (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ × ℝ → E3) ∪
      arcSet (cutArcs iW tW cW Ψ) ∪ bandSet (cutBands iW Ψ) = bandSet Ψ ∩ cyl := by
    rw [hband0, Set.empty_union, hg.inter_cyl_eq hσ, Set.union_comm]
  have hL' : Directed.IsRelLink 𝓘(ℝ, E3) cyl (stdPts θ w)
      (bandSet (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ × ℝ → E3) ∪
        arcSet (cutArcs iW tW cW Ψ) ∪ bandSet (cutBands iW Ψ)) := by
    rw [hset]
    exact hg.isRelLink hσ
  obtain ⟨r, hr⟩ := exists_smul_of_box a x (stdPts θ w) (isFramedPoints_stdPts hθ)
    (ρ := 7 / 8) (z₁ := 1 / 16) (z₂ := 7 / 16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hcut0 hcut.1 hin hout hL0 hL'
  refine ⟨arcMatching cW ν, γ, hγ, r, ?_⟩
  have e1 : qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
      ⟨bandSet Ψ ∩ cyl, hg.isRelLink hσ⟩ =
      qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x ⟨_, hL'⟩ :=
    congrArg _ (Subtype.ext hset.symm)
  have e2 : qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x
      ⟨arcSet (modelArcs θ w (arcMatching cW ν) γ),
        isRelLink_arcSet (isRelLinkParam_modelArcs hθ (arcMatching cW ν) hγ)⟩ =
      qmk (Manifold.Orientation.euclidean 3) (stdPts θ w) a x ⟨_, hL0⟩ := by
    refine qmk_eq_of_relIsotopic (Manifold.Orientation.euclidean 3) a x
      (Relation.EqvGen.rel _ _ ?_)
    show Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl (stdPts θ w)
      (arcSet (modelArcs θ w (arcMatching cW ν) γ))
      (bandSet (fun i : Fin 0 => i.elim0 : Fin 0 → ℝ × ℝ → E3) ∪ arcSet (cutArcs iW tW cW Ψ))
    rw [hband0, Set.empty_union]
    exact hW'
  rw [e1, hr, e2]

end Module

end RelKauffmanCylinder

end Skein
