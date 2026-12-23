/-
Parametrised bands in the plane for tests of crossingless links.
-/
import Canon.Lemmas.Skein.RogerYang.PlaneLinks

/-!
# Rings, segments and a tilted arc in the thickened plane

A ring is an annulus around the origin, vertical or bulged.  Families of segments are
vertical bands between punctures on the first axis, and the tilted arc is a band whose framing
leaves the vertical direction in its interior.

## Main statements

* `Skein.RogerYang.Plane.isLinkParam_ringBand`, `isLinkParam_segments`,
  `isLinkParam_tiltedBand`: they parametrise links.
-/

noncomputable section

namespace Skein.RogerYang.Plane

open scoped Manifold ContDiff
open Set

/-- The ring whose point at the parameter `(s, t)` lies over the radius `r t` at the angle
`2 π s`, at the height `t / 4`. -/
def ringBand (r : ℝ → ℝ) (p : ℝ × ℝ) : E2 × ℝ :=
  (point (r p.2 * Real.cos (2 * Real.pi * p.1)) (r p.2 * Real.sin (2 * Real.pi * p.1)), p.2 / 4)

/-- A radius equal to `2` at the middle and from `|t| = 1` on, but not in between. -/
def bulge (t : ℝ) : ℝ :=
  2 + t * hill t

/-- The bulged radius is smooth. -/
theorem contDiff_bulge : ContDiff ℝ ∞ bulge :=
  contDiff_const.add (contDiff_id.mul contDiff_hill)

/-- The bulged radius is `2` from `|t| = 1` on. -/
theorem bulge_eq_two {t : ℝ} (ht : 1 ≤ |t|) : bulge t = 2 := by
  rw [bulge, hill_eq_zero (by nlinarith [abs_mul_abs_self t]), mul_zero, add_zero]

/-- The bulged radius is positive. -/
theorem bulge_pos (t : ℝ) : 0 < bulge t := by
  rcases le_total 1 |t| with h | h
  · rw [bulge_eq_two h]
    exact two_pos
  · have h0 : 0 ≤ hill t := Real.smoothTransition.nonneg _
    have h1 : hill t ≤ 1 := Real.smoothTransition.le_one _
    obtain ⟨h2, h3⟩ := abs_le.1 h
    rw [bulge]
    nlinarith

/-- The bulged radius is not `2` at `1 / 2`. -/
theorem bulge_half : bulge (1 / 2) ≠ 2 := by
  have h : 0 < hill (1 / 2) := Real.smoothTransition.pos_of_pos (by norm_num)
  rw [bulge]
  linarith

/-- A point with smooth coordinates moves smoothly. -/
theorem contDiff_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => point (f x) (g x) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [point] using hf
  · simpa [point] using hg

/-- The ring is smooth. -/
theorem contDiff_ringBand {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ (ringBand r) := by
  refine (contDiff_point ?_ ?_).prodMk (by fun_prop)
  · exact (hr.comp contDiff_snd).mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))
  · exact (hr.comp contDiff_snd).mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))

/-- A band has injective differential where a directional derivative criterion holds. -/
theorem injective_mfderiv_of_fderiv {f : ℝ × ℝ → E2 × ℝ} {p : ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ v, fderiv ℝ f p v = 0 → v = 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f p) := by
  have hM : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f p (fderiv ℝ f p) := by
    rw [← modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ((hf.differentiable (by simp)) p).hasFDerivAt.hasMFDerivAt
  rw [hM.mfderiv]
  intro (v : ℝ × ℝ) (w : ℝ × ℝ) (e : fderiv ℝ f p v = fderiv ℝ f p w)
  exact sub_eq_zero.1 (h (v - w) ((map_sub (fderiv ℝ f p) v w).trans (sub_eq_zero.2 e)))

/-- A map into the thickened plane that is smooth in the usual sense is smooth as a map of
manifolds. -/
theorem contMDiff_of_contDiff {f : ℝ × ℝ → E2 × ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ f := by
  exact (contMDiff_iff_contDiff.2 hf.fst).prodMk (contMDiff_iff_contDiff.2 hf.snd)

/-- The ring has injective differential. -/
theorem fderiv_ringBand_ne_zero {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) {p : ℝ × ℝ}
    (hp : r p.2 ≠ 0) (v : ℝ × ℝ) (h : fderiv ℝ (ringBand r) p v = 0) : v = 0 := by
  set θ := 2 * Real.pi * p.1
  have hθ : HasFDerivAt (fun q : ℝ × ℝ => 2 * Real.pi * q.1)
      ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa using (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2 * Real.pi)
  have hR : HasFDerivAt (fun q : ℝ × ℝ => r q.2)
      ((deriv r p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hr.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd
  have hq : HasFDerivAt (fun q : ℝ × ℝ => q.2 / 4)
      ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [div_eq_inv_mul] using (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (1 / 4 : ℝ)
  have hd := ((contDiff_ringBand hr).differentiable (by simp) p).hasFDerivAt
  have e1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ E2 ℝ)).hasFDerivAt.comp p hd
  have e2 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ E2 ℝ)).hasFDerivAt.comp p hd
  have e3 := (ContinuousLinearMap.snd ℝ E2 ℝ).hasFDerivAt.comp p hd
  have w1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (e1.unique (hR.mul hθ.cos))
  have w2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (e2.unique (hR.mul hθ.sin))
  have w3 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) (e3.unique hq)
  simp [h] at w1 w2 w3
  have hv1 : r p.2 * (2 * Real.pi * v.1) = 0 := by
    linear_combination Real.sin θ * w1 + (-Real.cos θ) * w2 +
      (-(r p.2 * (2 * Real.pi * v.1))) * Real.sin_sq_add_cos_sq θ
  exact Prod.ext (by simpa [hp, Real.pi_ne_zero] using hv1) w3

/-- A ring with positive radius parametrises a framed knot. -/
theorem isBandFamily_ringBand {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hpos : ∀ t, 0 < r t) :
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => ringBand r := by
  refine ⟨fun _ => contMDiff_of_contDiff (contDiff_ringBand hr), fun _ s t => ?_,
    fun _ s t _ => injective_mfderiv_of_fderiv (contDiff_ringBand hr)
      (fderiv_ringBand_ne_zero hr (hpos t).ne'), ?_, fun _ _ _ _ => ?_⟩
  · simp [ringBand, mul_add]
  · intro i j s t s' t' _ _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨hc, hs⟩ := point_eq_iff.1 h1
    simp only [ringBand] at h2
    obtain rfl : t = t' := by linarith
    refine ⟨Subsingleton.elim i j, rfl, ?_⟩
    have hA : ((2 * Real.pi * s : ℝ) : Real.Angle) = ((2 * Real.pi * s' : ℝ) : Real.Angle) :=
      Real.Angle.cos_sin_inj (mul_left_cancel₀ (hpos t).ne' hc) (mul_left_cancel₀ (hpos t).ne' hs)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA.symm
    exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hk)⟩
  · exact BoundarylessManifold.isInteriorPoint

/-- A ring parametrises a link of the plane without punctures. -/
theorem isLinkParam_ringBand {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hpos : ∀ t, 0 < r t) :
    IsLinkParam (∅ : Set E2) (fun _ : Fin 1 => ringBand r)
      (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → E2 × ℝ)) :=
  ⟨isBandFamily_ringBand hr hpos, fun _ _ => id, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by simp [arcBandSet]⟩

/-- Vertical bands over segments of the first axis, at given heights, parametrise a link when
their ends and no other points lie over punctures and they do not meet. -/
theorem isLinkParam_segments {m : ℕ} {V : Set E2} (a b d : Fin m → ℝ) (hab : ∀ j, a j ≠ b j)
    (hd : ∀ j k, j ≠ k → 1 / 2 < |d j - d k|)
    (hV : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (point ((1 - t) * a j + t * b j) 0 ∈ V ↔ t = 0 ∨ t = 1)) :
    IsLinkParam V (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      (fun j => graphBand 0 (fun _ => d j) (a j) (b j)) := by
  obtain ⟨h1, h2, -⟩ := isLinkParam_empty (V := V)
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun p hp => hp.choose.elim0,
    fun j => (contMDiff_graphBand contDiff_const contDiff_const).contMDiffOn,
    fun j p hp => injective_mfderivWithin_graphBand contDiff_const contDiff_const (hab j) hp,
    fun j k p hp q hq h => ?_, fun j p hp => hV j p.1 hp.1, fun j t _ s _ => rfl,
    fun j t _ s _ s' _ hs => ?_, by simp [bandSet]⟩
  · have hjk : j = k := by
      by_contra hne
      have e := congrArg Prod.snd h
      simp only [graphBand] at e
      have e' : d j - d k = (q.2 - p.2) / 4 := by linarith
      have := hd j k hne
      rw [e', abs_div, abs_of_pos (four_pos (α := ℝ)), lt_div_iff₀ four_pos] at this
      linarith [abs_sub_le_iff.2 ⟨show q.2 - p.2 ≤ 2 by linarith [hq.2.2, hp.2.1],
        show p.2 - q.2 ≤ 2 by linarith [hp.2.2, hq.2.1]⟩]
    subst hjk
    exact ⟨rfl, graphBand_injective (hab j) h⟩
  · show d j + s / 4 < d j + s' / 4
    linarith

/-- A band from `(0, 0)` to `(5, 0)` whose framing leaves the vertical direction in between. -/
def tiltedBand (p : ℝ × ℝ) : E2 × ℝ :=
  (point (5 * p.1) (p.1 * (1 - p.1) * p.2), p.2 / 4)

/-- The tilted band parametrises a link. -/
theorem isLinkParam_tiltedBand :
    IsLinkParam ({point 0 0, point 5 0} : Set E2) (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → E2 × ℝ))
      (fun _ : Fin 1 => tiltedBand) := by
  have hf : ContDiff ℝ ∞ tiltedBand :=
    (contDiff_point (by fun_prop) (by fun_prop)).prodMk (by fun_prop)
  have hinj : Function.Injective tiltedBand := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have e := (point_eq_iff.1 h1).1
    simp only [tiltedBand] at h2
    exact Prod.ext (by linarith) (by linarith)
  have hd : ∀ p v, fderiv ℝ tiltedBand p v = 0 → v = 0 := by
    intro p v h
    have hD := (hf.differentiable (by simp) p).hasFDerivAt
    have e1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ E2 ℝ)).hasFDerivAt.comp p hD
    have e3 := (ContinuousLinearMap.snd ℝ E2 ℝ).hasFDerivAt.comp p hD
    have u1 := e1.unique ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul 5)
    have hq : HasFDerivAt (fun q : ℝ × ℝ => q.2 / 4) ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      simpa [div_eq_inv_mul] using (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (1 / 4 : ℝ)
    have u3 := e3.unique hq
    have w1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) u1
    have w3 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) u3
    simp [h] at w1 w3
    exact Prod.ext w1 w3
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun p hp => hp.choose.elim0,
    fun _ => (contMDiff_of_contDiff hf).contMDiffOn, fun _ p hp => ?_,
    fun j k p _ q _ h => ⟨Subsingleton.elim j k, hinj h⟩, fun _ p hp => ?_,
    fun _ t ht s _ => ?_, fun _ t _ s _ s' _ hs => ?_, by simp [bandSet]⟩
  · rw [mfderivWithin_eq_mfderiv (HalfPlaneBand.uniqueMDiffOn_bandRect p hp)
      ((contMDiff_of_contDiff hf).mdifferentiableAt (by simp))]
    exact injective_mfderiv_of_fderiv hf (hd p)
  · simp only [tiltedBand, mem_insert_iff, mem_singleton_iff, point_eq_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    · rintro (h | h) <;> simp [h]
  · rcases ht with rfl | rfl <;> simp [tiltedBand]
  · show s / 4 < s' / 4
    linarith

end Skein.RogerYang.Plane

end
