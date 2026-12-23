/-
Slides of rings in the level of an attaching link.
-/
import Canon.Lemmas.Published5.Cerf.Rings
import Canon.Published5.Cerf.Parallel

/-!
# Slides of rings

A patch of the level of an attaching link carries the two rings and the slid ring there, and so does
each solid torus in the level.

## Main definitions

* `Published5.Cerf.Rings.IsRingChart`: cylindrical coordinates on a solid torus in the level.
* `Published5.Cerf.Rings.IsRingSlide`: two attaching links that are related by the slide of a ring
  over another one.
* `Published5.Cerf.Rings.rings`, `Published5.Cerf.Rings.slidRings`: two circles about the same axis,
  before and after the slide.
* `Published5.Cerf.Rings.withParallel`, `Published5.Cerf.Rings.withSlidParallel`: an attaching link
  with one more component, which runs beside a given one, before and after the slide over that one.

## Main results

* `Published5.Cerf.Rings.IsRingSlide.isBandSum`: the parallels of the slid ring are band sums.
-/

open Manifold Metric Set Real
open scoped Manifold ContDiff

noncomputable section

namespace Published5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The points of a parallel. -/
theorem AttachingLink.mem_carrier_parallel [T2Space M] [IsManifold (𝓡 4) ∞ M] {L : AttachingLink M}
    {i : Fin L.numTubes} {w : closedBall (0 : ℂ) 1} {x : M} :
    x ∈ (L.parallel i w).carrier ↔ ∃ t : ℝ, L.tube i (t, w) = x := by
  rw [Kirby.carrier_knot]
  rfl

namespace Rings

/-! ### Ring charts -/

/-- The part of the cylindrical coordinates in which the two rings and the thickened square lie. -/
def ringBox : Set (ℝ × ℝ × ℝ) := {q | |q.1| ≤ 1 ∧ |q.2.2| ≤ 3}

/-- Bounds for the logarithm of two. -/
theorem log_two_bounds : 1 / 2 ≤ log 2 ∧ log 2 ≤ 7 / 8 :=
  ⟨by linarith [one_sub_inv_le_log_of_pos (zero_lt_two' ℝ)],
    (log_le_iff_le_exp two_pos).2
      (by linarith [quadratic_le_exp_of_nonneg (x := 7 / 8) (by norm_num)])⟩

/-- The first solid torus lies in the box. -/
theorem inner_mem_ringBox (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) : inner (t, w) ∈ ringBox := by
  have hb := disc_bounds hw
  constructor <;> simp only [inner, abs_le] <;> constructor <;> linarith [hb.1.1, hb.1.2, hb.2.1,
    hb.2.2]

/-- The second solid torus lies in the box. -/
theorem outer_mem_ringBox {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    outer r (t, w) ∈ ringBox := by
  have hb := disc_bounds hw
  have hl := log_two_bounds
  constructor <;> simp only [outer, abs_le] <;> constructor <;> nlinarith [hb.1.1, hb.1.2, hb.2.1,
    hb.2.2]

/-- The slid solid torus lies in the box. -/
theorem slid_mem_ringBox (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) : slid (t, w) ∈ ringBox := by
  have hb := disc_bounds hw
  have hl := log_two_bounds
  have h0 := Kirby.stadiumX_nonneg t
  have h1 := Kirby.stadiumX_le_one t
  have h2 : |(1 + w.im / 8) * (Kirby.stadiumX t - 1 / 2)| ≤ 9 / 8 * (1 / 2) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (by norm_num)
  rw [abs_le] at h2
  constructor <;> simp only [slid, abs_le] <;> constructor
  · nlinarith
  · nlinarith
  · linarith
  · linarith

/-- The thickened square lies in the box. -/
theorem halfAnnuli_mem_ringBox {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    halfAnnuli q ∈ ringBox := by
  have hl := log_two_bounds
  have h0 := hq.1.1
  have h1 := hq.2.1
  have h2 := hq.1.2.1
  have h3 := hq.2.2.1
  simp at h0 h1 h2 h3
  constructor <;> simp only [halfAnnuli, abs_le] <;> constructor <;> nlinarith

/-- The map `Ψ` gives cylindrical coordinates on a solid torus in the zero level of the function
`h`: triples with the same point of three-space have the same image, and in the box `ringBox` the
map is immersed and only such triples have the same image. -/
structure IsRingChart (h : M → ℝ) (Ψ : ℝ × ℝ × ℝ → M) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) ∞ Ψ
  /-- The map takes its values in the level. -/
  apply_eq_zero (q : ℝ × ℝ × ℝ) : h (Ψ q) = 0
  /-- The map does not change by turns about the axis. -/
  congr {q q' : ℝ × ℝ × ℝ} (hq : polar q = polar q') : Ψ q = Ψ q'
  /-- The map is immersed in the box. -/
  mfderiv_injective {q : ℝ × ℝ × ℝ} (hq : q ∈ ringBox) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) Ψ q)
  /-- Triples of the box with the same image differ by turns about the axis. -/
  polar_eq {q q' : ℝ × ℝ × ℝ} (hq : q ∈ ringBox) (hq' : q' ∈ ringBox) (h : Ψ q = Ψ q') :
    polar q = polar q'

namespace IsRingChart

variable {h : M → ℝ} {Ψ : ℝ × ℝ × ℝ → M}

/-- A smooth map into the coordinates gives a smooth map into the level. -/
theorem contMDiff_comp (hΨ : IsRingChart h Ψ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ × ℝ × ℝ} (hg : ContDiff ℝ ∞ g) : ContMDiff 𝓘(ℝ, E) (𝓡 4) ∞ fun p => Ψ (g p) :=
  hΨ.contMDiff.comp hg.contMDiff

/-- An immersion into the box gives an immersion into the level. -/
theorem mfderiv_comp_injective (hΨ : IsRingChart h Ψ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ × ℝ × ℝ} {p : E} (hg : DifferentiableAt ℝ g p)
    (hp : g p ∈ ringBox) (hinj : Function.Injective (fderiv ℝ g p)) :
    Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 4) (fun p => Ψ (g p)) p) :=
  Cerf.mfderiv_comp_injective (hΨ.contMDiff.mdifferentiableAt (by simp)) (hΨ.mfderiv_injective hp)
    hg hinj

/-- Solid tori in the box give solid tori in the level. -/
theorem isTubeFamily (hΨ : IsRingChart h Ψ) {n : ℕ} {g : Fin n → ℝ × ℂ → ℝ × ℝ × ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hbox : ∀ i t w, ‖w‖ ≤ 1 → g i (t, w) ∈ ringBox)
    (hT : IsSolidTori fun i p => polar (g i p)) : IsTubeFamily h fun i p => Ψ (g i p) := by
  refine ⟨fun i => ?_, fun i t w => hΨ.congr (hT.2.1 i t w), fun i p => hΨ.apply_eq_zero _,
    fun i t w hw => ?_, fun i j s t w w' hw hw' h' =>
      hT.2.2.2 i j s t w w' hw hw' (hΨ.polar_eq (hbox i s w hw) (hbox j t w' hw') h')⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hΨ.contMDiff_comp (hg i)
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have h1 := (hg i).differentiable (by simp) (t, w)
    refine hΨ.mfderiv_comp_injective h1 (hbox i t w hw) ?_
    have h2 : fderiv ℝ (fun p => polar (g i p)) (t, w) = _ :=
      (((contDiff_polar.differentiable (by simp)) (g i (t, w))).hasFDerivAt.comp (t, w)
        h1.hasFDerivAt).fderiv
    have h3 := hT.2.2.1 i t w hw
    rw [h2] at h3
    exact Function.Injective.of_comp h3

end IsRingChart

/-- A patch of the level is a ring chart. -/
theorem _root_.Published5.Cerf.IsPatch.isRingChart {h : M → ℝ} {φ : ℂ × ℝ → M}
    (hφ : IsPatch h φ) : IsRingChart h fun q => φ (polar q) where
  contMDiff := hφ.contMDiff_comp contDiff_polar
  apply_eq_zero _ := hφ.2.2.2 _
  congr := congrArg φ
  mfderiv_injective {q} _ :=
    hφ.mfderiv_comp_injective (contDiff_polar.differentiable (by simp) q) (fderiv_polar_injective q)
  polar_eq _ _ h := hφ.2.1 h

/-- The point of the solid torus with the cylindrical coordinates `q`: the circle of radius two at
the height zero is the core, which runs in the other direction. -/
def discPoint (q : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  (-q.2.1, Complex.equivRealProdCLM.symm (q.2.2 / 48, (q.1 - log 2) / 2))

/-- The box lies in the solid torus. -/
theorem norm_discPoint_le {q : ℝ × ℝ × ℝ} (hq : q ∈ ringBox) : ‖(discPoint q).2‖ ≤ 1 := by
  have hl := log_two_bounds
  obtain ⟨h1, h2⟩ := hq
  rw [abs_le] at h1 h2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h3 : |q.2.2 / 48| ≤ 1 / 16 := abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : |(q.1 - log 2) / 2| ≤ 15 / 16 := abs_le.2 ⟨by linarith, by linarith⟩
  simp only [discPoint, Complex.equivRealProdCLM_symm_apply_re,
    Complex.equivRealProdCLM_symm_apply_im]
  linarith

/-- The second solid torus is a thinner solid torus about the core. -/
theorem discPoint_outer (r t : ℝ) (w : ℂ) : discPoint (outer r (t, w)) = (t, (r / 16 : ℝ) * w) := by
  refine Prod.ext (by simp [discPoint, outer]) (Complex.ext ?_ ?_) <;>
    simp [discPoint, outer] <;> ring

/-- A solid torus in the level is a ring chart. -/
theorem _root_.Published5.Cerf.IsTubeFamily.isRingChart {h : M → ℝ} {n : ℕ}
    {T : Fin n → ℝ × ℂ → M} (hT : IsTubeFamily h T) (k : Fin n) :
    IsRingChart h fun q => T k (discPoint q) := by
  have hd : ContDiff ℝ ∞ discPoint :=
    contDiff_snd.fst.neg.prodMk (Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_snd.snd.div_const _).prodMk ((contDiff_fst.sub contDiff_const).div_const _)))
  refine ⟨(hT.contMDiff_self k).comp hd.contMDiff, fun q => hT.apply_eq_zero k _,
    fun {q q'} hq => ?_, fun {q} hq => ?_, fun {q q'} hq hq' hqq => ?_⟩
  · obtain ⟨h1, h2, m, hm⟩ := polar_eq_polar (x := q.1) (y := q.2.1) (z := q.2.2) hq
    have h3 : Function.Periodic (fun t => T k (t, (discPoint q).2)) (2 * π) := fun t =>
      hT.periodic k t _
    have h4 := h3.int_mul m (-q.2.1)
    have h5 : (discPoint q).2 = (discPoint q').2 := by simp only [discPoint, h1, h2]
    show T k (-q.2.1, (discPoint q).2) = T k (-q'.2.1, (discPoint q').2)
    rw [← h5, ← h4]
    congr 2
    linarith
  · refine Cerf.mfderiv_comp_injective (φ := T k)
      ((hT.contMDiff_self k).mdifferentiableAt (by simp))
      (hT.mfderiv_self_injective k (norm_discPoint_le hq)) (hd.differentiable (by simp) q)
      (fderiv_injective_of_leftInverse
        (h := fun p : ℝ × ℂ => (log 2 + 2 * p.2.im, -p.1, 48 * p.2.re))
        (hd.differentiable (by simp) q) ?_ fun q => ?_)
    · have h3 : Differentiable ℝ fun p : ℝ × ℂ => p.2.im :=
        Complex.imCLM.differentiable.comp differentiable_snd
      have h4 : Differentiable ℝ fun p : ℝ × ℂ => p.2.re :=
        Complex.reCLM.differentiable.comp differentiable_snd
      fun_prop
    · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [discPoint] <;> ring
  · obtain ⟨-, h1, m, hm⟩ := hT.injective k k _ _ _ _ (norm_discPoint_le hq)
      (norm_discPoint_le hq') hqq
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp [discPoint] at h2 h3 hm
    obtain ⟨x, y, z⟩ := q
    obtain ⟨x', y', z'⟩ := q'
    simp only at h2 h3 hm
    obtain rfl : x = x' := by linarith
    obtain rfl : z = z' := by linarith
    rw [← polar_add_turn x y z m]
    congr 3
    linarith

/-! ### The slide -/

variable [T2Space M] [IsManifold (𝓡 4) ∞ M]

/-- In the ring chart `Ψ` the components `i` and `j` of the attaching link `L` are the two rings,
and the components of `L'` are those after the slide.  The other components stay away. -/
structure IsRingSlide (L L' : AttachingLink M) (Ψ : ℝ × ℝ × ℝ → M)
    (e : Fin L.numTubes ≃ Fin L'.numTubes) (i j : Fin L.numTubes) : Prop where
  /-- The map is a ring chart. -/
  isRingChart : IsRingChart L.cut Ψ
  /-- The two components are different. -/
  ne : i ≠ j
  /-- The level stays. -/
  cut_eq : L'.cut = L.cut
  /-- The component `i` is the first ring. -/
  tube_left (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) : L.tube i (t, w) = Ψ (inner (t, w))
  /-- The component `j` is the second ring. -/
  tube_right (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) : L.tube j (t, w) = Ψ (outer 1 (t, w))
  /-- The new component is the slid ring. -/
  tube_new (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) : L'.tube (e i) (t, w) = Ψ (slid (t, w))
  /-- The other components become thinner. -/
  tube_eq (k : Fin L.numTubes) (hk : k ≠ i) (t : ℝ) (w : ℂ) :
    L'.tube (e k) (t, w) = L.tube k (t, (1 / 4 : ℝ) * w)
  /-- The other components do not meet the box. -/
  apply_ne_tube (k : Fin L.numTubes) (hk : k ≠ i) (hk' : k ≠ j) (q : ℝ × ℝ × ℝ) (hq : q ∈ ringBox)
    (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) : Ψ q ≠ L.tube k (t, w)

namespace IsRingSlide

variable {L L' : AttachingLink M} {Ψ : ℝ × ℝ × ℝ → M} {e : Fin L.numTubes ≃ Fin L'.numTubes}
  {i j : Fin L.numTubes}

/-- The thickened square stays away from the other components, also from the second ring. -/
theorem halfAnnuli_ne_tube (h : IsRingSlide L L' Ψ e i j) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) {k : Fin L.numTubes} (hk : k ≠ i) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ < 2 / 3) : Ψ (halfAnnuli p) ≠ L.tube k (t, w) := fun h' => by
  have hw' : ‖w‖ ≤ 1 := hw.le.trans (by norm_num)
  by_cases hkj : k = j
  · subst hkj
    rw [h.tube_right t w hw'] at h'
    have h2 := (polar_eq_polar (h.isRingChart.polar_eq (halfAnnuli_mem_ringBox hp)
      (outer_mem_ringBox zero_le_one le_rfl t hw') h')).2.1
    have h3 := (Complex.re_le_norm w).trans_lt hw
    have h4 := hp.1.1
    simp at h2 h4
    linarith
  · exact h.apply_ne_tube k hk hkj _ (halfAnnuli_mem_ringBox hp) t w hw' h'

/-- The points of the parallels at the distances in the unit interval. -/
theorem norm_ofReal_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ‖(u : ℂ)‖ ≤ 1 := by
  simpa [abs_of_nonneg hu.1] using hu.2

/-- The thickened square meets the parallels of the first ring in one side alone. -/
theorem eq_zero_of_halfAnnuli_eq (h : IsRingSlide L L' Ψ e i j) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) {t u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h' : Ψ (halfAnnuli p) = L.tube i (t, u)) : p.2.1 = 0 := by
  have hlog : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  rw [h.tube_left t u (norm_ofReal_le hu)] at h'
  simpa [hlog] using (polar_eq_polar (h.isRingChart.polar_eq (halfAnnuli_mem_ringBox hp)
    (inner_mem_ringBox t (norm_ofReal_le hu)) h')).1

/-- The thickened square meets the parallels of the second ring in the opposite side alone. -/
theorem eq_one_of_halfAnnuli_eq (h : IsRingSlide L L' Ψ e i j) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) {t u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h' : Ψ (halfAnnuli p) = L.tube j (t, u)) : p.2.1 = 1 := by
  have hlog : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  rw [h.tube_right t u (norm_ofReal_le hu)] at h'
  simpa [hlog] using (polar_eq_polar (h.isRingChart.polar_eq (halfAnnuli_mem_ringBox hp)
    (outer_mem_ringBox zero_le_one le_rfl t (norm_ofReal_le hu)) h')).1

/-- The thickened square is immersed. -/
theorem mfderiv_halfAnnuli_injective (h : IsRingSlide L L' Ψ e i j) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) : Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) (fun q => Ψ (halfAnnuli q)) p) :=
  h.isRingChart.mfderiv_comp_injective (contDiff_halfAnnuli.differentiable (by simp) p)
    (halfAnnuli_mem_ringBox hp) (fderiv_halfAnnuli_injective p)

/-- The thickened square is embedded. -/
theorem injOn_halfAnnuli (h : IsRingSlide L L' Ψ e i j) :
    InjOn (fun q => Ψ (halfAnnuli q)) (Icc 0 1) := fun _ hp _ hq hpq =>
  halfAnnuli_injOn hp hq
    (h.isRingChart.polar_eq (halfAnnuli_mem_ringBox hp) (halfAnnuli_mem_ringBox hq) hpq)

/-- The parallels of the slid ring are band sums of parallels of the two rings, along the slices of
the thickened square. -/
theorem isBandSum (h : IsRingSlide L L' Ψ e i j) {u : ℝ} {w w' : closedBall (0 : ℂ) 1}
    (hu : 0 ≤ u) (hw : (w : ℂ) = u) (hw' : (w' : ℂ) = (2 + u) / 3) :
    Kirby.IsBandSum (fun p => Ψ (halfAnnuli (u, p))) (L.parallel i w) (L.parallel j w')
      (L'.parallel (e i) w) := by
  have hlog : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  have hpi := pi_pos
  have hre : (w : ℂ).re = u := by rw [hw]; simp
  have him : (w : ℂ).im = 0 := by rw [hw]; simp
  have hw1 := mem_closedBall_zero_iff.1 w.2
  have hw1' := mem_closedBall_zero_iff.1 w'.2
  have hu1 : u ≤ 1 := hre ▸ (Complex.re_le_norm _).trans hw1
  have hre' : (w' : ℂ).re = (2 + u) / 3 := by rw [hw']; norm_cast
  have him' : (w' : ℂ).im = 0 := by rw [hw']; norm_cast
  have hi (t : ℝ) : inner (t, w) = (0, t, 2 + u) := by simp [inner, hre, him]
  have ho (t : ℝ) : outer 1 (t, w') = (log 2, -t, 2 + u) := by
    simp [outer, hre', him']
    ring
  have hi' (t : ℝ) : ((0, t, 2 + u) : ℝ × ℝ × ℝ) ∈ ringBox := hi t ▸ inner_mem_ringBox t hw1
  have ho' (t : ℝ) : (log 2, t, 2 + u) ∈ ringBox := by
    have := ho (-t) ▸ outer_mem_ringBox zero_le_one le_rfl (-t) hw1'
    rwa [neg_neg] at this
  have e1 : ∀ t, L.tube i (t, w) = Ψ (0, t, 2 + u) := fun t => by rw [h.tube_left t w hw1, hi]
  have e2 : ∀ t, L.tube j (t, w') = Ψ (log 2, -t, 2 + u) := fun t => by
    rw [h.tube_right t w' hw1', ho]
  have hmem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : (u, p) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    ⟨⟨hu, hp.1⟩, ⟨hu1, hp.2⟩⟩
  have hb : Kirby.IsBand (fun p => Ψ (halfAnnuli (u, p))) (L.parallel i w) (L.parallel j w') := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact h.isRingChart.contMDiff_comp
        (contDiff_halfAnnuli.comp (contDiff_const.prodMk contDiff_id))
    · intro p hp q hq hpq
      exact congrArg Prod.snd (h.injOn_halfAnnuli (hmem hp) (hmem hq) hpq)
    · intro p hp
      have h1 : HasFDerivAt (fun p => halfAnnuli (u, p))
          ((fderiv ℝ halfAnnuli (u, p)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) p :=
        ((contDiff_halfAnnuli.differentiable (by simp)) (u, p)).hasFDerivAt.comp p
          (hasFDerivAt_prodMk_right u p)
      refine h.isRingChart.mfderiv_comp_injective h1.differentiableAt
        (halfAnnuli_mem_ringBox (hmem hp)) ?_
      rw [h1.fderiv]
      exact (fderiv_halfAnnuli_injective _).comp fun a b hab => congrArg Prod.snd hab
    · intro p hp
      rw [AttachingLink.mem_carrier_parallel]
      constructor
      · rintro ⟨t, ht⟩
        rw [e1] at ht
        exact (mul_eq_zero.1 (polar_eq_polar (h.isRingChart.polar_eq (hi' t)
          (halfAnnuli_mem_ringBox (hmem hp)) ht)).1.symm).resolve_left hlog
      · intro hp
        exact ⟨π * p.2, by rw [e1]; simp [halfAnnuli, hp]⟩
    · intro p hp
      rw [AttachingLink.mem_carrier_parallel]
      constructor
      · rintro ⟨t, ht⟩
        rw [e2] at ht
        exact mul_left_cancel₀ hlog ((polar_eq_polar (h.isRingChart.polar_eq (ho' _)
          (halfAnnuli_mem_ringBox (hmem hp)) ht)).1.symm.trans (mul_one _).symm)
      · intro hp
        exact ⟨-(π * p.2), by rw [e2]; simp [halfAnnuli, hp]⟩
  have h₀ : ∀ y, (fun p => Ψ (halfAnnuli (u, p))) (0, y) = L.parallel i w 0 (π * y) := fun y => by
    show Ψ _ = L.tube i (π * y, w)
    simp [e1, halfAnnuli]
  have h₁ : ∀ y, (fun p => Ψ (halfAnnuli (u, p))) (1, y) = L.parallel j w' 0 (0 - π * y) :=
    fun y => by
      show Ψ _ = L.tube j (0 - π * y, w')
      simp [e2, halfAnnuli]
  have hdisj : Disjoint (L.parallel i w).carrier (L.parallel j w').carrier := by
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨t, rfl⟩ := AttachingLink.mem_carrier_parallel.1 hx
    obtain ⟨t', ht'⟩ := AttachingLink.mem_carrier_parallel.1 hx'
    rw [e1, e2] at ht'
    exact hlog (polar_eq_polar (h.isRingChart.polar_eq (ho' _) (hi' _) ht')).1
  have hK : L'.parallel (e i) w = Kirby.bandSumKnot _ _ _ 0 hb hdisj h₀ h₁ := by
    refine Knot.Link.ext fun _ t => ?_
    show L'.tube (e i) (t, w) = Ψ (halfAnnuli (u, Kirby.stadiumPath t))
    rw [h.tube_new t w hw1]
    refine h.isRingChart.congr ?_
    have e3 : slid (t, w) = (log 2 * Kirby.stadiumX t, π * Kirby.stadiumY t, 2 + u) := by
      simp only [slid, hre, him, zero_div, add_zero, one_mul]
      congr 2 <;> ring
    rw [e3]
    unfold halfAnnuli Kirby.stadiumPath
    rcases Kirby.stadiumShift_eq t with h | h <;> rw [h]
    · simp
    · rw [← polar_add_turn _ (π * (Kirby.stadiumY t - 2)) _ 1]
      congr 3
      push_cast
      ring
  rw [hK]
  exact Kirby.isBandSum_bandSumKnot hb hdisj h₀ h₁

end IsRingSlide

/-! ### The attaching links -/

section Rings

variable (L : AttachingLink M) {φ : ℂ × ℝ → M} (hφ : IsPatch L.cut φ)

/-- The attaching link of two unknotted circles about the same axis, in a patch of the level. -/
def rings : AttachingLink M := L.withTubes (hφ.isTubeFamily isSolidTori_ringTubes)

/-- The attaching link after the slide. -/
def slidRings : AttachingLink M := L.withTubes (hφ.isTubeFamily isSolidTori_slidTubes)

instance : NeZero (rings L hφ).numTubes := ⟨two_ne_zero⟩

instance : NeZero (slidRings L hφ).numTubes := ⟨two_ne_zero⟩

/-- The two attaching links are related by a slide of rings. -/
theorem rings_isRingSlide :
    IsRingSlide (rings L hφ) (slidRings L hφ) (fun q => φ (polar q)) (Equiv.refl (Fin 2)) 0 1 where
  isRingChart := hφ.isRingChart
  ne := (zero_ne_one : (0 : Fin 2) ≠ 1)
  cut_eq := rfl
  tube_left _ _ _ := rfl
  tube_right _ _ _ := rfl
  tube_new _ _ _ := rfl
  tube_eq k hk t w := by
    obtain rfl : k = 1 := by
      change Fin 2 at k
      change k ≠ (0 : Fin 2) at hk
      change k = (1 : Fin 2)
      omega
    show φ (polar (outer (1 / 4) (t, w))) = φ (polar (outer 1 (t, _)))
    simp [outer, mul_assoc]
  apply_ne_tube k hk hk' := by
    change Fin 2 at k
    change k ≠ (0 : Fin 2) at hk
    change k ≠ (1 : Fin 2) at hk'
    omega

end Rings

section Parallel

variable (L : AttachingLink M) (k : Fin L.numTubes)

/-- A solid torus in the ring chart of the component `k`, and thinner solid tori about all
components. -/
theorem isTubeFamily_cons {g : ℝ × ℂ → ℝ × ℝ × ℝ} (hg : ContDiff ℝ ∞ g)
    (hbox : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → g (t, w) ∈ ringBox) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hT : IsSolidTori ![fun p => polar (g p), fun p => polar (outer r p)]) :
    IsTubeFamily L.cut (Fin.cons (fun p => L.tube k (discPoint (g p)))
      fun i p => L.tube i (p.1, (r / 16 : ℝ) * p.2)) := by
  have hΨ := L.isTubeFamily.isRingChart k
  refine (L.isTubeFamily.thin (by positivity) (by linarith)).cons
    (hΨ.isTubeFamily (fun _ : Fin 1 => hg) (fun _ => hbox) ⟨fun _ => hT.1 0, fun _ => hT.2.1 0,
      fun _ => hT.2.2.1 0, fun i j s t w w' hw hw' h =>
        ⟨Subsingleton.elim _ _, (hT.2.2.2 0 0 s t w w' hw hw' h).2⟩⟩)
    fun i s t w w' hw hw' h => ?_
  have hw'' : ‖((r / 16 : ℝ) : ℂ) * w'‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_one₀ (by linarith) (norm_nonneg _) hw'
  obtain ⟨rfl, -⟩ := L.isTubeFamily.injective _ _ _ _ _ _ (norm_discPoint_le (hbox s w hw)) hw'' h
  rw [← discPoint_outer] at h
  exact zero_ne_one (hT.2.2.2 0 1 s t w w' hw hw'
    (hΨ.polar_eq (hbox s w hw) (outer_mem_ringBox hr.le hr' t hw') h)).1

/-- The attaching link with one more component, which runs beside the component `k` in the other
direction and has the same framing. -/
def withParallel : AttachingLink M :=
  L.withTubes (isTubeFamily_cons L k contDiff_inner (fun t _ => inner_mem_ringBox t) one_pos le_rfl
    isSolidTori_ringTubes)

/-- The attaching link after the new component has been slid over the component `k`. -/
def withSlidParallel : AttachingLink M :=
  L.withTubes (isTubeFamily_cons L k contDiff_slid (fun t _ => slid_mem_ringBox t)
    (r := 1 / 4) (by norm_num) (by norm_num) isSolidTori_slidTubes)

/-- The two attaching links are related by a slide of rings. -/
theorem withParallel_isRingSlide : IsRingSlide (withParallel L k) (withSlidParallel L k)
    (fun q => L.tube k (discPoint q)) (Equiv.refl (Fin (L.numTubes + 1))) (0 : Fin (L.numTubes + 1))
      k.succ where
  isRingChart := L.isTubeFamily.isRingChart k
  ne := (Fin.succ_ne_zero k).symm
  cut_eq := rfl
  tube_left _ _ _ := rfl
  tube_right t w _ := by
    show L.tube k (t, ((1 : ℝ) / 16 : ℝ) * w) = _
    rw [discPoint_outer]
  tube_new _ _ _ := rfl
  tube_eq i hi t w := by
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
    show L.tube i (t, ((1 / 4 : ℝ) / 16 : ℝ) * w) = L.tube i (t, ((1 : ℝ) / 16 : ℝ) * _)
    congr 2
    push_cast
    ring
  apply_ne_tube i hi hi' q hq t w hw h := by
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
    have h1 : L.tube k (discPoint q) = L.tube i (t, ((1 : ℝ) / 16 : ℝ) * w) := h
    have hw' : ‖((1 / 16 : ℝ) : ℂ) * w‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_one₀ (by norm_num) (norm_nonneg _) hw
    exact hi' (congrArg Fin.succ
      (L.isTubeFamily.injective _ _ _ _ _ _ (norm_discPoint_le hq) hw' h1).1.symm)

end Parallel

end Rings

end Published5.Cerf
