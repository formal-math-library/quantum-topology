/-
The steps of a piece through the torus of its part.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Passages

/-!
# The steps of a piece

In the torus of a part a lift of a circle moves, along a passage through a strip of the part,
across by twice the difference of the real parts and up by the difference of the heights of its
ends: the lattice height below at a point of a side, and at a spot the lattice height below the
spot raised by the fraction at which the circle crosses the bottom circle. The fraction is that
of the lift there, so where two passages meet at the bottom circle it cancels.

## Main definitions

* `Manifold3.SeifertIsotopy.endHeight`: the height of an end of a passage in the torus.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsPassage.lift_step`
* `Manifold3.SeifertIsotopy.LevelFrame.IsPassage.mem_disc_of_spot`
* `Manifold3.SeifertIsotopy.LevelFrame.hasWinding_of_torusLift`: the winding of a torus lift.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Classical in
/-- The height in the torus of a part of an end `z` of a passage, with the fraction `f` at a
spot. -/
def endHeight (z : ℂ) (f : ℝ) : ℝ :=
  if z ∈ spots then z.im - 1 + f else ⌊z.im⌋

theorem endHeight_of_mem {z : ℂ} (f : ℝ) (h : z ∈ spots) : endHeight z f = z.im - 1 + f :=
  if_pos h

theorem endHeight_of_notMem {z : ℂ} (f : ℝ) (h : z ∉ spots) : endHeight z f = ⌊z.im⌋ :=
  if_neg h

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {k : ℤ} {u w : ℝ} {c : ℝ → ℂ}

/-- The end of a passage at a spot is a crossing with the bottom circle. -/
theorem IsPassage.mem_disc_of_spot (h : F.IsPassage γ k u w c) {τ : ℝ} (hτ : τ = u ∨ τ = w)
    (hs : c τ ∈ spots) : (γ τ : M) ∈ D := by
  by_contra hD
  obtain ⟨z, hz, hzγ⟩ := F.image_chart.ge ⟨(γ τ).2, hD⟩
  have hτI : τ ∈ Icc u w := by
    rcases hτ with rfl | rfl
    exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  have : (𝓝[Ioo u w] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (by rw [closure_Ioo h.lt.ne]; exact hτI)
  have h1 : Tendsto (fun t => F.torusPoint (γ t)) (𝓝[Ioo u w] τ) (𝓝 (latticeClass (c τ))) :=
    F.tendsto_torusPoint_of_lift ((h.continuousOn τ hτI).mono Ioo_subset_Icc_self).tendsto
      (eventually_of_mem self_mem_nhdsWithin fun t ht => ⟨h.notMem_spots ht, h.lift t ht⟩)
  have hev : ∀ᶠ t in 𝓝[Ioo u w] τ, (γ t : M) ∈ L \ D := eventually_of_mem self_mem_nhdsWithin
    fun t ht => by rw [← h.lift t ht]; exact F.chart_mem (h.notMem_spots ht)
  have h2 : Tendsto (fun t => F.torusPoint (γ t)) (𝓝[Ioo u w] τ) (𝓝 (latticeClass z)) := by
    rw [← F.torusPoint_chart hz, hzγ]
    exact (F.continuousOn_torusPoint _ ⟨(γ τ).2, hD⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(continuous_subtype_val.comp γ.continuous).continuousWithinAt.tendsto, hev⟩)
  exact hz (mem_spots_of_class hs (tendsto_nhds_unique h1 h2))

/-- Where a lift to the torus of a part is over a crossing with the bottom circle off the dividing
one, its height is not whole. -/
theorem fract_ne_zero_of_disc {i : Fin 3} {G : M → Circle × Circle}
    (hG1 : ∀ x ∈ F.part i ∩ L, G x = 1 ↔ x ∈ D')
    (hGD : ∀ x ∈ F.part i ∩ D ∩ L, (G x).1 = 1) {x : M} (hx : x ∈ F.part i ∩ L) (hxD : x ∈ D)
    (hxD' : x ∉ D') {z : ℂ}
    (hz : G x = (Circle.exp (2 * π * z.re), Circle.exp (2 * π * z.im))) :
    Int.fract z.im ≠ 0 := fun h0 => by
  refine hxD' ((hG1 x hx).1 (Prod.ext (hGD x ⟨⟨hx.1, hxD⟩, hx.2⟩) ?_))
  rw [hz]
  obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 h0
  exact Circle.exp_eq_one.2 ⟨n, by rw [← hn]; ring⟩

/-- **The step of a passage.** -/
theorem IsPassage.lift_step (h : F.IsPassage γ k u w c) {G : M → Circle × Circle}
    (hGchart : ∀ z ∈ spotStrip k \ spots,
      G (F.chart z) = (Circle.exp (2 * π * (2 * z.re)), Circle.exp (2 * π * partHeight z)))
    {θ : ℝ → ℂ} (hθ : ContinuousOn θ (Icc u w))
    (hθG : ∀ t ∈ Icc u w,
      G (γ t) = (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im)))
    (hspot : ∀ τ, τ = u ∨ τ = w → c τ ∈ spots → Int.fract (θ τ).im ≠ 0) :
    (θ w).re - (θ u).re = 2 * ((c w).re - (c u).re) ∧
      (θ w).im - (θ u).im =
        endHeight (c w) (Int.fract (θ w).im) - endHeight (c u) (Int.fract (θ u).im) := by
  set g : ℝ → ℂ := fun t => θ t - (((2 * (c t).re : ℝ) : ℂ) + partHeight (c t) * Complex.I)
  have hmem : ∀ t ∈ Ioo u w, c t ∈ spotStrip k \ spots := fun t ht =>
    ⟨Ioo_subset_Icc_self (h.re_mem t ht), h.notMem_spots ht⟩
  have hcI : ContinuousOn c (Ioo u w) := h.continuousOn.mono Ioo_subset_Icc_self
  have hph : ContinuousOn (fun t => partHeight (c t)) (Ioo u w) := fun t ht =>
    (continuousAt_partHeight (h.notMem_spots ht)).comp_continuousWithinAt (hcI t ht)
  have hgre : ContinuousOn (fun t => (g t).re) (Ioo u w) := by
    simp only [g, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact (Complex.continuous_re.comp_continuousOn (hθ.mono Ioo_subset_Icc_self)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hcI))
  have hgim : ContinuousOn (fun t => (g t).im) (Ioo u w) := by
    simp only [g, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, zero_add, add_zero]
    exact (Complex.continuous_im.comp_continuousOn (hθ.mono Ioo_subset_Icc_self)).sub hph
  have hint : ∀ t ∈ Ioo u w, (∃ n : ℤ, (g t).re = n) ∧ ∃ n : ℤ, (g t).im = n := fun t ht => by
    have he := (hθG t (Ioo_subset_Icc_self ht)).symm.trans
      ((congrArg G (h.lift t ht).symm).trans (hGchart _ (hmem t ht)))
    obtain ⟨m, hm⟩ := exists_int_of_exp_eq (congrArg Prod.fst he)
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq (congrArg Prod.snd he)
    exact ⟨⟨m, by simp [g, hm]⟩, n, by simp [g, hn]⟩
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 h.lt
  obtain ⟨⟨m, hm⟩, n, hn⟩ := hint x hx
  have hconst : ∀ t ∈ Ioo u w,
      (θ t).re = 2 * (c t).re + m ∧ (θ t).im = partHeight (c t) + n := fun t ht => by
    have h1 := eq_of_intValued isPreconnected_Ioo hgre (fun s hs => (hint s hs).1) ht hx
    have h2 := eq_of_intValued isPreconnected_Ioo hgim (fun s hs => (hint s hs).2) ht hx
    rw [hm] at h1
    rw [hn] at h2
    simp [g] at h1 h2
    constructor <;> linarith
  have hend : ∀ τ, τ = u ∨ τ = w → (θ τ).re = 2 * (c τ).re + m ∧
      (θ τ).im = endHeight (c τ) (Int.fract (θ τ).im) + n := by
    intro τ hτ
    have hτI : τ ∈ Icc u w := by
      rcases hτ with rfl | rfl
      exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
    have : (𝓝[Ioo u w] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ioo h.lt.ne]; exact hτI)
    have hθτ := ((hθ τ hτI).mono Ioo_subset_Icc_self).tendsto
    have hcτ := ((h.continuousOn τ hτI).mono Ioo_subset_Icc_self).tendsto
    have hre : (θ τ).re = 2 * (c τ).re + m := tendsto_nhds_unique
      ((Complex.continuous_re.tendsto _).comp hθτ)
      ((((Complex.continuous_re.tendsto _).comp hcτ).const_mul 2 |>.add_const (m : ℝ)).congr'
        (eventually_of_mem self_mem_nhdsWithin fun t ht => (hconst t ht).1.symm))
    have hlim : Tendsto (fun t => partHeight (c t)) (𝓝[Ioo u w] τ) (𝓝 ((θ τ).im - n)) :=
      (((Complex.continuous_im.tendsto _).comp hθτ).sub_const (n : ℝ)).congr'
        (eventually_of_mem self_mem_nhdsWithin fun t ht => by
          rw [comp_apply, (hconst t ht).2]; ring)
    refine ⟨hre, ?_⟩
    by_cases hs : c τ ∈ spots
    · rw [endHeight_of_mem _ hs]
      obtain ⟨-, p, -, hp⟩ := id hs
      have him := (Complex.continuous_im.tendsto _).comp hcτ
      have lo : (c τ).im - 1 ≤ (θ τ).im - n := le_of_tendsto_of_tendsto (him.sub_const 1) hlim
        (Eventually.of_forall fun t => (partHeight_mem (c t)).1)
      have hi : (θ τ).im - n ≤ (c τ).im := le_of_tendsto_of_tendsto hlim him
        (Eventually.of_forall fun t => (partHeight_mem (c t)).2)
      have hfl : ⌊(θ τ).im⌋ = p - 1 + n := by
        refine Int.floor_eq_iff.2 ⟨by push_cast; linarith, ?_⟩
        push_cast
        refine lt_of_le_of_ne (by linarith) fun e => hspot τ hτ hs ?_
        rw [e, show (p : ℝ) - 1 + n + 1 = ((p + n : ℤ) : ℝ) by push_cast; ring, Int.fract_intCast]
      rw [Int.fract, hfl, hp]
      push_cast
      ring
    · rw [endHeight_of_notMem _ hs]
      have hph : partHeight (c τ) = ⌊(c τ).im⌋ := by
        have hside : c τ ∈ stripSides k := by
          rcases hτ with rfl | rfl
          exacts [h.left_mem, h.right_mem]
        rcases hside with g | g
        exacts [partHeight_edge hs (m := k) g, partHeight_edge hs (m := k + 1) (by simpa using g)]
      have := tendsto_nhds_unique hlim ((continuousAt_partHeight hs).tendsto.comp hcτ)
      linarith
  obtain ⟨e1, e2⟩ := hend u (.inl rfl)
  obtain ⟨e3, e4⟩ := hend w (.inr rfl)
  constructor <;> linarith

/-- A lift to the torus gives the winding. -/
theorem hasWinding_of_torusLift {i : Fin 3} {W : M → Circle} {G : M → Circle × Circle}
    {R : M → ℝ} (hR : ContinuousOn R (F.part i ∩ L)) (hR0 : ∀ x ∈ F.part i ∩ D' ∩ L, R x = 0)
    (hWG : ∀ x ∈ F.part i ∩ L,
      W x = Circle.exp (2 * π * R x) * (G x).1 ^ α i * (G x).2 ^ β i)
    {e : ℝ → M} {a b : ℝ} (he : F.IsPiece e i a b) {θ : ℝ → ℂ} (hθ : ContinuousOn θ (Icc a b))
    (hθG : ∀ t ∈ Icc a b,
      G (e t) = (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im))) {n : ℤ}
    (hn : (n : ℝ) = α i * ((θ b).re - (θ a).re) + β i * ((θ b).im - (θ a).im)) :
    HasWinding W e a b n := by
  refine ⟨fun t => R (e t) + α i * (θ t).re + β i * (θ t).im,
    ((hR.comp he.continuousOn he.mapsTo).add (continuousOn_const.mul
      (Complex.continuous_re.comp_continuousOn hθ))).add (continuousOn_const.mul
        (Complex.continuous_im.comp_continuousOn hθ)), fun t ht => ?_, ?_⟩
  · rw [hWG _ (he.mapsTo ht), hθG t ht, ← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add,
      ← Circle.exp_add]
    congr 1
    simp only [zsmul_eq_mul]
    ring
  · simp only
    rw [hR0 _ ⟨⟨(he.mapsTo (left_mem_Icc.2 he.lt.le)).1, he.start_mem⟩,
        (he.mapsTo (left_mem_Icc.2 he.lt.le)).2⟩,
      hR0 _ ⟨⟨(he.mapsTo (right_mem_Icc.2 he.lt.le)).1, he.end_mem⟩,
        (he.mapsTo (right_mem_Icc.2 he.lt.le)).2⟩, hn]
    ring

end LevelFrame

end Manifold3.SeifertIsotopy
