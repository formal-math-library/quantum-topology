import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band

/-!
# Slides along embedded bands

A slide moves each point of a band along it by an amount that depends on the height and vanishes
beyond height one half. The slides by the multiples `t • ρ` form a smooth family of
diffeomorphisms from the identity, so a slide whose amount is an integer at some heights is
isotopic to the identity and pushes each point of those heights round the band.

## Main definitions

* `Canon.Band.slide`: the slide along a band.

## Main results

* `Canon.Band.contMDiff_slide_family`: the slides by the multiples form a smooth family;
* `Canon.Band.slide_slide`: slides along one band compose by adding the amounts.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : ℝ × ℝ → M} {ρ : ℝ → ℝ}

/-- The map that moves the point `(x, s)` of a band to `(x + ρ s, s)` and fixes all other
points. -/
def slide (e : ℝ × ℝ → M) (ρ : ℝ → ℝ) : M → M :=
  extend e (fun q => e (q.1 + ρ q.2, q.2)) id

/-- The slide read in the band is the translation by the amount. -/
lemma slide_apply (he : IsAnnularBand I e) (ρ : ℝ → ℝ) (q : ℝ × ℝ) :
    slide e ρ (e q) = e (q.1 + ρ q.2, q.2) :=
  (he.factorsThrough (g := fun q => e (q.1 + ρ q.2, q.2)) fun x s m => by
    show e (x + m + ρ s, s) = e (x + ρ s, s)
    rw [add_right_comm, he.apply_add_int]).extend_apply _ q

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- A slide fixes every point outside the band. -/
lemma slide_of_notMem {x : M} (hx : x ∉ range e) (ρ : ℝ → ℝ) : slide e ρ x = x :=
  extend_apply' _ _ _ hx

/-- A slide fixes the points of the heights at which the amount is an integer. -/
lemma slide_apply_of_int (he : IsAnnularBand I e) {q : ℝ × ℝ} {m : ℤ} (h : ρ q.2 = m) :
    slide e ρ (e q) = e q := by
  rw [slide_apply he, h, he.apply_add_int]

/-- Slides along one band compose by adding the amounts. -/
lemma slide_slide (he : IsAnnularBand I e) (ρ ρ' : ℝ → ℝ) (x : M) :
    slide e ρ (slide e ρ' x) = slide e (fun s => ρ' s + ρ s) x := by
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    simp only [slide_apply he, add_assoc]
  · simp only [slide_of_notMem hx]

/-- The slide by the amount zero is the identity. -/
lemma slide_zero (he : IsAnnularBand I e) (x : M) : slide e (fun _ => (0 : ℝ)) x = x := by
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    simp [slide_apply he]
  · exact slide_of_notMem hx _

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- If the amount is smooth and vanishes beyond height one half, the slides by its multiples form
a smooth family. -/
theorem contMDiff_slide_family (he : IsAnnularBand I e) (hρ : ContDiff ℝ ∞ ρ)
    (hsupp : ∀ s ∉ Icc (-(1 / 2) : ℝ) (1 / 2), ρ s = 0) :
    ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => slide e (fun s => p.1 * ρ s) p.2 := by
  rintro ⟨t, x⟩
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    refine ((isLocalDiffeomorphAt_graph (e := fun _ => e) (he.contMDiff.comp contMDiff_snd)
      (fun _ => he) (t, q)).contMDiffAt_comp_iff_o).1 ?_
    have hc : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => (p.2.1 + p.1 * ρ p.2.2, p.2.2) :=
      ((contDiff_fst.comp contDiff_snd).add
        (contDiff_fst.mul (hρ.comp (contDiff_snd.comp contDiff_snd)))).prodMk
        (contDiff_snd.comp contDiff_snd)
    have : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) I ∞
        fun p : ℝ × (ℝ × ℝ) => e (p.2.1 + p.1 * ρ p.2.2, p.2.2) :=
      he.contMDiff.comp (hc.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
    exact this.contMDiffAt.congr_of_eventuallyEq
      (.of_forall fun p => slide_apply he (fun s => p.1 * ρ s) p.2)
  · have hC : IsClosed (e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) :=
      ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hC.isOpen_compl.preimage continuous_snd).mem_nhds (x := (t, x))
      fun ⟨c, _, h⟩ => hx ⟨c, h⟩] with ⟨t', y⟩ hy
    by_cases hyr : y ∈ range e
    · obtain ⟨⟨u, s⟩, rfl⟩ := hyr
      by_cases hs : s ∈ Icc (-(1 / 2) : ℝ) (1 / 2)
      · refine absurd ?_ hy
        refine ⟨(Int.fract u, s), ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, hs⟩, ?_⟩
        show e (Int.fract u, s) = e (u, s)
        rw [← he.apply_add_int (Int.fract u) s ⌊u⌋, Int.fract_add_floor]
      · exact slide_apply_of_int he (m := 0) (by simp [hsupp s hs])
    · exact slide_of_notMem hyr _

end Canon.Band

end
