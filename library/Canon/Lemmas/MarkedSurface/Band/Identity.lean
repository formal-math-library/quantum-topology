/-
The band diagram of the identity has no crossing.
-/
import Canon.Lemmas.FurtherNotions.Band.CycleCurves
import Canon.Lemmas.FurtherNotions.Band.OpenBand
import Canon.Lemmas.FurtherNotions.LoopClass.LocalShape

/-!
# The band diagram of the identity

The strands of the identity permutation close up to disjoint simple closed curves, so that the
diagram has no crossing.

* `MarkedSurface.planarAt_exp_image_of_isStrand`: the closed curve of a strand that ends above its
  beginning is a line near each of its points.
* `MarkedSurface.IsBandDiagram.not_isCrossing_of_one`: the band diagram of the identity has no
  crossing.
-/

open Set Topology FurtherNotions FurtherNotions.LoopClass FurtherNotions.Bracelet
open scoped Real

namespace MarkedSurface

/-- The exponential function closes a strand of the strip `|im z| ≤ π` that ends above its
beginning to a simple closed curve, which is a line in a planar chart at each of its points. -/
theorem planarAt_exp_image_of_isStrand {θ a : ℝ} {E : Set ℂ} (h : IsStrand θ a a E) {p : ℂ}
    (hp : p ∈ Complex.exp '' E) : PlanarAt (Complex.exp '' E) p {z | z.im = 0} := by
  obtain ⟨g, hg, hinj, himg, hg0, hg1⟩ := h.isArc
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ E := fun s hs => himg ▸ mem_image_of_mem g hs
  have hfr : ∀ u : ℝ, Int.fract u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  have hends : Complex.exp (g 1) = Complex.exp (g 0) := by
    rw [hg0, hg1]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, Complex.ext (by simp) ?_⟩
    simp
    ring
  have him : ∀ u : ℝ, -π ≤ (g (Int.fract u)).im ∧ (g (Int.fract u)).im < π := fun u => by
    have h1 := abs_le.1 (h.abs_im_le _ (hmem _ (hfr u)))
    refine ⟨h1.1, h1.2.lt_of_ne fun e => (Int.fract_lt_one u).ne ?_⟩
    refine hinj (hfr u) (right_mem_Icc.2 zero_le_one) ?_
    rw [hg1]
    exact Complex.ext (h.high _ (hmem _ (hfr u)) (e ▸ h.lt_pi)) e
  have hcong : ∀ s t, Complex.exp (g (Int.fract s)) = Complex.exp (g (Int.fract t)) →
      Congruent 1 s t := fun s t hst => by
    have h1 := hinj (hfr s) (hfr t) (IsStrandSystem.eq_of_exp_eq (him s).1 (him s).2 (him t).1
      (him t).2 hst)
    refine ⟨⌊s⌋ - ⌊t⌋, ?_⟩
    push_cast
    linarith [Int.floor_add_fract s, Int.floor_add_fract t]
  have hgen : IsGenericLoop (fun u => Complex.exp (g (Int.fract u))) 1 := by
    refine ⟨one_pos, continuous_floor_fract (f := fun _ s => Complex.exp (g s))
      (fun _ => Complex.continuous_exp.comp_continuousOn hg) fun _ => hends, fun u => by simp,
      fun s t hst hn => absurd (hcong s t hst) hn, ?_⟩
    convert finite_empty (α := ℂ)
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨s, t, rfl, hst, hn⟩
    exact hn (hcong s t hst.symm)
  have hrange : range (fun u => Complex.exp (g (Int.fract u))) = Complex.exp '' E := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact mem_image_of_mem _ (hmem _ (hfr u))
    · rintro ⟨_, hz, rfl⟩
      obtain ⟨s, hs, rfl⟩ : _ ∈ g '' Icc 0 1 := himg.symm ▸ hz
      rcases hs.2.eq_or_lt with rfl | h1
      · exact ⟨0, by simp [hends]⟩
      · exact ⟨s, by simp [Int.fract_eq_self.2 ⟨hs.1, h1⟩]⟩
  rw [← hrange] at hp ⊢
  obtain ⟨s, rfl⟩ := hp
  exact hgen.planarAt_line (OpenPartialHomeomorph.refl ℂ) (mem_univ _) fun t ht => hcong t s ht

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M L D : Set S} {φ : Circle × ℝ → S} {θ : ℝ}
  {k : ℕ} {t : Fin k → ℝ}

/-- The band diagram of the identity has no crossing. -/
theorem IsBandDiagram.not_isCrossing_of_one (hM : IsClosed M) (h : IsBandDiagram M L φ θ t 1 D)
    (p : S) : ¬ IsCrossing M D p := by
  obtain ⟨φ', θ', γ, h'⟩ := exists_isOpenBandDiagram hM h
  obtain ⟨E, hE, hring, rfl⟩ := exists_isStrandSystem h'
  have hφ := h'.isAnnularNeighbourhood
  rintro ⟨⟨z, hz, rfl⟩, -, hcr⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  have hline := planarAt_ringMap_image hφ (hring i) (hring i hi)
    (planarAt_exp_image_of_isStrand (hE.strand i) hi)
  refine (hline.congr_of_eventually ?_).not_cross hcr
  have hdisj : ∀ j, j ≠ i → z ∉ Complex.exp '' E j := by
    rintro j hji ⟨w, hw, hwz⟩
    obtain ⟨v, hv, rfl⟩ := hi
    have h1 := hE.eq_of_exp_eq_of_not_sameCycle (i := j) (j := i) (fun ⟨n, hn⟩ => hji (by
      simpa using hn)) hw hv hwz
    rcases lt_or_gt_of_ne hji with h2 | h2
    · exact h2.not_gt ((hE.inter_nonempty_iff h2).1 ⟨v, h1 ▸ hw, hv⟩)
    · exact h2.not_gt ((hE.inter_nonempty_iff h2).1 ⟨v, hv, h1 ▸ hw⟩)
  have hcl : ∀ j, IsClosed (ringMap φ' '' (Complex.exp '' E j)) := fun j =>
    (((hE.strand j).isArc.isCompact.image Complex.continuous_exp).image_of_continuousOn
      ((continuousOn_ringMap hφ).mono (hring j))).isClosed
  have hev : ∀ᶠ x in 𝓝 (ringMap φ' z), ∀ j, j ≠ i → x ∉ ringMap φ' '' (Complex.exp '' E j) :=
    Filter.eventually_all.2 fun j => by
      by_cases hji : j = i
      · exact Filter.Eventually.of_forall fun x h1 => absurd hji h1
      · have h1 : ringMap φ' z ∉ ringMap φ' '' (Complex.exp '' E j) := by
          rintro ⟨w, hw, hwz⟩
          exact hdisj j hji (injOn_ringMap hφ (hring j hw) (hring i hi) hwz ▸ hw)
        filter_upwards [(hcl j).isOpen_compl.mem_nhds h1] with x hx _ using hx
  filter_upwards [hev] with x hx
  rw [image_iUnion]
  refine ⟨fun h1 => mem_iUnion.2 ⟨i, h1⟩, fun h1 => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h1
  by_contra h2
  exact hx j (fun e => h2 (e ▸ hj)) hj

end MarkedSurface
