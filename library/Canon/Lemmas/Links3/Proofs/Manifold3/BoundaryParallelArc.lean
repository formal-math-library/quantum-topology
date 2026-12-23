import Canon.Lemmas.Manifold3.PushedArc
import Canon.Published3.Manifold3.BoundaryParallelArc

/-!
# Boundary-parallel arcs

The proofs describe an arc pushed from the Heegaard surface into a handlebody by an embedded half
disc, from one given end to the other.  It is a boundary-parallel arc with these two ends.

## Main results

* `Published3.Links.BoundaryParallelArc.isPushedArc_iff`
-/

open Set Topology Manifold3

namespace Published3.Links.BoundaryParallelArc

/-- The closed upper half of the unit disc. -/
abbrev HalfDisc : Type := {u : ℂ // ‖u‖ ≤ 1 ∧ 0 ≤ u.im}

/-- The folding map of the closed unit disc onto its upper half, as a homeomorphism. -/
theorem exists_homeomorph_foldDisc :
    ∃ e : Metric.closedBall (0 : ℂ) 1 ≃ₜ HalfDisc, ∀ x, (e x : ℂ) = foldDisc x := by
  have hx : ∀ x : Metric.closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ ≤ 1 := fun x =>
    mem_closedBall_zero_iff.1 x.2
  let f : Metric.closedBall (0 : ℂ) 1 → HalfDisc := fun x => ⟨foldDisc x, foldDisc_mem (hx x)⟩
  have hf : Continuous f :=
    (continuous_foldDisc.comp continuous_subtype_val).subtype_mk _
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (injective_foldDisc (congrArg Subtype.val h)), fun v => ?_⟩
    have h1 := sq_sqrt_one_sub v.2.1
    have h2 := abs_le.1 (abs_im_le_sqrt v.2.1)
    have h3 := v.2.2
    refine ⟨⟨⟨v.1.re, √(1 - v.1.re ^ 2) - 2 * v.1.im⟩, mem_closedBall_zero_iff.2
      ((norm_le_one_iff_sq _).2 ?_)⟩, Subtype.ext (Complex.ext ?_ ?_)⟩
    · nlinarith
    · simp [f]
    · simp [f]
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), fun x => rfl⟩

variable {M : Type*} [TopologicalSpace M] {H H' C : Set M} {a b : M} {k : Set M}

/-- A pushed arc may be run through backwards. -/
theorem isPushedArc_symm (h : IsPushedArc H H' C a b k) : IsPushedArc H H' C b a k := by
  obtain ⟨F, hF, hinj, hH, hH', rfl, rfl, rfl, hC⟩ := h
  let r : ℂ → ℂ := fun u => -(starRingEnd ℂ) u
  have hr : Function.Involutive r := fun u => by simp [r]
  have hc : Continuous r := Complex.continuous_conj.neg
  have hn : ∀ u, ‖r u‖ = ‖u‖ := fun u => by simp [r]
  have hi : ∀ u, (r u).im = u.im := fun u => by simp [r]
  have hm : MapsTo r {u | ‖u‖ ≤ 1 ∧ 0 ≤ u.im} {u | ‖u‖ ≤ 1 ∧ 0 ≤ u.im} := fun u hu => by
    rwa [mem_ofPred_eq, hn, hi]
  refine ⟨F ∘ r, hF.comp hc.continuousOn hm, hinj.comp hr.injective.injOn hm, ?_, fun u hu => ?_,
    by simp [r], by simp [r], ?_, fun u hu h0 => hC _ (hm hu) ((hi u).trans h0)⟩
  · rw [image_comp]
    exact (image_mono hm.image_subset).trans hH
  · rw [← hi u]
    exact hH' _ (hm hu)
  · rw [image_comp, hr.image_eq_preimage_symm]
    simp only [preimage_ofPred_eq, hn, hi]

/-- An embedded disc with its boundary circle on the arc and on the surface gives a pushed arc. -/
theorem isPushedArc_of_disc {D : Metric.closedBall (0 : ℂ) 1 → M} (hD : IsEmbedding D)
    (hH : range D ⊆ H) (hS : ∀ x, D x ∈ H ∩ H' ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    (hC : Disjoint (range D ∩ (H ∩ H')) C) :
    IsPushedArc H H' C (D ⟨-1, by simp⟩) (D ⟨1, by simp⟩)
      (D '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0}) := by
  classical
  obtain ⟨e, he⟩ := exists_homeomorph_foldDisc
  have hx : ∀ x : Metric.closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ ≤ 1 := fun x =>
    mem_closedBall_zero_iff.1 x.2
  let F : ℂ → M := fun u => if h : ‖u‖ ≤ 1 ∧ 0 ≤ u.im then D (e.symm ⟨u, h⟩) else D ⟨0, by simp⟩
  have hF : ∀ x : Metric.closedBall (0 : ℂ) 1, F (foldDisc x) = D x := fun x => by
    rw [← he x]
    exact (dif_pos (e x).2).trans (congrArg D (e.symm_apply_apply x))
  have hex : ∀ u, ‖u‖ ≤ 1 ∧ 0 ≤ u.im → ∃ x : Metric.closedBall (0 : ℂ) 1, foldDisc x = u :=
    fun u hu => ⟨e.symm ⟨u, hu⟩, by rw [← he, e.apply_symm_apply]⟩
  have hH' : ∀ x, D x ∈ H' ↔ D x ∈ H ∩ H' := fun x =>
    ⟨fun h => ⟨hH (mem_range_self x), h⟩, fun h => h.2⟩
  refine ⟨F, ?_, fun u hu v hv huv => ?_, ?_, fun u hu => ?_, ?_, ?_, ?_, fun u hu h0 => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : ({u | ‖u‖ ≤ 1 ∧ 0 ≤ u.im} : Set ℂ).domRestrict F = D ∘ e.symm :=
      funext fun u => dif_pos u.2
    exact h ▸ hD.continuous.comp e.symm.continuous
  · obtain ⟨x, rfl⟩ := hex u hu
    obtain ⟨y, rfl⟩ := hex v hv
    rw [hF, hF] at huv
    rw [hD.injective huv]
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨x, rfl⟩ := hex u hu
    exact hF x ▸ hH (mem_range_self x)
  · obtain ⟨x, rfl⟩ := hex u hu
    rw [hF, hH', hS, foldDisc_im_eq_zero_iff (hx x)]
  · exact (congrArg F (by simp [Complex.ext_iff])).trans (hF ⟨-1, by simp⟩)
  · exact (congrArg F (by simp [Complex.ext_iff])).trans (hF ⟨1, by simp⟩)
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨x, rfl⟩ := hex u ⟨hu.1.le, hu.2⟩
      exact ⟨x, (norm_foldDisc_eq_one_iff (hx x)).1 hu.1, (hF x).symm⟩
    · rintro ⟨x, hx', rfl⟩
      exact ⟨foldDisc x, ⟨(norm_foldDisc_eq_one_iff (hx x)).2 hx', (foldDisc_mem (hx x)).2⟩, hF x⟩
  · obtain ⟨x, rfl⟩ := hex u hu
    rw [hF]
    exact fun h => disjoint_left.1 hC ⟨mem_range_self x,
      (hS x).2 ((foldDisc_im_eq_zero_iff (hx x)).1 h0)⟩ h

/-- **Pushed arcs.**  In a Hausdorff space the arcs pushed into the handlebody `H` from the surface
`H ∩ H'` are the boundary-parallel arcs, each from one of its ends to the other. -/
theorem isPushedArc_iff [T2Space M] : IsPushedArc H H' C a b k ↔
    IsBoundaryParallelArc H (H ∩ H') C k ∧ k ∩ H' = {a, b} := by
  have hx : ∀ x : Metric.closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ ≤ 1 := fun x =>
    mem_closedBall_zero_iff.1 x.2
  constructor
  · intro h
    refine ⟨?_, h.inter_eq⟩
    obtain ⟨F, hF, hinj, hH, hH', -, -, rfl, hC⟩ := h
    obtain ⟨e, he⟩ := exists_homeomorph_foldDisc
    have hc : Continuous fun x : Metric.closedBall (0 : ℂ) 1 => F (foldDisc x) :=
      hF.comp_continuous (continuous_foldDisc.comp continuous_subtype_val)
        fun x => foldDisc_mem (hx x)
    have hD : ∀ x : Metric.closedBall (0 : ℂ) 1, F (foldDisc x) ∈ H ∩ H' ↔
        (foldDisc x).im = 0 := fun x =>
      ⟨fun h => (hH' _ (foldDisc_mem (hx x))).1 h.2, fun h =>
        ⟨hH ⟨_, foldDisc_mem (hx x), rfl⟩, (hH' _ (foldDisc_mem (hx x))).2 h⟩⟩
    refine ⟨fun x => F (foldDisc x), (hc.isClosedEmbedding fun x y hxy => Subtype.ext
      (injective_foldDisc (hinj (foldDisc_mem (hx x)) (foldDisc_mem (hx y)) hxy))).isEmbedding,
      ?_, fun x => (hD x).trans (foldDisc_im_eq_zero_iff (hx x)), ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact hH ⟨_, foldDisc_mem (hx x), rfl⟩
    · rw [disjoint_left]
      rintro _ ⟨⟨x, rfl⟩, h⟩
      exact hC _ (foldDisc_mem (hx x)) ((hD x).1 h)
    · ext y
      constructor
      · rintro ⟨x, h, rfl⟩
        exact ⟨_, ⟨(norm_foldDisc_eq_one_iff (hx x)).2 h, (foldDisc_mem (hx x)).2⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        have h1 : foldDisc (e.symm ⟨u, hu.1.le, hu.2⟩) = u := by rw [← he, e.apply_symm_apply]
        exact ⟨_, (norm_foldDisc_eq_one_iff (hx _)).1 (h1.symm ▸ hu.1), congrArg F h1⟩
  · rintro ⟨⟨D, hD, hH, hS, hC, rfl⟩, hk⟩
    have h := isPushedArc_of_disc hD hH hS hC
    rcases pair_eq_pair_iff.1 (h.inter_eq.symm.trans hk) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, isPushedArc_symm h]

end Published3.Links.BoundaryParallelArc
