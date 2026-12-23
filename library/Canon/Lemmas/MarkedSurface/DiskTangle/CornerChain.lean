/-
The chain of star moves at a marked corner of a sweep.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.CornerTools

/-!
# The chain at a marked corner

At a marked corner `a` of a sweep the first arc is turned past the rays of the rest `K₀` of the
diagram that start into the lens at `a`, one ray at a time.

* `MarkedSurface.IsCornerState.exists_step`: one step of the chain, past one ray.
* `MarkedSurface.IsSweep.exists_corner_chain_of_isCornerChart`: the chain, as an induction
  principle, from a corner chart.
-/

open Set Topology Complex

namespace MarkedSurface

open CornerChain

variable {S : Type*} [TopologicalSpace S]

/-- **One step of the chain.**  In a state of the chain at the marked corner `a`, let `x₁` be a
slope of a ray of `K₀` below the slope `ξ` of the arc `α'`, and let `ξ' < x₁` be such that no
other ray of `K₀` has its slope between `ξ'` and `ξ`.  Then the initial piece `τ` of `α'` up to
a height `s'` can be replaced by the arc `τ'` up the ray of slope `ξ'` and along the horizontal
segment: the two bound a triangle `T` which the rest of the diagram meets exactly in the initial
piece `ρ` of the ray of slope `x₁`, and the new arc is again a state of the chain, of slope
`ξ'` and height `s'`. -/
theorem IsCornerState.exists_step [T2Space S] {M B K₀ α β : Set S} {a b : S} {dirs : Finset ℂ}
    {W : Set S} {f : S → ℂ} {g : ℂ → S} {s₀ : ℝ} {B' α' : Set S} {ξ s ξ' x₁ s' : ℝ}
    (hC : IsCornerChart B K₀ α β a dirs W f g s₀)
    (hS : IsCornerState M B K₀ β a b (slopes dirs) W f s₀ B' α' ξ s) (ha : a ∈ M)
    (hbW : b ∉ W) (hx₁ : x₁ ∈ slopes dirs) (h1 : x₁ < ξ) (h2 : ξ' < x₁) (h3 : -1 < ξ')
    (hbetween : ∀ x ∈ slopes dirs, ξ' ≤ x → x ≤ ξ → x = x₁) (hs' : 0 < s') (hs's : s' < s) :
    ∃ (T τ τ' ρ B'' : Set S) (c y : S), τ ⊆ α' ∧ c ∈ α' ∧
      IsSweep M T (K₀ ∪ (α' \ τ) ∪ {c}) τ τ' a c ∧ Jordan.IsArc ρ a y ∧ ρ ⊆ K₀ ∧ ρ ⊆ T ∧
      ρ ∩ (τ ∪ τ') = {a, y} ∧ y ∈ τ' ∧ y ≠ c ∧ (K₀ ∪ (α' \ τ) ∪ {c}) ∩ T ⊆ ρ ∪ {c} ∧
      IsCornerState M B K₀ β a b (slopes dirs) W f s₀ B'' (τ' ∪ (α' \ τ) ∪ {c}) ξ' s' := by
  have hξξ' : ξ' < ξ := h2.trans h1
  have hss₀ : s' ≤ s₀ := hs's.le.trans hS.le
  have hsweep := hS.sweep
  have hd := hsweep.diagram_left
  have hab : a ≠ b := hsweep.left.ne
  have hξ' : ξ' ∉ slopes dirs := fun h => h2.ne (hbetween ξ' h le_rfl hξξ'.le)
  -- the plane sets lie in the cone
  have hΔ : triangle ξ ξ' s' ⊆ cone s₀ := triangle_subset_cone h3.le hξξ' hS.slope_le hss₀
  have hL₀ : slopeSeg ξ s' ⊆ triangle ξ ξ' s' := slopeSeg_subset_triangle hξξ'.le le_rfl
  have hL₁ : slopeSeg ξ' s' ⊆ triangle ξ ξ' s' := slopeSeg_subset_triangle le_rfl hξξ'.le
  have hL₂ : top ξ ξ' s' ⊆ triangle ξ ξ' s' := top_subset_triangle
  have hLρ : slopeSeg x₁ s' ⊆ triangle ξ ξ' s' := slopeSeg_subset_triangle h2.le h1.le
  have hL₁₂ : slopeSeg ξ' s' ∪ top ξ ξ' s' ⊆ triangle ξ ξ' s' := union_subset hL₁ hL₂
  -- the triangle, its sides, the piece of the ray, and the two corners
  obtain ⟨T, hTdef⟩ : ∃ T : Set S, T = g '' triangle ξ ξ' s' := ⟨_, rfl⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ : Set S, τ = g '' slopeSeg ξ s' := ⟨_, rfl⟩
  obtain ⟨τ', hτ'def⟩ : ∃ τ' : Set S, τ' = g '' (slopeSeg ξ' s' ∪ top ξ ξ' s') := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : Set S, ρ = g '' slopeSeg x₁ s' := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : S, c = g ⟨ξ * s', s'⟩ := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y : S, y = g ⟨x₁ * s', s'⟩ := ⟨_, rfl⟩
  have pT : ∀ x ∈ W, (x ∈ T ↔ f x ∈ triangle ξ ξ' s') := fun x hx => by
    rw [hTdef]
    exact hC.mem_image_iff hΔ hx
  have pτ : ∀ x ∈ W, (x ∈ τ ↔ f x ∈ slopeSeg ξ s') := fun x hx => by
    rw [hτdef]
    exact hC.mem_image_iff (hL₀.trans hΔ) hx
  have pτ' : ∀ x ∈ W, (x ∈ τ' ↔ f x ∈ slopeSeg ξ' s' ∨ f x ∈ top ξ ξ' s') := fun x hx => by
    rw [hτ'def]
    exact hC.mem_image_iff (hL₁₂.trans hΔ) hx
  have pρ : ∀ x ∈ W, (x ∈ ρ ↔ f x ∈ slopeSeg x₁ s') := fun x hx => by
    rw [hρdef]
    exact hC.mem_image_iff (hLρ.trans hΔ) hx
  have hTW : T ⊆ W := by
    rw [hTdef]
    exact hC.image_subset hΔ
  have hτT : τ ⊆ T := by
    rw [hτdef, hTdef]
    exact image_mono hL₀
  have hτ'T : τ' ⊆ T := by
    rw [hτ'def, hTdef]
    exact image_mono hL₁₂
  have hρT : ρ ⊆ T := by
    rw [hρdef, hTdef]
    exact image_mono hLρ
  have hTim : ∀ x ∈ T, 0 ≤ (f x).im ∧ (f x).im ≤ s' ∧ (f x).im < s := fun x hx => by
    obtain ⟨h4, h5, h6⟩ := (pT x (hTW hx)).1 hx
    exact ⟨by nlinarith, h4, h4.trans_lt hs's⟩
  have hc_cone : (⟨ξ * s', s'⟩ : ℂ) ∈ cone s₀ := hΔ (hL₀ ⟨hs'.le, le_rfl, rfl⟩)
  have hy_cone : (⟨x₁ * s', s'⟩ : ℂ) ∈ cone s₀ := hΔ (hLρ ⟨hs'.le, le_rfl, rfl⟩)
  have hfc : f c = ⟨ξ * s', s'⟩ := by
    rw [hcdef]
    exact hC.right_inv _ hc_cone
  have hfy : f y = ⟨x₁ * s', s'⟩ := by
    rw [hydef]
    exact hC.right_inv _ hy_cone
  have hcW : c ∈ W := by
    rw [hcdef]
    exact hC.mapsTo_symm hc_cone
  have hyW : y ∈ W := by
    rw [hydef]
    exact hC.mapsTo_symm hy_cone
  have haW : a ∈ W := hC.mem
  have hfa : f a = 0 := hC.map_corner
  have hzero : ∀ x ∈ W, f x = 0 → x = a := fun x hx h =>
    hC.injOn hx haW (by rw [h, hfa])
  have hzero' : ∀ x ∈ W, (f x).im = 0 → (f x).re = 0 → x = a := fun x hx h h' =>
    hzero x hx (Complex.ext h' h)
  have hcτ : c ∈ τ := (pτ c hcW).2 (by rw [hfc]; exact ⟨hs'.le, le_rfl, rfl⟩)
  have hcτ' : c ∈ τ' := (pτ' c hcW).2 (by
    rw [hfc]
    exact Or.inr ⟨rfl, mul_le_mul_of_nonneg_right hξξ'.le hs'.le, le_rfl⟩)
  have haτ : a ∈ τ := (pτ a haW).2 (by rw [hfa]; exact ⟨le_rfl, hs'.le, by simp⟩)
  have haτ' : a ∈ τ' := (pτ' a haW).2 (by rw [hfa]; exact Or.inl ⟨le_rfl, hs'.le, by simp⟩)
  have hyτ' : y ∈ τ' := (pτ' y hyW).2 (by
    rw [hfy]
    exact Or.inr ⟨rfl, mul_le_mul_of_nonneg_right h2.le hs'.le,
      mul_le_mul_of_nonneg_right h1.le hs'.le⟩)
  have hyc : y ≠ c := fun h => by
    have h4 : (f y).re = (f c).re := by rw [h]
    rw [hfy, hfc] at h4
    exact h1.ne (mul_right_cancel₀ hs'.ne' h4)
  have hτα' : τ ⊆ α' := fun x hx => by
    have hxW := hTW (hτT hx)
    obtain ⟨h4, -, h6⟩ := (pτ x hxW).1 hx
    exact (hS.arc x hxW (hTim x (hτT hx)).2.2).2 ⟨h4, h6⟩
  have hcα' : c ∈ α' := hτα' hcτ
  have hcb : c ≠ b := fun h => hbW (h ▸ hcW)
  have hbT : b ∉ T := fun h => hbW (hTW h)
  -- arcs and the disc
  have hτarc : Jordan.IsArc τ a c := by
    rw [hτdef, hcdef]
    exact hC.isArc_image_slopeSeg hS.lt_slope.le hS.slope_le hs' hss₀
  have hτ'arc : Jordan.IsArc τ' a c := by
    rw [hτ'def, hcdef]
    exact hC.isArc_image_bend h3.le hξξ' hS.slope_le hs' hss₀
  have hρarc : Jordan.IsArc ρ a y := by
    rw [hρdef, hydef]
    exact hC.isArc_image_slopeSeg (h3.le.trans h2.le) (h1.le.trans hS.slope_le) hs' hss₀
  have hττ' : τ ∩ τ' = {a, c} := by
    rw [hτdef, hτ'def, ← hC.injOn_symm.image_inter (hL₀.trans hΔ) (hL₁₂.trans hΔ),
      slopeSeg_inter_bend hs' hξξ', image_pair, hC.symm_zero, hcdef]
  have hρττ' : ρ ∩ (τ ∪ τ') = {a, y} := by
    rw [hρdef, hτdef, hτ'def, ← image_union,
      ← hC.injOn_symm.image_inter (hLρ.trans hΔ) ((union_subset hL₀ hL₁₂).trans hΔ),
      slopeSeg_inter_boundary hs' h2 h1, image_pair, hC.symm_zero, hydef]
  have hTdisk : IsDisk T (τ ∪ τ') := by
    rw [hTdef, hτdef, hτ'def]
    exact hC.isDisk_image_triangle h3.le hξξ' hS.slope_le hs' hss₀
  have hTB' : T ⊆ B' := fun x hx => by
    have hxW := hTW hx
    obtain ⟨h4, h5, h6⟩ := (pT x hxW).1 hx
    have h7 := (hTim x hx).1
    exact (hS.lens x hxW (hTim x hx).2.2).2 ⟨by nlinarith, h6⟩
  have hTo : IsOpen (T \ (τ ∪ τ')) :=
    (hsweep.disk.isOpen_diff_of_subset hsweep.isOpen hTdisk hTB').2
  have hTclosed : IsOpen Tᶜ := hTdisk.isClosed_disc.isOpen_compl
  have hTM : T ∩ M ⊆ {a} := fun x hx => by
    rcases hsweep.marked ⟨hTB' hx.1, hx.2⟩ with h | h
    · exact h
    · exact absurd (h ▸ hx.1) hbT
  -- the rest of the arc `α'`
  obtain ⟨σ, hσdef⟩ : ∃ σ : Set S, σ = α' \ τ ∪ {c} := ⟨_, rfl⟩
  have hσarc : Jordan.IsArc σ c b := by
    rw [hσdef]
    exact hsweep.left.isArc_diff_union hτarc hτα' hcb
  have hσα' : σ ⊆ α' := by
    rw [hσdef]
    rintro x (hx | rfl)
    · exact hx.1
    · exact hcα'
  have hcσ : c ∈ σ := by
    rw [hσdef]
    exact Or.inr rfl
  have pσ : ∀ x ∈ W, (f x).im < s → (x ∈ σ ↔ f x ∈ slopeRay ξ ∧ s' ≤ (f x).im) := by
    intro x hx hxs
    rw [hσdef]
    constructor
    · rintro (⟨hxα, hxτ⟩ | hxc)
      · have h := (hS.arc x hx hxs).1 hxα
        refine ⟨h, ?_⟩
        by_contra hlt
        exact hxτ ((pτ x hx).2 ⟨h.1, (not_le.1 hlt).le, h.2⟩)
      · rw [mem_singleton_iff.1 hxc, hfc]
        exact ⟨⟨hs'.le, rfl⟩, le_rfl⟩
    · rintro ⟨h, hle⟩
      rcases hle.eq_or_lt with heq | hlt
      · refine Or.inr (hC.injOn hx hcW ?_)
        rw [hfc]
        exact Complex.ext (by rw [h.2, ← heq]) heq.symm
      · exact Or.inl ⟨(hS.arc x hx hxs).2 h, fun hxτ =>
          absurd ((pτ x hx).1 hxτ).2.1 (not_le.2 hlt)⟩
  have hσT : σ ∩ T ⊆ {c} := fun x hx => by
    have hxW := hTW hx.2
    obtain ⟨h4, h5⟩ := (pσ x hxW (hTim x hx.2).2.2).1 hx.1
    have h6 : (f x).im = s' := le_antisymm (hTim x hx.2).2.1 h5
    refine hC.injOn hxW hcW ?_
    rw [hfc]
    exact Complex.ext (by rw [h4.2, h6]) h6
  have hK₀T : K₀ ∩ T ⊆ ρ := fun x hx => by
    have hxW := hTW hx.2
    obtain ⟨h4, h5, h6⟩ := (pT x hxW).1 hx.2
    rcases (hTim x hx.2).1.eq_or_lt with h0 | h0
    · have hxa : x = a := hzero' x hxW h0.symm (by rw [← h0] at h5 h6; linarith)
      rw [hxa]
      exact (pρ a haW).2 (by rw [hfa]; exact ⟨le_rfl, hs'.le, by simp⟩)
    · obtain ⟨-, x', hx', hre⟩ := (hC.mem_diagram_iff hxW h0).1 hx.1
      have hxx : x' = x₁ := hbetween x' hx'
        (le_of_mul_le_mul_right (by rw [← hre]; exact h5) h0)
        (le_of_mul_le_mul_right (by rw [← hre]; exact h6) h0)
      rw [hxx] at hre
      exact (pρ x hxW).2 ⟨h0.le, h4, hre⟩
  have hρK₀ : ρ ⊆ K₀ := fun x hx => by
    have hxW := hTW (hρT hx)
    obtain ⟨h4, -, h6⟩ := (pρ x hxW).1 hx
    rcases h4.eq_or_lt with h0 | h0
    · have hxa : x = a := hzero' x hxW h0.symm (by rw [h6, ← h0, mul_zero])
      rw [hxa]
      exact (hC.diagram a haW).2 (by rw [hfa]; exact zero_mem_star_of_mem_slopes hx₁)
    · exact (hC.mem_diagram_iff hxW h0).2 ⟨h4, x₁, hx₁, h6⟩
  have hτ'σ : τ' ∩ σ = {c} := by
    refine Subset.antisymm (fun x hx => hσT ⟨hx.2, hτ'T hx.1⟩) ?_
    rintro x hx
    rw [mem_singleton_iff.1 hx]
    exact ⟨hcτ', hcσ⟩
  have hστ : σ ∪ τ = α' := by
    rw [hσdef]
    ext x
    constructor
    · rintro ((hx | hx) | hx)
      · exact hx.1
      · rw [mem_singleton_iff.1 hx]
        exact hcα'
      · exact hτα' hx
    · intro hx
      by_cases hxτ : x ∈ τ
      · exact Or.inr hxτ
      · exact Or.inl (Or.inl ⟨hx, hxτ⟩)
  -- the new arc below the height `s'`
  have parc : ∀ x ∈ W, (f x).im < s' → (x ∈ τ' ∪ σ ↔ f x ∈ slopeRay ξ') := by
    intro x hx hxs
    rw [mem_union, pτ' x hx, pσ x hx (hxs.trans hs's)]
    constructor
    · rintro ((⟨h4, -, h6⟩ | ⟨h4, -, -⟩) | ⟨-, h4⟩)
      · exact ⟨h4, h6⟩
      · exact absurd h4 hxs.ne
      · exact absurd hxs (not_lt.2 h4)
    · rintro ⟨h4, h6⟩
      exact Or.inl (Or.inl ⟨h4, hxs.le, h6⟩)
  -- the two diagrams agree off the triangle
  have hoff : ∀ x, x ∉ T → (x ∈ α' ↔ x ∈ τ' ∪ σ) := by
    intro x hxT
    constructor
    · intro hx
      refine Or.inr ?_
      rw [hσdef]
      exact Or.inl ⟨hx, fun h => hxT (hτT h)⟩
    · rintro (hx | hx)
      · exact absurd (hτ'T hx) hxT
      · exact hσα' hx
  have hoffK : (K₀ ∪ α') ∩ Tᶜ = (K₀ ∪ (τ' ∪ σ)) ∩ Tᶜ := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxT⟩
      · exact ⟨Or.inl hx, hxT⟩
      · exact ⟨Or.inr ((hoff x hxT).1 hx), hxT⟩
    · rintro ⟨hx | hx, hxT⟩
      · exact ⟨Or.inl hx, hxT⟩
      · exact ⟨Or.inr ((hoff x hxT).2 hx), hxT⟩
  have hoffΓ : (α' ∪ β) ∩ Tᶜ = (τ' ∪ σ ∪ β) ∩ Tᶜ := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxT⟩
      · exact ⟨Or.inl ((hoff x hxT).1 hx), hxT⟩
      · exact ⟨Or.inr hx, hxT⟩
    · rintro ⟨hx | hx, hxT⟩
      · exact ⟨Or.inl ((hoff x hxT).2 hx), hxT⟩
      · exact ⟨Or.inr hx, hxT⟩
  -- the new diagram
  have hKσclosed : IsClosed (K₀ ∪ σ) := hsweep.closed.union hσarc.isClosed
  have hd' : IsCurveDiagram M (K₀ ∪ (τ' ∪ σ)) := by
    have hpic : ∀ x ∈ W, 0 < (f x).im → (f x).im < s → (x ∈ K₀ ∪ (τ' ∪ σ) ↔
        f x ∈ slopeStar (slopes dirs) ∨ f x ∈ slopeSeg ξ' s' ∨ f x ∈ top ξ ξ' s' ∨
          (f x ∈ slopeRay ξ ∧ s' ≤ (f x).im)) := by
      intro x hx hx0 hxs
      rw [mem_union, mem_union, hC.mem_diagram_iff hx hx0, pτ' x hx, pσ x hx hxs, or_assoc]
    have hold : ∀ p ∈ K₀ ∪ (τ' ∪ σ), p ∉ T → p ∈ K₀ ∪ α' := fun p hp hpT => by
      have h4 : p ∈ (K₀ ∪ (τ' ∪ σ)) ∩ Tᶜ := ⟨hp, hpT⟩
      rw [← hoffK] at h4
      exact h4.1
    refine ⟨?_, fun p hp hpM => ?_, fun p hp hpM => ?_, ?_⟩
    · have h4 : K₀ ∪ (τ' ∪ σ) = K₀ ∪ σ ∪ τ' := by
        rw [union_assoc, union_comm σ τ']
      rw [h4]
      exact (hd.isCompact.of_isClosed_subset hKσclosed
        (union_subset_union_right _ hσα')).union hτ'arc.isCompact
    · by_cases hpT : p ∈ T
      · have hpW := hTW hpT
        have hp0 : 0 < (f p).im := by
          rcases (hTim p hpT).1.eq_or_lt with h0 | h0
          · obtain ⟨-, h5, h6⟩ := (pT p hpW).1 hpT
            have hpa : p = a := hzero' p hpW h0.symm (by rw [← h0] at h5 h6; linarith)
            exact absurd (hpa ▸ ha) hpM
          · exact h0
        exact hC.planarAt_of_mem_triangle hx₁ h1 h2 h3 hS.notMem hbetween hs' hs's hpic hpW hp
          hp0 ((pT p hpW).1 hpT)
      · exact (hd.unmarked p (hold p hp hpT) hpM).imp
          (fun h => h.of_inter_eq hTclosed hpT hoffK) (fun h => h.of_inter_eq hTclosed hpT hoffK)
    · by_cases hpT : p ∈ T
      · have hpa : p = a := hTM ⟨hpT, hpM⟩
        rw [hpa]
        refine hC.star _ (slopeDir ξ') s' hs' (norm_slopeDir ξ') (slopeDir_im_pos ξ') ?_
        intro x hx hxs
        rw [star_slopeDir, mem_union, hC.diagram x hx, parc x hx hxs]
      · obtain ⟨D, hne, hnorm, h⟩ := hd.marked p (hold p hp hpT) hpM
        exact ⟨D, hne, hnorm, h.imp (fun h => h.of_inter_eq hTclosed hpT hoffK)
          (fun h => ⟨h.1, h.2.of_inter_eq hTclosed hpT hoffK⟩)⟩
    · refine (hd.finite_marked.union (finite_singleton a)).subset ?_
      rintro x ⟨hx | hx | hx, hxM⟩
      · exact Or.inl ⟨Or.inl hx, hxM⟩
      · exact Or.inr (hTM ⟨hτ'T hx, hxM⟩)
      · exact Or.inl ⟨Or.inr (hσα' hx), hxM⟩
  -- the crossing of the ray with the horizontal segment
  have hcross : ∀ K L : Set S,
      (∀ x ∈ W, 0 < (f x).im → (f x).im < s → f x ∉ crossAvoid (slopes dirs) ξ ξ' x₁ s' →
        (x ∈ K ↔ (f x).re = x₁ * (f x).im)) →
      (∀ x ∈ W, 0 < (f x).im → (f x).im < s → f x ∉ crossAvoid (slopes dirs) ξ ξ' x₁ s' →
        (x ∈ L ↔ (f x).im = s')) → CrossesAt K L y := by
    intro K L hK hL
    rw [hydef]
    exact hC.crossesAt_of_picture h1 h2 h3 hS.slope_le hs' hs's hS.le hK hL
  have pK₀ : ∀ x ∈ W, 0 < (f x).im → (f x).im < s →
      f x ∉ crossAvoid (slopes dirs) ξ ξ' x₁ s' → (x ∈ K₀ ↔ (f x).re = x₁ * (f x).im) := by
    intro x hx hx0 _ hxC
    rw [hC.mem_diagram_iff hx hx0]
    exact (picture_of_notMem_crossAvoid hx₁ hxC hx0.le).1
  -- the sweep across the triangle
  have hTsweep : IsSweep M T (K₀ ∪ σ) τ τ' a c := by
    refine ⟨hTdisk, hTo, hTM.trans (singleton_subset_iff.2 (Or.inl rfl)), hτarc, hτ'arc, hττ',
      hKσclosed, ?_, ?_, ?_⟩
    · rintro x ⟨hxK, hxΓ⟩ hxa hxc
      have hxT : x ∈ T := hxΓ.elim (fun h => hτT h) (fun h => hτ'T h)
      have hxy : x = y := by
        rcases hxK with hxK | hxK
        · have h4 : x ∈ ρ ∩ (τ ∪ τ') := ⟨hK₀T ⟨hxK, hxT⟩, hxΓ⟩
          rw [hρττ'] at h4
          exact h4.resolve_left hxa
        · exact absurd (hσT ⟨hxK, hxT⟩) hxc
      rw [hxy]
      refine hcross _ _ (fun x hx hx0 hxs hxC => ?_) (fun x hx hx0 hxs hxC => ?_)
      · obtain ⟨-, p2, -, -, -⟩ := picture_of_notMem_crossAvoid hx₁ hxC hx0.le
        rw [mem_union, pK₀ x hx hx0 hxs hxC, pσ x hx hxs]
        exact ⟨fun h => h.elim id fun h' => absurd h'.1 p2, Or.inl⟩
      · obtain ⟨-, p2, p3, -, p5⟩ := picture_of_notMem_crossAvoid hx₁ hxC hx0.le
        rw [mem_union, pτ x hx, pτ' x hx, p5]
        constructor
        · rintro (⟨h4, -, h6⟩ | ⟨h4, -, h6⟩ | h)
          · exact absurd ⟨h4, h6⟩ p2
          · exact absurd ⟨h4, h6⟩ p3
          · exact h
        · exact fun h => Or.inr (Or.inr h)
    · rw [union_assoc, hστ]
      exact hd
    · rw [union_assoc, union_comm σ τ']
      exact hd'
  -- the rest of the lens
  have hτ'Γ : τ' ∩ (α' ∪ β) = {a, c} := by
    ext x
    constructor
    · rintro ⟨hxτ', hx⟩
      have hxT := hτ'T hxτ'
      have hxW := hTW hxT
      have hpic := (pτ' x hxW).1 hxτ'
      rcases hx with hx | hx
      · obtain ⟨-, h5⟩ := (hS.arc x hxW (hTim x hxT).2.2).1 hx
        rcases hpic with ⟨h6, -, h8⟩ | ⟨h6, -, -⟩
        · have h9 : (ξ - ξ') * (f x).im = 0 := by linarith
          have h10 : (f x).im = 0 := by
            rcases mul_eq_zero.1 h9 with h | h
            · linarith
            · exact h
          exact Or.inl (hzero' x hxW h10 (by rw [h5, h10, mul_zero]))
        · refine Or.inr (hC.injOn hxW hcW ?_)
          rw [hfc]
          exact Complex.ext (by rw [h5, h6]) h6
      · obtain ⟨h5, -⟩ := (hC.right x hxW).1 hx
        rcases hpic with ⟨h6, -, h8⟩ | ⟨h6, h7, -⟩
        · have h9 : (ξ' + 1) * (f x).im = 0 := by linarith
          have h10 : (f x).im = 0 := by
            rcases mul_eq_zero.1 h9 with h | h
            · linarith
            · exact h
          exact Or.inl (hzero' x hxW h10 (by rw [h5, h10, neg_zero]))
        · rw [h5, h6] at h7
          nlinarith
    · rintro (hx | hx)
      · rw [hx]
        exact ⟨haτ', Or.inl hsweep.left.left_mem⟩
      · rw [hx]
        exact ⟨hcτ', Or.inl hcα'⟩
  obtain ⟨B'', hB''disk, hB''o, hTB'', hTB''inter⟩ :=
    hsweep.disk.exists_isDisk_of_subdisk hsweep.isOpen hTdisk hTB' hτarc hτ'arc hττ'
      (hτα'.trans subset_union_left) hτ'Γ
  have hΓeq : (α' ∪ β) \ τ ∪ τ' = τ' ∪ σ ∪ β := by
    ext x
    constructor
    · rintro (⟨hx | hx, hxτ⟩ | hx)
      · refine Or.inl (Or.inr ?_)
        rw [hσdef]
        exact Or.inl ⟨hx, hxτ⟩
      · exact Or.inr hx
      · exact Or.inl (Or.inl hx)
    · rintro ((hx | hx) | hx)
      · exact Or.inr hx
      · rw [hσdef] at hx
        rcases hx with hx | hx
        · exact Or.inl ⟨Or.inl hx.1, hx.2⟩
        · rw [mem_singleton_iff.1 hx]
          exact Or.inr hcτ'
      · by_cases hxτ : x ∈ τ
        · have h4 : x ∈ α' ∩ β := ⟨hτα' hxτ, hx⟩
          rw [hsweep.inter] at h4
          rcases h4 with h | h
          · rw [h]
            exact Or.inr haτ'
          · exact absurd (h ▸ hτT hxτ) hbT
        · exact Or.inl ⟨Or.inr hx, hxτ⟩
  rw [hΓeq] at hB''disk hB''o
  have hB''B' : B'' ⊆ B' := fun x hx => hTB'' ▸ Or.inr hx
  have hac : a ≠ c := hτarc.ne
  have hsweep' : IsSweep M B'' K₀ (τ' ∪ σ) β a b := by
    refine ⟨hB''disk, hB''o, fun x hx => hsweep.marked ⟨hB''B' hx.1, hx.2⟩,
      hτ'arc.union hσarc hτ'σ, hsweep.right, ?_, hsweep.closed, ?_, hd', hsweep.diagram_right⟩
    · ext x
      constructor
      · rintro ⟨hx | hx, hxβ⟩
        · have h4 : x ∈ τ' ∩ (α' ∪ β) := ⟨hx, Or.inr hxβ⟩
          rw [hτ'Γ] at h4
          rcases h4 with h | h
          · exact Or.inl h
          · have h5 : c ∈ α' ∩ β := ⟨hcα', h ▸ hxβ⟩
            rw [hsweep.inter] at h5
            rcases h5 with h6 | h6
            · exact absurd h6.symm hac
            · exact absurd h6 hcb
        · have h4 : x ∈ α' ∩ β := ⟨hσα' hx, hxβ⟩
          rw [hsweep.inter] at h4
          rcases h4 with h | h
          · rw [h, hσdef] at hx
            rcases hx with hx | hx
            · exact absurd haτ hx.2
            · exact absurd hx hac
          · exact Or.inr h
      · rintro (hx | hx)
        · rw [hx]
          exact ⟨Or.inl haτ', hsweep.right.left_mem⟩
        · rw [hx]
          exact ⟨Or.inr hσarc.right_mem, hsweep.right.right_mem⟩
    · rintro x ⟨hxK, hxΓ⟩ hxa hxb
      by_cases hxT : x ∈ T
      · have hxW := hTW hxT
        have hxρ : x ∈ ρ := hK₀T ⟨hxK, hxT⟩
        have hxy : x = y := by
          rcases hxΓ with (hx | hx) | hx
          · have h4 : x ∈ ρ ∩ (τ ∪ τ') := ⟨hxρ, Or.inr hx⟩
            rw [hρττ'] at h4
            exact h4.resolve_left hxa
          · have hxc : x = c := hσT ⟨hx, hxT⟩
            have h4 : x ∈ ρ ∩ (τ ∪ τ') := ⟨hxρ, Or.inl (hxc ▸ hcτ)⟩
            rw [hρττ'] at h4
            exact h4.resolve_left hxa
          · obtain ⟨h5, -⟩ := (hC.right x hxW).1 hx
            obtain ⟨-, h7, -⟩ := (pT x hxW).1 hxT
            have h8 := (hTim x hxT).1
            have h10 : (f x).im = 0 := by nlinarith
            exact absurd (hzero' x hxW h10 (by rw [h5, h10, neg_zero])) hxa
        rw [hxy]
        refine hcross _ _ pK₀ (fun x hx hx0 hxs hxC => ?_)
        obtain ⟨-, p2, p3, p4, p5⟩ := picture_of_notMem_crossAvoid hx₁ hxC hx0.le
        rw [mem_union, mem_union, pτ' x hx, pσ x hx hxs, p5, hC.right x hx]
        constructor
        · rintro (((⟨h4, -, h6⟩ | h) | ⟨h, -⟩) | ⟨h4, h6⟩)
          · exact absurd ⟨h4, h6⟩ p3
          · exact h
          · exact absurd h p2
          · exact absurd ⟨h6, by rw [h4]; ring⟩ p4
        · exact fun h => Or.inl (Or.inl (Or.inr h))
      · have hxΓ' : x ∈ α' ∪ β := by
          have h4 : x ∈ (τ' ∪ σ ∪ β) ∩ Tᶜ := ⟨hxΓ, hxT⟩
          rw [← hoffΓ] at h4
          exact h4.1
        exact (hsweep.crosses x ⟨hxK, hxΓ'⟩ hxa hxb).of_inter_eq hTclosed hxT rfl hoffΓ
  -- the new state
  have hstate : IsCornerState M B K₀ β a b (slopes dirs) W f s₀ B'' (τ' ∪ σ) ξ' s' := by
    refine ⟨hsweep', hB''B'.trans hS.subset, h3, hξξ'.le.trans hS.slope_le, hξ', hs', hss₀,
      parc, fun x hx hxs => ?_⟩
    have hxs' : (f x).im < s := hxs.trans hs's
    constructor
    · intro hxB
      obtain ⟨h4, h5⟩ := (hS.lens x hx hxs').1 (hB''B' hxB)
      refine ⟨h4, ?_⟩
      by_contra hlt
      have hxT : x ∈ T := (pT x hx).2 ⟨hxs.le, (not_le.1 hlt).le, h5⟩
      have hxτ' : x ∈ τ' := by
        rw [← hTB''inter]
        exact ⟨hxT, hxB⟩
      rcases (pτ' x hx).1 hxτ' with ⟨-, -, h8⟩ | ⟨h6, -, -⟩
      · exact hlt h8.le
      · exact hxs.ne h6
    · rintro ⟨h4, h5⟩
      have h0 : 0 ≤ (f x).im := by nlinarith
      have hxB' : x ∈ B' := (hS.lens x hx hxs').2 ⟨h4, by nlinarith⟩
      rw [← hTB''] at hxB'
      rcases hxB' with hxT | hxB
      · obtain ⟨-, h7, -⟩ := (pT x hx).1 hxT
        have hxτ' : x ∈ τ' := (pτ' x hx).2 (Or.inl ⟨h0, hxs.le, le_antisymm h5 h7⟩)
        rw [← hTB''inter] at hxτ'
        exact hxτ'.2
      · exact hxB
  have hσeq : K₀ ∪ α' \ τ ∪ {c} = K₀ ∪ σ := by
    rw [hσdef, union_assoc]
  have hαeq : τ' ∪ α' \ τ ∪ {c} = τ' ∪ σ := by
    rw [hσdef, union_assoc]
  refine ⟨T, τ, τ', ρ, B'', c, y, hτα', hcα', ?_, hρarc, hρK₀, hρT, hρττ', hyτ', hyc, ?_, ?_⟩
  · rw [hσeq]
    exact hTsweep
  · rw [hσeq]
    rintro x ⟨hx | hx, hxT⟩
    · exact Or.inl (hK₀T ⟨hx, hxT⟩)
    · exact Or.inr (hσT ⟨hx, hxT⟩)
  · rw [hαeq]
    exact hstate

/-- **The end of the chain.**  In a state of the chain with no ray of `K₀` between the arc `α'`
and `β`, nothing of `K₀` enters the lens at the corner. -/
theorem IsCornerState.exists_nhds {M B K₀ α β : Set S} {a b : S} {dirs : Finset ℂ}
    {W : Set S} {f : S → ℂ} {g : ℂ → S} {s₀ : ℝ} {B' α' : Set S} {ξ s : ℝ}
    (hC : IsCornerChart B K₀ α β a dirs W f g s₀)
    (hS : IsCornerState M B K₀ β a b (slopes dirs) W f s₀ B' α' ξ s)
    (hnone : ∀ x ∈ slopes dirs, -1 < x → ¬x < ξ) : ∃ U ∈ 𝓝 a, K₀ ∩ B' ∩ U ⊆ {a} := by
  refine ⟨{x | x ∈ W ∧ (f x).im < s}, (hC.isOpen_below s).mem_nhds
    ⟨hC.mem, by rw [hC.map_corner]; exact hS.pos⟩, ?_⟩
  rintro x ⟨⟨hxK, hxB⟩, hxW, hxs⟩
  obtain ⟨h1, h2⟩ := (hS.lens x hxW hxs).1 hxB
  have hξ : 0 < ξ + 1 := by linarith [hS.lt_slope]
  have h0 : 0 ≤ (f x).im := by
    by_contra h
    have h3 := mul_pos hξ (neg_pos.2 (not_le.1 h))
    linarith
  rcases h0.eq_or_lt with h0 | h0
  · refine hC.injOn hxW hC.mem ?_
    rw [hC.map_corner]
    rw [← h0] at h1 h2
    exact Complex.ext (by simp only [Complex.zero_re]; linarith) h0.symm
  · obtain ⟨-, x', hx', hre⟩ := (hC.mem_diagram_iff hxW h0).1 hxK
    rw [hre] at h1 h2
    have h3 : -1 ≤ x' := by
      by_contra h
      have h4 := mul_pos (show 0 < -1 - x' by linarith [not_le.1 h]) h0
      linarith
    have h4 : x' ≤ ξ := le_of_mul_le_mul_right h2 h0
    have h5 : -1 ≠ x' := fun h => notMem_slopes hC.off_cone (by simp) (h ▸ hx')
    have h6 : x' ≠ ξ := fun h => hS.notMem (h ▸ hx')
    exact absurd (lt_of_le_of_ne h4 h6) (hnone x' hx' (lt_of_le_of_ne h3 h5))

/-- **The chain from a state.**  From a state of the chain, the arc is turned past the rays of
`K₀` between it and `β`, one at a time, by induction on their number. -/
theorem IsCornerState.exists_chain [T2Space S] {M B K₀ α β : Set S} {a b : S} {dirs : Finset ℂ}
    {W : Set S} {f : S → ℂ} {g : ℂ → S} {s₀ : ℝ}
    (hC : IsCornerChart B K₀ α β a dirs W f g s₀) (ha : a ∈ M) (hbW : b ∉ W) (P : Set S → Prop)
    (hstep : ∀ (α' T τ τ' ρ : Set S) (c y : S), P α' → τ ⊆ α' → c ∈ α' →
      IsSweep M T (K₀ ∪ (α' \ τ) ∪ {c}) τ τ' a c → Jordan.IsArc ρ a y → ρ ⊆ K₀ → ρ ⊆ T →
      ρ ∩ (τ ∪ τ') = {a, y} → y ∈ τ' → y ≠ c → (K₀ ∪ (α' \ τ) ∪ {c}) ∩ T ⊆ ρ ∪ {c} →
      P (τ' ∪ (α' \ τ) ∪ {c})) (n : ℕ) :
    ∀ (B' α' : Set S) (ξ s : ℝ), IsCornerState M B K₀ β a b (slopes dirs) W f s₀ B' α' ξ s →
      P α' → ((slopes dirs).filter fun x => -1 < x ∧ x < ξ).card = n →
      ∃ α₁ B₁ : Set S, P α₁ ∧ IsSweep M B₁ K₀ α₁ β a b ∧ B₁ ⊆ B ∧
        ∃ U ∈ 𝓝 a, K₀ ∩ B₁ ∩ U ⊆ {a} := by
  induction n with
  | zero =>
    intro B' α' ξ s hS hP hcard
    refine ⟨α', B', hP, hS.sweep, hS.subset, hS.exists_nhds hC fun x hx h1 h2 => ?_⟩
    have h3 : x ∈ (slopes dirs).filter fun x => -1 < x ∧ x < ξ :=
      Finset.mem_filter.2 ⟨hx, h1, h2⟩
    rw [Finset.card_eq_zero.1 hcard] at h3
    exact Finset.notMem_empty x h3
  | succ n ih =>
    intro B' α' ξ s hS hP hcard
    -- the largest slope of a ray below the arc
    have hne : ((slopes dirs).filter fun x => -1 < x ∧ x < ξ).Nonempty :=
      Finset.card_pos.1 (by rw [hcard]; exact Nat.succ_pos n)
    obtain ⟨x₁, hx₁F, hmax⟩ := Finset.exists_max_image _ id hne
    obtain ⟨hx₁, h3, h1⟩ := Finset.mem_filter.1 hx₁F
    -- the next slope below it, or `-1`
    obtain ⟨m, hmG, hmmax⟩ := Finset.exists_max_image
      (insert (-1) ((slopes dirs).filter fun x => x < x₁)) id ⟨-1, Finset.mem_insert_self _ _⟩
    have hm1 : m < x₁ := by
      rcases Finset.mem_insert.1 hmG with h | h
      · rw [h]
        exact h3
      · exact (Finset.mem_filter.1 h).2
    have hm2 : -1 ≤ m := hmmax (-1) (Finset.mem_insert_self _ _)
    have hbetween : ∀ x ∈ slopes dirs, (x₁ + m) / 2 ≤ x → x ≤ ξ → x = x₁ := by
      intro x hx h4 h5
      rcases lt_trichotomy x x₁ with h | h | h
      · have h6 : x ≤ m := hmmax x (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hx, h⟩))
        linarith
      · exact h
      · have h6 : x < ξ := lt_of_le_of_ne h5 fun h' => hS.notMem (h' ▸ hx)
        have h7 : x ≤ x₁ := hmax x (Finset.mem_filter.2 ⟨hx, by linarith, h6⟩)
        linarith
    obtain ⟨T, τ, τ', ρ, B'', c, y, hτα', hcα', hTsweep, hρarc, hρK₀, hρT, hρττ', hyτ', hyc,
      hKT, hS'⟩ := hS.exists_step hC ha hbW hx₁ h1 (show (x₁ + m) / 2 < x₁ by linarith)
        (show -1 < (x₁ + m) / 2 by linarith) hbetween (half_pos hS.pos) (half_lt_self hS.pos)
    refine ih B'' _ _ _ hS'
      (hstep α' T τ τ' ρ c y hP hτα' hcα' hTsweep hρarc hρK₀ hρT hρττ' hyτ' hyc hKT) ?_
    -- one ray less
    have herase : ((slopes dirs).filter fun x => -1 < x ∧ x < (x₁ + m) / 2) =
        ((slopes dirs).filter fun x => -1 < x ∧ x < ξ).erase x₁ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, h4, h5⟩
        exact ⟨by linarith, hx, h4, by linarith⟩
      · rintro ⟨hxne, hx, h4, h5⟩
        refine ⟨hx, h4, ?_⟩
        by_contra h6
        exact hxne (hbetween x hx (not_lt.1 h6) h5.le)
    rw [herase, Finset.card_erase_of_mem hx₁F, hcard]
    rfl

/-- **The chain at a marked corner, from a corner chart.**  At a marked corner `a` of a sweep
with a corner chart, the arc `α` is turned past the rays of `K₀` that start into the lens at
`a`, one ray at a time, until it leaves `a` next to `β`.  Each step replaces an initial piece
`τ` of the current arc `α'`, from `a` to `c`, by an arc `τ'` from `a` to `c`; the two bound a
small lens `T` that meets the rest of the diagram exactly in the initial piece `ρ` of one ray of
`K₀`, which leaves `T` through `τ'`.  The statement is an induction principle: a property `P` of
arcs that holds for `α` and is kept by every such step holds for an arc `α₁` that bounds with
`β` a lens `B₁` in `B` which nothing of `K₀` enters at `a`. -/
theorem IsSweep.exists_corner_chain_of_isCornerChart [T2Space S] {M B K₀ α β : Set S} {a b : S}
    {dirs : Finset ℂ} {W : Set S} {f : S → ℂ} {g : ℂ → S} {s₀ : ℝ}
    (h : IsSweep M B K₀ α β a b) (ha : a ∈ M) (hC : IsCornerChart B K₀ α β a dirs W f g s₀)
    (P : Set S → Prop) (h0 : P α)
    (hstep : ∀ (α' T τ τ' ρ : Set S) (c y : S), P α' → τ ⊆ α' → c ∈ α' →
      IsSweep M T (K₀ ∪ (α' \ τ) ∪ {c}) τ τ' a c → Jordan.IsArc ρ a y → ρ ⊆ K₀ → ρ ⊆ T →
      ρ ∩ (τ ∪ τ') = {a, y} → y ∈ τ' → y ≠ c → (K₀ ∪ (α' \ τ) ∪ {c}) ∩ T ⊆ ρ ∪ {c} →
      P (τ' ∪ (α' \ τ) ∪ {c})) :
    ∃ α₁ B₁ : Set S, P α₁ ∧ IsSweep M B₁ K₀ α₁ β a b ∧ B₁ ⊆ B ∧
      ∃ U ∈ 𝓝 a, K₀ ∩ B₁ ∩ U ⊆ {a} := by
  have hbW : b ∉ W :=
    hC.notMem_of_mem_inter ⟨h.left.right_mem, h.right.right_mem⟩ h.left.ne
  have hS : IsCornerState M B K₀ β a b (slopes dirs) W f s₀ B α 1 s₀ := by
    refine ⟨h, Subset.rfl, by norm_num, le_rfl, notMem_slopes hC.off_cone (by simp), hC.pos,
      le_rfl, fun x hx _ => ?_, fun x hx _ => ?_⟩
    · rw [hC.left x hx]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, by rw [one_mul]; exact h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [one_mul] at h2; exact h2, h1⟩
    · rw [hC.lens x hx, abs_le, one_mul]
  exact IsCornerState.exists_chain hC ha hbW P hstep _ B α 1 s₀ hS h0 rfl

end MarkedSurface
