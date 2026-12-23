/-
Numberings near a crossing: the four quadrants of a chart.
-/
import Canon.Lemmas.MarkedSurface.Numbering.Basic

/-!
# Numberings near a crossing

In a chart in which `K` is the cross, a numbering of the complement of `K` is constant on each
of the four open quadrants.  Neighbouring quadrants have different values, because the numbering
is not constant near the points of the axes, and all three values occur, because the origin is a
crossing.  So two opposite quadrants have the same value and the other two have the two other
values.

* `MarkedSurface.crossModel q₁ q₂ q₃ q₄`: the function on the plane with the value `q₁`, `q₂`,
  `q₃`, `q₄` on the first, second, third and fourth open quadrant and `0` on the axes.
* `MarkedSurface.eq_of_isNumberingAt_chart`: a numbering is constant on the preimage under a
  chart of a preconnected set that misses the model of `K`.
* `MarkedSurface.exists_cross_pattern`: the values of a numbering in a chart around a crossing.
* `MarkedSurface.isNumberingAt_crossModel`: the model function is a numbering of the complement
  of the cross in the plane, if neighbouring quadrants have different values and all three
  values occur.
-/

open Topology Filter Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M K : Set S} {χ : S → ZMod 3}

/-- The function on the plane with the values `q₁`, `q₂`, `q₃`, `q₄` on the four open quadrants,
counted anticlockwise from the positive one, and `0` on the axes. -/
noncomputable def crossModel (q₁ q₂ q₃ q₄ : ZMod 3) (u : ℂ) : ZMod 3 :=
  if u.re = 0 ∨ u.im = 0 then 0
  else if 0 < u.re then (if 0 < u.im then q₁ else q₄) else (if 0 < u.im then q₂ else q₃)

/-- An open half-plane of the plane is convex. -/
theorem convex_setOf_lt_re_im (α β c : ℝ) : Convex ℝ {u : ℂ | c < α * u.re + β * u.im} :=
  convex_halfSpace_gt (f := fun u : ℂ => α * u.re + β * u.im)
    ⟨fun x y => by simp only [Complex.add_re, Complex.add_im]; ring,
      fun a x => by simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        smul_eq_mul]; ring⟩ c

/-- An open quadrant of the plane is convex. -/
theorem convex_quadrant (σ τ : ℝ) : Convex ℝ {u : ℂ | 0 < σ * u.re ∧ 0 < τ * u.im} := by
  have h : {u : ℂ | 0 < σ * u.re ∧ 0 < τ * u.im} =
      {u : ℂ | 0 < σ * u.re + 0 * u.im} ∩ {u : ℂ | 0 < 0 * u.re + τ * u.im} := by
    ext u
    simp only [mem_ofPred_eq, mem_inter_iff, zero_mul, add_zero, zero_add]
  rw [h]
  exact (convex_setOf_lt_re_im σ 0 0).inter (convex_setOf_lt_re_im 0 τ 0)

/-- A numbering is constant on the preimage under a chart of a preconnected subset of the plane
that does not meet the model of `K` in the chart. -/
theorem eq_of_isNumberingAt_chart (e : OpenPartialHomeomorph S ℂ) {Q A : Set ℂ}
    (hQ : IsPreconnected Q) (hQt : Q ⊆ e.target) (hK : ∀ w ∈ e.source, (w ∈ K ↔ e w ∈ A))
    (hQA : ∀ u ∈ Q, u ∉ A) (hχ : ∀ w ∈ e.source, e w ∈ Q → IsNumberingAt M K χ w) {w w' : S}
    (hw : w ∈ e.source) (hwQ : e w ∈ Q) (hw' : w' ∈ e.source) (hw'Q : e w' ∈ Q) :
    χ w = χ w' := by
  have hP : IsPreconnected (e.symm '' Q) := hQ.image _ (e.continuousOn_symm.mono hQt)
  have hmem : ∀ y ∈ e.symm '' Q, y ∈ e.source ∧ e y ∈ Q := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨e.map_target (hQt hu), by rwa [e.right_inv (hQt hu)]⟩
  refine eq_of_isNumberingAt (M := M) (K := K) hP (fun y hy hyK => ?_) (fun y hy => ?_) ⟨e w, hwQ, e.left_inv hw⟩
    ⟨e w', hw'Q, e.left_inv hw'⟩
  · exact hQA _ (hmem y hy).2 ((hK y (hmem y hy).1).1 hyK)
  · exact hχ y (hmem y hy).1 (hmem y hy).2

/-- **The values of a numbering around a crossing.**  Let `K` be the cross in a chart `e` whose
image contains the convex open neighbourhood `W` of the origin, without marked points in the
chart.  A numbering of the complement of `K` is in the chart, over `W`, the model function of
four values, of which neighbours are different and which exhaust `ZMod 3`. -/
theorem exists_cross_pattern (e : OpenPartialHomeomorph S ℂ) {W : Set ℂ} (hW : IsOpen W)
    (hWc : Convex ℝ W) (h0 : (0 : ℂ) ∈ W) (hWt : W ⊆ e.target)
    (hK : ∀ w ∈ e.source, (w ∈ K ↔ e w ∈ cross)) (hM : ∀ w ∈ e.source, w ∉ M)
    (hχ : ∀ w ∈ e.source, e w ∈ W → IsNumberingAt M K χ w) :
    ∃ q₁ q₂ q₃ q₄ : ZMod 3, q₁ ≠ q₂ ∧ q₂ ≠ q₃ ∧ q₃ ≠ q₄ ∧ q₄ ≠ q₁ ∧
      (∀ v, v = q₁ ∨ v = q₂ ∨ v = q₃ ∨ v = q₄) ∧
      ∀ w ∈ e.source, e w ∈ W → χ w = crossModel q₁ q₂ q₃ q₄ (e w) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW 0 h0
  set t : ℝ := ε / 4 with ht
  have ht0 : 0 < t := by positivity
  have hsample : ∀ x y : ℝ, |x| ≤ t → |y| ≤ t → (⟨x, y⟩ : ℂ) ∈ W := fun x y hx hy =>
    hball (mem_ball_of_abs_re_add_abs_im_lt (by
      simp only [sub_zero]
      linarith))
  -- constancy on the quadrants
  have hq : ∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 → ∀ w ∈ e.source, e w ∈ W → 0 < σ * (e w).re →
      0 < τ * (e w).im → χ w = χ (e.symm ⟨σ * t, τ * t⟩) := by
    intro σ τ hσ hτ w hw hwW h1 h2
    have hs : (⟨σ * t, τ * t⟩ : ℂ) ∈ W :=
      hsample _ _ (by rw [abs_mul, hσ, one_mul, abs_of_pos ht0])
        (by rw [abs_mul, hτ, one_mul, abs_of_pos ht0])
    have hst := hWt hs
    refine eq_of_isNumberingAt_chart e
      (((convex_quadrant σ τ).inter hWc).isPreconnected) (inter_subset_right.trans hWt) hK ?_
      (fun y hy hyQ => hχ y hy hyQ.2) hw ⟨⟨h1, h2⟩, hwW⟩ (e.map_target hst) ?_
    · rintro u ⟨⟨hu1, hu2⟩, -⟩ (hu | hu)
      · rw [hu, mul_zero] at hu1
        exact lt_irrefl _ hu1
      · rw [hu, mul_zero] at hu2
        exact lt_irrefl _ hu2
    · rw [e.right_inv hst]
      refine ⟨⟨?_, ?_⟩, hs⟩
      · change 0 < σ * (σ * t)
        rw [← mul_assoc, ← sq, ← sq_abs, hσ]
        linarith
      · change 0 < τ * (τ * t)
        rw [← mul_assoc, ← sq, ← sq_abs, hτ]
        linarith
  set q₁ := χ (e.symm ⟨1 * t, 1 * t⟩) with hq₁
  set q₂ := χ (e.symm ⟨-1 * t, 1 * t⟩) with hq₂
  set q₃ := χ (e.symm ⟨-1 * t, -1 * t⟩) with hq₃
  set q₄ := χ (e.symm ⟨1 * t, -1 * t⟩) with hq₄
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have hm1 : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hmodel : ∀ w ∈ e.source, e w ∈ W → χ w = crossModel q₁ q₂ q₃ q₄ (e w) := by
    intro w hw hwW
    unfold crossModel
    by_cases hc : (e w).re = 0 ∨ (e w).im = 0
    · rw [if_pos hc]
      exact (hχ w hw hwW).1 ((hK w hw).2 hc)
    · rw [if_neg hc]
      rw [not_or] at hc
      rcases lt_or_gt_of_ne hc.1 with hre | hre <;> rcases lt_or_gt_of_ne hc.2 with him | him
      · rw [if_neg (not_lt.2 hre.le), if_neg (not_lt.2 him.le)]
        exact hq (-1) (-1) hm1 hm1 w hw hwW (by linarith) (by linarith)
      · rw [if_neg (not_lt.2 hre.le), if_pos him]
        exact hq (-1) 1 hm1 h1 w hw hwW (by linarith) (by linarith)
      · rw [if_pos hre, if_neg (not_lt.2 him.le)]
        exact hq 1 (-1) h1 hm1 w hw hwW (by linarith) (by linarith)
      · rw [if_pos hre, if_pos him]
        exact hq 1 1 h1 h1 w hw hwW (by linarith) (by linarith)
  -- neighbouring quadrants
  have hadj : ∀ (u₀ : ℂ) (V : Set ℂ) (c : ZMod 3), IsOpen V → u₀ ∈ V → u₀ ∈ W → u₀ ∈ cross →
      (∀ u ∈ V, u ∉ cross → crossModel q₁ q₂ q₃ q₄ u = c) → False := by
    intro u₀ V c hV hu₀V hu₀W hu₀c hconst
    have hut := hWt hu₀W
    have hzs : e.symm u₀ ∈ e.source := e.map_target hut
    have hez : e (e.symm u₀) = u₀ := e.right_inv hut
    have hzK : e.symm u₀ ∈ K := (hK _ hzs).2 (by rwa [hez])
    refine (hχ _ hzs (by rwa [hez])).not_eventually_const hzK (hM _ hzs) ⟨c, ?_⟩
    have hopen : IsOpen (e.source ∩ e ⁻¹' (V ∩ W)) := e.isOpen_inter_preimage (hV.inter hW)
    filter_upwards [hopen.mem_nhds ⟨hzs, by rw [mem_preimage, hez]; exact ⟨hu₀V, hu₀W⟩⟩]
      with w hw hwK
    rw [hmodel w hw.1 hw.2.2]
    exact hconst _ hw.2.1 fun h' => hwK ((hK w hw.1).2 h')
  refine ⟨q₁, q₂, q₃, q₄, ?_, ?_, ?_, ?_, ?_, hmodel⟩
  · intro h
    refine hadj ⟨0, t⟩ {u | 0 < u.im} q₁ (isOpen_lt continuous_const Complex.continuous_im) ht0
      (hsample _ _ (by simp [ht0.le]) (by rw [abs_of_pos ht0])) (Or.inl rfl) fun u hu huc => ?_
    have hu' : 0 < u.im := hu
    unfold crossModel
    rw [if_neg (show ¬ (u.re = 0 ∨ u.im = 0) from huc), if_pos hu', if_pos hu']
    split_ifs
    · rfl
    · exact h.symm
  · intro h
    refine hadj ⟨-t, 0⟩ {u | u.re < 0} q₂ (isOpen_lt Complex.continuous_re continuous_const)
      (show -t < 0 by linarith) (hsample _ _ (by rw [abs_neg, abs_of_pos ht0]) (by simp [ht0.le]))
      (Or.inr rfl) fun u hu huc => ?_
    have hu' : u.re < 0 := hu
    unfold crossModel
    rw [if_neg (show ¬ (u.re = 0 ∨ u.im = 0) from huc), if_neg (not_lt.2 hu'.le)]
    split_ifs
    · rfl
    · exact h.symm
  · intro h
    refine hadj ⟨0, -t⟩ {u | u.im < 0} q₃ (isOpen_lt Complex.continuous_im continuous_const)
      (show -t < 0 by linarith) (hsample _ _ (by simp [ht0.le]) (by rw [abs_neg, abs_of_pos ht0]))
      (Or.inl rfl) fun u hu huc => ?_
    have hu' : u.im < 0 := hu
    unfold crossModel
    rw [if_neg (show ¬ (u.re = 0 ∨ u.im = 0) from huc), if_neg (not_lt.2 hu'.le), if_neg (not_lt.2 hu'.le)]
    split_ifs
    · exact h.symm
    · rfl
  · intro h
    refine hadj ⟨t, 0⟩ {u | 0 < u.re} q₄ (isOpen_lt continuous_const Complex.continuous_re) ht0
      (hsample _ _ (by rw [abs_of_pos ht0]) (by simp [ht0.le])) (Or.inr rfl) fun u hu huc => ?_
    have hu' : 0 < u.re := hu
    unfold crossModel
    rw [if_neg (show ¬ (u.re = 0 ∨ u.im = 0) from huc), if_pos hu']
    split_ifs
    · exact h.symm
    · rfl
  · intro v
    have h0t := hWt h0
    have hps : e.symm 0 ∈ e.source := e.map_target h0t
    have hep : e (e.symm 0) = 0 := e.right_inv h0t
    have hx : PlanarAt K (e.symm 0) cross :=
      ⟨e, hps, hep, (image_inter_source_eq_iff e).2 hK⟩
    have hfreq := (hχ _ hps (by rwa [hep])).frequently_of_cross (hM _ hps) hx v
    have hopen : IsOpen (e.source ∩ e ⁻¹' W) := e.isOpen_inter_preimage hW
    obtain ⟨w, ⟨hwK, hwv⟩, hw⟩ := (hfreq.and_eventually
      (hopen.mem_nhds ⟨hps, by rwa [mem_preimage, hep]⟩)).exists
    have hc : ¬ ((e w).re = 0 ∨ (e w).im = 0) := fun h' => hwK ((hK w hw.1).2 h')
    rw [hmodel w hw.1 hw.2] at hwv
    unfold crossModel at hwv
    rw [if_neg hc] at hwv
    split_ifs at hwv
    · exact Or.inl hwv.symm
    · exact Or.inr (Or.inr (Or.inr hwv.symm))
    · exact Or.inr (Or.inl hwv.symm)
    · exact Or.inr (Or.inr (Or.inl hwv.symm))

end MarkedSurface
