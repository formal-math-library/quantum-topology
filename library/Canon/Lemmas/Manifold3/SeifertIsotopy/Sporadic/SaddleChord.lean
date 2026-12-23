/-
The chord at a saddle of a band.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SideChord
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.MorseBox

/-!
# The chord at a saddle

Just above the value of a saddle of a band the two arcs of the level that pass the saddle are
joined by a chord: a path in the level on one side of the band, homotopic off the knot to the
short path through the saddle in the band. The side is the one into which the height increases.
The Morse coordinates are coordinates of the level near the chord; between the two branches it is
on that side, beyond them on the other.

## Main results

* `Manifold3.SeifertIsotopy.exists_saddleRect`
* `Manifold3.SeifertIsotopy.exists_saddleChord`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ}
  {U U' : Set M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- **Morse coordinates on a level just above a saddle**: a rectangle of the level in which the
branches are the band and the two kinds of other points lie on the two sides. -/
theorem exists_saddleRect {E : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) M}
    (hEh : ∀ p ∈ E.source, h (E p) = p.2) (hEa : ∀ p ∈ E.source, p.2 = h (a p.1) → E p = a p.1)
    {z₀ : ℝ × ℝ} {t₀ t₁ d : ℝ} {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hB : IsMorseBox (h ∘ a) t₀ t₁ z₀ e 1 (-1) d) {W : Set (ℝ × ℝ)} (hW : W ∈ 𝓝 z₀) {η : ℝ}
    (hη : 0 < η) {V V' : Set M}
    (hbox : ∀ z ∈ W, ∀ c, |c - h (a z₀)| < η → (z, c) ∈ E.source ∧
      (h (a z) < c → E (z, c) ∈ V) ∧ (c < h (a z) → E (z, c) ∈ V')) :
    ∃ η' > 0, ∀ r ∈ Ioo (0 : ℝ) η',
      ∃ D : OpenPartialHomeomorph (ℝ × ℝ) {y : M // h y = h (a z₀) + r ^ 2},
        D.source = Ioo (-(2 * r)) (2 * r) ×ˢ Ioo (-r) r ∧ ∀ p ∈ D.source,
          p ∈ e.target ∧ (p.1 ^ 2 = r ^ 2 + p.2 ^ 2 → (D p : M) = a (e.symm p)) ∧
          (p.1 ^ 2 < r ^ 2 + p.2 ^ 2 → (D p : M) ∈ V) ∧
          (r ^ 2 + p.2 ^ 2 < p.1 ^ 2 → (D p : M) ∈ V') := by
  classical
  have h0t : ((0 : ℝ), (0 : ℝ)) ∈ e.target := by
    have := e.map_source hB.center_mem
    rwa [hB.center] at this
  have h0 : e.symm (0, 0) = z₀ := by
    have := e.left_inv hB.center_mem
    rwa [hB.center] at this
  obtain ⟨κ, hκ, hκW⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds h0t)
    ((e.continuousAt_symm h0t).preimage_mem_nhds (h0 ▸ hW)))
  refine ⟨min (κ / 2) (min η 1), lt_min (half_pos hκ) (lt_min hη one_pos), fun r hr => ?_⟩
  obtain ⟨hr0, hr1⟩ := hr
  simp only [lt_min_iff] at hr1
  set c := h (a z₀) + r ^ 2
  have hc : |c - h (a z₀)| < η := by
    rw [add_sub_cancel_left, abs_of_nonneg (sq_nonneg r)]
    nlinarith [hr1.2.1, hr1.2.2]
  set O : Set (ℝ × ℝ) := Ioo (-(2 * r)) (2 * r) ×ˢ Ioo (-r) r
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hOW : ∀ p ∈ O, p ∈ e.target ∧ e.symm p ∈ W := fun p hp => hκW (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_lt, abs_lt]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    exact ⟨⟨by linarith [hr1.1], by linarith [hr1.1]⟩, by linarith [hr1.1], by linarith [hr1.1]⟩)
  have hOs : ∀ p ∈ O, (e.symm p, c) ∈ E.source := fun p hp => (hbox _ (hOW p hp).2 c hc).1
  let F : ↥O → {y : M // h y = c} := fun p =>
    ⟨E (e.symm p, c), hEh _ (hOs p p.2)⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ O := ⟨⟨by linarith, by linarith⟩, by linarith, hr0⟩
  let D : OpenPartialHomeomorph (ℝ × ℝ) {y : M // h y = c} :=
    { toFun := fun p => if hp : p ∈ O then F ⟨p, hp⟩ else F ⟨_, h00⟩
      invFun := fun y => e (E.symm y).1
      source := O
      target := Subtype.val ⁻¹' (E.target ∩ E.symm ⁻¹' (Prod.fst ⁻¹' (e.source ∩ e ⁻¹' O)))
      map_source' := fun p hp => by
        simp only [hp, dif_pos, F, mem_preimage, mem_inter_iff, E.map_source (hOs p hp),
          E.left_inv (hOs p hp), e.map_target (hOW p hp).1, e.right_inv (hOW p hp).1, and_self]
      map_target' := fun y hy => hy.2.2
      left_inv' := fun p hp => by
        simp only [hp, dif_pos, F, E.left_inv (hOs p hp), e.right_inv (hOW p hp).1]
      right_inv' := fun y ⟨hyE, hye, hyO⟩ => by
        have hp : e (E.symm y).1 ∈ O := hyO
        have h2 : (E.symm y).2 = c := by
          rw [← hEh _ (E.map_target hyE), E.right_inv hyE]
          exact y.2
        refine Subtype.ext ?_
        simp only [hp, dif_pos, F, e.left_inv hye]
        exact (congrArg E (show ((E.symm (y : M)).1, c) = E.symm (y : M) from
          Prod.ext rfl h2.symm)).trans (E.right_inv hyE)
      open_source := hO
      open_target := (E.continuousOn_symm.isOpen_inter_preimage E.open_target
        ((e.continuousOn.isOpen_inter_preimage e.open_source hO).preimage continuous_fst)).preimage
          continuous_subtype_val
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.congr (f := F) ?_ fun p => by simp [p.2]
        have hc' : Continuous fun p : ↥O => (e.symm (p : ℝ × ℝ), c) :=
          (e.continuousOn_symm.comp_continuous continuous_subtype_val
            fun p => (hOW p p.2).1).prodMk continuous_const
        exact (E.continuousOn.comp_continuous hc' fun p => hOs p p.2).subtype_mk _
      continuousOn_invFun := e.continuousOn.comp (continuous_fst.comp_continuousOn
        (E.continuousOn_symm.comp continuous_subtype_val.continuousOn fun y hy => hy.1))
        fun y hy => hy.2.1 }
  refine ⟨D, rfl, fun p hp => ?_⟩
  have hD : (D p : M) = E (e.symm p, c) := congrArg Subtype.val
    (dif_pos (show p ∈ O from hp) : D p = F ⟨p, hp⟩)
  have hg : h (a (e.symm p)) = h (a z₀) + p.1 ^ 2 - p.2 ^ 2 := by
    have h1 := hB.height _ (e.map_target (hOW p hp).1)
    rw [e.right_inv (hOW p hp).1] at h1
    simp only [comp_apply] at h1
    linarith
  obtain ⟨-, hlt, hgt⟩ := hbox _ (hOW p hp).2 c hc
  rw [hD]
  exact ⟨(hOW p hp).1, fun he => hEa _ (hOs p hp) (show c = _ by rw [hg]; simp only [c]; linarith),
    fun he => hlt (by rw [hg]; simp only [c]; linarith),
    fun he => hgt (by rw [hg]; simp only [c]; linarith)⟩

/-- **The chord at a saddle**, at all levels just above it: in the Morse box the segment across,
from one branch of the level to the other, is homotopic off the knot to a path in the level which
is in the side `V` off its ends, and a rectangle of Morse coordinates of the level is on `V`
between the branches and on the other side `V'` beyond them. -/
theorem exists_saddleChord (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a)
    {z₀ : ℝ × ℝ} {t₀ t₁ d : ℝ} {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (hB : IsMorseBox (h ∘ a) t₀ t₁ z₀ e 1 (-1) d)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z₀) ≠ 0) (hU : IsOpen U) (hU' : IsOpen U')
    (hUU : Disjoint U U') (hcompl : U ∪ U' = (a '' strip)ᶜ) (hcl : a z₀ ∈ closure U)
    (hcl' : a z₀ ∈ closure U') :
    ∃ η > 0, ∃ V V', ((V = U ∧ V' = U') ∨ (V = U' ∧ V' = U)) ∧ ∀ r ∈ Ioo (0 : ℝ) η,
      (∃ H : C(I × I, M),
      (∀ q, H q ∉ range γ) ∧ (∀ s, h (H (0, s)) = h (a z₀) + r ^ 2) ∧
      (∀ s : I, 0 < s → s < 1 → H (0, s) ∈ V) ∧
      (∀ s : I, H (1, s) = a (e.symm (r * (2 * s - 1), 0))) ∧
      (∀ u, H (u, 0) = a (e.symm (-r, 0)) ∧ H (u, 1) = a (e.symm (r, 0))) ∧
      (∀ s : I, |(e.symm (r * (2 * s - 1), 0)).1| < 1) ∧
      (∀ q, h (H q) ∈ Icc (h (a z₀)) (h (a z₀) + r ^ 2)) ∧
      ∀ u s : I, H (u, s) ∈ V ∨ H (u, s) = a (e.symm (r * (2 * s - 1), 0))) ∧
      ∃ D : OpenPartialHomeomorph (ℝ × ℝ) {y : M // h y = h (a z₀) + r ^ 2},
        D.source = Ioo (-(2 * r)) (2 * r) ×ˢ Ioo (-r) r ∧ ∀ p ∈ D.source,
          p ∈ e.target ∧ (p.1 ^ 2 = r ^ 2 + p.2 ^ 2 → (D p : M) = a (e.symm p)) ∧
          (p.1 ^ 2 < r ^ 2 + p.2 ^ 2 → (D p : M) ∈ V) ∧
          (r ^ 2 + p.2 ^ 2 < p.1 ^ 2 → (D p : M) ∈ V') := by
  obtain ⟨E, hEh, hEa, W, hW, η, hη, V, V', hV, hbox, hchord⟩ := exists_sideChord hh B
    (hB.inside z₀ hB.center_mem) hreg hU hU' hUU hcompl hcl hcl'
  obtain ⟨η', hη', hrect⟩ := exists_saddleRect hEh hEa hB hW hη hbox
  have hsq : ∀ x : ℝ, |x| ≤ 2 * d → ((x, (0 : ℝ)) : ℝ × ℝ) ∈ e.target := fun x hx => hB.disc _ (by
    have hd := hB.pos
    have := abs_le.1 hx
    simp only [sqRadius]
    nlinarith)
  have h0 : e.symm (0, 0) = z₀ := by
    have := e.left_inv hB.center_mem
    rwa [hB.center] at this
  have hc : ContinuousAt (fun x : ℝ => e.symm (x, 0)) 0 :=
    (e.continuousAt_symm (hsq 0 (by simpa using hB.pos.le))).comp
      (f := fun x : ℝ => ((x, (0 : ℝ)) : ℝ × ℝ)) (by fun_prop)
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (h0 ▸ hW))
  refine ⟨min η' (min (min (2 * d) ρ) (min η 1)), lt_min hη' (lt_min
    (lt_min (mul_pos two_pos hB.pos) hρ) (lt_min hη one_pos)), V, V', hV, fun r hr =>
    ⟨?_, hrect r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩⟩⟩
  obtain ⟨hr0, hr1⟩ := hr
  simp only [lt_min_iff] at hr1
  obtain ⟨-, ⟨hrd, hrρ⟩, hrη, hr1⟩ := hr1
  have habs : ∀ s : I, |r * (2 * (s : ℝ) - 1)| ≤ r := fun s => by
    rw [abs_mul, abs_of_pos hr0]
    exact mul_le_of_le_one_right hr0.le (abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
  have hmem : ∀ s : I, ((r * (2 * (s : ℝ) - 1), (0 : ℝ)) : ℝ × ℝ) ∈ e.target := fun s =>
    hsq _ ((habs s).trans hrd.le)
  let z : Path (e.symm (-r, 0)) (e.symm (r, 0)) :=
    { toFun := fun s => e.symm (r * (2 * (s : ℝ) - 1), 0)
      continuous_toFun := e.continuousOn_symm.comp_continuous (by fun_prop) hmem
      source' := by simp
      target' := by norm_num }
  have hval : ∀ s : I, h (a (z s)) = h (a z₀) + (r * (2 * (s : ℝ) - 1)) ^ 2 := fun s => by
    have h1 := hB.height _ (e.map_target (hmem s))
    rw [e.right_inv (hmem s)] at h1
    simpa [z] using h1
  obtain ⟨H, hγ, hlev, hside, hone, hends, hheight, hor⟩ := hchord (h (a z₀) + r ^ 2) z
    (by
      rw [add_sub_cancel_left, abs_of_nonneg (sq_nonneg r)]
      nlinarith)
    (fun s => hρW (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact (habs s).trans_lt hrρ))
    (fun s => by
      rw [hval]
      nlinarith [sq_abs (r * (2 * (s : ℝ) - 1)), habs s, abs_nonneg (r * (2 * (s : ℝ) - 1))])
    (by
      have := hval 0
      rw [z.source] at this
      simpa using this)
    (by
      have := hval 1
      rw [z.target] at this
      norm_num at this
      exact this)
  refine ⟨H, hγ, hlev, fun s hs0 hs1 => hside s ?_, hone, hends,
    fun s => hB.inside _ (e.map_target (hmem s)), fun q => ⟨?_, (hheight q.1 q.2).2⟩, hor⟩
  swap
  · have h2 := (hheight q.1 q.2).1
    rw [hval] at h2
    nlinarith [sq_nonneg (r * (2 * (q.2 : ℝ) - 1))]
  rw [hval]
  have h1 : (0 : ℝ) < s := hs0
  have h2 : (s : ℝ) < 1 := hs1
  nlinarith [mul_pos h1 (sub_pos.2 h2), mul_pos hr0 hr0]

end Manifold3.SeifertIsotopy

end
