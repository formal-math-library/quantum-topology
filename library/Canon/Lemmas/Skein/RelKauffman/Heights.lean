/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.CoreMove
import Canon.Lemmas.Skein.RelKauffman.PlateauCutoff
import Canon.Lemmas.Diagram.PlaneUnique

/-!
# Moving the heights of the cores of a gated family

The cores of a gated family of bands whose projection is a plane diagram can be moved
vertically to any prescribed heights which are in the order of the crossings of the diagram,
without changing the isotopy class of the cut nor the projection.

The cores move straight up or down; they stay embedded because at every crossing of the
projection the heights stay in the same order.  The bands follow by
`Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_cores`, with the horizontal part of
the velocity of the cores as the field of vectors: the core of a band over a plane diagram runs
nowhere vertically.

## Main results

* `Skein.RelKauffmanCylinder.coreVel_sq_add_sq_ne_zero`: the core of a band over a plane
  diagram runs nowhere vertically.
* `Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_heights`: the heights of the cores of
  a gated family can be prescribed.
-/

open scoped Manifold ContDiff Topology

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-! ### The cores of a gated family over a plane diagram -/

/-- A convex combination of two strict inequalities, with the same weights. -/
theorem convex_combination_lt {a a' b b' u : ℝ} (h : a < a') (h' : b < b') (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : (1 - u) * a + u * b < (1 - u) * a' + u * b' := by
  rcases le_or_gt u (1 / 2) with hl | hl
  · nlinarith [mul_pos (sub_pos.2 h) (by linarith : (0 : ℝ) < 1 - u),
      mul_nonneg hu0 (sub_nonneg.2 h'.le)]
  · nlinarith [mul_pos (sub_pos.2 h') (by linarith : (0 : ℝ) < u),
      mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 h.le)]

/-- The core of a band whose projection is a plane diagram runs nowhere vertically. -/
theorem coreVel_sq_add_sq_ne_zero {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) Ψ) {D : PlaneDiagram k}
    (hD : D.IsProjectionOf (coreLink Ψ hb)) (i : Fin k) (s : ℝ) :
    coreVel (Ψ i) s 0 ^ 2 + coreVel (Ψ i) s 1 ^ 2 ≠ 0 := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hΨd : Differentiable ℝ (Ψ i) :=
    (contMDiff_iff_contDiff.1 (hb.1 i)).differentiable (by simp)
  have hder : HasDerivAt (fun t : ℝ => Ψ i (t / (2 * Real.pi), 0))
      ((2 * Real.pi)⁻¹ • coreVel (Ψ i) s) (2 * Real.pi * s) := by
    have h1 : HasDerivAt (fun t : ℝ => t / (2 * Real.pi)) (2 * Real.pi)⁻¹ (2 * Real.pi * s) := by
      simpa using (hasDerivAt_id (2 * Real.pi * s)).div_const (2 * Real.pi)
    have h2 := hasDerivAt_coreVel hΨd (2 * Real.pi * s / (2 * Real.pi))
    have h3 := h2.scomp (2 * Real.pi * s) h1
    rw [mul_div_cancel_left₀ s hπ.ne'] at h3
    exact h3
  obtain ⟨e0, e1⟩ := hD.deriv_apply i (2 * Real.pi * s)
  have hL : deriv (coreLink Ψ hb i) (2 * Real.pi * s) = (2 * Real.pi)⁻¹ • coreVel (Ψ i) s :=
    hder.deriv
  rw [hL] at e0 e1
  intro h0
  have ha : coreVel (Ψ i) s 0 = 0 := by
    have : coreVel (Ψ i) s 0 ^ 2 = 0 := by
      nlinarith [sq_nonneg (coreVel (Ψ i) s 0), sq_nonneg (coreVel (Ψ i) s 1)]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have hb' : coreVel (Ψ i) s 1 = 0 := by
    have : coreVel (Ψ i) s 1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (coreVel (Ψ i) s 0), sq_nonneg (coreVel (Ψ i) s 1)]
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  refine D.deriv_ne_zero i (2 * Real.pi * s) ?_
  ext j
  fin_cases j
  · simpa [ha] using e0.symm
  · simpa [hb'] using e1.symm

/-- The core of a gated family over its windows and collar pieces runs at mid-height. -/
theorem IsGated.core_apply_two (hσ : IsOuterStrips θ w σ) {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3}
    {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ} (hg : IsGated σ Ψ iW tW cW eW) (l : Fin n)
    {x : ℝ} (hx : -(1 / 16) ≤ x) (hx' : x ≤ 17 / 16) :
    Ψ (iW l) (tW l + cW l * x, 0) 2 = 1 / 2 := by
  have key : Ψ (iW l) (tW l + cW l * x, 0) = σ l (x, 0) := by
    rcases le_or_gt x 0 with h2 | h2
    · obtain ⟨π, -, -, hπ⟩ := hg.collar l x (Or.inl ⟨hx, h2⟩)
      have := hπ 0 (by simp)
      rwa [mul_zero, mul_zero] at this
    rcases le_or_gt x 1 with h3 | h3
    · have := hg.window l x 0 h2.le h3 (by simp)
      rwa [mul_zero] at this
    · obtain ⟨π, -, -, hπ⟩ := hg.collar l x (Or.inr ⟨h3.le, hx'⟩)
      have := hπ 0 (by simp)
      rwa [mul_zero, mul_zero] at this
  rw [key, hσ.planar]

/-- The horizontal part of a vector, paired with a vertical translate of the vector. -/
theorem inner_sub_smul_upVec_add_smul_upVec (T : E3) (b : ℝ) :
    inner ℝ (T - T 2 • upVec) (T + b • upVec) = T 0 ^ 2 + T 1 ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    upVec_apply_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    upVec_apply_of_ne (show (1 : Fin 3) ≠ 2 by decide), upVec_apply_two]
  simp

/-! ### Prescribing the heights -/

/-- **The heights of the cores of a gated family can be prescribed.**  Let `Ψ` be a
gated family whose cores project onto the plane diagram `D`, and let `H` be smooth height
functions of the parameters of the bands, of period `1`, equal to `1/2` over the windows and the
collar pieces, within the heights of the arena outside the windows, and in the order of the
crossings of `D`: at every crossing the upper branch has the larger `H`.  Then there is a gated
family `Ψ₁` with the same window data, the same isotopy class of the cut and the same
projection `D` of the cores, whose cores run over the cores of `Ψ` at the heights `H`, and
whose bands lie within any given distance `ε` of their cores outside the windows and the collar
pieces.

The cores move straight from their heights `z` to the heights `H`: they keep their projection
and stay embedded, because at every crossing the heights, convex combinations of `z` and `H`,
stay in the same order.  The bands follow by
`Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_cores`, with the horizontal part of
the velocity of the cores as the field of vectors. -/
theorem IsGated.exists_cutClass_eq_of_heights (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {D : PlaneDiagram k}
    (hD : D.IsProjectionOf (coreLink Ψ hg.band)) {H : Fin k → ℝ → ℝ}
    (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hHper : ∀ i s, H i (s + 1) = H i s)
    (hHwin : ∀ l x, -(1 / 16) ≤ x → x ≤ 17 / 16 → H (iW l) (tW l + cW l * x) = 1 / 2)
    (hHarena : ∀ i s, ¬ InWindow iW tW cW 0 1 i s → |H i s - 1 / 2| < 3 / 8)
    (hHover : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      (D.IsOver i s ↔ H j (t / (2 * Real.pi)) < H i (s / (2 * Real.pi))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ψ₁ : Fin k → ℝ × ℝ → E3) (hg₁ : IsGated σ Ψ₁ iW tW cW eW),
      hg.cutClass hσ = hg₁.cutClass hσ ∧ D.IsProjectionOf (coreLink Ψ₁ hg₁.band) ∧
      (∀ i s, vertProj (Ψ₁ i (s, 0)) = vertProj (Ψ i (s, 0))) ∧
      (∀ i s, Ψ₁ i (s, 0) 2 = H i s) ∧
      ∀ i s t, ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) i s → |t| ≤ 1 →
        ‖Ψ₁ i (s, t) - Ψ₁ i (s, 0)‖ ≤ ε := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hband := hg.band
  have hΨsm : ∀ i, ContDiff ℝ ∞ (Ψ i) := fun i => contMDiff_iff_contDiff.1 (hband.1 i)
  have hΨd : ∀ i, Differentiable ℝ (Ψ i) := fun i => (hΨsm i).differentiable (by simp)
  have hΨper : ∀ i s τ, Ψ i (s + 1, τ) = Ψ i (s, τ) := hband.2.1
  have hT : ∀ i s, coreVel (Ψ i) s 0 ^ 2 + coreVel (Ψ i) s 1 ^ 2 ≠ 0 :=
    coreVel_sq_add_sq_ne_zero hband hD
  have hproj : ∀ i t, D i t = vertProj (Ψ i (t / (2 * Real.pi), 0)) := hD.1
  have hprojs : ∀ i s, vertProj (Ψ i (s, 0)) = D i (2 * Real.pi * s) := by
    intro i s
    rw [hproj, mul_div_cancel_left₀ s hπ.ne']
  -- the shifts
  obtain ⟨δ, hδdef⟩ : ∃ δ : Fin k → ℝ → ℝ, ∀ i s, δ i s = H i s - Ψ i (s, 0) 2 :=
    ⟨fun i s => H i s - Ψ i (s, 0) 2, fun _ _ => rfl⟩
  have hδ : ∀ i, ContDiff ℝ ∞ (δ i) := by
    intro i
    have e : δ i = fun s => H i s - Ψ i (s, 0) 2 := funext (hδdef i)
    rw [e]
    have h1 : ContDiff ℝ ∞ fun s : ℝ => Ψ i (s, 0) :=
      (hΨsm i).comp (contDiff_id.prodMk contDiff_const)
    have h2 : ContDiff ℝ ∞ fun s : ℝ => Ψ i (s, 0) 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp h1
    exact (hH i).sub h2
  have hδper : ∀ i s, δ i (s + 1) = δ i s := fun i s => by
    rw [hδdef, hδdef, hHper, hΨper]
  have hδwin : ∀ l x, -(1 / 16) ≤ x → x ≤ 17 / 16 → δ (iW l) (tW l + cW l * x) = 0 := by
    intro l x hx hx'
    rw [hδdef, hHwin l x hx hx', hg.core_apply_two hσ l hx hx', sub_self]
  -- the family of cores
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ → Fin k → ℝ → E3,
      ∀ u i s, c u i s = Ψ i (s, 0) + (u * δ i s) • upVec :=
    ⟨fun u i s => Ψ i (s, 0) + (u * δ i s) • upVec, fun _ _ _ => rfl⟩
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2 := by
    intro i
    have e : (fun q : ℝ × ℝ => c q.1 i q.2) =
        fun q : ℝ × ℝ => Ψ i (q.2, 0) + (q.1 * δ i q.2) • upVec := funext fun q => hcdef _ _ _
    rw [e]
    exact ((hΨsm i).comp (contDiff_snd.prodMk contDiff_const)).add
      ((contDiff_fst.mul ((hδ i).comp contDiff_snd)).smul contDiff_const)
  have hcper : ∀ u i s, c u i (s + 1) = c u i s := fun u i s => by
    rw [hcdef, hcdef, hδper, hΨper]
  have hc0 : ∀ i s, c 0 i s = Ψ i (s, 0) := fun i s => by
    rw [hcdef, zero_mul, zero_smul, add_zero]
  have hcwin : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x, -(1 / 16) ≤ x → x ≤ 17 / 16 →
      c u (iW l) (tW l + cW l * x) = Ψ (iW l) (tW l + cW l * x, 0) := by
    intro u _ l x hx hx'
    rw [hcdef, hδwin l x hx hx', mul_zero, zero_smul, add_zero]
  have hvert : ∀ u i s, vertProj (c u i s) = D i (2 * Real.pi * s) := fun u i s => by
    rw [hcdef, vertProj_add_smul_upVec, hprojs]
  have hc0' : ∀ u i s, c u i s 0 = Ψ i (s, 0) 0 := fun u i s => by
    rw [hcdef, add_smul_upVec_apply_of_ne _ _ (by decide)]
  have hc1' : ∀ u i s, c u i s 1 = Ψ i (s, 0) 1 := fun u i s => by
    rw [hcdef, add_smul_upVec_apply_of_ne _ _ (by decide)]
  have hheight : ∀ u i s, c u i s 2 = (1 - u) * Ψ i (s, 0) 2 + u * H i s := fun u i s => by
    rw [hcdef, add_smul_upVec_apply_two, hδdef]
    ring
  have horder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j t t', D i t = D j t' → ¬ SameParam i j t t' →
      (D.IsOver i t ↔ c u j (t' / (2 * Real.pi)) 2 < c u i (t / (2 * Real.pi)) 2) := by
    intro u hu i j t t' hst hnp
    rw [hheight, hheight]
    have hnp' : ¬ SameParam j i t' t := fun h => hnp h.symm
    constructor
    · intro ho
      exact convex_combination_lt ((hD.2 i j t t' hst hnp).1 ho)
        ((hHover i j t t' hst hnp).1 ho) hu.1 hu.2
    · intro hlt
      by_contra hno
      have ho' : D.IsOver j t' := by
        by_contra h
        exact hno ((D.isOver_xor hst hnp).2 h)
      have := convex_combination_lt ((hD.2 j i t' t hst.symm hnp').1 ho')
        ((hHover j i t' t hst.symm hnp').1 ho') hu.1 hu.2
      exact lt_irrefl _ (hlt.trans this)
  have hcinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s s', c u i s = c u j s' →
      i = j ∧ ∃ m : ℤ, s' = s + m := by
    intro u hu i j s s' heq
    have hv : D i (2 * Real.pi * s) = D j (2 * Real.pi * s') := by
      rw [← hvert u i s, ← hvert u j s', heq]
    by_cases hsp : SameParam i j (2 * Real.pi * s) (2 * Real.pi * s')
    · obtain ⟨hij, m, hm⟩ := hsp
      refine ⟨hij, -m, ?_⟩
      have h2 : 2 * Real.pi * (s - s') = 2 * Real.pi * m := by linarith
      have h3 : s - s' = m := mul_left_cancel₀ hπ.ne' h2
      push_cast
      linarith
    · exfalso
      have o1 := horder u hu i j _ _ hv hsp
      have o2 := horder u hu j i _ _ hv.symm (fun h => hsp h.symm)
      rw [mul_div_cancel_left₀ _ hπ.ne', mul_div_cancel_left₀ _ hπ.ne'] at o1 o2
      rw [heq] at o1 o2
      have n1 : ¬ D.IsOver i (2 * Real.pi * s) := fun h => lt_irrefl _ (o1.1 h)
      have n2 : ¬ D.IsOver j (2 * Real.pi * s') := fun h => lt_irrefl _ (o2.1 h)
      exact n1 ((D.isOver_xor hv hsp).2 n2)
  have hctr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l x,
      (-(1 / 8) ≤ x ∧ x ≤ -(1 / 16)) ∨ (17 / 16 ≤ x ∧ x ≤ 9 / 8) →
      vertProj (c u (iW l) (tW l + cW l * x)) = vertProj (σ l (x, 0)) := by
    intro u _ l x hx
    rw [hcdef, vertProj_add_smul_upVec]
    exact hg.transit l x hx
  have hcarena : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW 0 1 i s →
      c u i s ∈ arena := by
    intro u hu i s hw
    have hin := hg.inner i s 0 (by simp) hw
    refine ⟨?_, ?_⟩
    · rw [hc0', hc1']
      exact hin.1
    · rw [hheight]
      have e : (1 - u) * Ψ i (s, 0) 2 + u * H i s =
          Ψ i (s, 0) 2 + u * (H i s - Ψ i (s, 0) 2) := by ring
      rw [e]
      exact abs_sub_lt_of_convex hin.2 (hHarena i s hw) hu.1 hu.2
  have hcdisc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i s →
      c u i s 0 ^ 2 + c u i s 1 ^ 2 < (5 / 8) ^ 2 := by
    intro u _ i s hw
    rw [hc0', hc1']
    exact hg.core i s hw
  -- the field of vectors: the horizontal part of the velocity of the cores
  obtain ⟨N, hNdef⟩ : ∃ N : Fin k → ℝ → E3,
      ∀ i s, N i s = coreVel (Ψ i) s - coreVel (Ψ i) s 2 • upVec :=
    ⟨fun i s => coreVel (Ψ i) s - coreVel (Ψ i) s 2 • upVec, fun _ _ => rfl⟩
  have hN : ∀ i, ContDiff ℝ ∞ (N i) := by
    intro i
    have e : N i = fun s => coreVel (Ψ i) s - coreVel (Ψ i) s 2 • upVec := funext (hNdef i)
    rw [e]
    have h1 := contDiff_coreVel (hΨsm i)
    have h2 : ContDiff ℝ ∞ fun s : ℝ => coreVel (Ψ i) s 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp h1
    exact h1.sub (h2.smul contDiff_const)
  have hNper : ∀ i s, N i (s + 1) = N i s := fun i s => by
    have e := (coreVel_add_intCast (hΨper i) s 1).symm
    rw [Int.cast_one] at e
    rw [hNdef, hNdef, e]
  have hNc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, Inner.inner ℝ (N i s) (deriv (c u i) s) ≠ 0 := by
    intro u _ i s
    have hder : HasDerivAt (c u i) (coreVel (Ψ i) s + (u * deriv (δ i) s) • upVec) s := by
      have e : c u i = fun σ => Ψ i (σ, 0) + (u * δ i σ) • upVec := funext (hcdef u i)
      rw [e]
      exact (hasDerivAt_coreVel (hΨd i) s).add
        (((((hδ i).differentiable (by simp)) s).hasDerivAt.const_mul u).smul_const upVec)
    rw [hder.deriv, hNdef]
    exact (inner_sub_smul_upVec_add_smul_upVec _ _).trans_ne (hT i s)
  obtain ⟨Ψ₁, hg₁, hclass, hcore, hthin⟩ := hg.exists_cutClass_eq_of_cores hθ hσ hc hcper hc0
    hcwin hcinj hctr hcarena hcdisc hN hNper hNc hε
  refine ⟨Ψ₁, hg₁, hclass, ⟨?_, ?_⟩, ?_, ?_, hthin⟩
  · intro i t
    show D i t = vertProj (Ψ₁ i (t / (2 * Real.pi), 0))
    rw [hcore, hvert, mul_div_cancel₀ t hπ.ne']
  · intro i j s t hst hnp
    show D.IsOver i s ↔ Ψ₁ j (t / (2 * Real.pi), 0) 2 < Ψ₁ i (s / (2 * Real.pi), 0) 2
    rw [hcore, hcore]
    exact horder 1 ⟨zero_le_one, le_rfl⟩ i j s t hst hnp
  · intro i s
    rw [hcore, hcdef, vertProj_add_smul_upVec]
  · intro i s
    rw [hcore, hheight]
    ring

end RelKauffmanCylinder

end Skein
