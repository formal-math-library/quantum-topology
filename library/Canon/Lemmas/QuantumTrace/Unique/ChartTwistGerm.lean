/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBandShadow
import Canon.Lemmas.QuantumTrace.Unique.DiagramParam
import Canon.Lemmas.QuantumTrace.Unique.WindowAngle
import Canon.Lemmas.Skein.Wall.TwistGerms

/-!
# The twist of a window chart implanted into angle bands

Let the angles of twist data over a diagram vanish along a window of the curve `k₀`, and let a
wall chart `ψ` of the thickened surface be, over the window, the chart of the window with true
heights.  Along the window the angle bands are then the vertical band `ψ (u, 0, height + t)` of
the chart, and the band of the chart which makes one full turn about its core,
`ψ (u, ε t sin (twistRamp u), height + t cos (twistRamp u))`, can be implanted in its place: the
result is a germ of a tangle with the same cores, equal to the angle bands off the inner window.

## Main results

* `Skein.sumElim_angleBands`, `Skein.core_angleBands`: the band of a component of the angle
  bands over a diagram, and its core.
* `Skein.IsTwistData.exists_chartTwist_germ`: the germ with the twist of the chart along the
  window.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}
  {lam : Surface.IdealTriangulation S F E}
  {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
  {ηc φc : Fin n → ℝ → ℝ} {ηa φa : Fin m → ℝ → ℝ}

/-- The band of the component `k` of the angle bands over a diagram. -/
theorem sumElim_angleBands (lam : Surface.IdealTriangulation S F E) (g : Fin n → F)
    (y : Fin n → ℝ → Fin 3 → ℝ) (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ)
    (ηc φc : Fin n → ℝ → ℝ) (ηa φa : Fin m → ℝ → ℝ) (k : Fin n ⊕ Fin m) :
    Sum.elim (loopAngleBands lam g y ηc φc) (arcAngleBands lam f x ηa φa) k =
      angleBand lam (diagramFace g f k) (diagramCurve y x k) (diagramHeight ηc ηa k)
        (Sum.elim φc φa k) := by
  cases k <;> rfl

/-- The cores of the angle bands over a diagram are the curves of the diagram at their
heights. -/
theorem core_angleBands (lam : Surface.IdealTriangulation S F E) (g : Fin n → F)
    (y : Fin n → ℝ → Fin 3 → ℝ) (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ)
    (ηc φc : Fin n → ℝ → ℝ) (ηa φa : Fin m → ℝ → ℝ) (k : Fin n ⊕ Fin m) (s : ℝ) :
    KRel.core (loopAngleBands lam g y ηc φc) (arcAngleBands lam f x ηa φa) k s =
      (lam.arcCurve (diagramFace g f k) (diagramCurve y x k) s, diagramHeight ηc ηa k s) := by
  have h : KRel.core (loopAngleBands lam g y ηc φc) (arcAngleBands lam f x ηa φa) k s =
      Sum.elim (loopAngleBands lam g y ηc φc) (arcAngleBands lam f x ηa φa) k (s, 0) := by
    cases k <;> rfl
  rw [h, sumElim_angleBands, angleBand_core]

/-- Where the angle vanishes the angle band is the vertical band over the curve. -/
private theorem angleBand_of_eq_zero (lam : Surface.IdealTriangulation S F E) (f : F)
    (y : ℝ → Fin 3 → ℝ) (η : ℝ → ℝ) {φ : ℝ → ℝ} {τ : ℝ} (h0 : φ τ = 0) (s : ℝ) :
    angleBand lam f y η φ (τ, s) = (lam.arcCurve f y τ, η τ + s) := by
  have h : angleShadow y φ (τ, s) = y τ :=
    angleShadow_of_sin_eq_zero (p := (τ, s)) (by rw [h0, Real.sin_zero])
  rw [angleBand, h]
  simp only [h0, Real.cos_zero, mul_one]
  exact congrArg (fun z => (z, η τ + s)) (lam.arcCurve_congr rfl rfl)

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **The twist of a window chart is implanted into angle bands.**  Let the angles of twist
data over a diagram vanish along the window of a window chart `κ` of the curve `k₀`, and let
`ψ` be a wall chart which over the rectangle `[-3, 3] × [-2, 2]` is the chart `κ` with true
heights.  Then there is a germ of a tangle which is the angle bands off the inner window, has
the cores of the angle bands, and along the window is, near its core, the band of the chart
which makes one full turn about its core in the direction `ε`. -/
theorem IsTwistData.exists_chartTwist_germ
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    {φc₂ : Fin n → ℝ → ℝ} {φa₂ : Fin m → ℝ → ℝ} {kc' : Fin n → ℤ} {ka' : Fin m → ℤ}
    (hT₂ : IsTwistData lam g y f x ηc ηa φc₂ φa₂ kc' ka')
    {κ : ℝ × ℝ → Fin 3 → ℝ} {k₀ : Fin n ⊕ Fin m} {s₀ ℓ : ℝ}
    (hκ : IsWindowChart y x κ k₀ s₀ ℓ)
    {W : Set S} {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : KRel.IsWallChart o W e ψ)
    (hψκ : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ v ∈ Icc (-2 : ℝ) 2, ∀ z : ℝ,
      ψ !₂[u, v, z] = (lam.arcCurve (diagramFace g f k₀) (fun _ => κ (u, v)) 0, z))
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hw₂ : ∀ u ∈ Icc (-3 : ℝ) 3, Sum.elim φc₂ φa₂ k₀ (s₀ + ℓ * u) = 0) :
    ∃ (c₁ : Fin n → ℝ × ℝ → S × ℝ) (a₁ : Fin m → ℝ × ℝ → S × ℝ) (τ₁ : ℝ), 0 < τ₁ ∧
      KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S) c₁ a₁ ∧
      KRel.EqOffArc c₁ (loopAngleBands lam g y ηc φc₂) a₁ (arcAngleBands lam f x ηa φa₂) k₀
        (s₀ - 2 * ℓ) (s₀ + 2 * ℓ) ∧
      (∀ u ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ τ₁ → Sum.elim c₁ a₁ k₀ (s₀ + ℓ * u, t) =
        ψ !₂[u, ε * t * Real.sin (twistRamp u),
          diagramHeight ηc ηa k₀ (s₀ + ℓ * u) + t * Real.cos (twistRamp u)]) ∧
      (∀ k, ∀ s ∈ KRel.coreDom (n := n) (m := m) k, KRel.core c₁ a₁ k s =
        (lam.arcCurve (diagramFace g f k) (diagramCurve y x k) s, diagramHeight ηc ηa k s)) := by
  have hd := hT₂.isTangleDiagram
  have hg := hT₂.isTangleGerm
  have hℓ := hκ.pos_scale
  obtain ⟨hw0, hw1⟩ := hκ.window
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  -- the heights along the curve of the window
  have hHsm : ContDiff ℝ ∞ (diagramHeight ηc ηa k₀) := by
    rcases k₀ with i | j
    · exact hT₂.contDiff_loopHeight i
    · exact hT₂.contDiff_arcHeight j
  have hHu : ContDiff ℝ ∞ fun u : ℝ => diagramHeight ηc ηa k₀ (s₀ + ℓ * u) :=
    hHsm.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  -- the vertical band of the chart and the band with a full turn
  set K : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u => !₂[u, 0, diagramHeight ηc ηa k₀ (s₀ + ℓ * u)] with hK
  set M₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun p => !₂[p.1, 0, diagramHeight ηc ηa k₀ (s₀ + ℓ * p.1) + p.2] with hM₀def
  set M : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun _ p => K p.1 + p.2 • KRel.angleField ε (twistRamp p.1) with hMdef
  have hKsm : ContDiff ℝ ∞ K := KRel.contDiff_vec3 contDiff_id contDiff_const hHu
  have hFsm : ContDiff ℝ ∞ fun u : ℝ => KRel.angleField ε (twistRamp u) :=
    ContDiff.angleField contDiff_const contDiff_twistRamp
  have hM₀ : ContDiff ℝ ∞ M₀ :=
    KRel.contDiff_vec3 contDiff_fst contDiff_const ((hHu.comp contDiff_fst).add contDiff_snd)
  have hM : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => M q.1 q.2 :=
    (hKsm.comp (contDiff_fst.comp contDiff_snd)).add
      ((contDiff_snd.comp contDiff_snd).smul (hFsm.comp (contDiff_fst.comp contDiff_snd)))
  have hMeq : ∀ (u : ℝ) (p : ℝ × ℝ), M u p = !₂[p.1, ε * p.2 * Real.sin (twistRamp p.1),
      diagramHeight ηc ηa k₀ (s₀ + ℓ * p.1) + p.2 * Real.cos (twistRamp p.1)] := by
    intro u p
    ext i
    fin_cases i <;> simp [hMdef, hK, KRel.angleField]
    ring
  -- the window lies inside the parameters of the component
  have hwin : Icc (s₀ + ℓ * (-3)) (s₀ + ℓ * 3) ⊆
      interior (KRel.coreDom (n := n) (m := m) k₀) := by
    rcases k₀ with i | j
    · rw [KRel.coreDom_inl, interior_univ]
      exact subset_univ _
    · rw [KRel.coreDom_inr, interior_Icc]
      intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- along the window the angle bands are the vertical band of the chart
  have hstd : ∀ u ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 →
      Sum.elim (loopAngleBands lam g y ηc φc₂) (arcAngleBands lam f x ηa φa₂) k₀
        (s₀ + ℓ * u, t) = ψ (M₀ (u, t)) := by
    intro u hu t _
    rw [sumElim_angleBands, angleBand_of_eq_zero _ _ _ _ (hw₂ u hu) t]
    show _ = ψ !₂[u, 0, diagramHeight ηc ηa k₀ (s₀ + ℓ * u) + t]
    rw [hψκ u hu 0 (by norm_num)]
    exact congrArg (fun z => (z, diagramHeight ηc ηa k₀ (s₀ + ℓ * u) + t))
      (lam.arcCurve_congr rfl (hκ.axis u ⟨by linarith [hu.1], by linarith [hu.2]⟩).symm)
  -- no other point of the cores lies over the rectangle of the chart
  have hfree : ∀ k, ∀ s ∈ KRel.coreDom (n := n) (m := m) k,
      KRel.core (loopAngleBands lam g y ηc φc₂) (arcAngleBands lam f x ηa φa₂) k s ∈
        ψ '' {q : EuclideanSpace ℝ (Fin 3) | q 0 ∈ Icc (-3 : ℝ) 3 ∧ |q 1| ≤ 2} →
      ∃ u ∈ Icc (-3 : ℝ) 3, KRel.SameParam k k₀ s (s₀ + ℓ * u) := by
    rintro k s hs ⟨q, ⟨hq0, hq1⟩, hqe⟩
    have hqv : q = !₂[q 0, q 1, q 2] := by
      ext i
      fin_cases i <;> rfl
    have hq4 : q 0 ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hq0.1], by linarith [hq0.2]⟩
    have hq3 : q 1 ∈ Icc (-3 : ℝ) 3 :=
      ⟨by linarith [(abs_le.1 hq1).1], by linarith [(abs_le.1 hq1).2]⟩
    rw [hqv, hψκ (q 0) hq0 (q 1) (abs_le.1 hq1), core_angleBands] at hqe
    have hpt := (Prod.mk.inj hqe).1
    -- reduce the time to the interval of the curve
    obtain ⟨τ, hτ, hcurve, hsame⟩ : ∃ τ ∈ diagramDom n m k,
        diagramCurve y x k τ = diagramCurve y x k s ∧
          ∀ s', KRel.SameParam k k₀ τ s' → KRel.SameParam k k₀ s s' := by
      rcases k with i | j
      · refine ⟨Int.fract s, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩,
          (hd.isFaceLoop i).apply_fract s, ?_⟩
        rintro s' ⟨hk, h | ⟨-, z, hz⟩⟩
        · exact ⟨hk, Or.inr ⟨rfl, -⌊s⌋, by rw [← h, Int.fract]; push_cast; ring⟩⟩
        · exact ⟨hk, Or.inr ⟨rfl, z - ⌊s⌋, by rw [hz, Int.fract]; push_cast; ring⟩⟩
      · exact ⟨s, hs, rfl, fun s' h => h⟩
    have hmemκ : κ (q 0, q 1) ∈ Surface.idealTriangle := by
      have hp := hκ.pos (q 0) hq4 (q 1) hq3
      have hsum := hκ.sum_eq (q 0) hq4 (q 1) hq3
      refine Surface.mem_idealTriangle_iff.2 ⟨fun i => (hp i).le, hsum, fun i => ?_⟩
      have h0 := hp 0
      have h1 := hp 1
      have h2 := hp 2
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    have heq : diagramCurve y x k τ = κ (q 0, q 1) := by
      refine ((lam.arcCurve_eq_arcCurve_iff_of_injective hside (f := diagramFace g f k)
        (f' := diagramFace g f k₀) (x := diagramCurve y x k) (x' := fun _ => κ (q 0, q 1))
        (τ := τ) (τ' := 0) (hd.curve_mem k hτ) hmemκ).1 ?_).2
      rw [hpt]
      exact lam.arcCurve_congr rfl hcurve
    exact ⟨q 0, hq0, hsame _ (hκ.column k τ hτ (q 0) hq4 (q 1) hq3 heq).2⟩
  -- the band with a full turn is the vertical band off the inner window
  have hMstd : ∀ u x t : ℝ, x ∉ Ioo (-2 : ℝ) 2 → M u (x, t) = M₀ (x, t) := by
    intro u x t hx
    have hsc : Real.sin (twistRamp x) = 0 ∧ Real.cos (twistRamp x) = 1 := by
      by_cases h2 : x ≤ -2
      · rw [twistRamp_of_le h2]
        exact ⟨Real.sin_zero, Real.cos_zero⟩
      · have h3 : 2 ≤ x := by
          by_contra h3
          exact hx ⟨not_le.1 h2, not_le.1 h3⟩
        rw [twistRamp_of_ge h3]
        exact ⟨Real.sin_two_pi, Real.cos_two_pi⟩
    rw [hMeq u (x, t), hsc.1, hsc.2]
    simp [hM₀def]
  -- it is an immersion along its core, which is injective and stays over the rectangle
  have hMimm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-2 : ℝ) 2,
      Function.Injective (fderiv ℝ (M u) (x, 0)) := by
    intro u _ x _
    have hKd : HasDerivAt K
        !₂[1, 0, deriv (fun u : ℝ => diagramHeight ηc ηa k₀ (s₀ + ℓ * u)) x] x := by
      rw [Knot.hasDerivAt_euclidean_iff]
      intro i
      fin_cases i
      · exact hasDerivAt_id x
      · exact hasDerivAt_const x (0 : ℝ)
      · exact (hHu.differentiable (by simp) x).hasDerivAt
    refine KRel.injective_fderiv_add_smul hKd.differentiableAt
      (hFsm.differentiable (by simp) x) ?_
    rw [hKd.deriv]
    exact KRel.linearIndependent_pair_of_apply_zero (by simp) (by simp [KRel.angleField])
      (KRel.angleField_ne_zero hε0 _)
  have hMinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => M u (x, 0)) (Icc (-3 : ℝ) 3) := by
    intro u _ x _ x' _ hxx
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hxx
    simpa [hMeq] using h0
  have hMbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-3 : ℝ) 3,
      M u (x, 0) ∈ {q : EuclideanSpace ℝ (Fin 3) | q 0 ∈ Icc (-3 : ℝ) 3 ∧ |q 1| ≤ 2} := by
    intro u _ x hx
    rw [hMeq u (x, 0)]
    simpa using hx
  obtain ⟨C, A, hG, hoff, hform, -⟩ := KRel.exists_implant_germ_family hψ hg (s₀ := s₀)
    (x₁ := -3) (x₂ := 3) (y₁ := -2) (y₂ := 2) (τ := 1) hℓ (by linarith) one_pos
    ⟨by norm_num, by norm_num, by norm_num⟩ hwin hM₀ hstd hfree hM hMstd hMimm hMinj hMbox
  have hG0 := hG.isTangleGerm (u := 0) ⟨le_rfl, zero_le_one⟩
  have hoff0 : KRel.EqOffArc (C 0) (loopAngleBands lam g y ηc φc₂) (A 0)
      (arcAngleBands lam f x ηa φa₂) k₀ (s₀ - 2 * ℓ) (s₀ + 2 * ℓ) := by
    have h1 := hoff 0
    rwa [show s₀ + ℓ * (-2) = s₀ - 2 * ℓ by ring, show s₀ + ℓ * 2 = s₀ + 2 * ℓ by ring] at h1
  have hcore : ∀ (k : Fin n ⊕ Fin m) (s : ℝ),
      KRel.core (C 0) (A 0) k s = Sum.elim (C 0) (A 0) k (s, 0) := by
    intro k s
    cases k <;> rfl
  refine ⟨C 0, A 0, 1 / 3, by norm_num, hG0, hoff0, fun u hu t ht => ?_, fun k s hs => ?_⟩
  · rw [hform 0 u hu t ht, hMeq 0 (u, t)]
  · rw [← core_angleBands lam g y f x ηc φc₂ ηa φa₂ k s]
    by_cases hin : ∃ s' ∈ Icc (s₀ - 2 * ℓ) (s₀ + 2 * ℓ), KRel.SameParam k k₀ s s'
    · obtain ⟨s', hs', hsp⟩ := hin
      obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc (-3 : ℝ) 3, s' = s₀ + ℓ * u := by
        refine ⟨(s' - s₀) / ℓ, ⟨?_, ?_⟩, by field_simp; ring⟩
        · rw [le_div_iff₀ hℓ]
          nlinarith [hs'.1]
        · rw [div_le_iff₀ hℓ]
          nlinarith [hs'.2]
      rw [hsp.core_eq hG0, hsp.core_eq hg, hcore, hform 0 u hu 0 (by norm_num), hMeq 0 (u, 0),
        core_angleBands]
      simp only [mul_zero, zero_mul, add_zero]
      rw [hψκ u hu 0 (by norm_num)]
      exact congrArg (fun z => (z, diagramHeight ηc ηa k₀ (s₀ + ℓ * u)))
        (lam.arcCurve_congr rfl (hκ.axis u ⟨by linarith [hu.1], by linarith [hu.2]⟩))
    · rw [hcore, hoff0 k s hs hin 0]
      cases k <;> rfl

end Skein
