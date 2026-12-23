/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TwistImplant

/-!
# Windows of a germ of a tangle in a wall chart, and chains of implants

A germ of a tangle has an *implant window* (`Skein.KRel.IsImplantWindow`) when, along a window
of one of its cores, its band is `ψ ∘ M₀` for a wall chart `ψ` and a smooth map `M₀` of the
plane into `ℝ³`, and a given region of the thickened surface contains no point of the cores
other than the points of the window.  A smooth family of maps which coincide with `M₀` off an
inner window, are immersed along the first axis, have injective cores and keep the cores in the
region, is implanted by `Skein.KRel.exists_implant_germ_family_of_subset`; the germs of the
resulting family have again an implant window, with the same window of parameters and the same
region (`Skein.KRel.IsImplantWindow.exists_step`).  So moves of one band which are given by
explicit families in a chart can be chained: each step needs only the analysis of its family.

## Main definitions and results

* `Skein.KRel.IsImplantWindow ψ c a k₀ s₀ ℓ x₁ x₂ τ M₀ P`: the implant window.
* `Skein.KRel.free_of_eqOffArc`: a region which is free of the cores off a window stays free
  for a germ which coincides with the given one off an inner window.
* `Skein.KRel.IsImplantWindow.exists_step`: one implant, with the window and the region kept.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}

/-- The germ `(c, a)` has an *implant window*: along the window `s₀ + ℓ x`, `x₁ ≤ x ≤ x₂`, of
its component `k₀`, and for `|t| ≤ τ`, its band is `ψ ∘ M₀` for a smooth map `M₀` of the plane
into `ℝ³`; the window is shorter than `1` and lies in the interior of the parameters of the
component; and every point of the cores of the germ which lies in the region `P` is a point of
the window. -/
structure IsImplantWindow (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) (k₀ : Fin n ⊕ Fin m) (s₀ ℓ x₁ x₂ τ : ℝ)
    (M₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (P : Set (S × ℝ)) : Prop where
  /-- The window is run through at a positive speed. -/
  pos : 0 < ℓ
  /-- The window is shorter than a period. -/
  lt : ℓ * (x₂ - x₁) < 1
  /-- The band is controlled up to a positive width. -/
  tau_pos : 0 < τ
  /-- The window is not empty. -/
  lt_x : x₁ < x₂
  /-- The window lies in the interior of the parameters of the component. -/
  mem : Icc (s₀ + ℓ * x₁) (s₀ + ℓ * x₂) ⊆ interior (coreDom (n := n) (m := m) k₀)
  /-- The model of the band is smooth. -/
  smooth : ContDiff ℝ ∞ M₀
  /-- On the window the band is the model, read through the chart. -/
  std : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ τ → Sum.elim c a k₀ (s₀ + ℓ * x, t) = ψ (M₀ (x, t))
  /-- The region contains no point of the cores other than the points of the window. -/
  free : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ P →
    ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x)

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- **A free region stays free.**  If every point of the cores of `(c, a)` in the region `P` is
a point of the window `s₀ + ℓ x`, `x₁ ≤ x ≤ x₂`, of the component `k₀`, and the germ `(c', a')`
coincides with `(c, a)` off the inner window `y₁ ≤ x ≤ y₂`, then every point of the cores of
`(c', a')` in `P` is a point of the window. -/
theorem free_of_eqOffArc {s₀ ℓ x₁ x₂ y₁ y₂ : ℝ} {P : Set (S × ℝ)} (hℓ : 0 < ℓ)
    (hy₁ : x₁ ≤ y₁) (hy₂ : y₂ ≤ x₂)
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ P →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x))
    (h : EqOffArc c' c a' a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂)) :
    ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c' a' k s ∈ P →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x) := by
  intro k s hs hP
  by_cases hex : ∃ s' ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂), SameParam k k₀ s s'
  · obtain ⟨s', hs', hsame⟩ := hex
    refine ⟨(s' - s₀) / ℓ, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hℓ]
      nlinarith [hs'.1, mul_le_mul_of_nonneg_left hy₁ hℓ.le]
    · rw [div_le_iff₀ hℓ]
      nlinarith [hs'.2, mul_le_mul_of_nonneg_left hy₂ hℓ.le]
    · have e : s₀ + ℓ * ((s' - s₀) / ℓ) = s' := by
        field_simp
        ring
      rw [e]
      exact hsame
  · have e := h k s hs hex 0
    rw [← core_eq_elim, ← core_eq_elim] at e
    exact hfree k s hs (e ▸ hP)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S}
  {W X : Set S} {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}

/-- **One implant, with the window and the free region kept.**  Let the germ `(c, a)` have an
implant window with the model `M₀` and the free region `P`, in a wall chart `ψ`, and let `M u`
be a jointly smooth family of maps of the plane into `ℝ³`, starting at `M₀`, which for the times
of `[0, 1]` coincide with `M₀` off the inner window `(y₁, y₂)`, are immersions along the first
axis over the inner window, have cores injective on the window, and keep the cores in `P`.  Then
there is a smooth family of germs of tangles, starting at `(c, a)`, whose members at the times
of `[0, 1]` coincide with `(c, a)` off the inner window and have the implant window with the
same parameters, the model `M u`, a third of the width, and the same free region. -/
theorem IsImplantWindow.exists_step (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {s₀ ℓ x₁ x₂ τ : ℝ} {M₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {P : Set (S × ℝ)}
    (hw : IsImplantWindow ψ c a k₀ s₀ ℓ x₁ x₂ τ M₀ P) {y₁ y₂ : ℝ}
    (hy : x₁ < y₁ ∧ y₁ < y₂ ∧ y₂ < x₂) {M : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hM : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => M q.1 q.2)
    (hM₀ : ∀ x t, M 0 (x, t) = M₀ (x, t))
    (hMstd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x t, x ∉ Ioo y₁ y₂ → M u (x, t) = M₀ (x, t))
    (hMimm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc y₁ y₂, Injective (fderiv ℝ (M u) (x, 0)))
    (hMinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun x => M u (x, 0)) (Icc x₁ x₂))
    (hMbox : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc x₁ x₂, ψ (M u (x, 0)) ∈ P) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → S × ℝ) (A : ℝ → Fin m → ℝ × ℝ → S × ℝ),
      IsTangleGermFamily I X C A ∧ C 0 = c ∧ A 0 = a ∧
      ∀ u ∈ Icc (0 : ℝ) 1, EqOffArc (C u) c (A u) a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ∧
        IsImplantWindow ψ (C u) (A u) k₀ s₀ ℓ x₁ x₂ (τ / 3) (M u) P := by
  have hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a k s ∈ ψ '' (ψ ⁻¹' P) →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₀ s (s₀ + ℓ * x) := fun k s hs hmem =>
    hw.free k s hs (image_preimage_subset ψ P hmem)
  obtain ⟨C, A, hfam, heq, hwin, hconst⟩ :=
    exists_implant_germ_family_of_subset hψ hg hw.pos hw.lt hw.tau_pos hy hw.mem hw.smooth hw.std
      hfree hM (T := Icc (0 : ℝ) 1) Subset.rfl hMstd hMimm hMinj hMbox
  obtain ⟨hC₀, hA₀⟩ := hconst 0 hM₀
  refine ⟨C, A, hfam, hC₀, hA₀, fun u hu => ⟨heq u hu, ?_⟩⟩
  have hMu : ContDiff ℝ ∞ (M u) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((u, p) : ℝ × ℝ × ℝ) :=
      contDiff_const.prodMk contDiff_id
    exact hM.comp h1
  exact
    { pos := hw.pos
      lt := hw.lt
      tau_pos := by linarith [hw.tau_pos]
      lt_x := hw.lt_x
      mem := hw.mem
      smooth := hMu
      std := hwin u hu
      free := free_of_eqOffArc hw.pos hy.1.le hy.2.2.le hw.free (heq u hu) }

end Skein.KRel
