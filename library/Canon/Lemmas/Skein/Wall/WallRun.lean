/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Lengthwise
import Canon.Lemmas.Skein.Wall.WallFinite
import Canon.Lemmas.Skein.Wall.WallParams

/-!
# Wall points of bands which run along each other

Finitely many parametrisations of tangles which run along each other (`Skein.KRel.RunsAlongAt`)
are put in vertical position at a wall together.  This file collects what is common to the
members of such a family at a wall point.

* The wall points of the cores of finitely many germs of tangles with transverse cores are
  finitely many.
* A band which is, near a parameter, a lengthwise piece of another band has the same core point
  there, and the same *trace* of the wall up to the affine change of the lengthwise variable: if
  the parameters of the first band over the wall are the graph `s = τ t` on a box, then those of
  the second band are the graph `s = s' + w (τ t - s₀)` on a box.  What a map of the thickened
  surface does to the trace of the first band, it does to the trace of the second.

## Main results

* `Skein.IsTransverseAtB.comp_of_hasDerivAt`: transversal crossings are preserved by regular
  changes of the parameter.
* `Skein.KRel.IsLengthwisePieceAt.exists_pos`: a lengthwise piece on a closed interval.
* `Skein.KRel.RunsAlongAt.exists_core_eq`: the core point of a band which runs along a system is
  a core point of the system.
* `Skein.KRel.finite_setOf_core_mem_wall`: finitely many wall points of a finite family.
* `Skein.KRel.IsLengthwisePieceAt.exists_wallTrace`: the trace of the wall on the second band.
* `Skein.KRel.isTransverseAtB_of_lengthwise`, `Skein.KRel.strictMonoOn_of_lengthwise`: the
  trace of the second band under a map of the thickened surface.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Transversal crossings are preserved by regular changes of the parameter: if the curve `γ`
crosses the set `c` transversally at the time `g t'`, where `g` has a nonzero derivative at
`t'`, then a curve which agrees with `γ ∘ g` near `t'` crosses `c` transversally at `t'`. -/
theorem IsTransverseAtB.comp_of_hasDerivAt {c : Set S} {γ γ' : ℝ → S} {g : ℝ → ℝ} {t' w : ℝ}
    (h : IsTransverseAtB I c γ (g t')) (hg : HasDerivAt g w t') (hw : w ≠ 0)
    (heq : γ' =ᶠ[𝓝 t'] γ ∘ g) : IsTransverseAtB I c γ' t' := by
  obtain ⟨U, hU, φ, hφ, hc, d, hd, hder⟩ := h
  have h0 : γ' t' = γ (g t') := heq.self_of_nhds
  refine ⟨U, h0 ▸ hU, φ, hφ, hc, d * w, mul_ne_zero hd hw, ?_⟩
  have h1 : HasDerivAt ((φ ∘ γ) ∘ g) (d * w) t' := hder.comp t' hg
  exact h1.congr_of_eventuallyEq (heq.fun_comp φ)

namespace KRel

section Lengthwise

variable {M : Type*} {b b' : ℝ × ℝ → M} {s s' : ℝ}

/-- A lengthwise piece, on a closed interval about the parameter: for some `w ≠ 0` and `δ > 0`,
`b' (s' + w (s₁ - s), t) = b (s₁, t)` for `|s₁ - s| ≤ δ` and `t` in `[-1, 1]`. -/
theorem IsLengthwisePieceAt.exists_pos (h : IsLengthwisePieceAt b b' s s') :
    ∃ w δ : ℝ, w ≠ 0 ∧ 0 < δ ∧ ∀ s₁ ∈ Icc (s - δ) (s + δ), ∀ t ∈ Icc (-1 : ℝ) 1,
      b' (s' + w * (s₁ - s), t) = b (s₁, t) := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨w, ε / 2, hw, by positivity, fun s₁ hs₁ t ht => hball ?_ t ht⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hs₁.1, hs₁.2]

/-- A band which is a lengthwise piece of another band at a parameter has the same transversal
there. -/
theorem IsLengthwisePieceAt.apply_eq (h : IsLengthwisePieceAt b b' s s') {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : b' (s', t) = b (s, t) := by
  obtain ⟨w, hw, h⟩ := h
  have h1 := h.self_of_nhds t ht
  rwa [sub_self, mul_zero, add_zero] at h1

end Lengthwise

variable {W X : Set S}

omit [TopologicalSpace S] in
/-- The core point of a system of bands at a parameter at which it runs along another system is
a core point of the other system, at an interior parameter. -/
theorem RunsAlongAt.exists_core_eq {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
    {k : Fin n ⊕ Fin m} {s : ℝ} (h : RunsAlongAt c a c' a' k s) :
    ∃ (k' : Fin n' ⊕ Fin m') (s' : ℝ), s' ∈ interior (coreDom (n := n') (m := m') k') ∧
      core c' a' k' s' = core c a k s ∧
      IsLengthwisePieceAt (Sum.elim c a k) (Sum.elim c' a' k') s s' := by
  obtain ⟨k', s', hs', hl⟩ := h
  refine ⟨k', s', hs', ?_, hl⟩
  have h0 := hl.apply_eq (t := 0) ⟨by norm_num, zero_le_one⟩
  rcases k with i | j <;> rcases k' with i' | j' <;> exact h0

/-- **Finitely many wall points.**  The wall points of the cores of finitely many germs of
tangles, whose cores cross a closed wall transversally, are finitely many. -/
theorem finite_setOf_core_mem_wall [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    {o : Manifold.Orientation I S} {ι : Type*} [Finite ι] {n m : ι → ℕ}
    {c : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ} {a : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ}
    (hW : IsClosed W) (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source)
    (hg : ∀ k, IsTangleGerm I X (c k) (a k)) (h : ∀ k, IsCoreTransverse o W (c k) (a k)) :
    {y : S × ℝ | y.1 ∈ W ∧ ∃ k x, ∃ s ∈ coreDom (n := n k) (m := m k) x,
      core (c k) (a k) x s = y}.Finite := by
  refine (finite_iUnion fun k => ((h k).finite_wallParams hW hchart (hg k)).image
    fun p => core (c k) (a k) p.1 p.2).subset ?_
  rintro y ⟨hy, k, x, s, hs, rfl⟩
  obtain ⟨p, hp⟩ := (hg k).exists_wallParams_sameParam hs hy
  exact mem_iUnion.2 ⟨k, p.1, p.2, (hp.core_eq (hg k)).symm⟩

omit [TopologicalSpace S] in
/-- **The trace of the wall on a band which runs along a band.**  Let the band `b` be, near the
parameter `s₀`, a lengthwise piece of the band `b'` near `s'`, and let the parameters of `b`
over the wall be the graph `s = τ t` on the box `[s₀ - δ₀, s₀ + δ₀] × [-t₀, t₀]`, with
`τ 0 = s₀`.  Then for some `w ≠ 0` and smaller `δ`, `t₁`: the band `b'` is
`b' (s' + w (s₁ - s₀), t) = b (s₁, t)` for `|s₁ - s₀| ≤ δ`, the box
`[s' - |w| δ, s' + |w| δ]` lies in a given neighbourhood `D` of `s'`, and the parameters of
`b'` over the wall on the box `[s' - |w| δ, s' + |w| δ] × [-t₁, t₁]` are the graph
`s = s' + w (τ t - s₀)`, which stays in the interior of the box. -/
theorem IsLengthwisePieceAt.exists_wallTrace {b b' : ℝ × ℝ → S × ℝ} {s₀ s' : ℝ}
    (h : IsLengthwisePieceAt b b' s₀ s') {D : Set ℝ} (hD : D ∈ 𝓝 s') {τ : ℝ → ℝ} {δ₀ t₀ : ℝ}
    (hδ₀ : 0 < δ₀) (ht₀ : 0 < t₀) (ht₀1 : t₀ ≤ 1) (hτ : ContinuousAt τ 0) (hτ0 : τ 0 = s₀)
    (htr : ∀ s ∈ Icc (s₀ - δ₀) (s₀ + δ₀), ∀ t ∈ Icc (-t₀) t₀, ((b (s, t)).1 ∈ W ↔ s = τ t)) :
    ∃ w δ t₁ : ℝ, w ≠ 0 ∧ 0 < δ ∧ δ ≤ δ₀ ∧ 0 < t₁ ∧ t₁ ≤ t₀ ∧
      Icc (s' - |w| * δ) (s' + |w| * δ) ⊆ D ∧
      (∀ s₁ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ t ∈ Icc (-1 : ℝ) 1,
        b' (s' + w * (s₁ - s₀), t) = b (s₁, t)) ∧
      (∀ t ∈ Icc (-t₁) t₁, τ t ∈ Ioo (s₀ - δ) (s₀ + δ)) ∧
      (∀ t ∈ Icc (-t₁) t₁, s' + w * (τ t - s₀) ∈ Ioo (s' - |w| * δ) (s' + |w| * δ)) ∧
      ∀ s₂ ∈ Icc (s' - |w| * δ) (s' + |w| * δ), ∀ t ∈ Icc (-t₁) t₁,
        ((b' (s₂, t)).1 ∈ W ↔ s₂ = s' + w * (τ t - s₀)) := by
  obtain ⟨w, δa, hw, hδa, hB⟩ := h.exists_pos
  have hw' : 0 < |w| := abs_pos.2 hw
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hD
  -- the half-width of the box of `b`
  set δ : ℝ := min (min δ₀ δa) (ε / 2 / |w|) with hδ
  have hδpos : 0 < δ := lt_min (lt_min hδ₀ hδa) (by positivity)
  have hδ₀' : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδa' : δ ≤ δa := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : |w| * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / 2 / |w| := min_le_right _ _
    calc |w| * δ ≤ |w| * (ε / 2 / |w|) := mul_le_mul_of_nonneg_left h1 hw'.le
      _ = ε / 2 := by field_simp
  -- the height of the box
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.1 hτ δ hδpos
  set t₁ : ℝ := min t₀ (η / 2) with ht₁
  have ht₁pos : 0 < t₁ := lt_min ht₀ (by positivity)
  have ht₁₀ : t₁ ≤ t₀ := min_le_left _ _
  have hC : ∀ t ∈ Icc (-t₁) t₁, τ t ∈ Ioo (s₀ - δ) (s₀ + δ) := by
    intro t ht
    have h1 : dist t 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have h2 : t₁ ≤ η / 2 := min_le_right _ _
      constructor <;> linarith [ht.1, ht.2]
    have h2 := hcont h1
    rw [hτ0, Real.dist_eq, abs_lt] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hB' : ∀ s₁ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ t ∈ Icc (-1 : ℝ) 1,
      b' (s' + w * (s₁ - s₀), t) = b (s₁, t) := fun s₁ hs₁ t ht =>
    hB s₁ ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩ t ht
  refine ⟨w, δ, t₁, hw, hδpos, hδ₀', ht₁pos, ht₁₀, ?_, hB', hC, ?_, ?_⟩
  · intro s₂ hs₂
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs₂.1, hs₂.2]
  · intro t ht
    have h1 : |w * (τ t - s₀)| < |w| * δ := by
      rw [abs_mul]
      refine mul_lt_mul_of_pos_left ?_ hw'
      rw [abs_lt]
      exact ⟨by linarith [(hC t ht).1], by linarith [(hC t ht).2]⟩
    rw [abs_lt] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · intro s₂ hs₂ t ht
    -- the parameter of `b` which corresponds to `s₂`
    set s₁ : ℝ := s₀ + (s₂ - s') / w with hs₁
    have e1 : s' + w * (s₁ - s₀) = s₂ := by
      rw [hs₁]
      field_simp
      ring
    have habs : |s₁ - s₀| ≤ δ := by
      have h1 : s₁ - s₀ = (s₂ - s') / w := by rw [hs₁]; ring
      rw [h1, abs_div, div_le_iff₀ hw']
      rw [abs_le]
      constructor <;> nlinarith [hs₂.1, hs₂.2]
    obtain ⟨ha1, ha2⟩ := abs_le.1 habs
    have hmem : s₁ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
    have hmem₀ : s₁ ∈ Icc (s₀ - δ₀) (s₀ + δ₀) := ⟨by linarith, by linarith⟩
    have ht₀' : t ∈ Icc (-t₀) t₀ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht₀'.1], by linarith [ht₀'.2]⟩
    rw [← e1, hB' s₁ hmem t ht1, htr s₁ hmem₀ t ht₀', e1]
    constructor
    · intro h1
      rw [← h1, e1]
    · intro h1
      rw [hs₁, h1]
      field_simp
      ring

/-- If the band `b'` is `b' (s' + w (s₁ - s₀), t) = b (s₁, t)` for `|s₁ - s₀| ≤ δ`, and the
lengthwise curve of `b` at the transverse parameter `t`, carried along by a map `Θ` of the
thickened surface, crosses the wall transversally at an interior parameter `σ` of this interval,
then so does the lengthwise curve of `b'`, at the parameter `s' + w (σ - s₀)`. -/
theorem isTransverseAtB_of_lengthwise {b b' : ℝ × ℝ → S × ℝ} {Θ : S × ℝ → S × ℝ}
    {s₀ s' w δ t σ : ℝ} (hw : w ≠ 0)
    (hB : ∀ s₁ ∈ Icc (s₀ - δ) (s₀ + δ), b' (s' + w * (s₁ - s₀), t) = b (s₁, t))
    (hσ : σ ∈ Ioo (s₀ - δ) (s₀ + δ))
    (h : IsTransverseAtB I W (fun s => (Θ (b (s, t))).1) σ) :
    IsTransverseAtB I W (fun s => (Θ (b' (s, t))).1) (s' + w * (σ - s₀)) := by
  set g : ℝ → ℝ := fun s₂ => s₀ + (s₂ - s') / w with hg
  have hgσ : g (s' + w * (σ - s₀)) = σ := by
    rw [hg]
    field_simp
    ring
  have hder : HasDerivAt g (1 / w) (s' + w * (σ - s₀)) := by
    have h1 : HasDerivAt (fun s₂ : ℝ => s₂ - s') 1 (s' + w * (σ - s₀)) :=
      (hasDerivAt_id _).sub_const s'
    exact (h1.div_const w).const_add s₀
  have hcont : ContinuousAt g (s' + w * (σ - s₀)) := hder.continuousAt
  have hev : ∀ᶠ s₂ in 𝓝 (s' + w * (σ - s₀)), g s₂ ∈ Ioo (s₀ - δ) (s₀ + δ) :=
    hcont.eventually (hgσ.symm ▸ Ioo_mem_nhds hσ.1 hσ.2)
  refine IsTransverseAtB.comp_of_hasDerivAt (γ := fun s => (Θ (b (s, t))).1) (g := g)
    (hgσ.symm ▸ h) hder (one_div_ne_zero hw) ?_
  filter_upwards [hev] with s₂ hs₂
  have e1 : s' + w * (g s₂ - s₀) = s₂ := by
    rw [hg]
    field_simp
    ring
  change (Θ (b' (s₂, t))).1 = (Θ (b (g s₂, t))).1
  rw [← hB (g s₂) (Ioo_subset_Icc_self hs₂), e1]

omit [TopologicalSpace S] in
/-- If the band `b'` is `b' (s' + w (s₁ - s₀), t) = b (s₁, t)` for `|s₁ - s₀| ≤ δ`, and the
trace `t ↦ b (τ t, t)` of `b`, carried along by a map `Θ` of the thickened surface, has
increasing heights, then so has the trace `t ↦ b' (s' + w (τ t - s₀), t)` of `b'`: the two
traces are the same curve. -/
theorem strictMonoOn_of_lengthwise {b b' : ℝ × ℝ → S × ℝ} {Θ : S × ℝ → S × ℝ} {τ : ℝ → ℝ}
    {s₀ s' w δ t₁ : ℝ} (ht₁ : t₁ ≤ 1)
    (hB : ∀ s₁ ∈ Icc (s₀ - δ) (s₀ + δ), ∀ t ∈ Icc (-1 : ℝ) 1,
      b' (s' + w * (s₁ - s₀), t) = b (s₁, t))
    (hC : ∀ t ∈ Icc (-t₁) t₁, τ t ∈ Ioo (s₀ - δ) (s₀ + δ))
    (hmono : StrictMonoOn (fun t => (Θ (b (τ t, t))).2) (Icc (-t₁) t₁)) :
    StrictMonoOn (fun t => (Θ (b' (s' + w * (τ t - s₀), t))).2) (Icc (-t₁) t₁) := by
  have key : ∀ t ∈ Icc (-t₁) t₁, b' (s' + w * (τ t - s₀), t) = b (τ t, t) := fun t ht =>
    hB (τ t) (Ioo_subset_Icc_self (hC t ht)) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  intro t ht t' ht' hlt
  change (Θ (b' (s' + w * (τ t - s₀), t))).2 < (Θ (b' (s' + w * (τ t' - s₀), t'))).2
  rw [key t ht, key t' ht']
  exact hmono ht ht' hlt

end KRel

end Skein
