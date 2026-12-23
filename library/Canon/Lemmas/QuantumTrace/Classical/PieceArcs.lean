/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Classical.SeparatedOrder
import Canon.Lemmas.QuantumTrace.Lead.CutArcInj
import Canon.Lemmas.QuantumTrace.Lead.CutArcSmooth
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.Skein.VerticalTangle

/-!
# The pieces of a cut band in one face: a separated family of vertical arcs

Let `γ` be a closed curve with a cut structure for an ideal triangulation
(`Surface.IdealTriangulation.IsCutStructure`) whose pieces may cross each other, two pieces
which meet being wholly separated in height for the height function `η` and the half-width `ρ`.
The pieces which lie in one face, read in the model triangle (`Surface.cutArc`), with the heights
of `η` along them, are then a separated family of vertical arcs (`Skein.IsSeparatedArcs`), and a
boundary tangle of the model triangle as soon as the heights of the crossings of the curve with
the edges are further apart than the width.

## Main statements

* `Surface.IdealTriangulation.IsCutStructure.isSeparatedArcs_cutArc`: the pieces of one face are
  a separated family.
* `Surface.IdealTriangulation.IsCutStructure.isTangleParam_cutArc`: the vertical bands over the
  pieces of one face are a boundary tangle of the model triangle.
-/

open scoped Manifold ContDiff
open Set Skein

universe u v w

namespace Surface

namespace IdealTriangulation

namespace IsCutStructure

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type w}
  {lam : IdealTriangulation S F E} {χ : F → ModelTriangle.{u} → S} {γ : ℝ → S} {m : ℕ}
  {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} {η : ℝ → ℝ} {ρ : ℝ}

/-- Two pieces of a cut curve in one face which have the same lifted point at times which differ
by an integer are the same piece up to a number of periods. -/
theorem eq_add_mul_of_cutArc_eq
    (hc : lam.IsCutStructure γ m t f a b y) {j j' : ℤ} (hf : f j = f j') {τ τ' : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1)
    (h : cutArc.{u} t y j τ = cutArc.{u} t y j' τ') {z : ℤ}
    (hz : t j' + τ' * (t (j' + 1) - t j') = t j + τ * (t (j + 1) - t j) + z) :
    j' = j + z * m := by
  obtain ⟨hx, hx1, -⟩ := hc.cutArc_eq (j := j) hτ
  obtain ⟨hx', hx1', -⟩ := hc.cutArc_eq (j := j') hτ'
  have hy : y j (t j + τ * (t (j + 1) - t j)) = y j' (t j' + τ' * (t (j' + 1) - t j')) := by
    have := (isHomeomorph_faceMap_unit ModelTriangle.triangulation.{u}).injective
      (hx1.symm.trans (h.trans hx1'))
    exact congrArg Subtype.val this
  set s := t j + τ * (t (j + 1) - t j) with hs
  set s' := t j' + τ' * (t (j' + 1) - t j') with hs'
  have hsm : s ∈ Icc (t j) (t (j + 1)) := hc.param_mem j hτ
  have hsm' : s' ∈ Icc (t j') (t (j' + 1)) := hc.param_mem j' hτ'
  have hsm'' : s' ∈ Icc (t (j + z * m)) (t (j + z * m + 1)) := by
    rw [show j + z * (m : ℤ) + 1 = j + 1 + z * m by ring, hc.t_add_mul, hc.t_add_mul, hz]
    exact ⟨by linarith [hsm.1], by linarith [hsm.2]⟩
  have hy'' : y (j + z * m) s' = y j' s' := by
    have h1 := hc.y_add_mul j z s
    rw [← hz] at h1
    exact h1.trans hy
  have hle1 := hc.le_add_one_of_mem hsm'' hsm'
  have hle2 := hc.le_add_one_of_mem hsm' hsm''
  have hcase : j' = j + z * m ∨ j' = j + z * m + 1 ∨ j + z * m = j' + 1 := by omega
  rcases hcase with hc1 | hc2 | hc3
  · exact hc1
  · exfalso
    have hst : s' = t j' := le_antisymm (by rw [hc2]; exact hsm''.2) hsm'.1
    refine hc.y_stop_ne_y_start (j + z * m) ?_ ?_
    · rw [hc.f_add_mul, ← hc2]
      exact hf
    · rw [← hc2, ← hst]
      exact hy''
  · exfalso
    have hst : s' = t (j' + 1) := le_antisymm hsm'.2 (by rw [← hc3]; exact hsm''.1)
    refine hc.y_stop_ne_y_start j' ?_ ?_
    · rw [← hc3, hc.f_add_mul]
      exact hf.symm
    · rw [← hst, ← hc3]
      exact hy''.symm

/-- **The pieces of one face are a separated family.**  Let the pieces of a curve with a cut
structure be such that two of them which meet, at times which do not differ by an integer, are
wholly separated in height for the height function `η` and the half-width `ρ`.  Then the pieces
`J k` which lie in one face `φ`, pairwise different modulo the period, read in the model
triangle with the heights of `η` along them, are a separated family of vertical arcs: the piece
`J k` is below the piece `J k'` when every height of the first is lower than every height of
the second by more than the width. -/
theorem isSeparatedArcs_cutArc (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hc : lam.IsCutStructure γ m t f a b y) (hρ : 0 < ρ)
    (hsep : ∀ j j' : ℤ, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ s' ∈ Icc (t j') (t (j' + 1)),
      γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨
        (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), η u + 2 * ρ < η u') ∨
        (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), η u' + 2 * ρ < η u))
    {n : ℕ} {J : Fin n → ℤ} (hJ : ∀ k k', (∃ N : ℤ, J k' = J k + N * m) → k = k') {φ : F}
    (hf : ∀ k, f (J k) = φ) :
    IsSeparatedArcs (fun k => cutArc.{u} t y (J k))
      (fun k τ => η (t (J k) + τ * (t (J k + 1) - t (J k)))) ρ
      (fun k k' => ∀ u ∈ Icc (t (J k)) (t (J k + 1)), ∀ u' ∈ Icc (t (J k')) (t (J k' + 1)),
        η u + 2 * ρ < η u') := by
  -- two parameters of two pieces of the face with the same point: the times of the curve
  have key : ∀ k k', ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      cutArc.{u} t y (J k) τ = cutArc.{u} t y (J k') τ' →
      (∃ z : ℤ, J k' = J k + z * m ∧ t (J k') + τ' * (t (J k' + 1) - t (J k')) =
        t (J k) + τ * (t (J k + 1) - t (J k)) + z) ∨
      (∀ u ∈ Icc (t (J k)) (t (J k + 1)), ∀ u' ∈ Icc (t (J k')) (t (J k' + 1)),
        η u + 2 * ρ < η u') ∨
      (∀ u ∈ Icc (t (J k)) (t (J k + 1)), ∀ u' ∈ Icc (t (J k')) (t (J k' + 1)),
        η u' + 2 * ρ < η u) := by
    intro k k' τ hτ τ' hτ' h
    have hγ : γ (t (J k) + τ * (t (J k + 1) - t (J k))) =
        γ (t (J k') + τ' * (t (J k' + 1) - t (J k'))) := by
      rw [← hc.map_cutArc hχ (J k) hτ, ← hc.map_cutArc hχ (J k') hτ', hf k, hf k', h]
    rcases hsep (J k) (J k') _ (hc.param_mem (J k) hτ) _ (hc.param_mem (J k') hτ') hγ with
      ⟨z, hz⟩ | h2
    · exact Or.inl ⟨z, hc.eq_add_mul_of_cutArc_eq ((hf k).trans (hf k').symm) hτ hτ' h hz, hz⟩
    · exact Or.inr h2
  refine ⟨fun k τ hτ τ' hτ' h => ?_, fun k k' hkk τ hτ τ' hτ' h => ?_,
    fun k k' hb u hu u' hu' => hb _ (hc.param_mem (J k) hu) _ (hc.param_mem (J k') hu')⟩
  · rcases key k k τ hτ τ' hτ' h with ⟨z, hz, hzt⟩ | h2 | h2
    · have hm : (0 : ℤ) < m := by exact_mod_cast hc.pos
      have hz0 : z = 0 := by
        have : z * (m : ℤ) = 0 := by linarith
        rcases mul_eq_zero.1 this with h0 | h0
        · exact h0
        · omega
      subst hz0
      have hlt : t (J k) < t (J k + 1) := hc.strictMono (by omega)
      have h3 : τ * (t (J k + 1) - t (J k)) = τ' * (t (J k + 1) - t (J k)) := by
        simp only [Int.cast_zero, add_zero] at hzt
        linarith
      exact mul_right_cancel₀ (sub_pos.2 hlt).ne' h3
    · have := h2 _ (hc.param_mem (J k) hτ) _ (hc.param_mem (J k) hτ)
      linarith
    · have := h2 _ (hc.param_mem (J k) hτ) _ (hc.param_mem (J k) hτ)
      linarith
  · rcases key k k' τ hτ τ' hτ' h with ⟨z, hz, -⟩ | h2 | h2
    · exact absurd (hJ k k' ⟨z, hz⟩) hkk
    · exact Or.inl h2
    · exact Or.inr fun u hu u' hu' => h2 u' hu' u hu

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **The pieces of a cut band in one face are a boundary tangle of the model triangle.**  Let
the vertical band over a closed curve `γ` with a cut structure, with the heights `η` and the
half-width `ρ`, be a tangle, let the heights of the crossings of `γ` with the edges be pairwise
further apart than the width, and let two pieces which meet be wholly separated in height.  Then
the vertical bands over the pieces `J k` of one face `φ`, pairwise different modulo the period,
read in the model triangle with the heights of `η` along them, parametrise a boundary tangle of
the model triangle. -/
theorem isTangleParam_cutArc (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hc : lam.IsCutStructure γ m t f a b y) (hρ : 0 < ρ)
    (hpar : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun _ : Fin 1 => verticalBand γ η ρ)
      (fun j : Fin 0 => j.elim0))
    (hcross : ∀ j j' : ℤ, (¬ ∃ n : ℤ, j' = j + n * m) → 2 * ρ < |η (t j) - η (t j')|)
    (hsep : ∀ j j' : ℤ, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ s' ∈ Icc (t j') (t (j' + 1)),
      γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨
        (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), η u + 2 * ρ < η u') ∨
        (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), η u' + 2 * ρ < η u))
    {n : ℕ} {J : Fin n → ℤ} (hJ : ∀ k k', (∃ N : ℤ, J k' = J k + N * m) → k = k') {φ : F}
    (hf : ∀ k, f (J k) = φ) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u}) (fun i : Fin 0 => i.elim0)
      fun k => verticalBand (cutArc.{u} t y (J k))
        (fun τ => η (t (J k) + τ * (t (J k + 1) - t (J k)))) ρ := by
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ := VerticalBandFamily.contMDiff_curve hpar.1.1
  have hγr : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s ≠ 0 :=
    VerticalBandFamily.mfderiv_curve_ne_zero hpar.1.1
  have hηs : ContDiff ℝ ∞ η := VerticalBandFamily.contDiff_height hpar.1.1
  -- the crossing of the end `(k, e)` and its side
  let cr : Fin n × Bool → ℤ := fun p => if p.2 then J p.1 + 1 else J p.1
  let sd : Fin n × Bool → Fin 3 := fun p => if p.2 then b (J p.1) else a (J p.1)
  have hend : ∀ p : Fin n × Bool,
      t (J p.1) + endParam p.2 * (t (J p.1 + 1) - t (J p.1)) = t (cr p) := by
    rintro ⟨k, _ | _⟩ <;> simp [cr, endParam]
  have hmem : ∀ p : Fin n × Bool, cutArc.{u} t y (J p.1) (endParam p.2) ∈
      ModelTriangle.triangulation.{u}.edgeSet (sd p) := by
    rintro ⟨k, _ | _⟩
    · simpa [sd, endParam] using hc.cutArc_zero_mem_edgeSet (J k)
    · simpa [sd, endParam] using hc.cutArc_one_mem_edgeSet (J k)
  have hI : ∀ e : Bool, endParam e ∈ Icc (0 : ℝ) 1 := by
    rintro (_ | _) <;> simp [endParam]
  refine (isSeparatedArcs_cutArc hχ hc hρ hsep hJ hf).isTangleParam hρ
    (fun k => hc.contMDiffOn_cutArc (J k))
    (fun k τ hτ => hc.mfderivWithin_cutArc_ne hlam hχ hγs hγr (J k) hτ)
    (fun k => (hηs.comp (by fun_prop)).contDiffOn)
    (fun k τ hτ => hc.cutArc_mem_boundary_iff (J k) hτ)
    (fun p => (hc.cutArc_mem_boundary_iff (J p.1) (hI p.2)).2 (endParam_mem p.2)) ?_
  intro p q hpq hcomp
  simp only [hend]
  apply hcross
  rintro ⟨N, hN⟩
  -- the two ends lie on the same side of the triangle
  have hside : sd p = sd q := by
    by_contra hne
    have h1 := connectedComponentIn_boundary_eq
      (isBoundaryEdge_unit ModelTriangle.triangulation.{u} (sd p)) (hmem p)
    have h2 := connectedComponentIn_boundary_eq
      (isBoundaryEdge_unit ModelTriangle.triangulation.{u} (sd q)) (hmem q)
    rw [h1, h2] at hcomp
    exact (Set.disjoint_left.1 (ModelTriangle.triangulation.{u}.edgeSet_disjoint hne) (hmem p))
      (hcomp ▸ hmem p)
  obtain ⟨k, e⟩ := p
  obtain ⟨k', e'⟩ := q
  cases e <;> cases e'
  · exact hpq (by rw [hJ k k' ⟨N, by simpa [cr] using hN⟩])
  · -- the entry of the piece `J k` is the exit of the piece `J k'`
    have h1 : J k' + 1 = J k + N * m := by simpa [cr] using hN
    refine hc.side_ne (J k') (Prod.ext ?_ ?_)
    · change f (J k') = f (J k' + 1)
      rw [h1, hc.f_add_mul, hf k, hf k']
    · change b (J k') = a (J k' + 1)
      rw [h1, hc.a_add_mul]
      simpa [sd] using hside.symm
  · -- the exit of the piece `J k` is the entry of the piece `J k'`
    have h1 : J k + 1 = J k' + -N * m := by
      have : J k' = J k + 1 + N * m := by simpa [cr] using hN
      rw [this]
      ring
    refine hc.side_ne (J k) (Prod.ext ?_ ?_)
    · change f (J k) = f (J k + 1)
      rw [h1, hc.f_add_mul, hf k, hf k']
    · change b (J k) = a (J k + 1)
      rw [h1, hc.a_add_mul]
      simpa [sd] using hside
  · have h1 : J k' + 1 = J k + 1 + N * m := by simpa [cr] using hN
    exact hpq (by rw [hJ k k' ⟨N, by linarith⟩])

end IsCutStructure

end IdealTriangulation

end Surface
