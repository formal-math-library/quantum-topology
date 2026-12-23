/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Turn
import Canon.Lemmas.Analysis.ContinuousExpLift

/-!
# Moves of a knot across a core

Two knots that agree outside a window and are graphs off the core in a box round it have the
same value, by induction on the number of turns between the logarithms of their disc coordinates.

## Main results

* `SkeinStructure.NullType.IsTurnInvariant.eq_of_coreChart`: the two knots have the same value.
-/

open Set Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

/-- Two continuous logarithms of the same function on an interval differ by a fixed multiple of
`2πi`. -/
theorem exists_int_eq_add_of_exp_eq {f g : ℝ → ℂ} {x y : ℝ} (hxy : x ≤ y) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ t ∈ Icc x y, Complex.exp (g t) = Complex.exp (f t)) :
    ∃ k : ℤ, ∀ t ∈ Icc x y, g t = f t + (k : ℂ) * (2 * π * Complex.I) := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h x ⟨le_rfl, hxy⟩)
  have : PreconnectedSpace (Icc x y) := Subtype.preconnectedSpace isPreconnected_Icc
  refine ⟨k, fun t ht => congrFun (Complex.eq_of_forall_exp_eq_exp
    (f := fun s : Icc x y => g s) (g := fun s : Icc x y => f s + (k : ℂ) * (2 * π * Complex.I))
    (hg.comp continuous_subtype_val) ((hf.comp continuous_subtype_val).add continuous_const)
    (fun s => ?_) (x₀ := ⟨x, le_rfl, hxy⟩) hk) ⟨t, ht⟩⟩
  rw [h s s.2, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-k, by push_cast; ring⟩

variable {ι E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : ι → ℝ × ℂ → E} {F : Knot.Link 𝓘(ℝ, E) E 1 → α} {i : ι} {c : ℂ}
  {σ lo hi R a b : ℝ}

/-- Two graphs off the core whose logarithms differ by `n` turns at the second end have the same
value. -/
theorem IsTurnInvariant.eq_of_log_natAbs (hF : IsTurnInvariant μ F) (hμ : IsOpenTubes μ)
    (hC : IsCoreBox μ i c σ lo hi R) (hab : a < b) (hb : b < a + 2 * π)
    {K' : Knot.Link 𝓘(ℝ, E) E 1} {X' : ℝ → ℝ} {V' L' : ℝ → ℂ}
    (hK' : IsGraph (coreChart μ i c σ) lo hi R a b X' V' (K' 0)) (hL' : ContDiff ℝ ∞ L')
    (hexp' : ∀ t ∈ Icc a b, Complex.exp (L' t) = V' t) (n : ℕ) :
    ∀ (k : ℤ), k.natAbs = n → ∀ (K : Knot.Link 𝓘(ℝ, E) E 1) (X : ℝ → ℝ) (V L : ℝ → ℂ) (δ : ℝ),
      0 < δ → IsGraph (coreChart μ i c σ) lo hi R a b X V (K 0) →
      (∀ t, K 0 t ∉ Clasper.GraphClasper.tubeCores μ) →
      (∀ t ∈ Ioo b (a + 2 * π), K' 0 t = K 0 t) → ContDiff ℝ ∞ L →
      (∀ t ∈ Icc a b, Complex.exp (L t) = V t) →
      (∀ t ∈ Icc a b, t ≤ a + δ → X' t = X t ∧ L' t = L t) →
      (∀ t ∈ Icc a b, b - δ ≤ t → X' t = X t ∧ L' t = L t + (k : ℂ) * (2 * π * Complex.I)) →
      F K = F K' := by
  induction n with
  | zero =>
    intro k hk K X V L δ hδ hK hoff hout hL hexp ha' hb'
    obtain rfl : k = 0 := Int.natAbs_eq_zero.1 hk
    refine hF.eq_of_log hμ hC hK hK' hab hb hδ hL hexp hL' hexp' (fun t ht h => ?_)
      fun t ht => ⟨hout t ht, hoff t⟩
    rcases h with h | h
    · exact ha' t ht h
    · simpa using hb' t ht h
  | succ n ih =>
    intro k hk K X V L δ hδ hK hoff hout hL hexp ha' hb'
    obtain ⟨ε, hε, hk'⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (k - ε).natAbs = n := by
      rcases le_or_gt 0 k with h | h
      · exact ⟨1, .inl rfl, by omega⟩
      · exact ⟨-1, .inr rfl, by omega⟩
    obtain ⟨K₁, X₁, V₁, L₁, δ₁, hδ₁, hK₁, hoff₁, hout₁, hL₁, hexp₁, ha₁, hb₁, hFK⟩ :=
      hF.exists_step hμ hC hK hab hb hoff hL hexp (ε := (ε : ℝ))
        (hε.imp (fun h => by simp [h]) fun h => by simp [h])
    rw [hFK]
    refine ih (k - ε) hk' K₁ X₁ V₁ L₁ (min δ δ₁) (lt_min hδ hδ₁) hK₁ hoff₁
      (fun t ht => (hout t ht).trans (hout₁ t ht).symm) hL₁ hexp₁ (fun t ht h => ?_)
      fun t ht h => ?_
    · have h1 := ha' t ht (by linarith [min_le_left δ δ₁])
      have h2 := ha₁ t ht (by linarith [min_le_right δ δ₁])
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · have h1 := hb' t ht (by linarith [min_le_left δ δ₁])
      have h2 := hb₁ t ht (by linarith [min_le_right δ δ₁])
      refine ⟨h1.1.trans h2.1.symm, ?_⟩
      rw [h1.2, h2.2]
      push_cast
      ring

/-- **Moves across a core.** Two knots off the cores that agree outside a window and are graphs in
a box round a core, equal near the ends, have the same value. -/
theorem IsTurnInvariant.eq_of_coreChart (hF : IsTurnInvariant μ F) (hμ : IsOpenTubes μ)
    (hC : IsCoreBox μ i c σ lo hi R) {K K' : Knot.Link 𝓘(ℝ, E) E 1} {X X' : ℝ → ℝ} {V V' : ℝ → ℂ}
    (hK : IsGraph (coreChart μ i c σ) lo hi R a b X V (K 0))
    (hK' : IsGraph (coreChart μ i c σ) lo hi R a b X' V' (K' 0))
    (hab : a < b) (hb : b < a + 2 * π) {δ : ℝ} (hδ : 0 < δ)
    (hoff : ∀ t, K 0 t ∉ Clasper.GraphClasper.tubeCores μ)
    (hoff' : ∀ t, K' 0 t ∉ Clasper.GraphClasper.tubeCores μ)
    (hends : ∀ t ∈ Icc a b, t ≤ a + δ ∨ b - δ ≤ t → X' t = X t ∧ V' t = V t)
    (hout : ∀ t ∈ Ioo b (a + 2 * π), K' 0 t = K 0 t) : F K = F K' := by
  obtain ⟨L, hL, hexp⟩ := exists_contDiff_log_Icc hK.contDiff_coord hab
    fun t ht => hK.coord_ne_zero hoff ht
  obtain ⟨L', hL', hexp'⟩ := exists_contDiff_log_Icc hK'.contDiff_coord hab
    fun t ht => hK'.coord_ne_zero hoff' ht
  set δ' := min δ (b - a)
  have hδ' : 0 < δ' := lt_min hδ (by linarith)
  have hle : δ' ≤ b - a := min_le_right _ _
  have hle' : δ' ≤ δ := min_le_left _ _
  have hIa : Icc a (a + δ') ⊆ Icc a b := Icc_subset_Icc le_rfl (by linarith)
  have hIb : Icc (b - δ') b ⊆ Icc a b := Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨j, hj⟩ := exists_int_eq_add_of_exp_eq (x := a) (y := a + δ') (by linarith)
    hL.continuous hL'.continuous fun t ht => by
      rw [hexp t (hIa ht), hexp' t (hIa ht), (hends t (hIa ht) (.inl (by linarith [ht.2]))).2]
  obtain ⟨l, hl⟩ := exists_int_eq_add_of_exp_eq (x := b - δ') (y := b) (by linarith)
    hL.continuous hL'.continuous fun t ht => by
      rw [hexp t (hIb ht), hexp' t (hIb ht), (hends t (hIb ht) (.inr (by linarith [ht.1]))).2]
  refine hF.eq_of_log_natAbs hμ hC hab hb hK' (hL'.sub contDiff_const)
    (L' := fun t => L' t - (j : ℂ) * (2 * π * Complex.I)) (fun t ht => ?_) (l - j).natAbs (l - j)
    rfl K X V L δ' hδ' hK hoff hout hL hexp (fun t ht h => ?_) fun t ht h => ?_
  · rw [← hexp' t ht, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-j, by push_cast; ring⟩
  · exact ⟨(hends t ht (.inl (by linarith))).1, by rw [hj t ⟨ht.1, h⟩]; ring⟩
  · refine ⟨(hends t ht (.inr (by linarith))).1, ?_⟩
    rw [hl t ⟨h, ht.2⟩]
    push_cast
    ring

end SkeinStructure.NullType

end
