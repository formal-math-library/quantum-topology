/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.CanonBandImmersion
import Canon.Lemmas.Skein.RelKauffman.Outer

/-!
# The standard rectangles of a matching form a relative link

The standard rectangles `Skein.RelKauffmanCylinder.modelArcs` of a matching of the standard
framed points of the cylinder, with any twist angles, parametrise a relative link which joins
the framed points as the matching says.

The rectangles are smooth immersions (`Canon.Lemmas.Skein.RelKauffman.CanonBandImmersion`), lie
in the cylinder and meet its boundary in their ends (`Canon.Lemmas.Skein.RelKauffman.CanonBand`).
That they are embedded and pairwise disjoint is seen on three parts of the standard bands.

* Beyond the radius `21/32` a band is the radial collar of one of its two framed points; the
  sectors of the framed points are disjoint, and a point of a collar determines its framed point,
  its radius and its angle.
* The rest of a band lies within the radius `21/32`, and its height is affine in the coordinate
  along the band; the slabs of different bands are disjoint, so that a point determines the band
  and the coordinate along it, and then the coordinate across it.

## Main results

* `Skein.RelKauffmanCylinder.isRelLinkParam_modelArcs`: the standard rectangles form a relative
  link.
* `Skein.RelKauffmanCylinder.isMatched_modelArcs`: it joins the framed points as the matching
  says.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ}

/-! ### The two parts of a standard band -/

/-- Where its height is affine, the standard band lies within the radius `21/32`. -/
private theorem canonBand_sq_add_sq_le_of_mid (θa θb w : ℝ) (n g : ℕ) (γ : ℝ → ℝ) {τ t : ℝ}
    (h1 : -(1 / 32) ≤ τ) (h2 : τ ≤ 33 / 32) (ht : |t| ≤ 1) :
    canonBand θa θb w n g γ (τ, t) 0 ^ 2 + canonBand θa θb w n g γ (τ, t) 1 ^ 2 ≤
      (21 / 32) ^ 2 := by
  by_cases hl : τ ≤ 1 / 16
  · rw [canonBand_sq_add_sq_of_le hl]
    nlinarith
  · by_cases hr : 15 / 16 ≤ τ
    · rw [canonBand_sq_add_sq_of_ge hr]
      nlinarith
    · exact (canonBand_sq_add_sq_lt (by linarith) (by linarith) ht).le

/-- A point of the outer part of a standard band, beyond the radius `21/32`, lies on the radial
collar of one of its two framed points. -/
private theorem canonBand_far (g g₂ : Fin (2 * n)) (hw : 0 < w) (γ : ℝ → ℝ) {τ t : ℝ}
    (ht : |t| ≤ 1) (hτ : τ < -(1 / 32) ∨ 33 / 32 < τ) :
    ∃ (f : Fin (2 * n)) (ρ φ : ℝ), 21 / 32 < ρ ∧ |φ - θ f| ≤ w ∧
      canonBand (θ g) (θ g₂) w n g γ (τ, t) 0 = ρ * Real.cos φ ∧
      canonBand (θ g) (θ g₂) w n g γ (τ, t) 1 = ρ * Real.sin φ ∧
      ((f = g ∧ ρ = 5 / 8 - τ ∧ φ = θ g - w * t) ∨
        (f = g₂ ∧ ρ = τ - 3 / 8 ∧ φ = θ g₂ + w * t)) := by
  have hwt : |w * t| ≤ w := by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le ht
  rcases hτ with hτ | hτ
  · have e := canonBand_of_le (θa := θ g) (θb := θ g₂) (w := w) (n := n) (g := g) (γ := γ)
      (τ := τ) (by linarith) t
    refine ⟨g, 5 / 8 - τ, θ g - w * t, by linarith, ?_, by rw [e]; simp, by rw [e]; simp,
      Or.inl ⟨rfl, rfl, rfl⟩⟩
    rw [sub_sub_cancel_left, abs_neg]
    exact hwt
  · have e := canonBand_of_ge (θa := θ g) (θb := θ g₂) (w := w) (n := n) (g := g) (γ := γ)
      (τ := τ) (by linarith) t
    refine ⟨g₂, τ - 3 / 8, θ g₂ + w * t, by linarith, ?_, by rw [e]; simp, by rw [e]; simp,
      Or.inr ⟨rfl, rfl, rfl⟩⟩
    rw [add_sub_cancel_left]
    exact hwt

/-- The sectors of two framed points with standard angles are disjoint. -/
private theorem IsStdAngles.eq_of_abs_sub_le (hθ : IsStdAngles θ w) {f f' : Fin (2 * n)} {φ : ℝ}
    (h : |φ - θ f| ≤ w) (h' : |φ - θ f'| ≤ w) : f = f' := by
  have a := abs_le.1 h
  have a' := abs_le.1 h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · linarith [hθ.gap f f' hlt]
  · linarith [hθ.gap f' f hlt]

/-! ### The standard bands are embedded and disjoint -/

/-- **The standard bands of the pairs of a matching are embedded and pairwise disjoint**: a
point of the band from `g` to its partner which is a point of the band from `g'` to its partner
has the same smaller framed point and the same two coordinates. -/
private theorem canonBand_inj (hθ : IsStdAngles θ w) (m : Matching n)
    {γ : Fin (2 * n) → ℝ → ℝ} (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g))
    {g g' : Fin (2 * n)} (hg : g < m.1 g) (hg' : g' < m.1 g') {τ τ' t t' : ℝ} (ht : |t| ≤ 1)
    (ht' : |t'| ≤ 1)
    (h : canonBand (θ g) (θ (m.1 g)) w n g (γ g) (τ, t) =
      canonBand (θ g') (θ (m.1 g')) w n g' (γ g') (τ', t')) :
    g = g' ∧ τ = τ' ∧ t = t' := by
  have h0 := congrArg (fun p : E3 => p 0) h
  have h1 := congrArg (fun p : E3 => p 1) h
  have h2 := congrArg (fun p : E3 => p 2) h
  simp only at h0 h1 h2
  have hw := hθ.pos
  have hw2 : w < Real.pi / 2 := by linarith [hθ.gap _ _ hg, hθ.wrap g (m.1 g)]
  have hmm : ∀ i, m.1 (m.1 i) = i := fun i => by
    have := congrArg (fun e : Equiv.Perm (Fin (2 * n)) => e i) m.2.1
    simpa using this
  have hfar : ∀ {a a₂ : Fin (2 * n)} {δ : ℝ → ℝ} {x y : ℝ}, |y| ≤ 1 →
      (x < -(1 / 32) ∨ 33 / 32 < x) →
      (21 / 32 : ℝ) ^ 2 < canonBand (θ a) (θ a₂) w n a δ (x, y) 0 ^ 2 +
        canonBand (θ a) (θ a₂) w n a δ (x, y) 1 ^ 2 := by
    intro a a₂ δ x y hy hx
    obtain ⟨f, ρ, φ, hρ, -, e0, e1, -⟩ := canonBand_far (θ := θ) a a₂ hw δ hy hx
    have e : (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq φ
    rw [e0, e1, e]
    exact pow_lt_pow_left₀ hρ (by norm_num) two_ne_zero
  by_cases hF : τ < -(1 / 32) ∨ 33 / 32 < τ
  · by_cases hF' : τ' < -(1 / 32) ∨ 33 / 32 < τ'
    · obtain ⟨f, ρ, φ, hρ, hφ, e0, e1, hcase⟩ := canonBand_far (θ := θ) g (m.1 g) hw (γ g) ht hF
      obtain ⟨f', ρ', φ', hρ', hφ', e0', e1', hcase'⟩ :=
        canonBand_far (θ := θ) g' (m.1 g') hw (γ g') ht' hF'
      have hd : |φ - φ'| < 2 * Real.pi := by
        have a := abs_le.1 hφ
        have a' := abs_le.1 hφ'
        rw [abs_lt]
        constructor <;> linarith [hθ.wrap f f', hθ.wrap f' f]
      obtain ⟨hρρ, hφφ⟩ := polar_inj (r := ρ) (r' := ρ') (by linarith) (by linarith) hd
        (by rw [← e0, ← e0']; exact h0) (by rw [← e1, ← e1']; exact h1)
      subst hφφ
      have hff : f = f' := hθ.eq_of_abs_sub_le hφ hφ'
      subst hff
      rcases hcase with ⟨ef, hρ1, hφ1⟩ | ⟨ef, hρ1, hφ1⟩ <;>
        rcases hcase' with ⟨ef', hρ2, hφ2⟩ | ⟨ef', hρ2, hφ2⟩
      · have hgg : g = g' := ef.symm.trans ef'
        subst hgg
        refine ⟨rfl, by linarith, ?_⟩
        have : w * t = w * t' := by linarith
        exact mul_left_cancel₀ hw.ne' this
      · exfalso
        have e3 : g = m.1 g' := ef.symm.trans ef'
        have e4 : m.1 g = g' := by rw [e3, hmm]
        rw [e4] at hg
        rw [← e3] at hg'
        exact lt_asymm hg hg'
      · exfalso
        have e3 : g' = m.1 g := ef'.symm.trans ef
        have e4 : m.1 g' = g := by rw [e3, hmm]
        rw [e4] at hg'
        rw [← e3] at hg
        exact lt_asymm hg hg'
      · have hgg : g = g' := m.1.injective (ef.symm.trans ef')
        subst hgg
        refine ⟨rfl, by linarith, ?_⟩
        have : w * t = w * t' := by linarith
        exact mul_left_cancel₀ hw.ne' this
    · exfalso
      rw [not_or, not_lt, not_lt] at hF'
      have hlt := hfar (a := g) (a₂ := m.1 g) (δ := γ g) ht hF
      have hle := canonBand_sq_add_sq_le_of_mid (θ g') (θ (m.1 g')) w n g' (γ g') hF'.1 hF'.2 ht'
      rw [h0, h1] at hlt
      exact absurd hle (not_le.2 hlt)
  · rw [not_or, not_lt, not_lt] at hF
    by_cases hF' : τ' < -(1 / 32) ∨ 33 / 32 < τ'
    · exfalso
      have hlt := hfar (a := g') (a₂ := m.1 g') (δ := γ g') ht' hF'
      have hle := canonBand_sq_add_sq_le_of_mid (θ g) (θ (m.1 g)) w n g (γ g) hF.1 hF.2 ht
      rw [h0, h1] at hle
      exact absurd hle (not_le.2 hlt)
    · rw [not_or, not_lt, not_lt] at hF'
      rw [canonBand_apply_two, canonBand_apply_two] at h2
      have hgg : g = g' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact (canonHeight_lt_canonHeight n hlt ⟨hF.1, hF.2⟩ ⟨hF'.1, hF'.2⟩).ne h2
        · exact (canonHeight_lt_canonHeight n hlt ⟨hF'.1, hF'.2⟩ ⟨hF.1, hF.2⟩).ne' h2
      subst hgg
      have hττ : τ = τ' := (strictMonoOn_canonHeight n g).injOn ⟨hF.1, hF.2⟩ ⟨hF'.1, hF'.2⟩ h2
      subst hττ
      exact ⟨rfl, rfl, injOn_canonBand_snd hw hw2 (hγ g hg) n g τ (abs_le.1 ht) (abs_le.1 ht') h⟩

/-! ### The standard rectangles -/

/-- The smaller points of the pairs of a matching are pairwise distinct. -/
private theorem pairLo_injective (m : Matching n) : Function.Injective (pairLo m) :=
  (Classical.choose_spec (exists_pairs m)).1

/-- Every point smaller than its partner is the smaller point of a pair. -/
private theorem exists_pairLo_eq (m : Matching n) {g : Fin (2 * n)} (h : g < m.1 g) :
    ∃ j, pairLo m j = g :=
  (Classical.choose_spec (exists_pairs m)).2.2 g h

/-- **The standard rectangles form a relative link**, whatever the twist angles are. -/
theorem isRelLinkParam_modelArcs (hθ : IsStdAngles θ w) (m : Matching n)
    {γ : Fin (2 * n) → ℝ → ℝ} (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g)) :
    IsRelLinkParam 𝓘(ℝ, E3) cyl (stdPts θ w) (fun i : Fin 0 => i.elim0)
      (modelArcs θ w m γ) := by
  have hmm : ∀ i, m.1 (m.1 i) = i := fun i => by
    have := congrArg (fun e : Equiv.Perm (Fin (2 * n)) => e i) m.2.1
    simpa using this
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, fun i => i.elim0, fun j => contMDiffOn_modelArcs m hγ j,
    fun j p hp => injective_mfderivWithin_modelArcs hθ m hγ j hp,
    fun j j' p hp p' hp' h => ?_, fun i => i.elim0, fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · obtain ⟨hgg, hττ, htt⟩ := canonBand_inj hθ m hγ (pairLo_lt m j) (pairLo_lt m j')
      (abs_le.2 hp.2) (abs_le.2 hp'.2) h
    exact ⟨pairLo_injective m hgg, Prod.ext (by linarith) htt⟩
  · exact ⟨modelArcs_mem_cyl θ w m γ j hp, modelArcs_mem_regionBoundary_iff θ w m γ j hp⟩
  · exact ⟨pairLo m j, m.1 (pairLo m j), fun t _ =>
      ⟨modelArcs_zero θ w m γ j t, modelArcs_one θ w m γ j t⟩⟩
  · rcases lt_or_gt_of_ne (m.2.2 i) with hi | hi
    · obtain ⟨j, hj⟩ := exists_pairLo_eq m (g := m.1 i) (by rw [hmm]; exact hi)
      exact ⟨j, Or.inr (by rw [modelArcs_one, hj, hmm])⟩
    · obtain ⟨j, hj⟩ := exists_pairLo_eq m hi
      exact ⟨j, Or.inl (by rw [modelArcs_zero, hj, neg_zero])⟩

/-- The standard rectangles join the framed points as the matching says. -/
theorem isMatched_modelArcs (hθ : IsStdAngles θ w) (m : Matching n)
    {γ : Fin (2 * n) → ℝ → ℝ} (hγ : ∀ g, g < m.1 g → IsTwistAngle (θ g) (θ (m.1 g)) (γ g)) :
    IsMatched (stdPts θ w) m.1 (arcSet (modelArcs θ w m γ)) :=
  ⟨modelArcs θ w m γ, isRelLinkParam_modelArcs hθ m hγ, rfl, fun j =>
    ⟨pairLo m j, by rw [modelArcs_zero, neg_zero], modelArcs_one θ w m γ j 0⟩⟩

end RelKauffmanCylinder

end Skein
