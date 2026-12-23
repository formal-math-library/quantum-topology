/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs
import Canon.Lemmas.Skein.PieceGluing
import Canon.Lemmas.Perm.CycleReversal
import Canon.Lemmas.Analysis.Seeley.Rectangle

/-!
# The closure of a relative link in the cylinder is a family of bands

A relative framed link in the cylinder whose rectangles are cones near the wall is closed up by
an outer system of rectangles: the inner and the outer rectangles together sweep out a family of
closed bands, and every inner rectangle is a lengthwise piece of one of these bands, possibly run
backwards and turned over.

## Main results

* `Skein.RelKauffmanCylinder.exists_isBandFamily_of_coned_pieces`: rectangles that are cones over
  their ends near them, each ending where its successor begins, are glued to a family of bands.
* `Skein.RelKauffmanCylinder.exists_isBandFamily_of_two_kinds`: rectangles of two kinds, whose
  ends are the arcs of a family of framed points, each arc being an end of exactly one rectangle
  of either kind, are glued to a family of bands after a direction has been chosen for each.
* `Skein.RelKauffmanCylinder.exists_closure_windows`: the closure of a coned relative link by an
  outer system.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## Rectangles that are cones over their ends -/

/-- The cone over a smooth arc is smooth in the depth and the parameter of the arc, on the
strip. -/
theorem contDiffOn_coneArc {γ : ℝ → E3} (hγ : ContDiffOn ℝ ∞ γ (Icc (-1) 1)) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => coneArc (γ q.2) (φ q.1)) (univ ×ˢ Icc (-1) 1) := by
  unfold coneArc
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.2) (univ ×ˢ Icc (-1) 1) :=
    hγ.comp contDiff_snd.contDiffOn fun q hq => hq.2
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => 1 - φ q.1) (univ ×ˢ Icc (-1) 1) :=
    (contDiff_const.sub (hφ.comp contDiff_fst)).contDiffOn
  exact contDiffOn_const.add (h1.smul (h2.sub contDiffOn_const))

/-- A rectangle which is a cone over each of its two ends near that end, continued beyond its
ends by these cones, agrees on the strip with a smooth map of the plane. -/
theorem exists_contDiff_coned_extension {r : ℝ × ℝ → E3} {σ ρ : ℝ} (hρ : 0 < ρ)
    (hr : ContDiffOn ℝ ∞ r (Icc 0 1 ×ˢ Icc (-1) 1))
    (hcone : ∀ s ∈ Icc (0 : ℝ) ρ, ∀ t ∈ Icc (-1 : ℝ) 1,
      r (s, t) = coneArc (r (0, t)) (σ * s) ∧ r (1 - s, t) = coneArc (r (1, t)) (σ * s)) :
    ∃ g : ℝ × ℝ → E3, ContDiff ℝ ∞ g ∧
      (∀ x t, 0 ≤ x → x ≤ 1 → |t| ≤ 1 → g (x, t) = r (x, t)) ∧
      (∀ x t, x ≤ 0 → |t| ≤ 1 → g (x, t) = coneArc (r (0, t)) (σ * x)) ∧
      ∀ x t, 1 ≤ x → |t| ≤ 1 → g (x, t) = coneArc (r (1, t)) (σ * (1 - x)) := by
  classical
  set C₀ : ℝ × ℝ → E3 := fun q => coneArc (r (0, q.2)) (σ * q.1) with hC₀
  set C₁ : ℝ × ℝ → E3 := fun q => coneArc (r (1, q.2)) (σ * (1 - q.1)) with hC₁
  set F : ℝ × ℝ → E3 := fun q => if q.1 ≤ 0 then C₀ q else if q.1 ≤ 1 then r q else C₁ q
    with hF
  have hγ₀ : ContDiffOn ℝ ∞ (fun t : ℝ => r (0, t)) (Icc (-1) 1) :=
    hr.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have hγ₁ : ContDiffOn ℝ ∞ (fun t : ℝ => r (1, t)) (Icc (-1) 1) :=
    hr.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩
  have hC₀s : ContDiffOn ℝ ∞ C₀ (univ ×ˢ Icc (-1) 1) :=
    contDiffOn_coneArc hγ₀ (contDiff_const.mul contDiff_id)
  have hC₁s : ContDiffOn ℝ ∞ C₁ (univ ×ˢ Icc (-1) 1) :=
    contDiffOn_coneArc hγ₁ (contDiff_const.mul (contDiff_const.sub contDiff_id))
  set ρ₁ := min ρ (1 / 2) with hρ₁def
  have hρ₁ : 0 < ρ₁ := lt_min hρ (by norm_num)
  have hρ₁ρ : ρ₁ ≤ ρ := min_le_left _ _
  have hρ₁h : ρ₁ ≤ 1 / 2 := min_le_right _ _
  have hF₀ : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-1 : ℝ) 1 → q.1 < ρ₁ → F q = C₀ q := by
    intro q hq hx
    simp only [hF]
    split_ifs with h0 h1
    · rfl
    · exact (hcone q.1 ⟨(not_le.1 h0).le, hx.le.trans hρ₁ρ⟩ q.2 hq).1
    · exfalso; linarith [not_le.1 h1]
  have hF₁ : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-1 : ℝ) 1 → 1 - ρ₁ < q.1 → F q = C₁ q := by
    intro q hq hx
    simp only [hF]
    split_ifs with h0 h1
    · exfalso; linarith
    · have := (hcone (1 - q.1) ⟨by linarith, by linarith⟩ q.2 hq).2
      rw [sub_sub_cancel] at this
      exact this
    · rfl
  have hFr : ∀ q : ℝ × ℝ, 0 < q.1 → q.1 ≤ 1 → F q = r q := by
    intro q h0 h1
    simp only [hF, if_neg (not_le.2 h0), if_pos h1]
  have hFs : ContDiffOn ℝ ∞ F (univ ×ˢ Icc (-1) 1) := by
    refine contDiffOn_of_locally_contDiffOn fun q hq => ?_
    rcases lt_or_ge q.1 ρ₁ with hx | hx
    · refine ⟨{q | q.1 < ρ₁}, isOpen_lt continuous_fst continuous_const, hx, ?_⟩
      exact (hC₀s.mono inter_subset_left).congr fun q' hq' => hF₀ q' hq'.1.2 hq'.2
    · rcases lt_or_ge (1 - ρ₁) q.1 with hx' | hx'
      · refine ⟨{q | 1 - ρ₁ < q.1}, isOpen_lt continuous_const continuous_fst, hx', ?_⟩
        exact (hC₁s.mono inter_subset_left).congr fun q' hq' => hF₁ q' hq'.1.2 hq'.2
      · refine ⟨{q | 0 < q.1 ∧ q.1 < 1}, (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const), ⟨by linarith, by linarith⟩, ?_⟩
        refine (hr.mono ?_).congr fun q' hq' => hFr q' hq'.2.1 hq'.2.2.le
        rintro q' ⟨⟨-, h2⟩, h3, h4⟩
        exact ⟨⟨h3.le, h4.le⟩, h2⟩
  obtain ⟨g, hg, hgF⟩ := SeeleyExtension.exists_contDiff_extension_strip F hFs
  refine ⟨g, hg, fun x t h0 h1 ht => ?_, fun x t h0 ht => ?_, fun x t h1 ht => ?_⟩
  · rw [hgF x t ht]
    rcases h0.eq_or_lt with rfl | h0'
    · simp [hF, hC₀, coneArc_zero]
    · exact hFr (x, t) h0' h1
  · rw [hgF x t ht]
    simp only [hF, if_pos h0, hC₀]
  · rw [hgF x t ht]
    rcases h1.eq_or_lt with rfl | h1'
    · simp [hF, coneArc_zero]
    · simp only [hF, hC₁, if_neg (not_le.2 (zero_lt_one.trans h1')), if_neg (not_le.2 h1')]

/-- **Gluing coned rectangles.**  Finitely many rectangles, each a cone over its two ends near
them, such that every rectangle ends where its successor begins, the successor being coned the
other way, immersed and jointly injective on the half-open rectangles, are swept out by a
family of bands of which every rectangle is a lengthwise piece. -/
theorem exists_isBandFamily_of_coned_pieces {Q : Type*} [Fintype Q] (r : Q → ℝ × ℝ → E3)
    (σ : Q → ℝ) (ν : Equiv.Perm Q) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : ∀ p, ContDiffOn ℝ ∞ (r p) (Icc 0 1 ×ˢ Icc (-1) 1))
    (himm : ∀ p, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Function.Injective (fderivWithin ℝ (r p) (Icc 0 1 ×ˢ Icc (-1) 1) q))
    (hcone : ∀ p, ∀ s ∈ Icc (0 : ℝ) ρ, ∀ t ∈ Icc (-1 : ℝ) 1,
      r p (s, t) = coneArc (r p (0, t)) (σ p * s) ∧
        r p (1 - s, t) = coneArc (r p (1, t)) (σ p * s))
    (hjoin : ∀ p, ∀ t ∈ Icc (-1 : ℝ) 1, r (ν p) (0, t) = r p (1, t))
    (hσ : ∀ p, σ (ν p) = -σ p)
    (hinj : ∀ p q x y t t', 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → |t| ≤ 1 → |t'| ≤ 1 →
      r p (x, t) = r q (y, t') → p = q ∧ x = y ∧ t = t') :
    ∃ (N : ℕ) (B : Fin N → ℝ × ℝ → E3), IsBandFamily 𝓘(ℝ, E3) B ∧
      bandSet B = ⋃ p, r p '' (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      ∀ p, ∃ (i : Fin N) (α w : ℝ), 0 < w ∧
        ∀ x t, 0 ≤ x → x ≤ 1 → |t| ≤ 1 → B i (α + w * x, t) = r p (x, t) := by
  choose g hg hg1 hg0 hg2 using fun p => exists_contDiff_coned_extension hρ (hr p) (hcone p)
  have hρ₂ : 0 < min ρ 1 := lt_min hρ one_pos
  have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hjoin' : ∀ p x t, |x| < min ρ 1 → |t| ≤ 1 → g (ν p) (x, t) = g p (1 + x, t) := by
    intro p x t hx ht
    have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
    have hx1 : |x| < 1 := hx.trans_le (min_le_right _ _)
    have hxρ : |x| < ρ := hx.trans_le (min_le_left _ _)
    rcases le_total x 0 with h0 | h0
    · rw [hg0 (ν p) x t h0 ht, hg1 p (1 + x) t (by linarith [(abs_lt.1 hx1).1]) (by linarith) ht,
        hjoin p t ht', hσ p]
      have := (hcone p (-x) ⟨by linarith, by linarith [(abs_lt.1 hxρ).1]⟩ t ht').2
      rw [sub_neg_eq_add] at this
      rw [this]
      congr 1
      ring
    · rw [hg1 (ν p) x t h0 (by linarith [(abs_lt.1 hx1).2]) ht,
        hg2 p (1 + x) t (by linarith) ht,
        (hcone (ν p) x ⟨h0, by linarith [(abs_lt.1 hxρ).2]⟩ t ht').1, hjoin p t ht', hσ p]
      congr 1
      ring
  have himm' : ∀ p x t, 0 ≤ x → x ≤ 1 → |t| ≤ 1 →
      Function.Injective (fderiv ℝ (g p) (x, t)) := by
    intro p x t h0 h1 ht
    have hmem : (x, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨h0, h1⟩, abs_le.1 ht⟩
    have hd : DifferentiableAt ℝ (g p) (x, t) :=
      ((hg p).differentiable (by simp)).differentiableAt
    rw [← hd.fderivWithin (hS _ hmem),
      fderivWithin_congr (fun q hq => hg1 p q.1 q.2 hq.1.1 hq.1.2 (abs_le.2 hq.2))
        (hg1 p x t h0 h1 ht)]
    exact himm p _ hmem
  have hinj' : ∀ p q x y t t', 0 ≤ x → x < 1 → 0 ≤ y → y < 1 → |t| ≤ 1 → |t'| ≤ 1 →
      g p (x, t) = g q (y, t') → p = q ∧ x = y ∧ t = t' := by
    intro p q x y t t' hx0 hx1 hy0 hy1 ht ht' h
    rw [hg1 p x t hx0 hx1.le ht, hg1 q y t' hy0 hy1.le ht'] at h
    exact hinj p q x y t t' hx0 hx1 hy0 hy1 ht ht' h
  obtain ⟨N, B, hB, hset, -, -, -, hwin⟩ :=
    exists_isBandFamily_of_pieces_of_windows g (fun _ => 1) ν hρ₂ hg (fun _ => one_pos)
      hjoin' himm' hinj'
  refine ⟨N, B, hB, hset.trans (iUnion_congr fun p => ?_), fun p => ?_⟩
  · refine image_congr fun q hq => ?_
    exact hg1 p q.1 q.2 hq.1.1 hq.1.2 (abs_le.2 hq.2)
  · obtain ⟨i, α, w, hw, h⟩ := hwin p
    exact ⟨i, α, w, hw, fun x t h0 h1 ht => (h x t h0 h1 ht).trans (hg1 p x t h0 h1 ht)⟩

/-! ## Directed rectangles -/

/-- The closed rectangle is carried to itself when it is run backwards and turned over. -/
theorem flip_mem {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ((1 - q.1, -q.2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩⟩

/-- A rectangle with a direction: as it is, or run backwards and turned over. -/
def dirRect (r : ℝ × ℝ → E3) (d : Bool) (q : ℝ × ℝ) : E3 :=
  if d then r (1 - q.1, -q.2) else r q

/-- The rectangle in its own direction. -/
theorem dirRect_false (r : ℝ × ℝ → E3) (q : ℝ × ℝ) : dirRect r false q = r q := by
  simp [dirRect]

/-- The rectangle run backwards and turned over. -/
theorem dirRect_true (r : ℝ × ℝ → E3) (q : ℝ × ℝ) : dirRect r true q = r (1 - q.1, -q.2) := by
  simp [dirRect]

/-- A directed rectangle is smooth on the closed rectangle. -/
theorem contDiffOn_dirRect {r : ℝ × ℝ → E3} (hr : ContDiffOn ℝ ∞ r (Icc 0 1 ×ˢ Icc (-1) 1))
    (d : Bool) : ContDiffOn ℝ ∞ (dirRect r d) (Icc 0 1 ×ˢ Icc (-1) 1) := by
  cases d
  · exact hr.congr fun q _ => dirRect_false r q
  · have h : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => r (1 - q.1, -q.2)) (Icc 0 1 ×ˢ Icc (-1) 1) :=
      hr.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd.neg).contDiffOn
        fun q hq => flip_mem hq
    exact h.congr fun q _ => dirRect_true r q

/-- A directed rectangle is immersed on the closed rectangle. -/
theorem injective_fderivWithin_dirRect {r : ℝ × ℝ → E3}
    (hr : ContDiffOn ℝ ∞ r (Icc 0 1 ×ˢ Icc (-1) 1))
    (himm : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Function.Injective (fderivWithin ℝ r (Icc 0 1 ×ˢ Icc (-1) 1) q))
    (d : Bool) (q : ℝ × ℝ) (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (fderivWithin ℝ (dirRect r d) (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  cases d
  · rw [fderivWithin_congr (fun q' _ => dirRect_false r q') (dirRect_false r q)]
    exact himm q hq
  · rw [fderivWithin_congr (fun q' _ => dirRect_true r q') (dirRect_true r q)]
    have hφ : HasFDerivAt (fun q : ℝ × ℝ => ((1 - q.1, -q.2) : ℝ × ℝ))
        (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) q := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) - q)
          (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) q := (hasFDerivAt_id q).const_sub _
      have h2 : (fun q : ℝ × ℝ => ((1 - q.1, -q.2) : ℝ × ℝ)) =
          fun q : ℝ × ℝ => (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) - q := by
        funext q'
        ext <;> simp
      rw [h2]
      exact h1
    have hD : HasFDerivWithinAt r (fderivWithin ℝ r (Icc 0 1 ×ˢ Icc (-1) 1) (1 - q.1, -q.2))
        (Icc 0 1 ×ˢ Icc (-1) 1) (1 - q.1, -q.2) :=
      ((hr.differentiableOn (by simp)) _ (flip_mem hq)).hasFDerivWithinAt
    have hc : HasFDerivWithinAt (fun q : ℝ × ℝ => r (1 - q.1, -q.2))
        ((fderivWithin ℝ r (Icc 0 1 ×ˢ Icc (-1) 1) (1 - q.1, -q.2)).comp
          (-(ContinuousLinearMap.id ℝ (ℝ × ℝ)))) (Icc 0 1 ×ˢ Icc (-1) 1) q :=
      hD.comp q hφ.hasFDerivWithinAt fun q' hq' => flip_mem hq'
    rw [hc.fderivWithin (hS q hq)]
    intro u v huv
    have h3 := himm _ (flip_mem hq) huv
    simpa using h3

/-- A directed rectangle is a cone over its ends where the rectangle is. -/
theorem dirRect_coned {r : ℝ × ℝ → E3} {σ ρ : ℝ}
    (hcone : ∀ s ∈ Icc (0 : ℝ) ρ, ∀ t ∈ Icc (-1 : ℝ) 1,
      r (s, t) = coneArc (r (0, t)) (σ * s) ∧ r (1 - s, t) = coneArc (r (1, t)) (σ * s))
    (d : Bool) : ∀ s ∈ Icc (0 : ℝ) ρ, ∀ t ∈ Icc (-1 : ℝ) 1,
      dirRect r d (s, t) = coneArc (dirRect r d (0, t)) (σ * s) ∧
        dirRect r d (1 - s, t) = coneArc (dirRect r d (1, t)) (σ * s) := by
  intro s hs t ht
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  cases d
  · simp only [dirRect_false]
    exact hcone s hs t ht
  · simp only [dirRect_true, sub_zero, sub_self, sub_sub_cancel]
    exact ⟨(hcone s hs (-t) ht').2, (hcone s hs (-t) ht').1⟩

/-! ## Rectangles of two kinds -/

/-- **Closing up rectangles of two kinds.**  Finitely many rectangles of two kinds (`σ = 1` and
`σ = -1`), immersed, coned over their ends the two kinds in opposite senses, whose ends are
framed arcs `ξ i`, run through in opposite senses by the two kinds, every framed arc being an end
of a rectangle of each kind; rectangles of one kind are disjoint and embedded, rectangles of
different kinds meet only in their ends.  Then the union of the rectangles is swept out by a
family of bands, of which every rectangle is a lengthwise piece, possibly run backwards and
turned over. -/
theorem exists_isBandFamily_of_two_kinds {K ι : Type*} [Finite K] (r : K → ℝ × ℝ → E3)
    (σ : K → ℝ) (ξ : ι → ℝ → E3) {ρ : ℝ} (hρ : 0 < ρ) (hσ : ∀ q, σ q = 1 ∨ σ q = -1)
    (hr : ∀ q, ContDiffOn ℝ ∞ (r q) (Icc 0 1 ×ˢ Icc (-1) 1))
    (himm : ∀ q, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Function.Injective (fderivWithin ℝ (r q) (Icc 0 1 ×ˢ Icc (-1) 1) p))
    (hcone : ∀ q, ∀ s ∈ Icc (0 : ℝ) ρ, ∀ t ∈ Icc (-1 : ℝ) 1,
      r q (s, t) = coneArc (r q (0, t)) (σ q * s) ∧
        r q (1 - s, t) = coneArc (r q (1, t)) (σ q * s))
    (hends : ∀ q, ∃ i i', ∀ t ∈ Icc (-1 : ℝ) 1,
      r q (0, t) = ξ i (-(σ q * t)) ∧ r q (1, t) = ξ i' (σ q * t))
    (hall : ∀ i κ, κ = 1 ∨ κ = -1 →
      ∃ q, σ q = κ ∧ (r q (0, 0) = ξ i 0 ∨ r q (1, 0) = ξ i 0))
    (hsame : ∀ q q', σ q = σ q' → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, r q p = r q' p' → q = q' ∧ p = p')
    (hdiff : ∀ q q', σ q ≠ σ q' → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, r q p = r q' p' →
        (p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1))
    (hξ : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1, ξ i t = ξ j t' → i = j ∧ t = t') :
    ∃ (N : ℕ) (B : Fin N → ℝ × ℝ → E3), IsBandFamily 𝓘(ℝ, E3) B ∧
      bandSet B = ⋃ q, r q '' (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      ∀ q, ∃ (i : Fin N) (α w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ x t, 0 ≤ x → x ≤ 1 → |t| ≤ 1 → B i (α + w * x, e * t) = r q (x, t) := by
  classical
  choose i0 i1 hi using hends
  -- the directed pieces, the framed arcs at which they start, the reversal
  let rD : K × Bool → ℝ × ℝ → E3 := fun d => dirRect (r d.1) d.2
  let src : K × Bool → ι := fun d => if d.2 then i1 d.1 else i0 d.1
  let rev : K × Bool → K × Bool := fun d => (d.1, !d.2)
  have hmemσ : ∀ q : K, ∀ t ∈ Icc (-1 : ℝ) 1,
      σ q * t ∈ Icc (-1 : ℝ) 1 ∧ -(σ q * t) ∈ Icc (-1 : ℝ) 1 := by
    intro q t ht
    rcases hσ q with h | h <;> rw [h] <;> constructor <;> constructor <;>
      linarith [ht.1, ht.2]
  have hend : ∀ d : K × Bool, ∀ t ∈ Icc (-1 : ℝ) 1,
      rD d (0, t) = ξ (src d) (-(σ d.1 * t)) ∧ rD d (1, t) = ξ (src (rev d)) (σ d.1 * t) := by
    rintro ⟨q, δ⟩ t ht
    have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    cases δ
    · simp only [rD, src, rev, dirRect_false, Bool.not_false, if_true, Bool.false_eq_true,
        if_false]
      exact hi q t ht
    · simp only [rD, src, rev, dirRect_true, Bool.not_true, if_true, Bool.false_eq_true,
        if_false, sub_zero, sub_self]
      have := hi q (-t) ht'
      constructor
      · rw [this.2]
        congr 1
        ring
      · rw [this.1]
        congr 1
        ring
  have hend0 : ∀ d : K × Bool, rD d (0, 0) = ξ (src d) 0 := by
    intro d
    have := (hend d 0 ⟨by norm_num, by norm_num⟩).1
    simpa using this
  have hrD0 : ∀ d : K × Bool, rD d (0, 0) = r d.1 (if d.2 then 1 else 0, 0) := by
    rintro ⟨q, δ⟩
    cases δ <;> simp [rD, dirRect]
  -- a kind and a framed arc determine the directed piece
  have huniq : ∀ d d' : K × Bool, σ d.1 = σ d'.1 → src d = src d' → d = d' := by
    intro d d' hσd hs
    have h1 : r d.1 (if d.2 then 1 else 0, 0) = r d'.1 (if d'.2 then 1 else 0, 0) := by
      rw [← hrD0, ← hrD0, hend0, hend0, hs]
    have hm : ∀ δ : Bool, ((if δ then (1 : ℝ) else 0, (0 : ℝ)) : ℝ × ℝ) ∈
        Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      intro δ
      cases δ <;> simp
    obtain ⟨hq, hp⟩ := hsame _ _ hσd _ (hm d.2) _ (hm d'.2) h1
    have hδ : d.2 = d'.2 := by
      have := congrArg Prod.fst hp
      cases h2 : d.2 <;> cases h3 : d'.2 <;> simp [h2, h3] at this ⊢
    exact Prod.ext hq hδ
  have hex : ∀ i κ, κ = 1 ∨ κ = -1 → ∃ d : K × Bool, σ d.1 = κ ∧ src d = i := by
    intro i κ hκ
    obtain ⟨q, hq, h | h⟩ := hall i κ hκ
    · refine ⟨(q, false), hq, ?_⟩
      have := hend0 (q, false)
      rw [show rD (q, false) (0, 0) = r q (0, 0) from dirRect_false _ _, h] at this
      exact ((hξ _ _ 0 (by simp) 0 (by simp) this).1).symm
    · refine ⟨(q, true), hq, ?_⟩
      have := hend0 (q, true)
      rw [show rD (q, true) (0, 0) = r q (1, 0) from by simp [rD, dirRect], h] at this
      exact ((hξ _ _ 0 (by simp) 0 (by simp) this).1).symm
  -- the successor
  have hnegσ : ∀ q, -σ q = 1 ∨ -σ q = -1 := fun q => by
    rcases hσ q with h | h <;> simp [h]
  choose next hnext using fun d : K × Bool => hex (src (rev d)) (-σ d.1) (hnegσ d.1)
  have hrevrev : ∀ d, rev (rev d) = d := by
    rintro ⟨q, δ⟩
    simp [rev]
  have hnext_inj : Function.Injective next := by
    intro d d' h
    have h1 : σ d.1 = σ d'.1 := by
      have h2 := (hnext d).1
      have h3 := (hnext d').1
      rw [h] at h2
      linarith
    have h2 : src (rev d) = src (rev d') := by rw [← (hnext d).2, ← (hnext d').2, h]
    have := huniq (rev d) (rev d') h1 h2
    rw [← hrevrev d, ← hrevrev d', this]
  let ν : Equiv.Perm (K × Bool) :=
    Equiv.ofBijective next (Finite.injective_iff_bijective.1 hnext_inj)
  have hν : ∀ d, ν d = next d := fun d => rfl
  have hconj : ∀ d, rev (ν (rev (ν d))) = d := by
    intro d
    have h1 := hnext d
    have h2 := hnext (rev (next d))
    have h3 : next (rev (next d)) = rev d := by
      refine huniq _ _ ?_ ?_
      · rw [h2.1]
        show -σ (next d).1 = σ d.1
        rw [h1.1, neg_neg]
      · rw [h2.2, hrevrev, h1.2]
    rw [hν, hν, h3, hrevrev]
  have hfix : ∀ d, rev d ≠ d := by
    rintro ⟨q, δ⟩ h
    simp [rev] at h
  have hσne : ∀ q, σ q ≠ -σ q := by
    intro q h
    rcases hσ q with h' | h' <;> rw [h'] at h <;> norm_num at h
  have hodd : ∀ d, rev d ≠ ν d := by
    intro d h
    have h1 := (hnext d).1
    rw [← hν, ← h] at h1
    exact hσne d.1 h1
  obtain ⟨P, hPν, hPrev⟩ := Equiv.Perm.exists_section_of_reversal ν rev hrevrev hconj hfix hodd
  have hbool : ∀ a b : Bool, ¬a = b → b = !a := by decide
  have hneg : ∀ a b : ℝ, a = 1 ∨ a = -1 → b = 1 ∨ b = -1 → a ≠ b → -b = a := by
    rintro a b (rfl | rfl) (rfl | rfl) h
    · exact absurd rfl h
    · norm_num
    · rfl
    · exact absurd rfl h
  -- the parameter of the rectangle under a point of a directed piece
  let u : Bool → ℝ × ℝ → ℝ × ℝ := fun δ q => if δ then (1 - q.1, -q.2) else q
  have hu : ∀ (d : K × Bool) (q : ℝ × ℝ), rD d q = r d.1 (u d.2 q) := by
    rintro ⟨k, δ⟩ q
    cases δ <;> simp [rD, u, dirRect]
  have huS : ∀ (δ : Bool) (q : ℝ × ℝ), q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      u δ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro δ q hq
    cases δ
    · simpa [u] using hq
    · simpa [u] using flip_mem hq
  have hjoinP : ∀ p : {d : K × Bool // d ∈ P}, ∀ t ∈ Icc (-1 : ℝ) 1,
      rD (ν.subtypePerm hPν p).1 (0, t) = rD p.1 (1, t) := by
    intro p t ht
    rw [Equiv.Perm.subtypePerm_apply]
    have h1 := (hend (ν p.1) t ht).1
    have h2 := (hend p.1 t ht).2
    rw [h1, h2, hν, (hnext p.1).1, (hnext p.1).2]
    congr 1
    ring
  have hinjP : ∀ (p q : {d : K × Bool // d ∈ P}) (x y t t' : ℝ), 0 ≤ x → x < 1 → 0 ≤ y →
      y < 1 → |t| ≤ 1 → |t'| ≤ 1 → rD p.1 (x, t) = rD q.1 (y, t') → p = q ∧ x = y ∧ t = t' := by
    intro p q x y t t' hx0 hx1 hy0 hy1 ht ht' h
    have hxS : ((x, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨hx0, hx1.le⟩, abs_le.1 ht⟩
    have hyS : ((y, t') : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨hy0, hy1.le⟩, abs_le.1 ht'⟩
    have h' := h
    rw [hu, hu] at h'
    by_cases hσeq : σ p.1.1 = σ q.1.1
    · obtain ⟨hk, huu⟩ := hsame _ _ hσeq _ (huS _ _ hxS) _ (huS _ _ hyS) h'
      by_cases hδ : p.1.2 = q.1.2
      · refine ⟨Subtype.ext (Prod.ext hk hδ), ?_⟩
        rw [hδ] at huu
        cases hq2 : q.1.2 <;> simp [u, hq2] at huu
        · exact huu
        · exact ⟨by linarith [huu.1], by linarith [huu.2]⟩
      · exfalso
        have hqp : q.1 = rev p.1 := by
          exact Prod.ext hk.symm (hbool _ _ hδ)
        have hq := q.2
        rw [hqp] at hq
        exact (hPrev p.1).1 hq p.2
    · exfalso
      obtain ⟨hx', hy'⟩ := hdiff _ _ hσeq _ (huS _ _ hxS) _ (huS _ _ hyS) h'
      have hx0' : x = 0 := by
        cases h1 : p.1.2 <;> simp [u, h1] at hx' <;> rcases hx' with h2 | h2 <;> linarith
      have hy0' : y = 0 := by
        cases h1 : q.1.2 <;> simp [u, h1] at hy' <;> rcases hy' with h2 | h2 <;> linarith
      rw [hx0', hy0', (hend p.1 t (abs_le.1 ht)).1, (hend q.1 t' (abs_le.1 ht')).1] at h
      have hsrc : src p.1 = src q.1 :=
        (hξ _ _ _ (hmemσ _ _ (abs_le.1 ht)).2 _ (hmemσ _ _ (abs_le.1 ht')).2 h).1
      have h3 : next (rev q.1) = p.1 := by
        refine huniq _ _ ?_ ?_
        · rw [(hnext (rev q.1)).1]
          exact hneg _ _ (hσ p.1.1) (hσ q.1.1) hσeq
        · rw [(hnext (rev q.1)).2, hrevrev, hsrc]
      have h4 : rev q.1 ∈ P := by
        rw [← hPν, hν, h3]
        exact p.2
      exact (hPrev q.1).1 h4 q.2
  have : Fintype {d : K × Bool // d ∈ P} := Fintype.ofFinite _
  obtain ⟨N, B, hB, hset, hwin⟩ := exists_isBandFamily_of_coned_pieces
    (fun p : {d : K × Bool // d ∈ P} => rD p.1) (fun p => σ p.1.1) (ν.subtypePerm hPν) hρ
    (fun p => contDiffOn_dirRect (hr p.1.1) p.1.2)
    (fun p => injective_fderivWithin_dirRect (hr p.1.1) (himm p.1.1) p.1.2)
    (fun p => dirRect_coned (hcone p.1.1) p.1.2) hjoinP (fun p => (hnext p.1).1) hinjP
  refine ⟨N, B, hB, ?_, ?_⟩
  · rw [hset]
    ext z
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨p, q, hq, rfl⟩
      exact ⟨p.1.1, u p.1.2 q, huS _ _ hq, (hu p.1 q).symm⟩
    · rintro ⟨k, q, hq, rfl⟩
      by_cases hk : (k, false) ∈ P
      · exact ⟨⟨(k, false), hk⟩, q, hq, dirRect_false _ _⟩
      · have hk' : (k, true) ∈ P := (hPrev (k, false)).2 hk
        refine ⟨⟨(k, true), hk'⟩, (1 - q.1, -q.2), flip_mem hq, ?_⟩
        simp [rD, dirRect]
  · intro k
    by_cases hk : (k, false) ∈ P
    · obtain ⟨i, α, w, hw, hwin'⟩ := hwin ⟨(k, false), hk⟩
      refine ⟨i, α, w, 1, hw.ne', by simp, fun x t h0 h1 ht => ?_⟩
      rw [one_mul, hwin' x t h0 h1 ht]
      exact dirRect_false _ _
    · have hk' : (k, true) ∈ P := (hPrev (k, false)).2 hk
      obtain ⟨i, α, w, hw, hwin'⟩ := hwin ⟨(k, true), hk'⟩
      refine ⟨i, α + w, -w, -1, neg_ne_zero.2 hw.ne', by simp, fun x t h0 h1 ht => ?_⟩
      have := hwin' (1 - x) (-t) (by linarith) (by linarith) (by rwa [abs_neg])
      have e1 : α + w + -w * x = α + w * (1 - x) := by ring
      rw [e1, neg_one_mul, this]
      simp [rD, dirRect]

/-! ## The closure of a coned relative link by an outer system -/

/-- **The closure of the rectangles is a family of bands, with the inner rectangles as
windows.**  The rectangles of a coned relative link of the cylinder and the rectangles of an
outer system are swept out by a family of bands, and every rectangle of the link is a lengthwise
piece of one of the bands, up to an affine change of the lengthwise parameter and possibly a
reflection across the band. -/
theorem exists_closure_windows {n k m : ℕ} (ξ : Fin (2 * n) → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) (m' : Equiv.Perm (Fin (2 * n))) {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : 0 < ε') {c : Fin n → ℝ × ℝ → E3} (hc : IsOuterSystem ε' ξ m' c)
    {b : Fin k → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}
    (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (ha : IsConed ε a) :
    ∃ (N : ℕ) (B : Fin N → ℝ × ℝ → E3), IsBandFamily 𝓘(ℝ, E3) B ∧
      bandSet B = arcSet a ∪ arcSet c ∧
      ∀ j, ∃ (i : Fin N) (α w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ x t, 0 ≤ x → x ≤ 1 → |t| ≤ 1 → B i (α + w * x, e * t) = a j (x, t) := by
  obtain ⟨-, -, hξinj, hξbd⟩ := hξ
  obtain ⟨hcS, hcI, hcInj, hcN, hcEnds, hcAll, hcCone⟩ := hc
  obtain ⟨-, -, haS, haI, haInj, -, haN, haEnds, haAll⟩ := h
  -- the rectangles of both kinds, and their kinds
  set r : Fin m ⊕ Fin n → ℝ × ℝ → E3 := Sum.elim a c with hr
  set σ : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun _ => -1) with hσ
  have h1 : ∀ q, σ q = 1 ∨ σ q = -1 := by
    rintro (j | j) <;> simp [hσ]
  have h2 : ∀ q, ContDiffOn ℝ ∞ (r q) (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rintro (j | j)
    · exact contMDiffOn_iff_contDiffOn.1 (haS j)
    · exact hcS j
  have h3 : ∀ q, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Function.Injective (fderivWithin ℝ (r q) (Icc 0 1 ×ˢ Icc (-1) 1) p) := by
    rintro (j | j) p hp
    · have := haI j p hp
      rwa [mfderivWithin_eq_fderivWithin] at this
    · exact hcI j p hp
  have h4 : ∀ q, ∀ s ∈ Icc (0 : ℝ) (min ε ε'), ∀ t ∈ Icc (-1 : ℝ) 1,
      r q (s, t) = coneArc (r q (0, t)) (σ q * s) ∧
        r q (1 - s, t) = coneArc (r q (1, t)) (σ q * s) := by
    rintro (j | j) s hs t ht
    · simp only [hr, hσ, Sum.elim_inl, one_mul]
      exact ha j s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ t ht
    · simp only [hr, hσ, Sum.elim_inr, neg_one_mul]
      exact hcCone j s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩ t ht
  have h5 : ∀ q, ∃ i i', ∀ t ∈ Icc (-1 : ℝ) 1,
      r q (0, t) = ξ i (-(σ q * t)) ∧ r q (1, t) = ξ i' (σ q * t) := by
    rintro (j | j)
    · obtain ⟨i, i', hi⟩ := haEnds j
      refine ⟨i, i', fun t ht => ?_⟩
      simp only [hr, hσ, Sum.elim_inl, one_mul]
      exact hi t ht
    · obtain ⟨i, hi⟩ := hcEnds j
      refine ⟨i, m' i, fun t ht => ?_⟩
      simp only [hr, hσ, Sum.elim_inr, neg_one_mul, neg_neg]
      exact hi t ht
  have h6 : ∀ i (κ : ℝ), κ = 1 ∨ κ = -1 →
      ∃ q, σ q = κ ∧ (r q (0, 0) = ξ i 0 ∨ r q (1, 0) = ξ i 0) := by
    rintro i κ (rfl | rfl)
    · obtain ⟨j, hj⟩ := haAll i
      exact ⟨Sum.inl j, rfl, hj⟩
    · obtain ⟨j, hj⟩ := hcAll i
      exact ⟨Sum.inr j, rfl, hj⟩
  have h7 : ∀ q q', σ q = σ q' → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, r q p = r q' p' → q = q' ∧ p = p' := by
    rintro (j | j) (j' | j') hσq p hp p' hp' hpp
    · obtain ⟨rfl, rfl⟩ := haInj j j' p hp p' hp' hpp
      exact ⟨rfl, rfl⟩
    · simp only [hσ, Sum.elim_inl, Sum.elim_inr] at hσq
      norm_num at hσq
    · simp only [hσ, Sum.elim_inl, Sum.elim_inr] at hσq
      norm_num at hσq
    · obtain ⟨rfl, rfl⟩ := hcInj j j' p hp p' hp' hpp
      exact ⟨rfl, rfl⟩
  have key : ∀ j j', ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a j p = c j' p' →
        (p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1) := by
    intro j j' p hp p' hp' hpp
    have hp'01 : p'.1 = 0 ∨ p'.1 = 1 := hcN j' p' hp' (hpp ▸ (haN j p hp).1)
    refine ⟨?_, hp'01⟩
    rw [← (haN j p hp).2, hpp]
    obtain ⟨i, hi⟩ := hcEnds j'
    rcases hp'01 with h0 | h0
    · have e : p' = (0, p'.2) := Prod.ext h0 rfl
      rw [e, (hi p'.2 hp'.2).1]
      exact hξbd i _ hp'.2
    · have e : p' = (1, p'.2) := Prod.ext h0 rfl
      rw [e, (hi p'.2 hp'.2).2]
      exact hξbd (m' i) _ ⟨by linarith [hp'.2.2], by linarith [hp'.2.1]⟩
  have h8 : ∀ q q', σ q ≠ σ q' → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, r q p = r q' p' →
        (p.1 = 0 ∨ p.1 = 1) ∧ (p'.1 = 0 ∨ p'.1 = 1) := by
    rintro (j | j) (j' | j') hσq p hp p' hp' hpp
    · exact absurd rfl hσq
    · exact key j j' p hp p' hp' hpp
    · exact (key j' j p' hp' p hp hpp.symm).symm
    · exact absurd rfl hσq
  obtain ⟨N, B, hB, hset, hwin⟩ :=
    exists_isBandFamily_of_two_kinds r σ ξ (lt_min hε hε') h1 h2 h3 h4 h5 h6 h7 h8 hξinj
  refine ⟨N, B, hB, ?_, fun j => hwin (Sum.inl j)⟩
  rw [hset]
  ext z
  simp only [mem_iUnion, mem_image, mem_union, arcSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨(j | j), p, hp, rfl⟩
    · exact Or.inl ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩
    · exact Or.inr ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩
  · rintro (⟨j, s, t, h0, h1, ht, rfl⟩ | ⟨j, s, t, h0, h1, ht, rfl⟩)
    · exact ⟨Sum.inl j, (s, t), ⟨⟨h0, h1⟩, abs_le.1 ht⟩, rfl⟩
    · exact ⟨Sum.inr j, (s, t), ⟨⟨h0, h1⟩, abs_le.1 ht⟩, rfl⟩

end RelKauffmanCylinder

end Skein
