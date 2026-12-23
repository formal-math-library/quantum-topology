/-
Moving one window of a framed link of an open subset of a normed space.
-/
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.WindowReplacement

/-!
# Moving a window of a framed link of an open subset

Let a framed link `K` of an open subset `U` of a normed space be swept out by bands, and let a
rectangle moving in `U` be, at the time `0`, a lengthwise window of one of the bands.  If the
rectangle does not move near its two ends and stays immersed, embedded and away from the rest of
the link, then `K` is joined by an isotopy of bands to the framed link of `U` obtained by
replacing the window by the rectangle at the time `1`.  This is
`Skein.WindowReplacement.exists_isBandDeformation` for one window, carried to the open subset.

## Main results

* `Skein.FramedLink.exists_bandIsotopic_of_window`.
-/

open Set Function

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Moving a window of a framed link of an open subset.**  Let the framed link `K` of the open
subset `U` of a normed space be swept out by the bands `b`, and let the rectangles `A (u, ·)` on
`[0, 1] × [-1, 1]`, depending smoothly on `u`, be at `u = 0` a lengthwise window of the band
`b i₀`.  Suppose that the rectangles do not depend on `u` near their two ends and that for every
`u` in `[0, 1]` they lie in `U`, are immersed and embedded, and meet the link only in points of
the window.  Then `K` is joined by an isotopy of bands to a framed link whose set is that of `K`
without the window, together with the rectangle at `u = 1`. -/
theorem FramedLink.exists_bandIsotopic_of_window {U : TopologicalSpace.Opens V} {N : ℕ}
    {b : Fin N → ℝ × ℝ → U} (hb : IsBandFamily 𝓘(ℝ, V) b) {K : FramedLink 𝓘(ℝ, V) U}
    (hK : (K : Set U) = bandSet b) (i₀ : Fin N) (A : ℝ × ℝ × ℝ → V) (hA : ContDiff ℝ ∞ A)
    {ε : ℝ} (hε : 0 < ε) {α w e : ℝ} (hw : w ≠ 0) (he : |e| = 1)
    (hAU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, A (u, p) ∈ U)
    (hwin : ∀ x t, 0 ≤ x → x ≤ 1 → |t| ≤ 1 → (b i₀ (α + w * x, e * t) : V) = A (0, x, t))
    (hend : ∀ u x t, 0 ≤ x → x ≤ 1 → x ≤ ε ∨ 1 - ε ≤ x → |t| ≤ 1 → A (u, x, t) = A (0, x, t))
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Injective (fderiv ℝ (fun q : ℝ × ℝ => A (u, q)) p))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1,
      InjOn (fun q : ℝ × ℝ => A (u, q)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hrest : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ i s t,
      |t| ≤ 1 → (b i (s, t) : V) = A (u, p) →
        ∃ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (b i (s, t) : V) = A (0, p')) :
    ∃ K' : FramedLink 𝓘(ℝ, V) U, K.BandIsotopic K' ∧
      Subtype.val '' (K' : Set U) =
        (Subtype.val '' (K : Set U) \
            (fun q : ℝ × ℝ => A (0, q)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
          (fun q : ℝ × ℝ => A (1, q)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  classical
  set B : Fin N → ℝ × ℝ → V := fun i p => (b i p : V) with hBdef
  have hB : IsBandFamily 𝓘(ℝ, V) B := hb.subtype_val
  have hKB : Subtype.val '' (K : Set U) = bandSet B := by
    rw [hK]
    exact image_val_bandSet fun _ _ _ _ => rfl
  obtain ⟨G, hG, hset⟩ := WindowReplacement.exists_isBandDeformation hB (fun _ : Fin 1 => A)
    (fun _ => hA) hε (fun _ => i₀) (fun _ => α) (fun _ => w) (fun _ => e) (fun _ => hw)
    (fun _ => he) (fun _ x t hx0 hx1 ht => hwin x t hx0 hx1 ht)
    (fun _ u x t hx0 hx1 hx ht => hend u x t hx0 hx1 hx ht)
    (fun u hu _ p hp => himm u hu p hp)
    (fun u hu j j' p hp p' hp' h => ⟨Subsingleton.elim _ _, hinj u hu hp hp' h⟩)
    (fun u hu _ p hp i s t ht h => by
      obtain ⟨p', hp', h'⟩ := hrest u hu p hp i s t ht h
      exact ⟨0, p', hp', h'⟩)
  have hset' : ∀ u ∈ Icc (0 : ℝ) 1, bandSet (G u) =
      (bandSet B \ (fun q : ℝ × ℝ => A (0, q)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∪
        (fun q : ℝ × ℝ => A (u, q)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    intro u hu
    rw [hset u hu, iUnion_const, iUnion_const]
  have hW0 : (fun q : ℝ × ℝ => A (0, q)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ bandSet B := by
    rintro _ ⟨⟨x, t⟩, ⟨⟨hx0, hx1⟩, ht⟩, rfl⟩
    refine ⟨i₀, α + w * x, e * t, ?_, hwin x t hx0 hx1 (abs_le.2 ht)⟩
    rw [abs_mul, he, one_mul]
    exact abs_le.2 ht
  have hBU : bandSet B ⊆ U := by
    rintro _ ⟨i, s, t, -, rfl⟩
    exact (b i (s, t)).2
  obtain ⟨G', hG'sm, hG'band, hG'0, hG'1⟩ := exists_bands_opens_of_family (U := U) hG.1 hG.2
    (fun u hu i s t ht => by
      have hmem : G u i (s, t) ∈ bandSet (G u) := ⟨i, s, t, ht, rfl⟩
      rw [hset' u hu] at hmem
      rcases hmem with h | ⟨p, hp, h⟩
      · exact hBU h.1
      · rw [← h]
        exact hAU u hu p hp)
  have e0 : Subtype.val '' bandSet (G' 0) = Subtype.val '' (K : Set U) := by
    refine (image_val_bandSet (U := (U : Set V)) hG'0).trans ?_
    rw [hset' 0 ⟨le_rfl, zero_le_one⟩, sdiff_union_of_subset hW0, hKB]
  refine ⟨⟨bandSet (G' 1), N, G' 1, hG'band 1, rfl⟩,
    ⟨N, G', hG'sm, fun u _ => hG'band u, ?_, rfl⟩, ?_⟩
  · exact (Subtype.val_injective.image_injective e0).symm
  · refine (image_val_bandSet (U := (U : Set V)) hG'1).trans ?_
    rw [hset' 1 ⟨zero_le_one, le_rfl⟩, hKB]

end Skein
