/-
The straight pair of the two-strand twist lemma as a pair of strips in a chart.
-/
import Canon.Lemmas.Skein.TwoStrand.PairChart

/-!
# The straight pair as a pair of strips in a chart

Let `c` be a chart of an open subset `U` of `ℝ³` which agrees with a map `χ` of `ℝ³` on a set
which contains the solid cylinder of half-length `δ` and radius `ρ`.

* `Skein.TwoStrand.isPairPicture_straightPair`: a family of bands of `U` two of whose bands
  run through the image of the cylinder as the two straight strips, and which meets the image
  of the cylinder in the image of the straight pair, crosses the chart in the straight pair, in
  the sense of `Skein.StripTube.IsPairPicture`.
-/

open Set

noncomputable section

namespace Skein.TwoStrand

open StripTube

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {Z : Set (EuclideanSpace ℝ (Fin 3))}
  {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {c : EuclideanSpace ℝ (Fin 3) → U} {n : ℕ} {b : Fin n → ℝ × ℝ → U}

/-- The point of the cylinder coordinates at the height `y` with the cross-section coordinate
`h + s w` is the point of the straight strip along `p 1 = h` with the parameters `(y, s)`. -/
theorem pt_ofReal_add_mul (h w y s : ℝ) :
    pt y ((h : ℂ) + (s : ℂ) * (w : ℂ)) = TwoStrand.strip h w (y, s) := by
  ext i
  fin_cases i
  · rfl
  · simp [pt, TwoStrand.strip, mul_comm]
  · simp [pt, TwoStrand.strip]

/-- **The straight pair as a pair picture.**  A family of bands of an open subset of `ℝ³`
whose bands `i₁`, `i₂` run through the image of the cylinder as the two straight strips
crosses the chart in the straight pair. -/
theorem isPairPicture_straightPair (hcχ : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p)
    {h w δ ρ : ℝ} (hw : 0 < w) (hwh : w < h) (hρ : h + w ≤ ρ) (hcyl : cylinder δ ρ ⊆ Z)
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0)
    (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) = χ (TwoStrand.strip h w (t, s)))
    (hwin₂ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
        χ (TwoStrand.strip (-h) w (t, s)))
    (hin : Subtype.val '' bandSet b ∩ χ '' cylinder δ ρ = χ '' straightPair h w δ) :
    IsPairPicture c δ ρ b ![i₁, i₂] ![t₁, t₂] ![c₁, c₂] ![e₁, e₂] (pairCentre (fun _ => h) 0)
      (pairWidth (fun _ => w) 0) := by
  have hh : 0 < h := hw.trans hwh
  have hρ0 : 0 ≤ ρ := by linarith
  have hsub : straightPair h w δ ⊆ Z := (straightPair_subset_cylinder hρ).trans hcyl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fin.forall_fin_two.2 ⟨hc₁, hc₂⟩
  · exact Fin.forall_fin_two.2 ⟨he₁, he₂⟩
  · intro k y _
    rw [norm_pairCentre, norm_pairWidth, abs_of_pos hh, abs_of_pos hw]
    exact hρ
  · intro y _ hcon
    rw [pairCentre_zero_zero, pairCentre_zero_one, ← Complex.ofReal_neg,
      Complex.ofReal_inj] at hcon
    linarith
  · intro k y hy s hs
    have hy' : |y| ≤ δ := abs_le.2 hy
    have hs' : |s| ≤ 1 := abs_le.2 hs
    refine Subtype.ext ?_
    fin_cases k
    · show (b i₁ (t₁ + c₁ * y, e₁ * s) : EuclideanSpace ℝ (Fin 3)) =
        c (pt y (pairCentre (fun _ => h) 0 0 y + s * pairWidth (fun _ => w) 0 0 y))
      rw [pairCentre_zero_zero, pairWidth_zero, pt_ofReal_add_mul, hwin₁ y hy s hs,
        hcχ _ (hsub (strip_mem_straightPair hw.le hwh.le hy' hs'))]
    · show (b i₂ (t₂ + c₂ * y, e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
        c (pt y (pairCentre (fun _ => h) 0 1 y + s * pairWidth (fun _ => w) 0 1 y))
      rw [pairCentre_zero_one, pairWidth_zero, ← Complex.ofReal_neg, pt_ofReal_add_mul,
        hwin₂ y hy s hs, hcχ _ (hsub (strip_neg_mem_straightPair hw.le hwh.le hy' hs'))]
  · have hS : (⋃ k, StripTube.strip (pairCentre (fun _ => h) 0 k) (pairWidth (fun _ => w) 0 k)) ∩
        slab (Icc (-δ) δ) = straightPair h w δ :=
      (straightPair_eq_pairStrips hw hwh).symm
    rw [hS, ← cylinder_eq_cyl hρ0]
    exact (inter_image_eq_iff_val hcχ hcyl hsub).2 hin

end Skein.TwoStrand
