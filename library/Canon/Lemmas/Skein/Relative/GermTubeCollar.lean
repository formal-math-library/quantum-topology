/-
Families of relative framed links from families of germs which keep the collars.
-/
import Canon.Lemmas.Skein.Fibred.Shear
import Canon.Lemmas.Skein.Relative.FamilyTrans
import Canon.Lemmas.Skein.Relative.GermTube

/-!
# Families of germs which keep the collars

A family of germs of relative framed links (`Skein.IsRelLinkParamOn` of width `0`) is narrowed to
a family of relative framed links by one taper (`Skein.exists_isTaper_isRelFamily_narrow`).  This
file proves a form of this statement for a family of germs which starts at a narrowing of a given
parametrised link and does not move its collars: the family of links can then be taken to start
at the given link itself, with its bands of full width, and to keep the collars of half the size
at all times.

## Main results

* `Skein.exists_isRelFamily_of_germ_family_of_collar`: a family of germs which starts at a
  narrowing of a parametrised relative framed link and keeps its collars of size `δ` is, after
  narrowing, the second half of a family of relative framed links which starts at the link and
  keeps its collars of size `δ / 2`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}

/-- **A family of germs which keeps the collars, made a family of links from a given link.**
Let `(b u, a u)` be a jointly smooth family of germs of relative framed links with collars of
size `δ`, for `u ∈ [0, 1]`, and `(b₀, a₀)` a parametrisation of a relative framed link such that
the germ of the time `0` has the closed bands `b₀` and the rectangles of `a₀` narrowed by a width
function `w₁` which is `1` on the collars, and such that at all times the rectangles `a u` agree
with `a₀` on the collars.  Then there are a width `c > 0`, a positive smooth width function `w`
and a family of relative framed links which starts at `(b₀, a₀)`, ends at the closed bands of
`b 1` of width `c` and the rectangles of `a 1` narrowed by `w`, and whose rectangles agree with
`a₀` on the collars of size `δ / 2` at all times. -/
theorem exists_isRelFamily_of_germ_family_of_collar {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W}
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, IsRelLinkParamOn I N ξ δ 0 (b u) (a u))
    {b₀ : Fin n → ℝ × ℝ → W} {a₀ : Fin m → ℝ × ℝ → W} (h0 : IsRelLinkParam I N ξ b₀ a₀)
    {w₁ : ℝ → ℝ} (ht₁ : IsTaper 1 w₁) (hw₁ : ∀ σ, σ ≤ δ ∨ 1 - δ ≤ σ → w₁ σ = 1)
    (hb0 : b 0 = b₀)
    (ha0 : ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a 0 j q = a₀ j (q.1, w₁ q.1 * q.2))
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, σ ≤ δ ∨ 1 - δ ≤ σ →
      ∀ t ∈ Icc (-1 : ℝ) 1, a u j (σ, t) = a₀ j (σ, t)) :
    ∃ (c : ℝ) (w : ℝ → ℝ) (b' : ℝ → Fin n → ℝ × ℝ → W) (a' : ℝ → Fin m → ℝ × ℝ → W),
      0 < c ∧ ContDiff ℝ ∞ w ∧ (∀ σ ∈ Icc (0 : ℝ) 1, 0 < w σ) ∧
      IsRelFamily I N ξ b' a' ∧ b' 0 = b₀ ∧ a' 0 = a₀ ∧
      (∀ i q, b' 1 i q = b 1 i (q.1, c * q.2)) ∧
      (∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' 1 j q = a 1 j (q.1, w q.1 * q.2)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, σ ≤ δ / 2 ∨ 1 - δ / 2 ≤ σ →
        ∀ t ∈ Icc (-1 : ℝ) 1, a' u j (σ, t) = a₀ j (σ, t) := by
  obtain ⟨ε, hε, hon⟩ := exists_pos_forall_isRelLinkParamOn hb ha hδ hg
  obtain ⟨f, hf, hf0, hf1, hfone, hfl, hfr⟩ :=
    Fibred.exists_contDiff_cutoff (a₁ := δ / 2) (a₂ := δ) (b₂ := 1 - δ) (b₁ := 1 - δ / 2)
      (by linarith) (by linarith)
  -- the taper: the width `c` between the collars of size `δ`, `1` on those of size `δ / 2`
  set c : ℝ := min ε 1 with hc
  have hc0 : 0 < c := lt_min hε one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  set w₂ : ℝ → ℝ := fun σ => 1 - (1 - c) * f σ with hw₂
  have hw₂sm : ContDiff ℝ ∞ w₂ := contDiff_const.sub (contDiff_const.mul hf)
  have hw₂col : ∀ σ, σ ≤ δ / 2 ∨ 1 - δ / 2 ≤ σ → w₂ σ = 1 := by
    rintro σ (h | h)
    · simp [hw₂, hfl σ h]
    · simp [hw₂, hfr σ h]
  have hw₂mid : ∀ σ, δ ≤ σ → σ ≤ 1 - δ → w₂ σ = c := by
    intro σ h1 h2
    simp [hw₂, hfone σ h1 h2]
  have hw₂pos : ∀ σ, 0 < w₂ σ := by
    intro σ
    have := mul_le_mul_of_nonneg_left (hf1 σ) (sub_nonneg.2 hc1)
    simp only [hw₂]
    linarith
  have hw₂le : ∀ σ, w₂ σ ≤ 1 := by
    intro σ
    have := mul_nonneg (sub_nonneg.2 hc1) (hf0 σ)
    simp only [hw₂]
    linarith
  have ht₂ : IsTaper c w₂ := ⟨hc0, hc1, hw₂sm, fun σ _ => hw₂pos σ, fun σ _ => hw₂le σ,
    hw₂col 0 (Or.inl (by linarith)), hw₂col 1 (Or.inr (by linarith))⟩
  -- the second family: the germs narrowed by the taper
  have hfam₂ : IsRelFamily I N ξ (fun u => thinBand c (b u))
      fun u => narrowArc (fun _ => w₂) (a u) := by
    refine ⟨fun i => ?_, fun j => ?_, fun u hu => ?_⟩
    · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((q.1, (q.2.1, c * q.2.2)) : ℝ × ℝ × ℝ) :=
        contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.mul contDiff_snd.snd))
      have h2 : (fun q : ℝ × ℝ × ℝ => thinBand c (b q.1) i q.2) =
          (fun q : ℝ × ℝ × ℝ => b q.1 i q.2) ∘
            fun q : ℝ × ℝ × ℝ => ((q.1, (q.2.1, c * q.2.2)) : ℝ × ℝ × ℝ) := by
        funext q
        simp [thinBand, widthAffine]
      rw [h2]
      exact (hb i).comp h1.contMDiff
    · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
          ((q.1, (q.2.1, w₂ q.2.1 * q.2.2)) : ℝ × ℝ × ℝ) :=
        contDiff_fst.prodMk (contDiff_snd.fst.prodMk
          ((hw₂sm.comp contDiff_snd.fst).mul contDiff_snd.snd))
      have h2 : MapsTo (fun q : ℝ × ℝ × ℝ => ((q.1, (q.2.1, w₂ q.2.1 * q.2.2)) : ℝ × ℝ × ℝ))
          (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
          (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) := by
        rintro ⟨u, s, t⟩ ⟨-, hs, ht'⟩
        refine ⟨mem_univ _, hs, abs_le.1 ?_⟩
        rw [abs_mul, abs_of_pos (hw₂pos s)]
        exact (mul_le_of_le_one_right (hw₂pos s).le (abs_le.2 ht')).trans (hw₂le s)
      exact (ha j).comp h1.contMDiff.contMDiffOn h2
    · refine (hon u hu).isRelLinkParam_narrow ht₂ (min_le_left _ _) fun σ _ h1 h2 => ?_
      rw [hw₂mid σ h1.le h2.le]
      exact min_le_left _ _
  -- the first family: the given link narrowed from the full widths to the taper
  set φ : ℝ → ℝ := Real.smoothTransition with hφ
  have hφsm : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hφI : ∀ v, φ v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩
  have hφ0 : φ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hφ1 : φ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have htv : ∀ v, IsTaper ((1 - φ v) * 1 + φ v * (1 * c))
      fun s => (1 - φ v) * 1 + φ v * (w₁ s * w₂ s) := fun v =>
    isTaper_one.convex (ht₁.mul ht₂) (hφI v)
  have hfam₁ : IsRelFamily I N ξ (fun v => thinBand ((1 - φ v) * 1 + φ v * (1 * c)) b₀)
      fun v => narrowArc (fun _ s => (1 - φ v) * 1 + φ v * (w₁ s * w₂ s)) a₀ := by
    refine ⟨fun i => ?_, fun j => ?_, fun v _ => h0.narrow_of_isTaper (htv v)⟩
    · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
          ((q.2.1, ((1 - φ q.1) * 1 + φ q.1 * (1 * c)) * q.2.2) : ℝ × ℝ) :=
        contDiff_snd.fst.prodMk
          ((((contDiff_const.sub (hφsm.comp contDiff_fst)).mul contDiff_const).add
            ((hφsm.comp contDiff_fst).mul contDiff_const)).mul contDiff_snd.snd)
      have h2 : (fun q : ℝ × ℝ × ℝ => thinBand ((1 - φ q.1) * 1 + φ q.1 * (1 * c)) b₀ i q.2) =
          b₀ i ∘ fun q : ℝ × ℝ × ℝ =>
            ((q.2.1, ((1 - φ q.1) * 1 + φ q.1 * (1 * c)) * q.2.2) : ℝ × ℝ) := by
        funext q
        simp [thinBand, widthAffine]
      rw [h2]
      exact (h0.1.1 i).comp h1.contMDiff
    · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
          ((q.2.1, ((1 - φ q.1) * 1 + φ q.1 * (w₁ q.2.1 * w₂ q.2.1)) * q.2.2) : ℝ × ℝ) :=
        contDiff_snd.fst.prodMk
          ((((contDiff_const.sub (hφsm.comp contDiff_fst)).mul contDiff_const).add
            ((hφsm.comp contDiff_fst).mul
              ((ht₁.contDiff.comp contDiff_snd.fst).mul (hw₂sm.comp contDiff_snd.fst)))).mul
            contDiff_snd.snd)
      have h2 : MapsTo (fun q : ℝ × ℝ × ℝ =>
          ((q.2.1, ((1 - φ q.1) * 1 + φ q.1 * (w₁ q.2.1 * w₂ q.2.1)) * q.2.2) : ℝ × ℝ))
          (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
        rintro ⟨v, s, t⟩ ⟨-, hs, ht'⟩
        refine ⟨hs, abs_le.1 ?_⟩
        rw [abs_mul, abs_of_pos ((htv v).width_pos s hs)]
        exact (mul_le_of_le_one_right ((htv v).width_pos s hs).le (abs_le.2 ht')).trans
          ((htv v).width_le_one s hs)
      exact (h0.2.2.1 j).comp h1.contMDiff.contMDiffOn h2
  -- the two families fit together
  have hjb : (fun v => thinBand ((1 - φ v) * 1 + φ v * (1 * c)) b₀) 1 =
      (fun u => thinBand c (b u)) 0 := by
    simp [hφ1, hb0]
  have hja : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (fun v => narrowArc (fun _ s => (1 - φ v) * 1 + φ v * (w₁ s * w₂ s)) a₀) 1 j p =
        (fun u => narrowArc (fun _ => w₂) (a u)) 0 j p := by
    rintro j ⟨s, t⟩ ⟨hs, ht'⟩
    have hmem : ((s, w₂ s * t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      refine ⟨hs, abs_le.1 ?_⟩
      rw [abs_mul, abs_of_pos (hw₂pos s)]
      exact (mul_le_of_le_one_right (hw₂pos s).le (abs_le.2 ht')).trans (hw₂le s)
    simp only [narrowArc_apply, hφ1]
    rw [ha0 j _ hmem]
    congr 2
    ring
  refine ⟨c, w₂, _, _, hc0, hw₂sm, fun σ _ => hw₂pos σ, hfam₁.trans hfam₂ hjb hja, ?_, ?_,
    fun i q => ?_, fun j q _ => ?_, fun u _ => ?_⟩
  · rw [KRel.timeConcat_zero]
    simp [hφ0, thinBand_one]
  · rw [KRel.timeConcat_zero]
    simp [hφ0, narrowArc_one]
  · rw [KRel.timeConcat_one]
    exact thinBand_apply c (b 1) i q.1 q.2
  · rw [KRel.timeConcat_one]
    rfl
  · refine KRel.timeConcat_mem (P := fun a' : Fin m → ℝ × ℝ → W => ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1,
      σ ≤ δ / 2 ∨ 1 - δ / 2 ≤ σ → ∀ t ∈ Icc (-1 : ℝ) 1, a' j (σ, t) = a₀ j (σ, t))
      (fun v _ j σ _ hσ' t _ => ?_) (fun v hv j σ hσ hσ' t ht' => ?_) u
    · have h1 : w₁ σ = 1 := hw₁ σ (hσ'.imp (fun h => by linarith) fun h => by linarith)
      simp [narrowArc_apply, h1, hw₂col σ hσ']
    · rw [narrowArc_apply, hw₂col σ hσ', one_mul]
      exact hcol v hv j σ hσ (hσ'.imp (fun h => by linarith) fun h => by linarith) t ht'

end Skein
