/-
Isotopies of numbered families of bands: thinning, changes off the strips, families of germs.
-/
import Canon.Skein.FramedSkeinModule
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Skein.StripSurgery

/-!
# Isotopies of framed oriented links

A framed oriented link (`Skein.OrientedFramedLink`) is a numbered family of bands, so the
elementary isotopies of framed links have to be stated for families of bands rather than for the
sets they sweep out.

## Main results

* `Skein.OrientedFramedLink.isotopic_of_family`: a smooth family of families of bands, the
  numbering kept, is an isotopy.
* `Skein.OrientedFramedLink.isotopic_thinBand`: a family of bands is isotopic to its thinner
  bands.
* `Skein.OrientedFramedLink.isotopic_of_eqOn_strip`: two families of bands with the same values
  on the closed strips `|t| ≤ 1` are isotopic; the values off the strips do not matter.
* `Skein.OrientedFramedLink.isotopic_of_isBandGerm_family`: a smooth family of band germs whose
  two ends are families of bands gives an isotopy between the two ends.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.OrientedFramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Isotopy of framed oriented links is symmetric. -/
theorem Isotopic.symm {L L' : OrientedFramedLink I M} (h : Isotopic L L') : Isotopic L' L :=
  Relation.EqvGen.symm _ _ h

/-- Isotopy of framed oriented links is transitive. -/
theorem Isotopic.trans {L L' L'' : OrientedFramedLink I M} (h : Isotopic L L')
    (h' : Isotopic L' L'') : Isotopic L L'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- A smooth family of families of bands, with the numbering and the edges kept, is an isotopy
between the families at its two ends. -/
theorem isotopic_of_family {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I (F u)) (h0 : F 0 = b) (h1 : F 1 = b') :
    Isotopic (⟨n, b, hb⟩ : OrientedFramedLink I M) ⟨n, b', hb'⟩ :=
  Relation.EqvGen.rel _ _ ⟨F, Equiv.refl _, fun _ => 1, hF, hfam, fun _ => abs_one, h0,
    fun i s t => by simp [h1]⟩

/-- A family of bands is isotopic to its thinner bands: the width shrinks linearly. -/
theorem isotopic_thinBand {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) :
    Isotopic (⟨n, b, hb⟩ : OrientedFramedLink I M) ⟨n, thinBand w b, hb.thinBand hw hw1⟩ := by
  refine isotopic_of_family _ _ (F := fun u => thinBand ((1 - u) + u * w) b) (fun i => ?_)
    (fun u hu => ?_) ?_ ?_
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, ((1 - p.1) + p.1 * w) * p.2.2) := by
      fun_prop
    have h2 : (fun p : ℝ × ℝ × ℝ => thinBand ((1 - p.1) + p.1 * w) b i p.2) =
        b i ∘ fun p : ℝ × ℝ × ℝ => (p.2.1, ((1 - p.1) + p.1 * w) * p.2.2) := by
      funext p
      simp [thinBand, widthAffine]
    rw [h2]
    exact (hb.1 i).comp h1.contMDiff
  · refine hb.thinBand ?_ ?_
    · rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · have := mul_pos h0 hw
        linarith [hu.2]
    · have := mul_le_mul_of_nonneg_left hw1 hu.1
      linarith
  · simp [thinBand_one]
  · simp

/-- Two families of bands with the same values on the closed strips `|t| ≤ 1` are isotopic. -/
theorem isotopic_of_eqOn_strip {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (h : ∀ i s t, |t| ≤ 1 → b' i (s, t) = b i (s, t)) :
    Isotopic (⟨n, b, hb⟩ : OrientedFramedLink I M) ⟨n, b', hb'⟩ := by
  -- both are isotopic to the bands `(s, t) ↦ b (s, clamp t / 2)`
  have hg : IsBandFamily I fun i (p : ℝ × ℝ) => b i (p.1, StripSurgery.clamp p.2 / 2) := by
    refine (hb.thinBand (w := 1 / 2) (by norm_num) (by norm_num)).of_eqOn_strip (fun i => ?_)
      (fun i s t => hb.2.1 i s _) fun i s t ht => ?_
    · exact (hb.1 i).comp
        (contDiff_fst.prodMk
          ((StripSurgery.contDiff_clamp.comp contDiff_snd).div_const 2)).contMDiff
    · rw [thinBand_apply, StripSurgery.clamp_of_abs_le (by linarith)]
      ring_nf
  have key : ∀ {c : Fin n → ℝ × ℝ → M} (hc : IsBandFamily I c),
      (∀ i s t, |t| ≤ 1 → c i (s, t) = b i (s, t)) →
      Isotopic (⟨n, c, hc⟩ : OrientedFramedLink I M) ⟨n, _, hg⟩ := by
    intro c hc hcb
    refine (isotopic_thinBand hc (w := 1 / 2) (by norm_num) (by norm_num)).trans
      (isotopic_of_family _ _ (F := fun u i (p : ℝ × ℝ) =>
        c i (p.1, ((1 - u) * p.2 + u * StripSurgery.clamp p.2) / 2)) (fun i => ?_) (fun u hu => ?_)
        ?_ ?_)
    · exact (hc.1 i).comp ((contDiff_fst.comp contDiff_snd).prodMk
        ((((contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp contDiff_snd)).add
          (contDiff_fst.mul (StripSurgery.contDiff_clamp.comp
            (contDiff_snd.comp contDiff_snd)))).div_const 2)).contMDiff
    · refine (hc.thinBand (w := 1 / 2) (by norm_num) (by norm_num)).of_eqOn_strip (fun i => ?_)
        (fun i s t => hc.2.1 i s _) fun i s t ht => ?_
      · exact (hc.1 i).comp (contDiff_fst.prodMk
          (((contDiff_const.mul contDiff_snd).add
            (contDiff_const.mul (StripSurgery.contDiff_clamp.comp contDiff_snd))).div_const
              2)).contMDiff
      · rw [thinBand_apply, StripSurgery.clamp_of_abs_le (by linarith)]
        ring_nf
    · funext i p
      obtain ⟨s, t⟩ := p
      rw [thinBand_apply]
      ring_nf
    · funext i p
      have h1 : |StripSurgery.clamp p.2 / 2| ≤ 1 := by
        rw [abs_div, abs_two]
        linarith [StripSurgery.abs_clamp_le p.2]
      have h2 : ((1 - 1) * p.2 + 1 * StripSurgery.clamp p.2) / 2 = StripSurgery.clamp p.2 / 2 := by
        ring
      rw [h2]
      exact hcb i p.1 _ h1
  exact (key hb fun i s t _ => rfl).trans (key hb' h).symm

variable [IsManifold I ∞ M] in
/-- **Isotopy from a family of band germs.**  Let `Φ u` be a smooth family of band germs,
`u ∈ [0, 1]`, whose ends `Φ 0` and `Φ 1` are families of bands.  Then these are isotopic, the
numbering kept. -/
theorem isotopic_of_isBandGerm_family [T2Space M] {Φ : ℝ → Fin n → ℝ × ℝ → M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u))
    (h0 : IsBandFamily I (Φ 0)) (h1 : IsBandFamily I (Φ 1)) :
    Isotopic (⟨n, Φ 0, h0⟩ : OrientedFramedLink I M) ⟨n, Φ 1, h1⟩ := by
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand hΦ hgerm
  have hw0 : 0 < min ε 1 := lt_min hε one_pos
  refine (isotopic_thinBand h0 hw0 (min_le_right _ _)).trans
    ((isotopic_of_family _ _ (F := fun u => thinBand (min ε 1) (Φ u)) (fun i => ?_)
      (fun u hu => hfam u hu _ hw0 (min_le_left _ _)) rfl rfl).trans
        (isotopic_thinBand h1 hw0 (min_le_right _ _)).symm)
  have h2 : (fun p : ℝ × ℝ × ℝ => thinBand (min ε 1) (Φ p.1) i p.2) =
      (fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2) ∘
        fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1, min ε 1 * p.2.2)) := by
    funext p
    simp [thinBand, widthAffine]
  rw [h2]
  exact (hΦ i).comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))).contMDiff

end Skein.OrientedFramedLink
