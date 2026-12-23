/-
Blending an end of a family of relative framed links into a collar.
-/
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Relative.EndNormal.BlendCore
import Canon.Lemmas.Skein.Relative.EndNormal.Germ

/-!
# Blending an end of a family of relative framed links into a collar

`Skein.exists_collar_blend`: let `(b u, a u)` be a family of relative framed links, let the end
`e` of the rectangle `j` be the framed point `ξ i`, and let `G` be a collar of a piece `[c, d]`
of this framed point, read in a chart.  Then the rectangle `j` can be deformed, for all times
`u` at once and within the relative framed links with the same framed points, into a rectangle
which is the collar near its end, over a smaller piece `[c', d']`.  Only points of a given
neighbourhood of the piece are moved, and the times at which the rectangle is the collar
already stay so.

The deformation of the rectangle, in the coordinates of the end, is `Skein.exists_endBlend`;
here the rest of the link is kept away from the moved points
(`Skein.IsRelFamily.exists_isOpen_forall_notMem`) and the rectangle is put back into the link
(`Skein.IsRelLinkParam.update_endGerm`).
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- **Blending an end into a collar.**  Let `(b u, a u)` be a family of relative framed links
whose rectangle `j`, read from its end `e`, starts on the framed point `ξ i` at all times of
`[0, 1]`, and let `G` be a collar of the piece `[c, d]` of `ξ i`, read in the chart at `x₀`.
Let `[c', d']` be a smaller piece (up to the ends `∓1` of the framed point), `U` an open set
which contains the piece `[c, d]`, and `ε₁ > 0`.  Then there are a depth `ε ≤ ε₁` and a smooth
family `A v u` of rectangles such that: with `A v u` in the place of `a u j` the bands
parametrise a relative framed link with the same framed points, for `v` and `u` in `[0, 1]`;
`A 0 u = a u j`; the points which are moved lie in `U`, before and after; the rectangle
`A 1 u` is the collar to the depth `ε` over `[c', d']`; at the times `u` at which `a u j`
is the collar to the depth `ε₁` over `[c', d']`, every `A v u` is the collar to the
depth `ε`; more precisely, at a point of `[0, 1] × [c, d]` where the rectangle `a u j`, read
from its end, is the collar already, so is `A v u`; and nothing moves at the depths
`s ≥ ε₁`. -/
theorem exists_collar_blend {k : ℕ} {ξ : Fin k → ℝ → W} {i : Fin k} {x₀ : W} {c d : ℝ}
    {G : ℝ × ℝ → E} (hG : IsChartCollar I ξ i x₀ c d G) {c' d' : ℝ}
    (hc : c < c' ∨ c = -1 ∧ c' = -1) (hd : d' < d ∨ d = 1 ∧ d' = 1)
    {U : Set W} (hU : IsOpen U) (hUξ : ∀ t ∈ Icc c d, ξ i t ∈ U)
    {n m : ℕ} {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ ξ b a) {j : Fin m} {e : Bool}
    (hje : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a u j) e (0, t) = ξ i t)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∃ A : ℝ → ℝ → ℝ × ℝ → W,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ × ℝ => A q.1 q.2.1 q.2.2)
        (univ ×ˢ (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        IsRelLinkParam I univ ξ (b u) (Function.update (a u) j (A v u))) ∧
      (∀ u, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, A 0 u q = a u j q) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        A v u q ≠ a u j q → A v u q ∈ U ∧ a u j q ∈ U) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsCollarEnd (collarMap I x₀ G) c' d' ε (A 1 u) e) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsCollarEnd (collarMap I x₀ G) c' d' ε₁ (a u j) e →
        ∀ v ∈ Icc (0 : ℝ) 1, IsCollarEnd (collarMap I x₀ G) c' d' ε (A v u) e) ∧
      (∀ v u, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d, endGerm (a u j) e q = collarMap I x₀ G q →
        endGerm (A v u) e q = collarMap I x₀ G q) ∧
      ∀ v u, ∀ q : ℝ × ℝ, ε₁ ≤ q.1 → endGerm (A v u) e q = endGerm (a u j) e q := by
  have hsub : Icc c d ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc hG.le_left hG.le_right
  have hp := hba.2.2
  -- a neighbourhood of the piece which the rest of the link misses at all times
  obtain ⟨O, hOo, hΛO, hOrest⟩ := hba.exists_isOpen_forall_notMem j (Λ := ξ i '' Icc c d) (by
    rintro u hu _ ⟨t, ht, rfl⟩
    refine ⟨endFlip e (0, t), endFlip_mem ⟨⟨le_rfl, zero_le_one⟩, hsub ht⟩, ?_⟩
    exact (endGerm_apply (a u j) e (0, t)).symm.trans (hje u hu t (hsub ht)))
  -- the blend of the rectangle, in the coordinates of the end
  obtain ⟨ε, hε, hεmin, B, hBsm, hBemb, hB0, hBU, hB1, hBst, hBdepth⟩ := exists_endBlend hG hc hd
    (hU.inter hOo) (fun t ht => ⟨hUξ t ht, hΛO ⟨t, ht, rfl⟩⟩)
    (g := fun u => endGerm (a u j) e)
    (contMDiffOn_endGerm_family (a := fun u => a u j) e (hba.2.1 j))
    (fun u hu => (hp u hu).injOn_endGerm j e)
    (fun u hu p hp' => (hp u hu).injective_mfderivWithin_endGerm j e hp')
    (fun u hu p hp' => by
      rw [← regionBoundary_univ_eq_boundary]
      exact (hp u hu).endGerm_mem_regionBoundary_iff j e hp')
    hje (ε₁ := min ε₁ 1) (lt_min hε₁ one_pos)
  have hεε₁ : ε ≤ ε₁ := hεmin.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hεmin.trans (min_le_right _ _)
  have hB0' : ∀ u q, B 0 u q = endGerm (a u j) e q := hB0
  have hBU' : ∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, B v u q ≠ endGerm (a u j) e q →
        B v u q ∈ U ∩ O ∧ endGerm (a u j) e q ∈ U ∩ O := hBU
  have hBst' : ∀ v u, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d,
      endGerm (a u j) e q = collarMap I x₀ G q → B v u q = collarMap I x₀ G q := hBst
  have hBdepth' : ∀ v u, ∀ q : ℝ × ℝ, ε₁ ≤ q.1 → B v u q = endGerm (a u j) e q :=
    fun v u q hq => hBdepth v u q ((min_le_left _ _).trans hq)
  have hcc' : c ≤ c' := by
    rcases hc with h | ⟨h1, h2⟩
    · exact h.le
    · rw [h1, h2]
  have hd'd : d' ≤ d := by
    rcases hd with h | ⟨h1, h2⟩
    · exact h.le
    · rw [h1, h2]
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ → ℝ × ℝ → W, A = fun v u => endGerm (B v u) e := ⟨_, rfl⟩
  have hAB : ∀ v u, endGerm (A v u) e = B v u := by
    intro v u
    rw [hA]
    exact endGerm_endGerm _ _
  have hAdef : ∀ v u q, A v u q = B v u (endFlip e q) := by
    intro v u q
    rw [hA]
    exact endGerm_apply _ _ _
  have haj : ∀ u q, a u j q = endGerm (a u j) e (endFlip e q) := by
    intro u q
    rw [endGerm_apply, endFlip_endFlip]
  refine ⟨ε, hε, hεε₁, A, ?_, fun v hv u hu => ?_, fun u q _ => ?_,
    fun v hv u hu q hq hne => ?_, fun u hu s hs t ht => ?_,
    fun u hu hcol v _ s hs t ht => ?_, fun v u q hq hcol => ?_, fun v u q hq => ?_⟩
  · -- the family is smooth
    have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ =>
        ((q.1, q.2.1, endFlip e q.2.2) : ℝ × ℝ × ℝ × ℝ) :=
      contDiff_fst.prodMk
        (contDiff_snd.fst.prodMk ((contDiff_endFlip e).comp contDiff_snd.snd))
    have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ × ℝ => ((q.1, q.2.1, endFlip e q.2.2) : ℝ × ℝ × ℝ × ℝ))
        (univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
        (univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) :=
      fun q hq => ⟨mem_univ _, mem_univ _, endFlip_mem hq.2.2⟩
    exact (hBsm.comp hρ.contMDiff.contMDiffOn hmaps).congr fun q _ => hAdef q.1 q.2.1 q.2.2
  · -- with the blend in the place of the rectangle the bands parametrise a link
    obtain ⟨hinj, himm, hbd, hend⟩ := hBemb v hv u hu
    have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (B v u) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      hBsm.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contMDiff.contMDiffOn
        fun p hp' => ⟨mem_univ v, mem_univ u, hp'⟩
    rw [hA]
    refine (hp u hu).update_endGerm j e hsm himm hinj (fun p hp' => ⟨mem_univ _, ?_⟩) hend
      (fun i' s t ht p hp' => ?_) (fun j' hj' p' hp'' p hp' => ?_)
    · rw [regionBoundary_univ_eq_boundary]
      exact hbd p hp'
    · by_cases heq : B v u p = endGerm (a u j) e p
      · rw [heq]
        exact (hp u hu).band_ne_endGerm i' j e s t ht hp'
      · intro hbB
        apply (hOrest u hu).1 i' s t ht
        rw [hbB]
        exact (hBU' v hv u hu p hp' heq).1.2
    · by_cases heq : B v u p = endGerm (a u j) e p
      · rw [heq]
        exact (hp u hu).arc_ne_endGerm hj' e hp'' hp'
      · intro haB
        apply (hOrest u hu).2 j' hj' p' hp''
        rw [haB]
        exact (hBU' v hv u hu p hp' heq).1.2
  · -- at `v = 0` nothing moves
    rw [hAdef, hB0', ← haj]
  · -- the moved points lie in `U`
    rw [hAdef, haj u q] at hne ⊢
    obtain ⟨h2, h3⟩ := hBU' v hv u hu _ (endFlip_mem hq) hne
    exact ⟨h2.1, h3.1⟩
  · -- at `v = 1` the rectangle is the collar near its end
    rw [hAB]
    exact hB1 u hu s hs t ht
  · -- a rectangle which is the collar stays the collar
    rw [hAB]
    exact hBst' v u (s, t) ⟨⟨hs.1, hs.2.trans hε1⟩, hcc'.trans ht.1, ht.2.trans hd'd⟩
      (hcol s ⟨hs.1, hs.2.trans hεε₁⟩ t ht)
  · -- pointwise: where the rectangle is the collar it stays the collar
    rw [hAB]
    exact hBst' v u q hq hcol
  · -- nothing moves beyond the depth `ε₁`
    rw [hAB]
    exact hBdepth' v u q hq

end Skein
