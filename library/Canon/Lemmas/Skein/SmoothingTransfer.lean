/-
The bands of a smoothing of a crossing of a family of bands in a manifold.
-/
import Canon.Lemmas.Skein.BandPullback
import Canon.Lemmas.Manifold.BumpEmbedding
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.Kauffman.SmoothingBandsChart

/-!
# The bands of a smoothing, in a manifold

`Skein.KauffmanSphere.exists_bands_of_smoothing_chart` replaces a crossing of a family of bands of
a normed space, seen in a chart, by one of its smoothings.  This file carries the statement over
to a family of bands of a manifold `M`: a neighbourhood of the compact set swept out by the bands
and the coordinate ball is embedded in a normed space (`Manifold.exists_bumpMap_of_isCompact`),
the statement is applied there, and the new bands are pulled back
(`Skein.exists_isBandFamily_comp_eq`).

## Main results

* `Skein.exists_bands_of_smoothing`: the bands of a smoothing of a crossing of a family
  of bands of a manifold, seen through a chart `φ : ℝ³ → M`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The bands of a smoothing, in a manifold.**  Let the family of bands `b` of the manifold
`M` meet the image of the standard ball under a chart `φ : ℝ³ → M` in the standard crossing, the
two bands of the crossing being lengthwise pieces of the bands `b i₁` and `b i₂`, with the same
side up if `i₁ = i₂`.  Then each smoothing is swept out by a family of bands of `M`; its cores
are the old cores outside the ball and the cores of the smoothing inside; and near every point
of a core a new band is an old band or, at a point of the box `crossBox` inside the ball, a band
of the smoothing, up to a change of the lengthwise parameter. -/
theorem exists_bands_of_smoothing [T2Space M] [FiniteDimensional ℝ E] {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {φ : E3 → M}
    (hφ : ContMDiff 𝓘(ℝ, E3) I ∞ φ) (hinj : InjOn φ standardBall)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, E3) I φ p))
    (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p))
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hside : i₁ = i₂ → c₁ * e₁ * (c₂ * e₂) < 0) {T C : Set E3}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → M), IsBandFamily I b' ∧
      bandSet b' = (bandSet b \ φ '' standardBall) ∪ φ '' (T ∩ standardBall) ∧
      (∀ x, (∃ i s, b' i (s, 0) = x) ↔
        ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall)) ∧
      ∀ i s, (∃ (i₀ : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = b i₀ (a + w * q.1, e * q.2)) ∨
        ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
          ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
          smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
            b' i q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)) := by
  -- the compact set swept out by the bands and the ball
  set K : Set M := bandSet b ∪ φ '' standardBall with hKdef
  have hbcomp : IsCompact (bandSet b) :=
    FramedLink.isCompact_coe (⟨bandSet b, n, b, hb, rfl⟩ : FramedLink I M)
  have hball0 : IsCompact standardBall := by
    have h : standardBall =
        (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' (Set.pi univ fun _ => Icc (-3) 3) := by
      ext p
      constructor
      · intro h k _
        exact abs_le.mp (h k)
      · intro h k
        exact abs_le.mpr (h k (mem_univ k))
    rw [h]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hballcomp : IsCompact (φ '' standardBall) := hball0.image hφ.continuous
  have hK : IsCompact K := hbcomp.union hballcomp
  have hKint : ∀ x ∈ K, I.IsInteriorPoint x := by
    rintro x (⟨i, s, t, ht, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact hb.2.2.2.2 i s t ht
    · exact hint p hp
  obtain ⟨N, j, U, hj, hUopen, hKU, hjsep, hjimm, hjπ'⟩ :=
    Manifold.exists_bumpMap_of_isCompact hK hKint
  have hjinj : InjOn j U := fun x hx y _ h => (hjsep x hx y h.symm).symm
  have hjπ : ∀ x ∈ K, ∃ (W : Set (Fin N → E × ℝ)) (π : (Fin N → E × ℝ) → M), IsOpen W ∧
      j x ∈ W ∧ ContMDiffOn 𝓘(ℝ, Fin N → E × ℝ) I ∞ π W ∧ ∀ᶠ y in 𝓝 x, π (j y) = y := by
    intro x hx
    obtain ⟨π, Ω, h1, h2, h3, h4⟩ := hjπ' x (hKU hx)
    exact ⟨Ω, π, h1, h2, h3, h4⟩
  have hbU : bandSet b ⊆ U := fun x hx => hKU (Or.inl hx)
  have hballU : φ '' standardBall ⊆ U := fun x hx => hKU (Or.inr hx)
  -- the bands and the chart in the normed space
  have hB : IsBandFamily 𝓘(ℝ, Fin N → E × ℝ) fun i p => j (b i p) :=
    hb.comp_of_injOn hj (hjinj.mono hbU) (fun x hx => hjimm x (hbU hx))
      fun x _ => BoundarylessManifold.isInteriorPoint
  have hΦ : ContDiff ℝ ∞ fun p => j (φ p) := (hj.comp hφ).contDiff
  have hΦinj : InjOn (fun p => j (φ p)) standardBall := fun p hp q hq h =>
    hinj hp hq (hjinj (hballU ⟨p, hp, rfl⟩) (hballU ⟨q, hq, rfl⟩) h)
  have hΦder : ∀ p ∈ standardBall, Injective (fderiv ℝ (fun p => j (φ p)) p) := by
    intro p hp
    have h1 : MDifferentiableAt I 𝓘(ℝ, Fin N → E × ℝ) j (φ p) := hj.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, E3) I φ p := hφ.mdifferentiableAt (by simp)
    have h3 : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, Fin N → E × ℝ) (fun p => j (φ p)) p =
        (mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (φ p)).comp (mfderiv 𝓘(ℝ, E3) I φ p) :=
      mfderiv_comp p h1 h2
    rw [← mfderiv_eq_fderiv, h3]
    exact (hjimm _ (hballU ⟨p, hp, rfl⟩)).comp (hder p hp)
  have himg : ∀ S : Set E3, (fun p => j (φ p)) '' S = j '' (φ '' S) :=
    fun S => (image_image j φ S).symm
  have hBset : bandSet (fun i p => j (b i p)) = j '' bandSet b := bandSet_comp j b
  have hΦover : IsCrossStrip (fun i p => j (b i p)) (fun p => j (φ p)) overStrip :=
    ⟨i₁, t₁, c₁, e₁, hc₁, he₁, fun t ht s hs => congrArg j (hover t ht s hs)⟩
  have hΦunder : IsCrossStrip (fun i p => j (b i p)) (fun p => j (φ p)) underStrip :=
    ⟨i₂, t₂, c₂, e₂, hc₂, he₂, fun t ht s hs => congrArg j (hunder t ht s hs)⟩
  have hΦinter : bandSet (fun i p => j (b i p)) ∩ (fun p => j (φ p)) '' standardBall =
      (fun p => j (φ p)) '' (crossingTangle ∩ standardBall) := by
    rw [hBset, himg, himg, ← hinter]
    exact (hjinj.image_inter hbU hballU).symm
  have hΦside : SameSideUp (fun i p => j (b i p)) fun p => j (φ p) :=
    sameSideUp_of_witness hB he₁ he₂ (fun x hx s hs => congrArg j (hover x hx s hs))
      (fun y hy s hs => congrArg j (hunder y hy s hs)) hside
  obtain ⟨n', B', hB', hset, hcore, hlocal⟩ :=
    exists_bands_of_smoothing_chart hB hΦ hΦinj hΦder hΦover hΦunder hΦinter hΦside hT
  -- the new bands lie in the image of the compact set
  have hB'K : bandSet B' ⊆ j '' K := by
    rw [hset]
    rintro x (⟨hx, -⟩ | ⟨p, hp, rfl⟩)
    · rw [hBset] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, Or.inl hy, rfl⟩
    · exact ⟨φ p, Or.inr ⟨p, hp.2, rfl⟩, rfl⟩
  obtain ⟨b', hb', hjb', hb'K⟩ :=
    exists_isBandFamily_comp_eq hj hK hKint (hjinj.mono hKU) hjπ hB' hB'K
  have hmemB' : ∀ i s t, |t| ≤ 1 → j (b' i (s, t)) ∈ bandSet B' := fun i s t ht =>
    ⟨i, s, t, ht, (hjb' i s t ht).symm⟩
  refine ⟨n', b', hb', ?_, fun x => ?_, fun i s => ?_⟩
  · -- the set swept out
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      have hxK := hb'K i s t ht
      have hx := hmemB' i s t ht
      rw [hset] at hx
      rcases hx with ⟨hx1, hx2⟩ | ⟨p, hp, hpx⟩
      · rw [hBset] at hx1
        obtain ⟨y, hy, hyx⟩ := hx1
        have hyeq : y = b' i (s, t) := hjinj (hbU hy) (hKU hxK) hyx
        refine Or.inl ⟨hyeq ▸ hy, ?_⟩
        rintro ⟨p, hp, hpx⟩
        exact hx2 ⟨p, hp, congrArg j hpx⟩
      · have hpeq : φ p = b' i (s, t) := hjinj (hballU ⟨p, hp.2, rfl⟩) (hKU hxK) hpx
        exact Or.inr ⟨p, hp, hpeq⟩
    · intro hx
      have hjx : j x ∈ bandSet B' := by
        rw [hset]
        rcases hx with ⟨hx1, hx2⟩ | ⟨p, hp, rfl⟩
        · refine Or.inl ⟨hBset ▸ ⟨x, hx1, rfl⟩, ?_⟩
          rintro ⟨p, hp, hpx⟩
          exact hx2 ⟨p, hp, hjinj (hballU ⟨p, hp, rfl⟩) (hbU hx1) hpx⟩
        · exact Or.inr ⟨p, hp, rfl⟩
      have hxU : x ∈ U := by
        rcases hx with ⟨hx1, -⟩ | ⟨p, hp, rfl⟩
        · exact hbU hx1
        · exact hballU ⟨p, hp.2, rfl⟩
      obtain ⟨i, s, t, ht, hBx⟩ := hjx
      refine ⟨i, s, t, ht, hjinj (hKU (hb'K i s t ht)) hxU ?_⟩
      rw [hjb' i s t ht, hBx]
  · -- the cores
    have h0 : |(0 : ℝ)| ≤ 1 := by simp
    constructor
    · rintro ⟨i, s, rfl⟩
      have hxK := hb'K i s 0 h0
      have hc := (hcore (j (b' i (s, 0)))).1 ⟨i, s, (hjb' i s 0 h0).symm⟩
      rcases hc with ⟨⟨i₀, s₀, h1⟩, h2⟩ | ⟨p, hp, hpx⟩
      · have heq : b i₀ (s₀, 0) = b' i (s, 0) :=
          hjinj (hbU ⟨i₀, s₀, 0, h0, rfl⟩) (hKU hxK) h1
        refine Or.inl ⟨⟨i₀, s₀, heq⟩, ?_⟩
        rintro ⟨p, hp, hpx⟩
        exact h2 ⟨p, hp, congrArg j hpx⟩
      · exact Or.inr ⟨p, hp, hjinj (hballU ⟨p, hp.2, rfl⟩) (hKU hxK) hpx⟩
    · intro hx
      have hxU : x ∈ U := by
        rcases hx with ⟨⟨i₀, s₀, rfl⟩, -⟩ | ⟨p, hp, rfl⟩
        · exact hbU ⟨i₀, s₀, 0, h0, rfl⟩
        · exact hballU ⟨p, hp.2, rfl⟩
      have hc : ∃ i s, B' i (s, 0) = j x := by
        refine (hcore (j x)).2 ?_
        rcases hx with ⟨⟨i₀, s₀, rfl⟩, h2⟩ | ⟨p, hp, rfl⟩
        · refine Or.inl ⟨⟨i₀, s₀, rfl⟩, ?_⟩
          rintro ⟨p, hp, hpx⟩
          exact h2 ⟨p, hp, hjinj (hballU ⟨p, hp, rfl⟩) (hbU ⟨i₀, s₀, 0, h0, rfl⟩) hpx⟩
        · exact Or.inr ⟨p, hp, rfl⟩
      obtain ⟨i, s, hBx⟩ := hc
      exact ⟨i, s, hjinj (hKU (hb'K i s 0 h0)) hxU ((hjb' i s 0 h0).trans hBx)⟩
  · -- the local form
    have hstrip : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), |q.2| < 1 :=
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds (by simp)
    rcases hlocal i s with ⟨i₀, a, w, e, hw, he, hev⟩ | ⟨d, d', θ, e, hd, he, hθ, hθ', hmem, hev⟩
    · refine Or.inl ⟨i₀, a, w, e, hw, he, ?_⟩
      filter_upwards [hev, hstrip] with q hq hq1
      have hq1' : |e * q.2| ≤ 1 := by rw [abs_mul, he, one_mul]; exact hq1.le
      refine hjinj (hKU (hb'K i q.1 q.2 hq1.le)) (hbU ⟨i₀, _, _, hq1', rfl⟩) ?_
      rw [hjb' i q.1 q.2 hq1.le]
      exact hq
    · refine Or.inr ⟨d, d', θ, e, hd, he, hθ, hθ', hmem, ?_⟩
      -- near the point the band of the smoothing stays in the open set `U`
      have hcont : ContinuousAt
          (fun q : ℝ × ℝ => φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2))) (s, 0) := by
        have h1 : ContinuousAt (fun q : ℝ × ℝ => (θ q.1, e * q.2)) (s, 0) :=
          (hθ.continuousAt.comp continuousAt_fst).prodMk
            (continuousAt_const.mul continuousAt_snd)
        exact (hφ.continuous.comp
          (contDiff_smoothingStrip (axis d) (axis d')).continuous).continuousAt.comp h1
      have hU : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)) ∈ U := by
        refine hcont.preimage_mem_nhds (hUopen.mem_nhds ?_)
        simp only [mul_zero]
        exact hballU ⟨_, crossBox_subset_standardBall hmem, rfl⟩
      filter_upwards [hev, hstrip, hU] with q hq hq1 hqU
      refine hjinj (hKU (hb'K i q.1 q.2 hq1.le)) hqU ?_
      rw [hjb' i q.1 q.2 hq1.le]
      exact hq

end Skein
