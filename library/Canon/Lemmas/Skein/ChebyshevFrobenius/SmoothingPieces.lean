/-
The bands of a smoothing of a crossing in a manifold, with the old bands as lengthwise pieces.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.SkeinTripleAt
import Canon.Lemmas.Skein.SmoothingTransfer
import Canon.Lemmas.Skein.SameSideManifold
import Canon.Lemmas.Skein.EmptyClass

/-!
# The bands of a smoothing, with the old bands as pieces

`Skein.KauffmanSphere.exists_bands_of_smoothing_box` replaces a crossing of a family of bands of
a normed space by one of its smoothings, and says that every lengthwise piece of an old band
whose core misses the box `Skein.KauffmanSphere.crossBox` of the crossing is, in its full width,
a lengthwise piece of a new band.  This file carries that statement over to a family of bands of
a manifold, as `Skein.exists_bands_of_smoothing` does for the statement about cores, and applies
it to the two smoothings of a skein triple with named data: the framed links `L₀` and `L∞` are
swept out by bands of which the arms of the crossing, outside the box, are full lengthwise
pieces.

## Main results

* `Skein.KCF.exists_bands_of_smoothing_pieces`: the bands of a smoothing of a crossing of a family
  of bands of a manifold; the pieces of the old bands outside the box are pieces of the new ones.
* `Skein.KCF.IsSkeinTripleAt.mul_mul_mul_neg`: at a crossing of a band with itself the same side
  of the band is up on both strands.
* `Skein.KCF.IsSkeinTripleAt.exists_bands_zero`, `Skein.KCF.IsSkeinTripleAt.exists_bands_infty`:
  bands of the two smoothings of a skein triple with named data.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

open KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The bands of a smoothing, with the old bands as pieces.**  Let the family of bands `b` of
the manifold `M` meet the image of the standard ball under a chart `φ : ℝ³ → M` in the standard
crossing, the two bands of the crossing being lengthwise pieces of the bands `b i₁` and `b i₂`,
with the same side up if `i₁ = i₂`.  Then each smoothing is swept out by a family of bands of
`M`, and every lengthwise piece of an old band whose core misses the image of the box `crossBox`
is, in its full width, a lengthwise piece of a new band, run through at a constant speed `w`
with a transverse sign `e`. -/
theorem exists_bands_of_smoothing_pieces [T2Space M] [FiniteDimensional ℝ E] {n : ℕ}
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
    (hside : i₁ = i₂ → c₁ * e₁ * (c₂ * e₂) < 0) {T : Set E3}
    (hT : T = zeroSmoothing ∨ T = inftySmoothing) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → M), IsBandFamily I b' ∧
      bandSet b' = (bandSet b \ φ '' standardBall) ∪ φ '' (T ∩ standardBall) ∧
      ∀ (i : Fin n) (α β : ℝ), α ≤ β → (∀ s ∈ Icc α β, b i (s, 0) ∉ φ '' crossBox) →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
          ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t) := by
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
  -- in the box the bands are the standard crossing
  have hΦinter' : bandSet (fun i p => j (b i p)) ∩ (fun p => j (φ p)) '' crossBox =
      (fun p => j (φ p)) '' (crossingTangle ∩ crossBox) := by
    ext x
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      have hmem : j (φ p) ∈ bandSet (fun i p => j (b i p)) ∩
          (fun p => j (φ p)) '' standardBall :=
        ⟨hx, mem_image_of_mem _ (crossBox_subset_standardBall hp)⟩
      rw [hΦinter] at hmem
      obtain ⟨p', ⟨hp', hball'⟩, hpe⟩ := hmem
      obtain rfl : p' = p := hΦinj hball' (crossBox_subset_standardBall hp) hpe
      exact ⟨p', ⟨hp', hp⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hbox⟩, rfl⟩
      have hmem : j (φ p) ∈ (fun p => j (φ p)) '' (crossingTangle ∩ standardBall) :=
        ⟨p, ⟨hp, crossBox_subset_standardBall hbox⟩, rfl⟩
      rw [← hΦinter] at hmem
      exact ⟨hmem.1, mem_image_of_mem _ hbox⟩
  have hTC : ∃ C : Set E3, (T = zeroSmoothing ∧ C = zeroArcs) ∨
      (T = inftySmoothing ∧ C = inftyArcs) := by
    rcases hT with rfl | rfl
    · exact ⟨zeroArcs, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨inftyArcs, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨C, hTC⟩ := hTC
  have hTflat : ∀ p, p ∉ crossBox → (p ∈ T ↔ p ∈ flatCross) := by
    intro p hp
    rcases hT with rfl | rfl
    · exact mem_zeroSmoothing_iff_of_notMem_crossBox hp
    · exact mem_inftySmoothing_iff_of_notMem_crossBox hp
  obtain ⟨n', B', hB', hset₀, -, -, hpiece⟩ :=
    exists_bands_of_smoothing_box hB hΦ hΦinj hΦder hΦover hΦunder hΦinter' hΦside hTC
  have hset : bandSet B' = (bandSet (fun i p => j (b i p)) \
      (fun p => j (φ p)) '' standardBall) ∪ (fun p => j (φ p)) '' (T ∩ standardBall) := by
    rw [hset₀, ← sdiff_union_inter ((bandSet (fun i p => j (b i p)) \
      (fun p => j (φ p)) '' crossBox) ∪ (fun p => j (φ p)) '' (T ∩ crossBox))
      ((fun p => j (φ p)) '' standardBall), refill_diff_image_standardBall,
      refill_inter_image_standardBall hΦinj hΦinter hTflat]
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
  refine ⟨n', b', hb', ?_, fun i α β hαβ hmiss => ?_⟩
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
  · -- the pieces of the old bands
    have h0 : |(0 : ℝ)| ≤ 1 := by simp
    have hmiss' : ∀ s ∈ Icc α β, j (b i (s, 0)) ∉ (fun p => j (φ p)) '' crossBox := by
      rintro s hs ⟨p, hp, hpx⟩
      exact hmiss s hs ⟨p, hp, hjinj (hballU ⟨p, crossBox_subset_standardBall hp, rfl⟩)
        (hbU ⟨i, s, 0, h0, rfl⟩) hpx⟩
    obtain ⟨i', a, w, e, hw, he, hpc, -⟩ := hpiece i α β hαβ hmiss'
    refine ⟨i', a, w, e, hw, he, fun s hs t ht => ?_⟩
    have het : |e * t| ≤ 1 := by
      rw [abs_mul, he, one_mul]
      exact abs_le.2 ht
    refine hjinj (hKU (hb'K i' _ _ het)) (hbU ⟨i, s, t, abs_le.2 ht, rfl⟩) ?_
    rw [hjb' i' _ _ het]
    exact hpc s hs t ht

variable {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} [T2Space M]

/-- At a crossing of a band with itself the same side of the band is up on both strands, because
the two smoothings of the crossing are framed links. -/
theorem IsSkeinTripleAt.mul_mul_mul_neg {i : Fin n}
    (h : IsSkeinTripleAt o φ b i i t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    c₁ * e₁ * (c₂ * e₂) < 0 := by
  obtain ⟨n₀, b₀, hb₀, hL0⟩ := L0.exists_bands
  obtain ⟨n₁, b₁, hb₁, hLi⟩ := Li.exists_bands
  have hL0' : (L0 : Set M) = bandSet b₀ := hL0
  have hLi' : (Li : Set M) = bandSet b₁ := hLi
  exact mul_mul_mul_neg_of_crossing_of_eq h.bands h.ball.1 h.ball.2.2 h.speed_over h.speed_under
    h.side_over h.side_under h.over h.under (h.coe_eq ▸ h.inter_crossing) hb₀ hb₁
    (hL0' ▸ h.inter_zero) (hLi' ▸ h.inter_infty) (by rw [← hL0', ← h.coe_eq]; exact h.diff_zero)
    (by rw [← hLi', ← h.coe_eq]; exact h.diff_infty)

omit [TopologicalSpace M] [T2Space M] in
/-- A piece of a band of a standard picture which is, through `φ`, a lengthwise piece of the
band `b i` and whose core misses the image of the box of the crossing is a full lengthwise piece
of a band of every family `b'` that has the lengthwise pieces of the bands of `b` off the box as
pieces. -/
theorem exists_piece_of_strand {n' : ℕ} {b' : Fin n' → ℝ × ℝ → M}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n} {t₀ c e₀ : ℝ} (hc : c ≠ 0)
    (he₀ : |e₀| = 1)
    (hσ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b i (t₀ + c * t, e₀ * s) = φ (σ (t, s)))
    (hpiece : ∀ (i : Fin n) (α β : ℝ), α ≤ β →
      (∀ s ∈ Icc α β, b i (s, 0) ∉ φ '' KauffmanSphere.crossBox) →
      ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t))
    {x₀ x₁ : ℝ} (h0 : -3 ≤ x₀) (h01 : x₀ ≤ x₁) (h1 : x₁ ≤ 3)
    (hmiss : ∀ x ∈ Icc x₀ x₁, φ (σ (x, 0)) ∉ φ '' KauffmanSphere.crossBox) :
    ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
      ∀ x ∈ Icc x₀ x₁, ∀ s ∈ Icc (-1 : ℝ) 1, b' i' (a + w * x, e * s) = φ (σ (x, s)) := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hes : ∀ s ∈ Icc (-1 : ℝ) 1, e₀ * s ∈ Icc (-1 : ℝ) 1 := by
    intro s hs
    have : |e₀ * s| ≤ 1 := by rw [abs_mul, he₀, one_mul]; exact abs_le.mpr hs
    exact abs_le.mp this
  have h3 : ∀ x ∈ Icc x₀ x₁, x ∈ Icc (-3 : ℝ) 3 := fun x hx =>
    ⟨h0.trans hx.1, hx.2.trans h1⟩
  have key : ∀ s ∈ Icc (t₀ + min (c * x₀) (c * x₁)) (t₀ + max (c * x₀) (c * x₁)),
      b i (s, 0) ∉ φ '' KauffmanSphere.crossBox := by
    intro s hs
    have hx : (s - t₀) / c ∈ Icc x₀ x₁ := by
      rcases lt_or_gt_of_ne hc with hneg | hpos
      · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)] at hs
        constructor
        · rw [le_div_iff_of_neg hneg]
          linarith [hs.2]
        · rw [div_le_iff_of_neg hneg]
          linarith [hs.1]
      · rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)] at hs
        constructor
        · rw [le_div_iff₀ hpos]
          linarith [hs.1]
        · rw [div_le_iff₀ hpos]
          linarith [hs.2]
    have hs' : s = t₀ + c * ((s - t₀) / c) := by
      rw [mul_div_cancel₀ _ hc]
      ring
    have e := hσ _ (h3 _ hx) 0 hz
    rw [mul_zero, ← hs'] at e
    rw [e]
    exact hmiss _ hx
  obtain ⟨i', a, w, e, hw, he, hp⟩ := hpiece i _ _
    (by linarith [min_le_max (a := c * x₀) (b := c * x₁)]) key
  refine ⟨i', a + w * t₀, w * c, e * e₀, mul_ne_zero hw hc, by rw [abs_mul, he, he₀, one_mul],
    fun x hx s hs => ?_⟩
  have hmem : t₀ + c * x ∈ Icc (t₀ + min (c * x₀) (c * x₁)) (t₀ + max (c * x₀) (c * x₁)) := by
    constructor
    · have : min (c * x₀) (c * x₁) ≤ c * x := by
        rcases lt_or_gt_of_ne hc with hneg | hpos
        · exact (min_le_right _ _).trans (by nlinarith [hx.2])
        · exact (min_le_left _ _).trans (by nlinarith [hx.1])
      linarith
    · have : c * x ≤ max (c * x₀) (c * x₁) := by
        rcases lt_or_gt_of_ne hc with hneg | hpos
        · exact le_trans (by nlinarith [hx.1]) (le_max_left _ _)
        · exact le_trans (by nlinarith [hx.2]) (le_max_right _ _)
      linarith
  have := hp _ hmem _ (hes s hs)
  rw [← hσ x (h3 x hx) s hs, ← this]
  congr 2 <;> ring

/-- The bands of a smoothing of a skein triple with named data: the framed link `X` which agrees
with `L₊` outside the ball and is the picture `T` of a smoothing inside is swept out by a family
of bands, of which every lengthwise piece of a band of `L₊` whose core misses the box of the
crossing is a full lengthwise piece; in particular the parts of the upper and of the lower band
of the crossing off the box, the four arms of the crossing, are full lengthwise pieces. -/
theorem IsSkeinTripleAt.exists_bands_of_smoothing
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li)
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : T = zeroSmoothing ∨ T = inftySmoothing)
    {X : FramedLink I M} (hin : (X : Set M) ∩ φ '' standardBall = φ '' (T ∩ standardBall))
    (hout : (Lp : Set M) \ φ '' standardBall = (X : Set M) \ φ '' standardBall) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → M), IsBandFamily I b' ∧ (X : Set M) = bandSet b' ∧
      (∀ (i : Fin n) (α β : ℝ), α ≤ β →
        (∀ s ∈ Icc α β, b i (s, 0) ∉ φ '' KauffmanSphere.crossBox) →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
          ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t)) ∧
      (∀ x₀ x₁ : ℝ, -3 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 3 → x₁ < -(5 / 2) ∨ 5 / 2 < x₀ →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧ ∀ x ∈ Icc x₀ x₁, ∀ s ∈ Icc (-1 : ℝ) 1,
          b' i' (a + w * x, e * s) = φ (overStrip (x, s))) ∧
      ∀ x₀ x₁ : ℝ, -3 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 3 → x₁ < -(5 / 2) ∨ 5 / 2 < x₀ →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧ ∀ x ∈ Icc x₀ x₁, ∀ s ∈ Icc (-1 : ℝ) 1,
          b' i' (a + w * x, e * s) = φ (underStrip (x, s)) := by
  have hfin : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [h.ball.finrank_eq]; norm_num)
  obtain ⟨n', b', hb', hset, hpiece⟩ := exists_bands_of_smoothing_pieces h.bands h.ball.1
    h.ball.2.2 (fun p _ => (StripSurgery.bijective_mfderiv_of_isOrientedBall h.ball p).1)
    (fun p _ => StripSurgery.isInteriorPoint_of_isOrientedBall h.ball p) h.speed_over
    h.speed_under h.side_over h.side_under h.over h.under (h.coe_eq ▸ h.inter_crossing)
    (fun hi => by subst hi; exact h.mul_mul_mul_neg) hT
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmiss : ∀ (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (k : Fin 3),
      (∀ x ∈ Icc (-3 : ℝ) 3, σ (x, 0) ∈ standardBall) → (∀ x, σ (x, 0) k = x) →
      ∀ x₀ x₁ : ℝ, -3 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 3 → x₁ < -(5 / 2) ∨ 5 / 2 < x₀ →
      ∀ x ∈ Icc x₀ x₁, φ (σ (x, 0)) ∉ φ '' KauffmanSphere.crossBox := by
    rintro σ k hσ hk x₀ x₁ h0 - h1 hbox x hx ⟨p, hp, hpx⟩
    have hpe : p = σ (x, 0) := h.ball.2.2 (KauffmanSphere.crossBox_subset_standardBall hp)
      (hσ x ⟨h0.trans hx.1, hx.2.trans h1⟩) hpx
    have hpk := hp k
    rw [hpe, hk, abs_le] at hpk
    rcases hbox with hbox | hbox
    · linarith [hx.2, hpk.1]
    · linarith [hx.1, hpk.2]
  refine ⟨n', b', hb', ?_, hpiece, fun x₀ x₁ h0 h01 h1 hbox => ?_,
    fun x₀ x₁ h0 h01 h1 hbox => ?_⟩
  · rw [hset, ← h.coe_eq, hout, ← hin]
    exact (sdiff_union_inter _ _).symm
  · exact exists_piece_of_strand h.speed_over h.side_over h.over hpiece h0 h01 h1
      (hmiss overStrip 0 (fun x hx => overStrip_mem_standardBall ⟨hx, hz⟩)
        (fun x => by simp [overStrip]) x₀ x₁ h0 h01 h1 hbox)
  · exact exists_piece_of_strand h.speed_under h.side_under h.under hpiece h0 h01 h1
      (hmiss underStrip 1 (fun x hx => underStrip_mem_standardBall ⟨hx, hz⟩)
        (fun x => by simp [underStrip]) x₀ x₁ h0 h01 h1 hbox)

/-- The `0`-smoothing of a skein triple with named data is swept out by a family of bands of
which the four arms of the crossing, off the box of the crossing, are full lengthwise pieces. -/
theorem IsSkeinTripleAt.exists_bands_zero
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → M), IsBandFamily I b' ∧ (L0 : Set M) = bandSet b' ∧
      (∀ x₀ x₁ : ℝ, -3 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 3 → x₁ < -(5 / 2) ∨ 5 / 2 < x₀ →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧ ∀ x ∈ Icc x₀ x₁, ∀ s ∈ Icc (-1 : ℝ) 1,
          b' i' (a + w * x, e * s) = φ (overStrip (x, s))) ∧
      ∀ x₀ x₁ : ℝ, -3 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 3 → x₁ < -(5 / 2) ∨ 5 / 2 < x₀ →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧ ∀ x ∈ Icc x₀ x₁, ∀ s ∈ Icc (-1 : ℝ) 1,
          b' i' (a + w * x, e * s) = φ (underStrip (x, s)) := by
  obtain ⟨n', b', hb', hset, -, hover, hunder⟩ :=
    h.exists_bands_of_smoothing (Or.inl rfl) h.inter_zero h.diff_zero
  exact ⟨n', b', hb', hset, hover, hunder⟩

/-- The `∞`-smoothing of a skein triple with named data is swept out by a family of bands of
which the four arms of the crossing, off the box of the crossing, are full lengthwise pieces. -/
theorem IsSkeinTripleAt.exists_bands_infty
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → M), IsBandFamily I b' ∧ (Li : Set M) = bandSet b' ∧
      (∀ x₀ x₁ : ℝ, -3 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 3 → x₁ < -(5 / 2) ∨ 5 / 2 < x₀ →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧ ∀ x ∈ Icc x₀ x₁, ∀ s ∈ Icc (-1 : ℝ) 1,
          b' i' (a + w * x, e * s) = φ (overStrip (x, s))) ∧
      ∀ x₀ x₁ : ℝ, -3 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 3 → x₁ < -(5 / 2) ∨ 5 / 2 < x₀ →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧ ∀ x ∈ Icc x₀ x₁, ∀ s ∈ Icc (-1 : ℝ) 1,
          b' i' (a + w * x, e * s) = φ (underStrip (x, s)) := by
  obtain ⟨n', b', hb', hset, -, hover, hunder⟩ :=
    h.exists_bands_of_smoothing (Or.inr rfl) h.inter_infty h.diff_infty
  exact ⟨n', b', hb', hset, hover, hunder⟩

end Skein.KCF
