/-
The outside of a standard crossing of a family of bands of a manifold.
-/
import Canon.Lemmas.Skein.Kauffman.CutClosing
import Canon.Lemmas.Manifold.BumpEmbedding
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.Projections

/-!
# The outside of a crossing, in a manifold

Outside the box of a standard crossing, seen through a chart `φ : ℝ³ → M` of a manifold `M`, a
family of bands of `M` consists of the bands which miss the box and of two strips joining the
four faces of the box.  This file states this decomposition for bands of a manifold; it is the
form for manifolds of `Skein.KauffmanSphere.IsCrossingCut`, which is its form for bands of a
normed space.

## Main definitions

* `Skein.KauffmanSphere.IsCrossingCutM`: bands of a manifold which miss the box of a chart,
  together with two embedded strips which run outside the box from one of its faces to another
  one, with flat ends.

## Main results

* `Skein.KauffmanSphere.exists_isCrossingCutM`: a family of bands of a manifold which is the
  standard crossing in a chart is, outside the box, such a decomposition; the bands away from
  the crossing are bands of the family and the two strips are lengthwise pieces of its bands.
  The proof embeds a neighbourhood of the bands and the ball in a normed space
  (`Manifold.exists_bumpMap_of_isCompact`) and applies
  `Skein.KauffmanSphere.exists_isCrossingCut_of_chart` there.
-/

open scoped Manifold ContDiff

open Set Function

noncomputable section

namespace Skein

namespace KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The outside of a crossing, in a manifold.**  Seen through the chart `φ : ℝ³ → M`, the
bands `bZ` of the manifold `M` miss the box, and the two strips `Λ k`, of lengths `len k`, are
smooth, immersed, embedded, disjoint from each other and from the bands `bZ`, lie in the
interior of `M` and outside the box between their ends, leave the box at `x = 0` as the flat
strip along the direction `axis (dS k)` (with speed `1 / lS k`) and come back to it at
`x = len k` as the flat strip along `axis (dE k)` (with speed `1 / lE k`); the four directions
are different, and all four ends are positively oriented in the plane of the chart. -/
structure IsCrossingCutM (φ : E3 → M) {m : ℕ} (bZ : Fin m → ℝ × ℝ → M)
    (Λ : Fin 2 → ℝ × ℝ → M) (len lS lE : Fin 2 → ℝ) (dS dE : Fin 2 → Fin 4) : Prop where
  /-- The bands away from the crossing form a family of bands. -/
  isBandFamily : IsBandFamily I bZ
  /-- The two strips are smooth. -/
  contMDiff : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (Λ k)
  /-- The lengths of the strips are positive. -/
  len_pos : ∀ k, 0 < len k
  /-- The inverse speeds at the beginnings of the strips are positive. -/
  lS_pos : ∀ k, 0 < lS k
  /-- The inverse speeds at the ends of the strips are positive. -/
  lE_pos : ∀ k, 0 < lE k
  /-- No strip begins on a face of the box on which a strip ends. -/
  start_ne_finish : ∀ k k', dS k ≠ dE k'
  /-- The two strips begin on different faces of the box. -/
  start_injective : Injective dS
  /-- The two strips end on different faces of the box. -/
  finish_injective : Injective dE
  /-- A strip leaves the box as a flat strip along an axis. -/
  start : ∀ k x t, |x| ≤ lS k / 2 → |t| ≤ 1 →
    Λ k (x, t) = φ (flatEnd (axis (dS k)) (5 / 2 + x / lS k) t)
  /-- A strip comes back to the box as a flat strip along an axis. -/
  finish : ∀ k x t, |x| ≤ lE k / 2 → |t| ≤ 1 →
    Λ k (len k - x, t) = φ (flatEnd (axis (dE k)) (5 / 2 + x / lE k) (-t))
  /-- The strips are immersed. -/
  injective_mfderiv : ∀ k x t, 0 ≤ x → x ≤ len k → |t| ≤ 1 →
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (Λ k) (x, t))
  /-- The strips lie in the interior of the manifold. -/
  isInteriorPoint : ∀ k x t, 0 ≤ x → x ≤ len k → |t| ≤ 1 → I.IsInteriorPoint (Λ k (x, t))
  /-- The strips are embedded and disjoint. -/
  inj : ∀ k k' x x' t t', 0 ≤ x → x ≤ len k → 0 ≤ x' → x' ≤ len k' → |t| ≤ 1 → |t'| ≤ 1 →
    Λ k (x, t) = Λ k' (x', t') → k = k' ∧ x = x' ∧ t = t'
  /-- The strips are disjoint from the bands away from the crossing. -/
  ne_band : ∀ k x t j s t', 0 ≤ x → x ≤ len k → |t| ≤ 1 → |t'| ≤ 1 → Λ k (x, t) ≠ bZ j (s, t')
  /-- The bands away from the crossing miss the box. -/
  band_notMem : ∀ j s t, |t| ≤ 1 → bZ j (s, t) ∉ φ '' crossBox
  /-- Between their ends the strips lie outside the box. -/
  notMem : ∀ k x t, 0 < x → x < len k → |t| ≤ 1 → Λ k (x, t) ∉ φ '' crossBox

variable {I}

/-- **The outside of a crossing of a family of bands of a manifold.**  Let the family of bands
`b` of the manifold `M` meet the image of the standard ball under a chart `φ : ℝ³ → M`, which is
injective on the ball and sends it to the interior of `M`, in the standard crossing, the two
bands of the crossing being lengthwise pieces of the bands `b i₁` and `b i₂`, with the same side
up if `i₁ = i₂`.  Outside the image of the box the family is the union of the bands which miss
the box and of two strips which form a cut: the set of the bands outside the box is the union of
the bands `bZ` and of the two strips between their ends; the bands `bZ` are bands of the family,
and the two strips are lengthwise pieces of bands of the family. -/
theorem exists_isCrossingCutM [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {φ : E3 → M} (hφ : Continuous φ)
    (hinj : InjOn φ standardBall) (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p))
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hside : i₁ = i₂ → c₁ * e₁ * (c₂ * e₂) < 0) :
    ∃ (m : ℕ) (bZ : Fin m → ℝ × ℝ → M) (Λ : Fin 2 → ℝ × ℝ → M) (len lS lE : Fin 2 → ℝ)
      (dS dE : Fin 2 → Fin 4), IsCrossingCutM I φ bZ Λ len lS lE dS dE ∧
      bandSet b \ φ '' crossBox =
        bandSet bZ ∪ ⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1) ∧
      (∀ j, ∃ i, bZ j = b i) ∧
      ∀ k, ∃ (i : Fin n) (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ q : ℝ × ℝ, Λ k q = b i (a + w * q.1, e * q.2) := by
  -- a neighbourhood of the bands and the ball is embedded in a normed space
  have hbcomp : IsCompact (bandSet b) :=
    FramedLink.isCompact_coe (⟨bandSet b, n, b, hb, rfl⟩ : FramedLink I M)
  have hball0 : IsCompact standardBall := isCompact_centredCube (r := 3) (by norm_num)
  have hK : IsCompact (bandSet b ∪ φ '' standardBall) := hbcomp.union (hball0.image hφ)
  have hKint : ∀ x ∈ bandSet b ∪ φ '' standardBall, I.IsInteriorPoint x := by
    rintro x (⟨i, s, t, ht, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact hb.2.2.2.2 i s t ht
    · exact hint p hp
  obtain ⟨N, ι, U, hι, -, hKU, hιsep, hιimm, -⟩ := Manifold.exists_bumpMap_of_isCompact hK hKint
  have hιinj : InjOn ι U := fun x hx y _ h => (hιsep x hx y h.symm).symm
  have hbU : bandSet b ⊆ U := fun x hx => hKU (Or.inl hx)
  have hballU : φ '' standardBall ⊆ U := fun x hx => hKU (Or.inr hx)
  have hmemb : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ bandSet b := fun i s t ht => ⟨i, s, t, ht, rfl⟩
  -- the bands and the chart in the normed space
  have hB : IsBandFamily 𝓘(ℝ, Fin N → E × ℝ) fun i p => ι (b i p) :=
    hb.comp_of_injOn hι (hιinj.mono hbU) (fun x hx => hιimm x (hbU hx))
      fun x _ => BoundarylessManifold.isInteriorPoint
  have hΦinj : InjOn (fun p => ι (φ p)) standardBall := fun p hp q hq h =>
    hinj hp hq (hιinj (hballU ⟨p, hp, rfl⟩) (hballU ⟨q, hq, rfl⟩) h)
  have hΦinter : bandSet (fun i p => ι (b i p)) ∩ (fun p => ι (φ p)) '' crossBox =
      (fun p => ι (φ p)) '' (crossingTangle ∩ crossBox) := by
    ext x
    constructor
    · rintro ⟨⟨i, s, t, ht, hx⟩, p, hp, rfl⟩
      have hpB : p ∈ standardBall := crossBox_subset_standardBall hp
      have hpe : b i (s, t) = φ p := hιinj (hbU (hmemb i s t ht)) (hballU ⟨p, hpB, rfl⟩) hx
      have hmem : φ p ∈ bandSet b ∩ φ '' standardBall := ⟨hpe ▸ hmemb i s t ht, p, hpB, rfl⟩
      rw [hinter] at hmem
      obtain ⟨p', ⟨hp', hball'⟩, hpe'⟩ := hmem
      obtain rfl : p' = p := hinj hball' hpB hpe'
      exact ⟨p', ⟨hp', hp⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hbox⟩, rfl⟩
      have hmem : φ p ∈ φ '' (crossingTangle ∩ standardBall) :=
        ⟨p, ⟨hp, crossBox_subset_standardBall hbox⟩, rfl⟩
      rw [← hinter] at hmem
      obtain ⟨i, s, t, ht, hx⟩ := hmem.1
      exact ⟨⟨i, s, t, ht, congrArg ι hx⟩, p, hbox, rfl⟩
  obtain ⟨m, BZ, LV, len, lS, lE, dS, dE, hcut, hset, -, hZ, hΛ⟩ :=
    exists_isCrossingCut_of_chart hB hΦinj
      ⟨i₁, t₁, c₁, e₁, hc₁, he₁, fun t ht s hs => congrArg ι (hover t ht s hs)⟩
      ⟨i₂, t₂, c₂, e₂, hc₂, he₂, fun t ht s hs => congrArg ι (hunder t ht s hs)⟩ hΦinter
      (sameSideUp_of_witness hB he₁ he₂ (fun x hx s hs => congrArg ι (hover x hx s hs))
        (fun y hy s hs => congrArg ι (hunder y hy s hs)) hside)
  -- the bands and the strips in the manifold
  choose iZ hiZ using hZ
  choose iΛ a w e hw he hΛeq using hΛ
  have hBZ : ∀ j p, BZ j p = ι (b (iZ j) p) := fun j p => congrFun (hiZ j) p
  have hLV : ∀ k q, LV k q = ι (b (iΛ k) (a k + w k * q.1, e k * q.2)) := hΛeq
  have het : ∀ k t, |t| ≤ 1 → |e k * t| ≤ 1 := fun k t ht => by rwa [abs_mul, he k, one_mul]
  have hΛU : ∀ k x t, |t| ≤ 1 → b (iΛ k) (a k + w k * x, e k * t) ∈ U :=
    fun k x t ht => hbU (hmemb _ _ _ (het k t ht))
  have hΛsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞
      fun q : ℝ × ℝ => b (iΛ k) (a k + w k * q.1, e k * q.2) := fun k =>
    (hb.1 (iΛ k)).comp (ContDiff.contMDiff (by fun_prop))
  have hflat : ∀ (d : Fin 4) {x l t : ℝ}, 0 < l → |x| ≤ l / 2 → |t| ≤ 1 →
      φ (flatEnd (axis d) (5 / 2 + x / l) t) ∈ U := by
    intro d x l t hl hx ht
    refine hballU ⟨_, flatEnd_mem_standardBall d ?_ ht, rfl⟩
    have h1 : |x / l| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
      linarith
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  have hcutM : IsCrossingCutM I φ (fun j => b (iZ j))
      (fun k q => b (iΛ k) (a k + w k * q.1, e k * q.2)) len lS lE dS dE := by
    refine
      { isBandFamily := ⟨fun j => hb.1 _, fun j => hb.2.1 _, fun j => hb.2.2.1 _,
          fun j j' s t s' t' ht ht' h => ?_, fun j => hb.2.2.2.2 _⟩
        contMDiff := hΛsm
        len_pos := hcut.len_pos
        lS_pos := hcut.lS_pos
        lE_pos := hcut.lE_pos
        start_ne_finish := hcut.start_ne_stop
        start_injective := hcut.start_injective
        finish_injective := hcut.stop_injective
        start := fun k x t hx ht => ?_
        finish := fun k x t hx ht => ?_
        injective_mfderiv := fun k x t hx0 hx1 ht => ?_
        isInteriorPoint := fun k x t _ _ ht => hb.2.2.2.2 _ _ _ (het k t ht)
        inj := fun k k' x x' t t' hx0 hx1 hx0' hx1' ht ht' h => ?_
        ne_band := fun k x t j s t' hx0 hx1 ht ht' h => ?_
        band_notMem := ?_
        notMem := ?_ }
    · obtain ⟨-, htt, hk⟩ := hb.2.2.2.1 _ _ _ _ _ _ ht ht' h
      refine ⟨(hcut.isBandFamily.2.2.2.1 j j' s t s' t' ht ht' ?_).1, htt, hk⟩
      rw [hBZ, hBZ]
      exact congrArg ι h
    · refine hιinj (hΛU k x t ht) (hflat _ (hcut.lS_pos k) hx ht) ?_
      rw [← hLV k (x, t)]
      exact hcut.start k x t hx ht
    · refine hιinj (hΛU k _ t ht) (hflat _ (hcut.lE_pos k) hx (by rwa [abs_neg])) ?_
      rw [← hLV k (len k - x, t)]
      exact hcut.stop k x t hx ht
    · have h1 : MDifferentiableAt I 𝓘(ℝ, Fin N → E × ℝ) ι
          (b (iΛ k) (a k + w k * x, e k * t)) := hι.mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I
          (fun q : ℝ × ℝ => b (iΛ k) (a k + w k * q.1, e k * q.2)) (x, t) :=
        (hΛsm k).mdifferentiableAt (by simp)
      have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin N → E × ℝ)
          (fun q : ℝ × ℝ => ι (b (iΛ k) (a k + w k * q.1, e k * q.2))) (x, t) =
          (mfderiv I 𝓘(ℝ, Fin N → E × ℝ) ι (b (iΛ k) (a k + w k * x, e k * t))).comp
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I
              (fun q : ℝ × ℝ => b (iΛ k) (a k + w k * q.1, e k * q.2)) (x, t)) :=
        mfderiv_comp (x, t) h1 h2
      have h4 := hcut.injective_fderiv k x t hx0 hx1 ht
      rw [← mfderiv_eq_fderiv, show LV k = fun q : ℝ × ℝ =>
        ι (b (iΛ k) (a k + w k * q.1, e k * q.2)) from funext (hLV k), h3] at h4
      intro u v huv
      exact h4 (congrArg (mfderiv I 𝓘(ℝ, Fin N → E × ℝ) ι
        (b (iΛ k) (a k + w k * x, e k * t))) huv)
    · refine hcut.inj k k' x x' t t' hx0 hx1 hx0' hx1' ht ht' ?_
      rw [hLV, hLV]
      exact congrArg ι h
    · refine hcut.ne_band k x t j s t' hx0 hx1 ht ht' ?_
      rw [hLV, hBZ]
      exact congrArg ι h
    · rintro j s t ht ⟨p, hp, hpe⟩
      refine hcut.band_notMem j s t ht ⟨p, hp, ?_⟩
      rw [hBZ]
      exact congrArg ι hpe
    · rintro k x t hx0 hx1 ht ⟨p, hp, hpe⟩
      refine hcut.notMem k x t hx0 hx1 ht ⟨p, hp, ?_⟩
      rw [hLV]
      exact congrArg ι hpe
  refine ⟨m, fun j => b (iZ j), fun k q => b (iΛ k) (a k + w k * q.1, e k * q.2), len, lS, lE,
    dS, dE, hcutM, ?_, fun j => ⟨iZ j, rfl⟩,
    fun k => ⟨iΛ k, a k, w k, e k, hw k, he k, fun q => rfl⟩⟩
  -- the set swept out outside the box
  ext x
  constructor
  · rintro ⟨hx, hxn⟩
    have hmem : ι x ∈ bandSet (fun i p => ι (b i p)) \ (fun p => ι (φ p)) '' crossBox := by
      refine ⟨by rw [bandSet_comp]; exact mem_image_of_mem ι hx, ?_⟩
      rintro ⟨p, hp, hpe⟩
      exact hxn ⟨p, hp, hιinj (hballU ⟨p, crossBox_subset_standardBall hp, rfl⟩) (hbU hx) hpe⟩
    rw [hset] at hmem
    rcases hmem with ⟨j, s, t, ht, hxe⟩ | hmem
    · refine Or.inl ⟨j, s, t, ht, hιinj (hbU (hmemb _ _ _ ht)) (hbU hx) ?_⟩
      rw [← hBZ]
      exact hxe
    · obtain ⟨k, q, hq, hxe⟩ := mem_iUnion.1 hmem
      have hq2 : |q.2| ≤ 1 := abs_le.2 hq.2
      refine Or.inr (mem_iUnion.2 ⟨k, q, hq, hιinj (hΛU k q.1 q.2 hq2) (hbU hx) ?_⟩)
      rw [← hLV]
      exact hxe
  · rintro (⟨j, s, t, ht, rfl⟩ | hmem)
    · exact ⟨hmemb _ _ _ ht, hcutM.band_notMem j s t ht⟩
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hmem
      have hq2 : |q.2| ≤ 1 := abs_le.2 hq.2
      exact ⟨hmemb _ _ _ (het k q.2 hq2), hcutM.notMem k q.1 q.2 hq.1.1 hq.1.2 hq2⟩

end KauffmanSphere

end Skein
