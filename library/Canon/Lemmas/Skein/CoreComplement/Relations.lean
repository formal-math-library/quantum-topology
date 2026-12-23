/-
The skein relations of a three-manifold come from the complement of a closed set off which
curves can be pushed.
-/
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.BandTaper
import Canon.Lemmas.Skein.ChebyshevFrobenius.SmoothingPieces
import Canon.Lemmas.Skein.CoreComplement.TripleOpens
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.ProjectiveSpace.PointRemoval
import Canon.Lemmas.Skein.PunctureIsotopy
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.Wall.BallOff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The skein relations come from the complement of a thin closed set

Let `C` be a closed subset without interior points of a Hausdorff three-manifold `M`, and
suppose that finitely many smooth curves can be pushed off `C` by an interior diffeotopy
supported in any given open set containing `C`; the union of finitely many disjoint embedded
circles is such a set.  Then the pictures which define the relations of the Kauffman bracket
skein module of `M`, a skein triple and a union with a trivial framed knot, are pictures of the
complement of `C`, up to isotopy of each of their links.

The picture is moved in three steps.  The coordinate ball is squeezed into a small ball which
misses `C`, by an interior diffeotopy which the links follow.  The cores of the bands are pushed
off `C` by a diffeotopy which fixes the ball.  Finally the bands are made thin where they meet
`C`: the width of a band at a cross-section is the value at its core point of a smooth function
on `M` which is `1` on the ball and small at the core points of the cross-sections which meet
`C`.  A cross-section of a band of `L₊` lies in the ball or does not meet it, and a
cross-section off the ball of a band of a smoothing is a cross-section of a band of `L₊`; so the
three thin links agree outside the ball and are the standard pictures inside it.

## Main results

* `Skein.CoreComplement.exists_bandIsotopic_image`: a framed link follows an interior
  diffeotopy.
* `Skein.CoreComplement.exists_isSkeinTripleAt_image`: a skein triple follows an interior
  diffeotopy which carries its ball to a ball.
* `Skein.CoreComplement.exists_isInteriorDiffeotopy_ball_disjoint`: a coordinate ball is
  squeezed off a closed set without interior points.
* `Skein.CoreComplement.exists_isSkeinTripleAt_disjoint`: the members of a skein triple are made
  thin off a closed set which meets neither the ball nor the cores of the bands.
* `Skein.CoreComplement.exists_isSkeinTriple_opens_of_push`,
  `Skein.CoreComplement.exists_isTrivialUnion_opens_of_push`: the pictures of the two skein
  relations are pictures of the complement of `C`, up to isotopy of their links.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.CoreComplement

open KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [IsManifold I ∞ M] in
/-- The image of a framed link under the end of an interior diffeotopy is a framed link, joined
to the given one by an isotopy of bands. -/
theorem exists_bandIsotopic_image {Φ : ℝ → M → M} (hΦ : IsInteriorDiffeotopy I Φ)
    (L : FramedLink I M) :
    ∃ L' : FramedLink I M, (L' : Set M) = Φ 1 '' (L : Set M) ∧ L.BandIsotopic L' := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hLint : ∀ x ∈ (L : Set M), I.IsInteriorPoint x := by
    intro x hx
    obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
    have hLb : (L : Set M) = bandSet b := hLb
    rw [hLb] at hx
    obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact hb.2.2.2.2 i s t ht
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands_image (hΦ.contMDiff_apply 1)
    (hΦ.injective 1 h11).injOn (fun x _ => hΦ.injective_mfderiv 1 h11 x)
    (fun x hx => (hΦ.isInteriorPoint_apply_iff h11).2 (hLint x hx))
  have := L.isManifold
  have := L.t2Space
  refine ⟨⟨Φ 1 '' (L : Set M), n, b, hb, hLb⟩, rfl, ?_⟩
  refine FramedLink.bandIsotopic_of_family (L := L) Φ hΦ.contMDiff
    (fun u hu => (hΦ.injective u hu).injOn) (fun u hu x _ => hΦ.injective_mfderiv u hu x)
    (fun u hu x hx => (hΦ.isInteriorPoint_apply_iff hu).2 (hLint x hx)) ?_ rfl
  rw [hΦ.zero, image_id]

variable {φ φ' : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {Lp L0 Li : FramedLink I M}

/-- **A skein triple follows an interior diffeotopy.**  If the end of an interior diffeotopy
carries the ball `φ` of a skein triple with named data to the ball `φ'`, point by point on the
standard ball, then the images of the three links form a skein triple at `φ'` with the images of
the bands, and each image is joined to its link by an isotopy of bands. -/
theorem exists_isSkeinTripleAt_image {Φ : ℝ → M → M} (hΦ : IsInteriorDiffeotopy I Φ)
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) (hφ' : IsOrientedBall o φ')
    (hball : ∀ z ∈ standardBall, Φ 1 (φ z) = φ' z) :
    ∃ Lp' L0' Li' : FramedLink I M,
      IsSkeinTripleAt o φ' (fun i p => Φ 1 (b i p)) i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp' L0' Li' ∧
      Lp.BandIsotopic Lp' ∧ L0.BandIsotopic L0' ∧ Li.BandIsotopic Li' := by
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΨ : Injective (Φ 1) := hΦ.injective 1 h11
  obtain ⟨Lp', hp, hisoP⟩ := exists_bandIsotopic_image hΦ Lp
  obtain ⟨L0', h0, hiso0⟩ := exists_bandIsotopic_image hΦ L0
  obtain ⟨Li', hi, hisoI⟩ := exists_bandIsotopic_image hΦ Li
  have hsub : ∀ A ⊆ standardBall, Φ 1 '' (φ '' A) = φ' '' A := fun A hA => by
    rw [image_image]
    exact image_congr fun z hz => hball z (hA hz)
  have hB := hsub standardBall subset_rfl
  refine ⟨Lp', L0', Li', ⟨hφ', ?_, ?_, h.speed_over, h.side_over, fun t ht s hs => ?_,
    h.speed_under, h.side_under, fun t ht s hs => ?_, ?_, ?_, ?_, ?_, ?_⟩, hisoP, hiso0, hisoI⟩
  · exact h.bands.comp_of_injOn (hΦ.contMDiff_apply 1) hΨ.injOn
      (fun x _ => hΦ.injective_mfderiv 1 h11 x) fun x hx => by
        obtain ⟨i, s, t, ht, rfl⟩ := hx
        exact (hΦ.isInteriorPoint_apply_iff h11).2 (h.bands.2.2.2.2 i s t ht)
  · rw [hp, h.coe_eq, bandSet_comp]
  · rw [h.over t ht s hs, hball _ (overStrip_mem_standardBall ⟨ht, hs⟩)]
  · rw [h.under t ht s hs, hball _ (underStrip_mem_standardBall ⟨ht, hs⟩)]
  · rw [hp, ← hB, ← image_inter hΨ, h.inter_crossing, hsub _ inter_subset_right]
  · rw [h0, ← hB, ← image_inter hΨ, h.inter_zero, hsub _ inter_subset_right]
  · rw [hi, ← hB, ← image_inter hΨ, h.inter_infty, hsub _ inter_subset_right]
  · rw [hp, h0, ← hB, ← image_sdiff hΨ, ← image_sdiff hΨ, h.diff_zero]
  · rw [hp, hi, ← hB, ← image_sdiff hΨ, ← image_sdiff hΨ, h.diff_infty]

/-- **A coordinate ball is squeezed off a closed set without interior points.**  For an oriented
coordinate ball `φ` of a Hausdorff manifold and a closed set `C` without interior points there
are an interior diffeotopy and an oriented coordinate ball `φ'` whose standard ball misses `C`,
such that the end of the diffeotopy carries `φ z` to `φ' z` for every point `z` of the standard
ball. -/
theorem exists_isInteriorDiffeotopy_ball_disjoint [T2Space M] (hφ : IsOrientedBall o φ)
    {C : Set M} (hC : IsClosed C) (hCi : interior C = ∅) :
    ∃ (Φ : ℝ → M → M) (φ' : EuclideanSpace ℝ (Fin 3) → M), IsInteriorDiffeotopy I Φ ∧
      IsOrientedBall o φ' ∧ (∀ z ∈ standardBall, Φ 1 (φ z) = φ' z) ∧
      Disjoint (φ' '' standardBall) C := by
  obtain ⟨φ₁, hφ₁, hinj, hagree⟩ := hφ.exists_injective
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ₁ :=
    isLocalDiffeomorph_of_preserves hφ₁.1 hφ₁.2.1
  -- a point of the ball of radius `2` whose image is not in `C`
  obtain ⟨x₀, hx₀, hx₀C⟩ : ∃ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2, φ₁ x₀ ∉ C := by
    by_contra hcon
    push Not at hcon
    have hopen : IsOpen (φ₁ '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2) :=
      hloc.isOpenMap _ Metric.isOpen_ball
    have hsub : φ₁ '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 ⊆ interior C :=
      interior_maximal (by
        rintro _ ⟨x, hx, rfl⟩
        exact hcon x hx) hopen
    rw [hCi] at hsub
    exact hsub ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩
  -- a small ball about it whose image does not meet `C`
  have hU : IsOpen (φ₁ ⁻¹' Cᶜ) := hC.isOpen_compl.preimage hφ₁.1.continuous
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀C
  have hr : 0 < min (1 / 3 : ℝ) (δ / 12) := lt_min (by norm_num) (by positivity)
  have hx₀k : ∀ k, |x₀ k| ≤ 2 := fun k => by
    have h1 : ‖x₀ k‖ ≤ ‖x₀‖ := PiLp.norm_apply_le x₀ k
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖x₀‖ < 2 := by simpa using hx₀
    linarith
  obtain ⟨Φ, hΦ, hK⟩ := hφ₁.exists_isInteriorDiffeotopy_affine hinj hr (min_le_left _ _) hx₀k
  refine ⟨Φ, fun p => φ₁ (x₀ + min (1 / 3 : ℝ) (δ / 12) • p), hΦ,
    hφ₁.comp_affine_of_injective hinj x₀ hr, fun z hz => ?_, ?_⟩
  · rw [← hagree z hz]
    exact hK z hz
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzC
    refine hδU (a := x₀ + min (1 / 3 : ℝ) (δ / 12) • z) ?_ hzC
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    have h1 := norm_le_six_of_mem_standardBall hz
    have h2 : min (1 / 3 : ℝ) (δ / 12) ≤ δ / 12 := min_le_right _ _
    have h3 : min (1 / 3 : ℝ) (δ / 12) * ‖z‖ ≤ δ / 12 * 6 :=
      mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    linarith

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A transverse sign squares to one. -/
theorem mul_mul_cancel_of_abs_eq_one {e : ℝ} (he : |e| = 1) (t : ℝ) : e * (e * t) = t := by
  have h : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  rw [← mul_assoc, h, one_mul]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A transverse sign keeps the interval `[-1, 1]`. -/
theorem abs_mul_le_one_of_abs_eq_one {e t : ℝ} (he : |e| = 1) (ht : |t| ≤ 1) : |e * t| ≤ 1 := by
  rwa [abs_mul, he, one_mul]

/-- **A cross-section of a band of a skein triple lies in the ball or off it.**  If one point of
a cross-section of a band of `L₊` lies in the image of the standard ball, the whole
cross-section does. -/
theorem forall_mem_ball_of_mem (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li)
    {i : Fin n} {s t : ℝ} (ht : |t| ≤ 1) (hmem : b i (s, t) ∈ φ '' standardBall) {t' : ℝ}
    (ht' : |t'| ≤ 1) : b i (s, t') ∈ φ '' standardBall := by
  rcases h.isCrossing.exists_of_mem_ball ht hmem with
    ⟨rfl, x, hx, v, -, k, rfl, -⟩ | ⟨rfl, y, hy, v, -, k, rfl, -⟩
  · rw [apply_add_int_of_periodic (h.bands.2.1 i) k, ← mul_mul_cancel_of_abs_eq_one h.side_over t',
      h.over x hx _ (abs_le.1 (abs_mul_le_one_of_abs_eq_one h.side_over ht'))]
    exact mem_image_of_mem _ (overStrip_mem_standardBall
      ⟨hx, abs_le.1 (abs_mul_le_one_of_abs_eq_one h.side_over ht')⟩)
  · rw [apply_add_int_of_periodic (h.bands.2.1 i) k,
      ← mul_mul_cancel_of_abs_eq_one h.side_under t',
      h.under y hy _ (abs_le.1 (abs_mul_le_one_of_abs_eq_one h.side_under ht'))]
    exact mem_image_of_mem _ (underStrip_mem_standardBall
      ⟨hy, abs_le.1 (abs_mul_le_one_of_abs_eq_one h.side_under ht')⟩)

/-- **A cross-section of a band of a smoothing off the ball is a cross-section of `L₊`.**  Let
`b'` be bands of a framed link `X` which agrees with `L₊` outside the ball and of which the
lengthwise pieces of the bands of `L₊` off the box of the crossing are full lengthwise pieces.
A cross-section of `b'` with a point outside the ball is, up to the sign of its parameter, a
cross-section of a band of `L₊`, which does not meet the ball. -/
theorem exists_crossSection_eq (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li)
    {n' : ℕ} {b' : Fin n' → ℝ × ℝ → M} (hb' : IsBandFamily I b') {X : FramedLink I M}
    (hX : (X : Set M) = bandSet b')
    (hout : (Lp : Set M) \ φ '' standardBall = (X : Set M) \ φ '' standardBall)
    (hpiece : ∀ (i : Fin n) (α β : ℝ), α ≤ β →
      (∀ s ∈ Icc α β, b i (s, 0) ∉ φ '' KauffmanSphere.crossBox) →
      ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
        ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t))
    {i' : Fin n'} {s' t₀ : ℝ} (ht₀ : |t₀| ≤ 1) (hmem : b' i' (s', t₀) ∉ φ '' standardBall) :
    ∃ (i : Fin n) (s e : ℝ), |e| = 1 ∧ (∀ t ∈ Icc (-1 : ℝ) 1, b' i' (s', e * t) = b i (s, t)) ∧
      ∀ t, |t| ≤ 1 → b i (s, t) ∉ φ '' standardBall := by
  have hy : b' i' (s', t₀) ∈ (Lp : Set M) \ φ '' standardBall := by
    rw [hout, hX]
    exact ⟨⟨i', s', t₀, ht₀, rfl⟩, hmem⟩
  rw [h.coe_eq] at hy
  obtain ⟨⟨i, s, t, ht, hst⟩, -⟩ := hy
  have hoff : ∀ t₁, |t₁| ≤ 1 → b i (s, t₁) ∉ φ '' standardBall := fun t₁ ht₁ hc =>
    hmem (hst ▸ forall_mem_ball_of_mem h ht₁ hc ht)
  obtain ⟨i'', a, w, e, -, he, hp⟩ := hpiece i s s le_rfl fun s₁ hs₁ hc => by
    obtain rfl : s₁ = s := le_antisymm hs₁.2 hs₁.1
    exact hoff 0 (by simp) (image_mono KauffmanSphere.crossBox_subset_standardBall hc)
  have hss : s ∈ Icc s s := ⟨le_rfl, le_rfl⟩
  obtain ⟨rfl, -, k, rfl⟩ := hb'.2.2.2.1 i'' i' (a + w * s) (e * t) s' t₀
    (abs_mul_le_one_of_abs_eq_one he ht) ht₀ ((hp s hss t (abs_le.1 ht)).trans hst)
  refine ⟨i, s, e, he, fun t₁ ht₁ => ?_, hoff⟩
  rw [apply_add_int_of_periodic (hb'.2.1 i'') k]
  exact hp s hss t₁ ht₁

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A width in `(0, 1]` keeps the interval `[-1, 1]`. -/
theorem abs_mul_le_one_of_pos_of_le_one {r t : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (ht : |t| ≤ 1) :
    |r * t| ≤ 1 := by
  rw [abs_mul, abs_of_pos hr]
  exact (mul_le_of_le_one_right hr.le ht).trans hr1

/-- **The bands of `L₊` with widths read off an ambient function, inside the ball.**  If the
width function `G` is `1` on the ball of a skein triple, the bands of `L₊` run through with the
widths `G` of their core points meet the ball in the same set as `L₊`. -/
theorem bandSet_taperBand_inter_ball
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) {G : M → ℝ}
    (hGpos : ∀ x, 0 < G x) (hGle : ∀ x, G x ≤ 1) (hGB : ∀ x ∈ φ '' standardBall, G x = 1) :
    bandSet (taperBand (fun i s => G (b i (s, 0))) b) ∩ φ '' standardBall =
      (Lp : Set M) ∩ φ '' standardBall := by
  rw [h.coe_eq]
  ext x
  constructor
  · rintro ⟨⟨i, s, t, ht, rfl⟩, hx⟩
    exact ⟨⟨i, s, _, abs_mul_le_one_of_pos_of_le_one (hGpos _) (hGle _) ht, rfl⟩, hx⟩
  · rintro ⟨⟨i, s, t, ht, rfl⟩, hx⟩
    refine ⟨⟨i, s, t, ht, ?_⟩, hx⟩
    rw [taperBand_apply, hGB _ (forall_mem_ball_of_mem h ht hx (by simp)), one_mul]

/-- **The bands of a smoothing with widths read off an ambient function.**  Let `G` be a smooth
function with values in `(0, 1]` which is `1` on the ball of a skein triple with named data, and
let `X` be a framed link which is a standard smoothing in the ball and agrees with `L₊` outside.
Then `X` is joined by an isotopy of bands to a framed link `X'` which meets the ball in the same
set as `X` and agrees outside the ball with the bands of `L₊` run through with the widths `G` of
their core points. -/
theorem exists_bandIsotopic_taper_smoothing [T2Space M]
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) {G : M → ℝ}
    (hG : ContMDiff I 𝓘(ℝ, ℝ) ∞ G) (hGpos : ∀ x, 0 < G x) (hGle : ∀ x, G x ≤ 1)
    (hGB : ∀ x ∈ φ '' standardBall, G x = 1) {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : T = zeroSmoothing ∨ T = inftySmoothing) {X : FramedLink I M}
    (hin : (X : Set M) ∩ φ '' standardBall = φ '' (T ∩ standardBall))
    (hout : (Lp : Set M) \ φ '' standardBall = (X : Set M) \ φ '' standardBall) :
    ∃ X' : FramedLink I M, X.BandIsotopic X' ∧
      (X' : Set M) ∩ φ '' standardBall = (X : Set M) ∩ φ '' standardBall ∧
      bandSet (taperBand (fun i s => G (b i (s, 0))) b) \ φ '' standardBall =
        (X' : Set M) \ φ '' standardBall := by
  obtain ⟨n', b', hb', hX, hpiece, -, -⟩ := h.exists_bands_of_smoothing hT hin hout
  have hρs : ∀ i', ContDiff ℝ ∞ fun s : ℝ => G (b' i' (s, 0)) := fun i' =>
    contMDiff_iff_contDiff.1
      (hG.comp ((hb'.1 i').comp (contDiff_id.prodMk contDiff_const).contMDiff))
  have hρper : ∀ i' (s : ℝ), G (b' i' (s + 1, 0)) = G (b' i' (s, 0)) := fun i' s => by
    rw [hb'.2.1 i' s 0]
  have hb'' := hb'.taperBand hρs hρper (fun i' s => hGpos _) (fun i' s => hGle _)
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨⟨bandSet (taperBand (fun i' s => G (b' i' (s, 0))) b'), n', _, hb'', rfl⟩,
    FramedLink.bandIsotopic_taperBand hb' hρs hρper (fun i' s => hGpos _) (fun i' s => hGle _)
      hX rfl, ?_, ?_⟩
  · show bandSet (taperBand (fun i' s => G (b' i' (s, 0))) b') ∩ φ '' standardBall = _
    rw [hX]
    ext x
    constructor
    · rintro ⟨⟨i', s', t, ht, rfl⟩, hx⟩
      exact ⟨⟨i', s', _, abs_mul_le_one_of_pos_of_le_one (hGpos _) (hGle _) ht, rfl⟩, hx⟩
    · rintro ⟨⟨i', s', t, ht, rfl⟩, hx⟩
      refine ⟨⟨i', s', t, ht, ?_⟩, hx⟩
      have hcore : b' i' (s', 0) ∈ φ '' standardBall := by
        by_contra hc
        obtain ⟨i, s, e, he, heq, hoff⟩ :=
          exists_crossSection_eq h hb' hX hout hpiece (by simp) hc
        refine hoff (e * t) (abs_mul_le_one_of_abs_eq_one he ht) ?_
        rw [← heq _ (abs_le.1 (abs_mul_le_one_of_abs_eq_one he ht)),
          mul_mul_cancel_of_abs_eq_one he]
        exact hx
      rw [taperBand_apply, hGB _ hcore, one_mul]
  · show _ = bandSet (taperBand (fun i' s => G (b' i' (s, 0))) b') \ φ '' standardBall
    ext x
    constructor
    · rintro ⟨⟨i, s, t, ht, rfl⟩, hx⟩
      refine ⟨?_, hx⟩
      rw [taperBand_apply] at hx ⊢
      have hρt := abs_mul_le_one_of_pos_of_le_one (hGpos (b i (s, 0))) (hGle _) ht
      have hoff : ∀ t₁, |t₁| ≤ 1 → b i (s, t₁) ∉ φ '' standardBall := fun t₁ ht₁ hc =>
        hx (forall_mem_ball_of_mem h ht₁ hc hρt)
      obtain ⟨i', a, w, e, -, he, hp⟩ := hpiece i s s le_rfl fun s₁ hs₁ hc => by
        obtain rfl : s₁ = s := le_antisymm hs₁.2 hs₁.1
        exact hoff 0 (by simp) (image_mono KauffmanSphere.crossBox_subset_standardBall hc)
      have hss : s ∈ Icc s s := ⟨le_rfl, le_rfl⟩
      have hc0 := hp s hss 0 hz
      rw [mul_zero] at hc0
      refine ⟨i', a + w * s, e * t, abs_mul_le_one_of_abs_eq_one he ht, ?_⟩
      rw [taperBand_apply, hc0, ← hp s hss _ (abs_le.1 hρt)]
      congr 2
      ring
    · rintro ⟨⟨i', s', t, ht, rfl⟩, hx⟩
      refine ⟨?_, hx⟩
      rw [taperBand_apply] at hx ⊢
      have hρt := abs_mul_le_one_of_pos_of_le_one (hGpos (b' i' (s', 0))) (hGle _) ht
      obtain ⟨i, s, e, he, heq, -⟩ := exists_crossSection_eq h hb' hX hout hpiece hρt hx
      have hc0 := heq 0 hz
      rw [mul_zero] at hc0
      refine ⟨i, s, e * t, abs_mul_le_one_of_abs_eq_one he ht, ?_⟩
      rw [taperBand_apply, ← hc0, ← heq _ (abs_le.1 (abs_mul_le_one_of_pos_of_le_one
        (hGpos (b' i' (s', 0))) (hGle _) (abs_mul_le_one_of_abs_eq_one he ht)))]
      congr 2
      rw [mul_left_comm, mul_mul_cancel_of_abs_eq_one he]

/-- **A skein triple is made thin off a closed set.**  Let `C` be a closed subset of a Hausdorff
sigma-compact manifold which meets neither the ball of a skein triple with named data nor the
cores of the bands of `L₊`.  Then the three links are joined by isotopies of bands to the links
of a skein triple with the same ball none of which meets `C`: the bands keep their width in the
ball and are made thin where their cross-sections meet `C`. -/
theorem exists_isSkeinTripleAt_disjoint [T2Space M] [SigmaCompactSpace M]
    (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) {C : Set M} (hC : IsClosed C)
    (hBC : Disjoint (φ '' standardBall) C) (hcore : ∀ i s, b i (s, 0) ∉ C) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (Lp' L0' Li' : FramedLink I M),
      IsSkeinTripleAt o φ b' i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp' L0' Li' ∧
      Lp.BandIsotopic Lp' ∧ L0.BandIsotopic L0' ∧ Li.BandIsotopic Li' ∧
      Disjoint (Lp' : Set M) C ∧ Disjoint (L0' : Set M) C ∧ Disjoint (Li' : Set M) C := by
  have hfin : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [h.ball.finrank_eq]; norm_num)
  have hBc : IsCompact (φ '' standardBall) :=
    (isCompact_centredCube (r := 3) (by norm_num)).image h.ball.1.continuous
  -- near their cores the bands do not meet `C`
  obtain ⟨ε, hε, hεC⟩ := exists_pos_forall_mem_of_core_mem (F := fun _ : ℝ => b)
    (fun i => (h.bands.1 i).continuous.comp continuous_snd) (fun _ _ => h.bands.2.1)
    hC.isOpen_compl (fun _ _ i s => hcore i s)
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the core points of the cross-sections which meet `C`
  set Y : Set M := ⋃ i, (fun p : ℝ × ℝ => b i (p.1, 0)) ''
    ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ b i ⁻¹' C) with hY
  have hYc : IsClosed Y := isClosed_iUnion_of_finite fun i =>
    (((isCompact_Icc.prod isCompact_Icc).inter_right
      (hC.preimage (h.bands.1 i).continuous)).image
      ((h.bands.1 i).continuous.comp (continuous_fst.prodMk continuous_const))).isClosed
  have hYB : Disjoint Y (φ '' standardBall) := by
    rw [Set.disjoint_left]
    intro x hx hxB
    obtain ⟨i, p, ⟨hp, hpC⟩, rfl⟩ := mem_iUnion.1 hx
    exact Set.disjoint_left.1 hBC (forall_mem_ball_of_mem h (by simp) hxB (abs_le.2 hp.2)) hpC
  have hYmem : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ C → b i (s, 0) ∈ Y := by
    intro i s t ht hC'
    have hfr : ∀ t', b i (Int.fract s, t') = b i (s, t') := fun t' => by
      have h2 := apply_add_int_of_periodic (h.bands.2.1 i) ⌊s⌋ (Int.fract s) t'
      rw [Int.fract_add_floor] at h2
      exact h2.symm
    refine mem_iUnion.2 ⟨i, (Int.fract s, t),
      ⟨⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, ?_⟩, hfr 0⟩
    show b i (Int.fract s, t) ∈ C
    rwa [hfr]
  -- the width function
  obtain ⟨f, hf0, hf1, hf01⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed I hYc hBc.isClosed hYB (n := ⊤)
  set δ : ℝ := min ε 1 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    have := min_le_right ε 1
    rw [hδ]
    linarith
  have hδε : δ < ε := by
    have := min_le_left ε 1
    rw [hδ]
    linarith
  set G : M → ℝ := fun x => δ + (1 - δ) * f x with hGdef
  have hG : ContMDiff I 𝓘(ℝ, ℝ) ∞ G :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp f.contMDiff
  have hGpos : ∀ x, 0 < G x := fun x => by
    have h1 : 0 ≤ (1 - δ) * f x := mul_nonneg (by linarith) (hf01 x).1
    show 0 < δ + (1 - δ) * f x
    linarith
  have hGle : ∀ x, G x ≤ 1 := fun x => by
    have h1 : (1 - δ) * f x ≤ (1 - δ) * 1 :=
      mul_le_mul_of_nonneg_left (hf01 x).2 (by linarith)
    show δ + (1 - δ) * f x ≤ 1
    linarith
  have hGB : ∀ x ∈ φ '' standardBall, G x = 1 := fun x hx => by
    show δ + (1 - δ) * f x = 1
    rw [hf1 hx]
    simp
  have hGY : ∀ x ∈ Y, G x = δ := fun x hx => by
    show δ + (1 - δ) * f x = δ
    rw [hf0 hx]
    simp
  -- the bands of `L₊` with these widths
  have hρs : ∀ i, ContDiff ℝ ∞ fun s : ℝ => G (b i (s, 0)) := fun i =>
    contMDiff_iff_contDiff.1
      (hG.comp ((h.bands.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff))
  have hρper : ∀ i (s : ℝ), G (b i (s + 1, 0)) = G (b i (s, 0)) := fun i s => by
    rw [h.bands.2.1 i s 0]
  have hbt := h.bands.taperBand hρs hρper (fun i s => hGpos _) (fun i s => hGle _)
  obtain ⟨L0', hiso0, hin0, hout0⟩ := exists_bandIsotopic_taper_smoothing h hG hGpos hGle hGB
    (Or.inl rfl) h.inter_zero h.diff_zero
  obtain ⟨Li', hisoi, hini, houti⟩ := exists_bandIsotopic_taper_smoothing h hG hGpos hGle hGB
    (Or.inr rfl) h.inter_infty h.diff_infty
  have hPC : Disjoint (bandSet (taperBand (fun i s => G (b i (s, 0))) b)) C := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, s, t, ht, rfl⟩ hxC
    rw [taperBand_apply] at hxC
    have hρt := abs_mul_le_one_of_pos_of_le_one (hGpos (b i (s, 0))) (hGle _) ht
    have hGδ : G (b i (s, 0)) = δ := hGY _ (hYmem i s _ hρt hxC)
    refine hεC 0 h00 i s _ ?_ hxC
    rw [hGδ, abs_mul, abs_of_pos hδ0]
    calc δ * |t| ≤ δ * 1 := by gcongr
      _ < ε := by linarith
  have hXC : ∀ X' : FramedLink I M,
      bandSet (taperBand (fun i s => G (b i (s, 0))) b) \ φ '' standardBall =
        (X' : Set M) \ φ '' standardBall → Disjoint (X' : Set M) C := by
    intro X' hX'
    rw [Set.disjoint_left]
    intro x hx hxC
    by_cases hxB : x ∈ φ '' standardBall
    · exact Set.disjoint_left.1 hBC hxB hxC
    · have hx' : x ∈ bandSet (taperBand (fun i s => G (b i (s, 0))) b) \ φ '' standardBall := by
        rw [hX']
        exact ⟨hx, hxB⟩
      exact Set.disjoint_left.1 hPC hx'.1 hxC
  refine ⟨taperBand (fun i s => G (b i (s, 0))) b,
    ⟨bandSet (taperBand (fun i s => G (b i (s, 0))) b), n, _, hbt, rfl⟩, L0', Li',
    ⟨h.ball, hbt, rfl, h.speed_over, h.side_over, fun t ht s hs => ?_, h.speed_under,
      h.side_under, fun t ht s hs => ?_,
      (bandSet_taperBand_inter_ball h hGpos hGle hGB).trans h.inter_crossing,
      hin0.trans h.inter_zero, hini.trans h.inter_infty, hout0, houti⟩,
    FramedLink.bandIsotopic_taperBand h.bands hρs hρper (fun i s => hGpos _)
      (fun i s => hGle _) h.coe_eq rfl, hiso0, hisoi, hPC, hXC L0' hout0, hXC Li' houti⟩
  · have hc := h.over t ht 0 hz
    rw [mul_zero] at hc
    rw [taperBand_apply, hGB _ ⟨_, overStrip_mem_standardBall ⟨ht, hz⟩, hc.symm⟩, one_mul]
    exact h.over t ht s hs
  · have hc := h.under t ht 0 hz
    rw [mul_zero] at hc
    rw [taperBand_apply, hGB _ ⟨_, underStrip_mem_standardBall ⟨ht, hz⟩, hc.symm⟩, one_mul]
    exact h.under t ht s hs

/-- A framed link of an open subset whose image is the underlying set of a framed link of the
manifold is carried to that link by the inclusion. -/
theorem map_subtype_val_eq [T2Space M] {U : TopologicalSpace.Opens M} {K : FramedLink I U}
    {L : FramedLink I M} (h : Subtype.val '' (K : Set U) = (L : Set M)) :
    (K.map Subtype.val : FramedLink I M) = L :=
  FramedLink.ext ((FramedLink.coe_map_subtype_val K).trans h)

/-- **Skein triples are pushed off a closed set.**  Let `C` be a closed subset without interior
points of a Hausdorff sigma-compact manifold off which finitely many smooth curves can be pushed
by an interior diffeotopy supported in any given open set containing `C`.  Then every
skein triple of the manifold is, up to isotopy of each of its three links, the image of a skein
triple of the complement of `C`. -/
theorem exists_isSkeinTriple_opens_of_push [T2Space M] [SigmaCompactSpace M] {C : Set M}
    (hC : IsClosed C) (hCi : interior C = ∅)
    (hpush : ∀ V : Set M, IsOpen V → C ⊆ V → ∀ (m : ℕ) (γ : Fin m → ℝ → M),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) → ∃ Φ : ℝ → M → M, IsInteriorDiffeotopy I Φ ∧
        (∀ u, ∀ x ∉ V, Φ u x = x) ∧ ∀ i t, Φ 1 (γ i t) ∉ C)
    {W : TopologicalSpace.Opens M} (hW : (W : Set M) = Cᶜ) {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    ∃ Kp K0 Ki : FramedLink I W, IsSkeinTriple (o.restrictOpens W) Kp K0 Ki ∧
      Lp.IsotopicB (Kp.map Subtype.val) ∧ L0.IsotopicB (K0.map Subtype.val) ∧
      Li.IsotopicB (Ki.map Subtype.val) := by
  obtain ⟨φ, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, h⟩ := isSkeinTriple_iff_exists.1 h
  -- the ball is squeezed off `C`
  obtain ⟨Φ, φ', hΦ, hφ', hball, hBC⟩ :=
    exists_isInteriorDiffeotopy_ball_disjoint h.ball hC hCi
  obtain ⟨Lp₁, L0₁, Li₁, h₁, hp₁, h0₁, hi₁⟩ := exists_isSkeinTripleAt_image hΦ h hφ' hball
  -- the cores of the bands are pushed off `C`, the ball being fixed
  have hBcl : IsClosed (φ' '' standardBall) :=
    ((isCompact_centredCube (r := 3) (by norm_num)).image hφ'.1.continuous).isClosed
  obtain ⟨Ψ, hΨ, hΨid, hΨC⟩ := hpush (φ' '' standardBall)ᶜ hBcl.isOpen_compl
    (fun x hx hxB => Set.disjoint_left.1 hBC hxB hx) n (fun i s => Φ 1 (b i (s, 0)))
    (fun i => (h₁.bands.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff)
  obtain ⟨Lp₂, L0₂, Li₂, h₂, hp₂, h0₂, hi₂⟩ := exists_isSkeinTripleAt_image hΨ h₁ hφ'
    fun z hz => hΨid 1 _ fun hc => hc (mem_image_of_mem _ hz)
  -- the bands are made thin where they meet `C`
  obtain ⟨b₃, Lp₃, L0₃, Li₃, h₃, hp₃, h0₃, hi₃, hpC, h0C, hiC⟩ :=
    exists_isSkeinTripleAt_disjoint h₂ hC hBC fun i s => hΨC i s
  have hsub : ∀ {S : Set M}, Disjoint S C → S ⊆ (W : Set M) := fun hS => by
    rw [hW]
    exact fun x hx hc => Set.disjoint_left.1 hS hx hc
  obtain ⟨Kp, K0, Ki, hK, hKp, hK0, hKi⟩ :=
    exists_isSkeinTriple_opens h₃ (hsub hBC) (hsub hpC) (hsub h0C) (hsub hiC)
  refine ⟨Kp, K0, Ki, hK, ?_, ?_, ?_⟩
  · rw [map_subtype_val_eq hKp]
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hp₁.isotopic hp₂.isotopic)
      hp₃.isotopic
  · rw [map_subtype_val_eq hK0]
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h0₁.isotopic h0₂.isotopic)
      h0₃.isotopic
  · rw [map_subtype_val_eq hKi]
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hi₁.isotopic hi₂.isotopic)
      hi₃.isotopic

/-! ### Unions with a trivial framed knot -/

omit [IsManifold I ∞ M] in
/-- Making the bands of a family thinner by a constant factor, beside a fixed family of bands
which they do not meet, is an isotopy of bands. -/
theorem bandIsotopic_taperBand_union {m : ℕ} (hb : IsBandFamily I b) {c : Fin m → ℝ × ℝ → M}
    (hc : IsBandFamily I c) (hd : Disjoint (bandSet b) (bandSet c)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {K K' : FramedLink I M} (hK : (K : Set M) = bandSet b ∪ bandSet c)
    (hK' : (K' : Set M) = bandSet (taperBand (fun _ _ => δ) b) ∪ bandSet c) :
    K.BandIsotopic K' := by
  have hw : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) + u * δ ∧ (1 - u) + u * δ ≤ 1 := by
    intro u hu
    constructor
    · rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · have := mul_pos h0 hδ
        linarith [hu.2]
    · have := mul_le_mul_of_nonneg_left hδ1 hu.1
      linarith
  have hsub : ∀ w : ℝ, 0 < w → w ≤ 1 → bandSet (taperBand (fun _ _ => w) b) ⊆ bandSet b := by
    rintro w hw0 hw1 _ ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, w * t, abs_mul_le_one_of_pos_of_le_one hw0 hw1 ht, rfl⟩
  refine ⟨n + m, fun u => Fin.append (taperBand (fun _ _ => (1 - u) + u * δ) b) c, ?_,
    fun u hu => ?_, ?_, ?_⟩
  · refine contMDiff_bands_append (F := fun u => taperBand (fun _ _ => (1 - u) + u * δ) b)
      (F' := fun _ => c) (fun i => ?_) (contMDiff_bands_const hc)
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, ((1 - p.1) + p.1 * δ) * p.2.2) :=
      (contDiff_fst.comp contDiff_snd).prodMk
        (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).mul
          (contDiff_snd.comp contDiff_snd))
    exact (hb.1 i).comp h1.contMDiff
  · exact (hb.taperBand (fun _ => contDiff_const) (fun _ _ => rfl) (fun _ _ => (hw u hu).1)
      (fun _ _ => (hw u hu).2)).append hc (hd.mono_left (hsub _ (hw u hu).1 (hw u hu).2))
  · rw [hK, bandSet_append]
    simp [taperBand_one]
  · rw [hK', bandSet_append]
    simp

/-- **A union with a trivial framed knot inside an open subset is one of it.**  If the standard
ball of the trivial framed knot and the framed link `L` lie in the open subset `U`, the link and
its union with the knot are the images of such a pair of `U`. -/
theorem exists_isTrivialUnion_opens (hφ : IsOrientedBall o φ) {L L' : FramedLink I M}
    (hd : Disjoint (φ '' standardBall) (L : Set M))
    (hL' : (L' : Set M) = (L : Set M) ∪ φ '' standardAnnulus) {U : TopologicalSpace.Opens M}
    (hball : φ '' standardBall ⊆ U) (hL : (L : Set M) ⊆ U) :
    ∃ K K' : FramedLink I U, IsTrivialUnion (o.restrictOpens U) K K' ∧
      Subtype.val '' (K : Set U) = (L : Set M) ∧ Subtype.val '' (K' : Set U) = (L' : Set M) := by
  obtain ⟨φ', hφ', hφeq⟩ := hφ.exists_opens (U := U) hball
  obtain ⟨K, hK⟩ := L.exists_opens hL
  obtain ⟨K', hK'⟩ := L'.exists_opens (U := U) (by
    rw [hL']
    exact union_subset hL ((image_mono standardAnnulus_subset_standardBall).trans hball))
  have hinj := Set.image_injective.2 (Subtype.val_injective (p := fun x : M => x ∈ U))
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ standardBall →
      Subtype.val '' (φ' '' S) = φ '' S := fun S hS => image_val_image_of_eqOn hφeq hS
  refine ⟨K, K', ⟨φ', hφ', ?_, ?_⟩, hK, hK'⟩
  · rw [← himg _ subset_rfl, ← hK] at hd
    exact (disjoint_image_iff Subtype.val_injective).1 hd
  · apply hinj
    rw [image_union, himg _ standardAnnulus_subset_standardBall, hK, hK']
    exact hL'

/-- **Unions with a trivial framed knot are pushed off a closed set.**  Let `C` be a closed
subset without interior points of a Hausdorff manifold off which finitely many smooth curves
can be pushed by an interior diffeotopy supported in any given open set containing `C`.
Then every framed link together with its union with a trivial framed knot is, up to isotopy of
the two links, the image of such a pair of the complement of `C`. -/
theorem exists_isTrivialUnion_opens_of_push [T2Space M] {C : Set M} (hC : IsClosed C)
    (hCi : interior C = ∅)
    (hpush : ∀ V : Set M, IsOpen V → C ⊆ V → ∀ (m : ℕ) (γ : Fin m → ℝ → M),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) → ∃ Φ : ℝ → M → M, IsInteriorDiffeotopy I Φ ∧
        (∀ u, ∀ x ∉ V, Φ u x = x) ∧ ∀ i t, Φ 1 (γ i t) ∉ C)
    {W : TopologicalSpace.Opens M} (hW : (W : Set M) = Cᶜ) {L L' : FramedLink I M}
    (h : IsTrivialUnion o L L') :
    ∃ K K' : FramedLink I W, IsTrivialUnion (o.restrictOpens W) K K' ∧
      L.IsotopicB (K.map Subtype.val) ∧ L'.IsotopicB (K'.map Subtype.val) := by
  obtain ⟨φ, hφ, hd, hL'⟩ := h
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the ball is squeezed off `C`
  obtain ⟨Φ, φ', hΦ, hφ', hball, hBC⟩ := exists_isInteriorDiffeotopy_ball_disjoint hφ hC hCi
  have hΦinj := hΦ.injective 1 h11
  obtain ⟨L₁, hL₁, hiso₁⟩ := exists_bandIsotopic_image hΦ L
  obtain ⟨L₁', hL₁', hiso₁'⟩ := exists_bandIsotopic_image hΦ L'
  have hsub : ∀ A ⊆ standardBall, Φ 1 '' (φ '' A) = φ' '' A := fun A hA => by
    rw [image_image]
    exact image_congr fun z hz => hball z (hA hz)
  have hd₁ : Disjoint (φ' '' standardBall) (L₁ : Set M) := by
    rw [hL₁, ← hsub standardBall subset_rfl]
    exact (disjoint_image_iff hΦinj).2 hd
  have hL₁'' : (L₁' : Set M) = (L₁ : Set M) ∪ φ' '' standardAnnulus := by
    rw [hL₁', hL', image_union, hL₁, hsub _ standardAnnulus_subset_standardBall]
  -- the cores of the bands are pushed off `C`, the ball being fixed
  obtain ⟨n, b, hb, hLb⟩ := L₁.exists_bands
  have hLb : (L₁ : Set M) = bandSet b := hLb
  have hBcl : IsClosed (φ' '' standardBall) :=
    ((isCompact_centredCube (r := 3) (by norm_num)).image hφ'.1.continuous).isClosed
  obtain ⟨Ψ, hΨ, hΨid, hΨC⟩ := hpush (φ' '' standardBall)ᶜ hBcl.isOpen_compl
    (fun x hx hxB => Set.disjoint_left.1 hBC hxB hx) n (fun i s => b i (s, 0))
    (fun i => (hb.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff)
  have hΨinj := hΨ.injective 1 h11
  obtain ⟨L₂, hL₂, hiso₂⟩ := exists_bandIsotopic_image hΨ L₁
  obtain ⟨L₂', hL₂', hiso₂'⟩ := exists_bandIsotopic_image hΨ L₁'
  have hfix : ∀ A ⊆ φ' '' standardBall, Ψ 1 '' A = A := fun A hA => by
    have h1 : ∀ x ∈ A, Ψ 1 x = id x := fun x hx => hΨid 1 x fun hc => hc (hA hx)
    rw [image_congr h1, image_id]
  have hd₂ : Disjoint (φ' '' standardBall) (L₂ : Set M) := by
    rw [hL₂, ← hfix _ subset_rfl]
    exact (disjoint_image_iff hΨinj).2 hd₁
  have hL₂'' : (L₂' : Set M) = (L₂ : Set M) ∪ φ' '' standardAnnulus := by
    rw [hL₂', hL₁'', image_union, hL₂,
      hfix _ (image_mono standardAnnulus_subset_standardBall)]
  have hb₂ : IsBandFamily I fun i p => Ψ 1 (b i p) :=
    hb.comp_of_injOn (hΨ.contMDiff_apply 1) hΨinj.injOn
      (fun x _ => hΨ.injective_mfderiv 1 h11 x) fun x hx => by
        obtain ⟨i, s, t, ht, rfl⟩ := hx
        exact (hΨ.isInteriorPoint_apply_iff h11).2 (hb.2.2.2.2 i s t ht)
  have hL₂b : (L₂ : Set M) = bandSet fun i p => Ψ 1 (b i p) := by
    rw [hL₂, hLb, bandSet_comp]
  -- the bands are made thin
  obtain ⟨ε, hε, hεC⟩ := exists_pos_forall_mem_of_core_mem
    (F := fun (_ : ℝ) i p => Ψ 1 (b i p))
    (fun i => (hb₂.1 i).continuous.comp continuous_snd) (fun _ _ => hb₂.2.1)
    hC.isOpen_compl (fun _ _ i s => hΨC i s)
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set δ : ℝ := min ε 1 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have := min_le_right ε 1
    rw [hδ]
    linarith
  have hδε : δ < ε := by
    have := min_le_left ε 1
    rw [hδ]
    linarith
  have hbt := hb₂.taperBand (π := fun _ _ => δ) (fun _ => contDiff_const) (fun _ _ => rfl)
    (fun _ _ => hδ0) (fun _ _ => hδ1)
  have hsub₃ : bandSet (taperBand (fun _ _ => δ) fun i p => Ψ 1 (b i p)) ⊆ (L₂ : Set M) := by
    rw [hL₂b]
    rintro _ ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, δ * t, abs_mul_le_one_of_pos_of_le_one hδ0 hδ1 ht, rfl⟩
  have hC₃ : Disjoint (bandSet (taperBand (fun _ _ => δ) fun i p => Ψ 1 (b i p))) C := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, s, t, ht, rfl⟩ hxC
    refine hεC 0 h00 i s (δ * t) ?_ hxC
    rw [abs_mul, abs_of_pos hδ0]
    calc δ * |t| ≤ δ * 1 := by gcongr
      _ < ε := by linarith
  -- the band of the trivial framed knot
  obtain ⟨T, hT, -⟩ := exists_isTrivialUnion_empty hφ'
  obtain ⟨m, c, hc, hTc⟩ := T.exists_bands
  have hcA : bandSet c = φ' '' standardAnnulus := hTc.symm.trans hT
  have hdc : Disjoint (bandSet fun i p => Ψ 1 (b i p)) (bandSet c) := by
    rw [hcA, ← hL₂b]
    exact (hd₂.mono_left (image_mono standardAnnulus_subset_standardBall)).symm
  obtain ⟨L₃, hL₃⟩ : ∃ L₃ : FramedLink I M,
      (L₃ : Set M) = bandSet (taperBand (fun _ _ => δ) fun i p => Ψ 1 (b i p)) :=
    ⟨⟨_, n, _, hbt, rfl⟩, rfl⟩
  obtain ⟨L₃', hL₃'⟩ : ∃ L₃' : FramedLink I M, (L₃' : Set M) =
      bandSet (taperBand (fun _ _ => δ) fun i p => Ψ 1 (b i p)) ∪ bandSet c :=
    ⟨⟨_, n + m, _, hbt.append hc (hdc.mono_left (hL₂b ▸ hsub₃)), (bandSet_append _ _).symm⟩,
      rfl⟩
  have hiso₃ : L₂.BandIsotopic L₃ :=
    FramedLink.bandIsotopic_taperBand hb₂ (fun _ => contDiff_const) (fun _ _ => rfl)
      (fun _ _ => hδ0) (fun _ _ => hδ1) hL₂b hL₃
  have hiso₃' : L₂'.BandIsotopic L₃' :=
    bandIsotopic_taperBand_union hb₂ hc hdc hδ0 hδ1 (by rw [hL₂'', hL₂b, hcA]) hL₃'
  -- the pair lies in the complement of `C`
  have hsubW : ∀ {S : Set M}, Disjoint S C → S ⊆ (W : Set M) := fun hS => by
    rw [hW]
    exact fun x hx hc => Set.disjoint_left.1 hS hx hc
  obtain ⟨K, K', hK, hKL, hKL'⟩ := exists_isTrivialUnion_opens hφ' (L := L₃) (L' := L₃')
    (by rw [hL₃]; exact hd₂.mono_right hsub₃) (by rw [hL₃', hL₃, hcA]) (hsubW hBC)
    (by rw [hL₃]; exact hsubW hC₃)
  refine ⟨K, K', hK, ?_, ?_⟩
  · rw [map_subtype_val_eq hKL]
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.trans _ _ _ hiso₁.isotopic hiso₂.isotopic) hiso₃.isotopic
  · rw [map_subtype_val_eq hKL']
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.trans _ _ _ hiso₁'.isotopic hiso₂'.isotopic) hiso₃'.isotopic

end Skein.CoreComplement
