/-
The crossing change for the cores of framed oriented links.
-/
import Canon.Skein.FramedSkeinModule
import Canon.Lemmas.Skein.CrossingFlipBands
import Canon.Lemmas.Skein.OrientedFraming
import Canon.Lemmas.Skein.Homotopy.Invariance
import Canon.Lemmas.Skein.CoreTube

/-!
# Changing a crossing of framed oriented links

Let `d` be a core system of an oriented three-manifold which is standard at a crossing in a chart
`φ`, both strands run in the directions of the axes.  The bands of a framing of `d` may be taken
to be the standard crossing in the ball, and the crossing flip of the ball, extended to `M` by
the identity, carries them to a family of bands with the crossing changed
(`Skein.Homotopy.IsCrossing.exists_isCrossingChange`).

So a function of framed oriented links which has the same value on isotopic links, on a link and
the link with one more twist of the framing, and on two links which differ by the change of a
crossing, has the same value on all framings of two core systems which differ by the crossing
change at a flat crossing: it gives a core relation
(`Skein.OrientedFramedLink.coreRelation`), whatever the directions of the two strands are, as the
chart may be turned by quarter turns.

The two sides of the bands at the crossing can be chosen, and are chosen so that the same side is
up on both strands (`Skein.IsSidedCrossingChange`): the crossing then has an oriented smoothing
even if it is a crossing of a component with itself.

## Main definitions and results

* `Skein.IsSidedCrossingChange`: a crossing change with the same side of the bands up.
* `Skein.exists_crossingFlip_of_preserves`: the crossing flip of a chart of a manifold.
* `Skein.injective_mfderiv_of_eqOn_rect`: the differential on a rectangle decides injectivity.
* `Skein.Homotopy.IsCrossing.exists_crossingBands`: bands with the crossing and with the crossing
  changed, in a given chart.
* `Skein.Homotopy.IsCrossing.exists_isCrossingChange`: bands with the crossing and with the
  crossing changed, on given cores.
* `Skein.Homotopy.IsCrossing.halfTurn`: a standard crossing seen after a half turn.
* `Skein.OrientedFramedLink.coreRelation`: the core relation of such a function.
* `Skein.OrientedFramedLink.apply_eq_of_homotopic_cores`: such a function has the same value on
  two links whose cores are freely homotopic, one by one.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If a map `F` of the plane is, on the rectangle `{(t₀ + c t, e s) | |t| ≤ 3, |s| ≤ 1}`, the
map `G` in the coordinates `(t, s)`, and the differential of `G` at a point of the rectangle is
injective, then so is the differential of `F` at the corresponding point. -/
theorem injective_mfderiv_of_eqOn_rect {F G : ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ F) (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G) {t₀ c e : ℝ}
    (hc : c ≠ 0) (he : e ≠ 0)
    (hFG : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, F (t₀ + c * t, e * s) = G (t, s))
    {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1)
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I G (t, s))) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I F (t₀ + c * t, e * s)) := by
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (c • ContinuousLinearMap.id ℝ ℝ).prodMap (e • ContinuousLinearMap.id ℝ ℝ) with hA
  set a : ℝ × ℝ → ℝ × ℝ := fun q => (t₀, (0 : ℝ)) + A q with ha
  have haapp : ∀ q : ℝ × ℝ, a q = (t₀ + c * q.1, e * q.2) := fun q => by
    simp [ha, hA, Prod.map]
  have hda : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) a (t, s) A :=
    (A.hasFDerivAt.const_add _).hasMFDerivAt
  set S := Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 with hS
  have hmem : ((t, s) : ℝ × ℝ) ∈ S := ⟨ht, hs⟩
  have h1 := (((hF.mdifferentiable (by simp)) (a (t, s))).hasMFDerivAt.comp (t, s)
    hda).hasMFDerivWithinAt (s := S)
  have h2 := ((hG.mdifferentiable (by simp)) (t, s)).hasMFDerivAt.hasMFDerivWithinAt (s := S)
  have heq : EqOn (F ∘ a) G S := by
    rintro ⟨t', s'⟩ ⟨ht', hs'⟩
    show F (a (t', s')) = G (t', s')
    rw [haapp]
    exact hFG t' ht' s' hs'
  have h3 := (uniqueDiffOn_crossRect (t, s) hmem).uniqueMDiffWithinAt.eq
    (h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem self_mem_nhdsWithin heq.symm)
      (heq hmem).symm) h2
  have hAsurj : Surjective A := fun q =>
    ⟨(q.1 / c, q.2 / e), Prod.ext (by simp [hA, Prod.map]; field_simp)
      (by simp [hA, Prod.map]; field_simp)⟩
  rw [← haapp (t, s)]
  intro v w hvw
  obtain ⟨v', rfl⟩ := hAsurj v
  obtain ⟨w', rfl⟩ := hAsurj w
  refine congrArg A (hinj ?_)
  rw [← h3]
  exact hvw

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- The crossing change from `bp` to `bm` in some ball with the same side of the bands up on both
strands: the upper band runs through `overStrip` with the sign `1` across and the lower band
through `underStrip` with the sign `-1`. -/
def IsSidedCrossingChange (o : Manifold.Orientation I M) {n : ℕ} (bp bm : Fin n → ℝ × ℝ → M) :
    Prop :=
  ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (i j : Fin n) (t₁ c₁ t₂ c₂ : ℝ),
    IsOrientedBall o φ ∧ IsBandFamily I bp ∧ IsBandFamily I bm ∧ 0 < c₁ ∧ 0 < c₂ ∧
    (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      bp i (t₁ + c₁ * t, 1 * s) = φ (overStrip (t, s)) ∧
        bm i (t₁ + c₁ * t, 1 * s) = φ (oppositeUnderStrip (t, s))) ∧
    (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      bp j (t₂ + c₂ * t, -1 * s) = φ (underStrip (t, s)) ∧
        bm j (t₂ + c₂ * t, -1 * s) = φ (oppositeOverStrip (t, s))) ∧
    bandSet bp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
    ∀ i s t, |t| ≤ 1 → bp i (s, t) ∉ φ '' standardBall → bm i (s, t) = bp i (s, t)

/-- A crossing change with the same side up is a crossing change. -/
theorem IsSidedCrossingChange.isCrossingChange {n : ℕ} {bp bm : Fin n → ℝ × ℝ → M}
    (h : IsSidedCrossingChange o bp bm) : IsCrossingChange o bp bm := by
  obtain ⟨φ, i, j, t₁, c₁, t₂, c₂, hball, hp, hm, hc₁, hc₂, hi, hj, hinter, hout⟩ := h
  exact ⟨φ, hball, hp, hm, ⟨i, t₁, c₁, 1, hc₁, abs_one, hi⟩,
    ⟨j, t₂, c₂, -1, hc₂, by simp, hj⟩, hinter, hout⟩

/-- **The crossing flip of a chart.**  A smooth injective orientation-preserving map `φ` of `ℝ³`
into a manifold has a smooth map `Ψ` of the manifold which is the crossing flip with parameter
`-1` in the chart and the identity outside the image of the standard ball. -/
theorem exists_crossingFlip_of_preserves [T2Space M]
    (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hφi : Injective φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ) :
    ∃ Ψ : M → M, ContMDiff I I ∞ Ψ ∧ (∀ x ∉ φ '' standardBall, Ψ x = x) ∧
      ∀ p, Ψ (φ p) = φ (crossingFlip (-1) p) := by
  classical
  set κ : M → EuclideanSpace ℝ (Fin 3) := Function.invFunOn φ univ with hκdef
  have hκ : ∀ p, κ (φ p) = p := fun p => hφi.injOn.leftInvOn_invFunOn (mem_univ p)
  set Ψ : M → M := fun x => if x ∈ range φ then φ (crossingFlip (-1) (κ x)) else x with hΨ
  have hin : ∀ p, Ψ (φ p) = φ (crossingFlip (-1) p) := fun p => by
    simp only [hΨ, if_pos (mem_range_self p), hκ]
  set K := φ '' {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 2} with hK
  have hfix : ∀ x ∉ K, Ψ x = x := by
    intro x hx
    by_cases h : x ∈ range φ
    · obtain ⟨p, rfl⟩ := h
      obtain ⟨k, hk⟩ := not_forall.1 fun h2 : ∀ k, |p k| ≤ 2 => hx (mem_image_of_mem φ h2)
      rw [hin, flipAux_crossingFlip_eq_self (-1) (not_le.1 hk).le]
    · simp only [hΨ, if_neg h]
  refine ⟨Ψ, fun x => ?_, fun x hx => hfix x fun h => hx ?_, hin⟩
  · by_cases hx : x ∈ range φ
    · have hopen : IsOpen (range φ) := CoreTube.isOpen_range_of_preserves hφs hφo
      have h1 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ x :=
        (CoreTube.contMDiffOn_invFunOn_of_preserves hφs hφi hφo).contMDiffAt
          (hopen.mem_nhds hx)
      have h2 : ContDiff ℝ ∞ (crossingFlip (-1)) :=
        flipAux_contDiff_crossingFlip.comp (contDiff_const.prodMk contDiff_id)
      refine ((hφs.comp h2.contMDiff).contMDiffAt.comp x h1).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp only [hΨ, if_pos hy, comp_apply]
    · have hKc : IsClosed K := ((flipAux_isCompact_cube 2).image hφs.continuous).isClosed
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds (mem_compl fun h => hx (image_subset_range _ _ h))]
        with y hy using hfix y hy
  · exact image_mono (fun p hp k => (hp k).trans (by norm_num)) h

namespace Homotopy

open Fibred

variable {n : ℕ} {d : Fin n → ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A standard crossing seen after a half turn about the third axis. -/
theorem IsCrossing.halfTurn (hst : IsCrossing d φ i₁ i₂ t₁ c₁ t₂ c₂) :
    IsCrossing d (φ ∘ quarterTurn ∘ quarterTurn) i₁ i₂ t₁ (-c₁) t₂ (-c₂) := by
  have hT : ∀ p : EuclideanSpace ℝ (Fin 3),
      quarterTurn (quarterTurn p) = !₂[-p 0, -p 1, p 2] := fun p => by
    simp only [quarterTurn_apply]
    ext k
    fin_cases k <;> simp
  refine ⟨neg_ne_zero.2 hst.speed_over, neg_ne_zero.2 hst.speed_under, fun x hx => ?_,
    fun y hy => ?_, fun i s q hq h => ?_⟩
  · rw [comp_apply, comp_apply, hT, show t₁ + -c₁ * x = t₁ + c₁ * -x by ring,
      hst.strand_over (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, hill_neg]
    simp
  · rw [comp_apply, comp_apply, hT, show t₂ + -c₂ * y = t₂ + c₂ * -y by ring,
      hst.strand_under (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩, hill_neg]
    simp
  · rw [comp_apply, comp_apply, hT] at h
    rcases hst.box i s _ (abs_vec3_le (by rw [abs_neg]; exact hq 0)
      (by rw [abs_neg]; exact hq 1) (hq 2)) h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by simpa using h1, by simpa [hill_neg] using h2⟩
    · exact Or.inr ⟨by simpa using h1, by simpa [hill_neg] using h2⟩

/-- **Bands with a crossing and with the crossing changed, in the chart.**  Let the core system `d`
be standard at a crossing in the chart `φ`, both strands run in the directions of the axes.  Then
there are bands `bp` with the cores `d` that are the standard crossing in the ball of the chart, and
bands `bm` that are the changed crossing there and agree with `bp` outside. -/
theorem IsCrossing.exists_crossingBands [T2Space M] (hE : Module.finrank ℝ E = 3)
    (hd : IsCoreSystem I d) (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hφi : Injective φ) (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ)
    (hst : IsCrossing d φ i₁ i₂ t₁ c₁ t₂ c₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ bp bm : Fin n → ℝ × ℝ → M, IsBandFamily I bp ∧ IsBandFamily I bm ∧
      (∀ i s, bp i (s, 0) = d i s) ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        bp i₁ (t₁ + c₁ * x, 1 * s) = φ (overStrip (x, s)) ∧
          bm i₁ (t₁ + c₁ * x, 1 * s) = φ (oppositeUnderStrip (x, s))) ∧
      (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        bp i₂ (t₂ + c₂ * y, -1 * s) = φ (underStrip (y, s)) ∧
          bm i₂ (t₂ + c₂ * y, -1 * s) = φ (oppositeOverStrip (y, s))) ∧
      bandSet bp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
      ∀ i s t, |t| ≤ 1 → bp i (s, t) ∉ φ '' standardBall → bm i (s, t) = bp i (s, t) := by
  obtain ⟨b, hb, hbc⟩ := hd.exists_isBandFamily hE
  obtain ⟨bp, -, hp, -, -, hpc, hover, hunder, hinter⟩ :=
    hst.exists_band hφs hφi hφo hb hbc (e₁ := 1) (e₂ := -1) abs_one (by simp)
      (L := ⟨bandSet b, n, b, hb, rfl⟩) rfl
  simp only [one_mul] at hover
  obtain ⟨Ψ, hΨs, hΨout, hΨin⟩ := exists_crossingFlip_of_preserves hφs hφi hφo
  have hball : IsOrientedBall o φ := ⟨hφs, hφo, hφi.injOn⟩
  have hper : ∀ i (k : ℤ) s t, bp i (s + k, t) = bp i (s, t) := fun i k s t =>
    apply_add_int_of_periodic (hp.2.1 i) k s t
  have hm₁ : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ k : ℤ,
      Ψ (bp i₁ (t₁ + c₁ * x + k, s)) = φ (oppositeUnderStrip (x, s)) := fun x hx s hs k => by
    rw [hper, hover x hx s hs, hΨin, crossingFlip_neg_one_overStrip (abs_le.2 hs)]
  have hm₂ : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ k : ℤ,
      Ψ (bp i₂ (t₂ + c₂ * y + k, -1 * s)) = φ (oppositeOverStrip (y, s)) := fun y hy s hs k => by
    rw [hper, hunder y hy s hs, hΨin, crossingFlip_neg_one_underStrip (abs_le.2 hs)]
  -- the points of the bands in the ball
  have hcases : ∀ i s t, |t| ≤ 1 → bp i (s, t) ∈ φ '' standardBall →
      (i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, s = t₁ + c₁ * x + k) ∨
        (i = i₂ ∧ ∃ y ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, s = t₂ + c₂ * y + k) := by
    intro i s t ht hmem
    have hx : bp i (s, t) ∈ bandSet bp ∩ φ '' standardBall := ⟨⟨i, s, t, ht, rfl⟩, hmem⟩
    rw [hinter, crossingTangle_inter_standardBall, image_union] at hx
    rcases hx with ⟨_, ⟨q, hq, rfl⟩, hq2⟩ | ⟨_, ⟨q, hq, rfl⟩, hq2⟩
    · obtain ⟨hi, -, k, hk⟩ := hp.2.2.2.1 i i₁ s t _ q.2 ht (abs_le.2 hq.2)
        (hq2.symm.trans (hover q.1 hq.1 q.2 hq.2).symm)
      exact Or.inl ⟨hi, q.1, hq.1, -k, by push_cast; linarith⟩
    · obtain ⟨hi, -, k, hk⟩ := hp.2.2.2.1 i i₂ s t _ (-1 * q.2) ht
        (by rw [neg_one_mul, abs_neg]; exact abs_le.2 hq.2)
        (hq2.symm.trans (hunder q.1 hq.1 q.2 hq.2).symm)
      exact Or.inr ⟨hi, q.1, hq.1, -k, by push_cast; linarith⟩
  have hflipball : ∀ x, Ψ x ∈ φ '' standardBall ↔ x ∈ φ '' standardBall := fun x => by
    by_cases hx : x ∈ φ '' standardBall
    · obtain ⟨p, hpb, rfl⟩ := hx
      rw [hΨin]
      exact iff_of_true (mem_image_of_mem φ (crossingFlip_mem_standardBall (by norm_num) hpb))
        (mem_image_of_mem φ hpb)
    · rw [hΨout x hx]
  have hinjΨ : InjOn Ψ (bandSet bp) := by
    intro x hx y hy hxy
    by_cases hx' : x ∈ φ '' standardBall
    · have hy' : y ∈ φ '' standardBall := by rwa [← hflipball, ← hxy, hflipball]
      obtain ⟨p, hpT, rfl⟩ : x ∈ φ '' (crossingTangle ∩ standardBall) := hinter ▸ ⟨hx, hx'⟩
      obtain ⟨q, hqT, rfl⟩ : y ∈ φ '' (crossingTangle ∩ standardBall) := hinter ▸ ⟨hy, hy'⟩
      rw [hΨin, hΨin, crossingFlip_neg_one hpT, crossingFlip_neg_one hqT] at hxy
      rw [Curl.reflect_injective (hφi hxy)]
    · have hy' : y ∉ φ '' standardBall := fun h => by
        rw [← hflipball, ← hxy, hflipball] at h
        exact hx' h
      rw [hΨout x hx', hΨout y hy'] at hxy
      exact hxy
  have hm : IsBandFamily I fun i q => Ψ (bp i q) := by
    refine ⟨fun i => hΨs.comp (hp.1 i), fun i s t => congrArg Ψ (hp.2.1 i s t),
      fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_, fun i s t ht => ?_⟩
    · by_cases hmem : bp i (s, t) ∈ φ '' standardBall
      · have hst₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q => φ (oppositeUnderStrip q) :=
          hφs.comp contDiff_oppositeUnderStrip.contMDiff
        have hst₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q => φ (oppositeOverStrip q) :=
          hφs.comp contDiff_oppositeOverStrip.contMDiff
        have key : ∀ (a : Fin n) (t₀ c e : ℝ) (G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
            c ≠ 0 → e * e = 1 → ContDiff ℝ ∞ G → (∀ q, Injective (fderiv ℝ G q)) →
            (∀ x ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1, ∀ k : ℤ,
              Ψ (bp a (t₀ + c * x + k, e * r)) = φ (G (x, r))) →
            ∀ x ∈ Icc (-3 : ℝ) 3, ∀ k : ℤ,
              Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Ψ (bp a q)) (t₀ + c * x + k, t)) := by
          intro a t₀ c e G hc he hG hGi hrect x hx k
          have het : e * t ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
            rw [abs_mul, (by rcases mul_self_eq_one_iff.1 he with h | h <;> simp [h] : |e| = 1),
              one_mul]
            exact ht)
          have h := injective_mfderiv_of_eqOn_rect (G := fun q => φ (G q))
            (hΨs.comp (hp.1 a)) (hφs.comp hG.contMDiff) (t₀ := t₀ + k) hc
            (left_ne_zero_of_mul_eq_one he)
            (fun x' hx' r hr => by
              rw [comp_apply, show t₀ + k + c * x' = t₀ + c * x' + k by ring]
              exact hrect x' hx' r hr k)
            hx het
            (StripSurgery.injective_mfderiv_comp_of_isOrientedBall hball
              (hG.differentiable (by simp) _) (hGi _))
          rwa [← mul_assoc, he, one_mul, show t₀ + k + c * x = t₀ + c * x + k by ring] at h
        rcases hcases i s t ht hmem with ⟨rfl, x, hx, k, rfl⟩ | ⟨rfl, y, hy, k, rfl⟩
        · exact key i t₁ c₁ 1 _ hc₁.ne' (one_mul 1) contDiff_oppositeUnderStrip
            injective_fderiv_oppositeUnderStrip
            (fun x hx r hr k => by rw [one_mul]; exact hm₁ x hx r hr k) x hx k
        · exact key i t₂ c₂ (-1) _ hc₂.ne' (by norm_num) contDiff_oppositeOverStrip
            injective_fderiv_oppositeOverStrip hm₂ y hy k
      · have hopen : IsOpen {q : ℝ × ℝ | bp i q ∉ φ '' standardBall} :=
          ((isCompact_standardBall.image hφs.continuous).isClosed.isOpen_compl).preimage
            (hp.1 i).continuous
        have hev : (fun q => Ψ (bp i q)) =ᶠ[𝓝 (s, t)] bp i := by
          filter_upwards [hopen.mem_nhds hmem] with q hq using hΨout _ hq
        rw [hev.mfderiv_eq]
        exact hp.2.2.1 i s t ht
    · exact hp.2.2.2.1 i j s t s' t' ht ht'
        (hinjΨ ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', rfl⟩ heq)
    · by_cases hmem : bp i (s, t) ∈ φ '' standardBall
      · obtain ⟨p, -, hpe⟩ := hmem
        show I.IsInteriorPoint (Ψ (bp i (s, t)))
        rw [← hpe, hΨin]
        exact StripSurgery.isInteriorPoint_of_isOrientedBall hball _
      · show I.IsInteriorPoint (Ψ (bp i (s, t)))
        rw [hΨout _ hmem]
        exact hp.2.2.2.2 i s t ht
  refine ⟨bp, fun i q => Ψ (bp i q), hp, hm, hpc,
    fun x hx s hs => ⟨by rw [one_mul]; exact hover x hx s hs, ?_⟩,
    fun y hy s hs => ⟨hunder y hy s hs, ?_⟩, hinter, fun i s t _ hx => hΨout _ hx⟩
  · simpa using hm₁ x hx s hs 0
  · simpa using hm₂ y hy s hs 0

/-- **Bands with a crossing and with the crossing changed.**  Let the core system `d` be standard
at a crossing in the chart `φ`, both strands run in the directions of the axes.  Then there are a
family of bands `bp` with the cores `d` and a family `bm` which differ by the change of this
crossing, the cores of `bm` being those of `d` moved by the crossing flip of the chart: they are
the cores of `d` outside the ball and the two strands with their heights reversed inside. -/
theorem IsCrossing.exists_isCrossingChange [T2Space M] (hE : Module.finrank ℝ E = 3)
    (hd : IsCoreSystem I d) (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hφi : Injective φ) (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ)
    (hst : IsCrossing d φ i₁ i₂ t₁ c₁ t₂ c₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ bp bm : Fin n → ℝ × ℝ → M, IsBandFamily I bp ∧ IsBandFamily I bm ∧
      IsSidedCrossingChange o bp bm ∧ (∀ i s, bp i (s, 0) = d i s) ∧
      (∀ i s, d i s ∉ φ '' standardBall → bm i (s, 0) = d i s) ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ k : ℤ, bm i₁ (t₁ + c₁ * x + k, 0) = φ !₂[x, 0, -hill x]) ∧
      ∀ y ∈ Icc (-3 : ℝ) 3, ∀ k : ℤ, bm i₂ (t₂ + c₂ * y + k, 0) = φ !₂[0, y, hill y] := by
  obtain ⟨bp, bm, hp, hm, hpc, h₁, h₂, hinter, hout⟩ :=
    hst.exists_crossingBands hE hd hφs hφi hφo hc₁ hc₂
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  refine ⟨bp, bm, hp, hm, ⟨φ, i₁, i₂, t₁, c₁, t₂, c₂, ⟨hφs, hφo, hφi.injOn⟩, hp, hm, hc₁, hc₂, h₁,
    h₂, hinter, hout⟩, hpc, fun i s hx => ?_, fun x hx k => ?_, fun y hy k => ?_⟩
  · rw [← hpc] at hx ⊢
    exact hout i s 0 (by simp) hx
  · have h := (h₁ x hx 0 h0).2
    rw [mul_zero] at h
    rw [apply_add_int_of_periodic (hm.2.1 i₁) k, h]
    simp [oppositeUnderStrip]
  · have h := (h₂ y hy 0 h0).2
    rw [mul_zero] at h
    rw [apply_add_int_of_periodic (hm.2.1 i₂) k, h]
    simp [oppositeOverStrip]

end Homotopy

namespace OrientedFramedLink

open Fibred

variable {n : ℕ} {X : Type*} {f : OrientedFramedLink I M → X}

/-- **A crossing change of standard cores.**  Let `f` have the same value on isotopic links, on a
link with a twist of the framing and on links which differ by a crossing change with the same side
up.  If the core
systems `d` and `d'` are a standard crossing and the crossing turned by a quarter in one chart and
agree outside the ball, then `f` has the same value on all their framings. -/
theorem apply_eq_of_isCrossing [T2Space M] (hE : Module.finrank ℝ E = 3)
    (hiso : ∀ L L', Isotopic L L' → f L = f L')
    (htw : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (g : ℝ × ℝ → M) (hb : IsBandFamily I b)
      (hg : IsBandFamily I (Function.update b k g)), IsFramingTwistAt o b k g →
        f ⟨n, _, hg⟩ = f ⟨n, b, hb⟩)
    (hcc : ∀ (n : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (hp : IsBandFamily I bp)
      (hm : IsBandFamily I bm), IsSidedCrossingChange o bp bm → f ⟨n, bp, hp⟩ = f ⟨n, bm, hm⟩)
    {d d' : Fin n → ℝ → M} (hd : IsCoreSystem I d) (hd' : IsCoreSystem I d')
    (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hφi : Injective φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ)
    {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ} (hst : Homotopy.IsCrossing d φ i₁ i₂ t₁ c₁ t₂ c₂)
    (hst' : Homotopy.IsCrossing d' (φ ∘ quarterTurn) i₂ i₁ t₂ c₂ t₁ (-c₁))
    (hout : ∀ i s, d i s ∉ φ '' standardBall → d' i s = d i s)
    (hout' : ∀ i s, d' i s ∉ φ '' standardBall → d i s = d' i s)
    {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hbc : ∀ i s, b i (s, 0) = d i s) (hbc' : ∀ i s, b' i (s, 0) = d' i s) :
    f ⟨n, b, hb⟩ = f ⟨n, b', hb'⟩ := by
  -- both strands in the directions of the axes
  have key : ∀ {d d' : Fin n → ℝ → M}, IsCoreSystem I d →
      ∀ {φ : EuclideanSpace ℝ (Fin 3) → M}, IsOrientedBall o φ → Injective φ →
      ∀ {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}, 0 < c₁ → 0 < c₂ →
      Homotopy.IsCrossing d φ i₁ i₂ t₁ c₁ t₂ c₂ →
      Homotopy.IsCrossing d' (φ ∘ quarterTurn) i₂ i₁ t₂ c₂ t₁ (-c₁) →
      (∀ i s (k : ℤ), d' i (s + k) = d' i s) →
      (∀ i s, d i s ∉ φ '' standardBall → d' i s = d i s) →
      ∀ {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b'),
        (∀ i s, b i (s, 0) = d i s) → (∀ i s, b' i (s, 0) = d' i s) →
          f ⟨n, b, hb⟩ = f ⟨n, b', hb'⟩ := by
    intro d d' hd φ hball hφi i₁ i₂ t₁ c₁ t₂ c₂ hc₁ hc₂ hst hst' hper' hout b b' hb hb' hbc hbc'
    obtain ⟨bp, bm, hp, hm, hch, hpc, hmout, hm₁, hm₂⟩ :=
      hst.exists_isCrossingChange hE hd hball.1 hφi hball.2.1 hc₁ hc₂
    have hmc : ∀ i s, bm i (s, 0) = d' i s := by
      intro i s
      by_cases hx : d i s ∈ φ '' standardBall
      · obtain ⟨q, hq, hqs⟩ := hx
        have h0 := abs_le.1 (hq 0)
        have h1 := abs_le.1 (hq 1)
        rcases hst.box i s q (fun k => (hq k).trans (by norm_num)) hqs.symm with
          ⟨h2, h3⟩ | ⟨h2, h3⟩
        · have h4 : d i s = d i₁ (t₁ + c₁ * q 0) := by
            rw [hst.strand_over (q 0) ⟨by linarith, by linarith⟩, ← hqs, ← h2, ← h3]
            exact congrArg φ (Homotopy.eq_vec3 q)
          obtain ⟨rfl, k, hk⟩ := hd.2.2.2.1 i₁ i (t₁ + c₁ * q 0) s h4.symm
          rw [hk, hm₁ (q 0) ⟨h0.1, h0.2⟩, hper',
            show t₁ + c₁ * q 0 = t₁ + -c₁ * -q 0 by ring,
            hst'.strand_under (-q 0) ⟨by linarith, by linarith⟩, hill_neg]
          simp [quarterTurn_apply]
        · have h4 : d i s = d i₂ (t₂ + c₂ * q 1) := by
            rw [hst.strand_under (q 1) ⟨by linarith, by linarith⟩, ← hqs, ← h2, ← h3]
            exact congrArg φ (Homotopy.eq_vec3 q)
          obtain ⟨rfl, k, hk⟩ := hd.2.2.2.1 i₂ i (t₂ + c₂ * q 1) s h4.symm
          rw [hk, hm₂ (q 1) ⟨h1.1, h1.2⟩, hper',
            hst'.strand_over (q 1) ⟨by linarith, by linarith⟩]
          simp [quarterTurn_apply]
      · rw [hmout i s hx, hout i s hx]
    exact ((apply_eq_of_core_eq o hE hiso htw hb hp
      fun i s => (hpc i s).trans (hbc i s).symm).trans (hcc n bp bm hp hm hch)).trans
        (apply_eq_of_core_eq o hE hiso htw hm hb' fun i s => (hbc' i s).trans (hmc i s).symm)
  have hball : IsOrientedBall o φ := ⟨hφs, hφo, hφi.injOn⟩
  have hball₁ := hball.comp_quarterTurn
  have hball₂ := hball₁.comp_quarterTurn
  have hball₃ := hball₂.comp_quarterTurn
  have hq := quarterTurn.injective
  have himg : ∀ ψ : EuclideanSpace ℝ (Fin 3) → M,
      (ψ ∘ quarterTurn) '' standardBall = ψ '' standardBall := fun ψ =>
    image_comp_quarterTurn_standardBall ψ
  rcases hst.speed_over.lt_or_gt with h1 | h1 <;> rcases hst.speed_under.lt_or_gt with h2 | h2
  · -- both strands backwards: a half turn
    refine key (φ := φ ∘ quarterTurn ∘ quarterTurn) hd hball₂ ((hφi.comp hq).comp hq)
      (neg_pos.2 h1) (neg_pos.2 h2) hst.halfTurn ?_ hd'.apply_add_intCast
      (fun i s hx => hout i s (by rwa [← comp_assoc, himg, himg] at hx)) hb hb' hbc hbc'
    exact hst'.halfTurn
  · -- the lower strand of `d'` is turned into the direction of the second axis
    refine (key (φ := φ ∘ quarterTurn) hd' hball₁ (hφi.comp hq) h2 (neg_pos.2 h1) hst' ?_
      hd.apply_add_intCast (fun i s hx => hout' i s (by rwa [himg] at hx)) hb' hb hbc' hbc).symm
    exact hst.halfTurn
  · refine (key (φ := φ ∘ quarterTurn ∘ quarterTurn ∘ quarterTurn) hd' hball₃
      (((hφi.comp hq).comp hq).comp hq) (neg_pos.2 h2) (by linarith : 0 < - -c₁) hst'.halfTurn ?_
      hd.apply_add_intCast
      (fun i s hx => hout' i s (by rwa [← comp_assoc, ← comp_assoc, himg, himg, himg] at hx))
      hb' hb hbc' hbc).symm
    have h := hst.halfTurn.halfTurn
    simp only [neg_neg] at h ⊢
    exact h
  · exact key hd hball hφi h1 h2 hst hst' hd'.apply_add_intCast hout hb hb' hbc hbc'

/-- **The core relation of a function of links.**  Let `f` be a function of framed oriented links
of an oriented three-manifold which has the same value on isotopic links, on a link with one more
twist of the framing, and on two links which differ by the change of a crossing.  Two core
systems are related if `f` has the same value on all their framings; this is a core relation. -/
def coreRelation [T2Space M] (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    (hiso : ∀ L L', Isotopic L L' → f L = f L')
    (htw : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (g : ℝ × ℝ → M) (hb : IsBandFamily I b)
      (hg : IsBandFamily I (Function.update b k g)), IsFramingTwistAt o b k g →
        f ⟨n, _, hg⟩ = f ⟨n, b, hb⟩)
    (hcc : ∀ (n : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (hp : IsBandFamily I bp)
      (hm : IsBandFamily I bm), IsSidedCrossingChange o bp bm → f ⟨n, bp, hp⟩ = f ⟨n, bm, hm⟩) :
    Homotopy.CoreRelation o where
  Rel {n} c c' := ∀ (b b' : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b) (hb' : IsBandFamily I b'),
    (∀ i s, b i (s, 0) = c i s) → (∀ i s, b' i (s, 0) = c' i s) →
      f ⟨n, b, hb⟩ = f ⟨n, b', hb'⟩
  refl c b b' hb hb' h h' :=
    apply_eq_of_core_eq o hE hiso htw hb hb' fun i s => (h' i s).trans (h i s).symm
  symm h b b' hb hb' e e' := (h b' b hb' hb e' e).symm
  trans {n c c' c''} hc' h h' b b'' hb hb'' e e'' := by
    obtain ⟨b', hb', e'⟩ := hc'.exists_isBandFamily hE
    exact (h b b' hb hb' e e').trans (h' b' b'' hb' hb'' e' e'')
  of_isCoreFamily {n C} hC b b' hb hb' e e' := by
    obtain ⟨b₁, -, hb₁, -, e₁, -, hnum⟩ :=
      (coresCarried_of_isCoreFamily hC).1 b ⟨bandSet b, n, b, hb, rfl⟩ hb rfl e
    exact (hiso _ _ hnum).trans
      (apply_eq_of_core_eq o hE hiso htw hb₁ hb' fun i s => (e' i s).trans (e₁ i s).symm)
  of_isFlatCrossing {n c c'} hc hc' {φ} hφs hφi hφo {i₁ i₂ t₁ c₁ t₂ c₂} hst hst' h h'
      b b' hb hb' e e' := by
    obtain ⟨d, hd, ⟨C, hC, hC0, hC1⟩, ha, hb₀, hbox, hoff⟩ :=
      hst.exists_push o hc hφs hφi hφo abs_one
    obtain ⟨d', hd', ⟨C', hC', hC'0, hC'1⟩, ha', hb₀', hbox', hoff'⟩ :=
      hst'.exists_push o hc' hφs hφi hφo (by simp)
    -- framings carried to the pushed systems
    obtain ⟨b₁, -, hb₁, -, e₁, -, hnum⟩ := (coresCarried_of_isCoreFamily hC).1 b
      ⟨bandSet b, n, b, hb, rfl⟩ hb rfl (by rw [hC0]; exact e)
    obtain ⟨b₁', -, hb₁', -, e₁', -, hnum'⟩ := (coresCarried_of_isCoreFamily hC').1 b'
      ⟨bandSet b', n, b', hb', rfl⟩ hb' rfl (by rw [hC'0]; exact e')
    rw [hC1] at e₁
    rw [hC'1] at e₁'
    refine ((hiso _ _ hnum).trans ?_).trans (hiso _ _ hnum').symm
    refine apply_eq_of_isCrossing hE hiso htw hcc hd hd' hφs hφi hφo
      (hst.isCrossing_push ha hb₀ hbox) (hst'.isCrossing_push_quarterTurn ha' hb₀' hbox')
      (fun i s hx => ?_) (fun i s hx => ?_) hb₁ hb₁' e₁ e₁'
    · have h1 := (hoff i s).1 hx
      rw [← h1] at hx
      have h2 := h i s hx
      rw [← h2] at hx
      rw [(hoff' i s).2 hx, h2, h1]
    · have h1 := (hoff' i s).1 hx
      rw [← h1] at hx
      have h2 := h' i s hx
      rw [← h2] at hx
      rw [(hoff i s).2 hx, h2, h1]

/-- **Homotopy invariance.**  A function of framed oriented links of an oriented three-manifold
which has the same value on isotopic links, on a link with one more twist of the framing and on
two links which differ by the change of a crossing with the same side up has the same value on two
links whose cores are
freely homotopic, one by one. -/
theorem apply_eq_of_homotopic_cores [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3)
    (hiso : ∀ L L', Isotopic L L' → f L = f L')
    (htw : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (g : ℝ × ℝ → M) (hb : IsBandFamily I b)
      (hg : IsBandFamily I (Function.update b k g)), IsFramingTwistAt o b k g →
        f ⟨n, _, hg⟩ = f ⟨n, b, hb⟩)
    (hcc : ∀ (n : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (hp : IsBandFamily I bp)
      (hm : IsBandFamily I bm), IsSidedCrossingChange o bp bm → f ⟨n, bp, hp⟩ = f ⟨n, bm, hm⟩)
    {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    {κ κ' : Fin n → C(Circle, M)} (hκ : ∀ i s, Homotopy.loopCurve (κ i) s = b i (s, 0))
    (hκ' : ∀ i s, Homotopy.loopCurve (κ' i) s = b' i (s, 0))
    (h : ∀ i, (κ i).Homotopic (κ' i)) : f ⟨n, b, hb⟩ = f ⟨n, b', hb'⟩ := by
  have e : (fun i => Homotopy.loopCurve (κ i)) = fun i s => b i (s, 0) :=
    funext fun i => funext (hκ i)
  have e' : (fun i => Homotopy.loopCurve (κ' i)) = fun i s => b' i (s, 0) :=
    funext fun i => funext (hκ' i)
  exact (coreRelation o hE hiso htw hcc).rel_of_homotopic hE
    (e ▸ isCoreSystem_of_isBandFamily hb) (e' ▸ isCoreSystem_of_isBandFamily hb') h b b' hb hb'
    (fun i s => (hκ i s).symm) fun i s => (hκ' i s).symm

end OrientedFramedLink

end Skein
