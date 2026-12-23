/-
A trivial component is removed in the relative Kauffman skein module of a convex region of space.
-/
import Canon.Lemmas.Skein.Relative.ArcRead
import Canon.Lemmas.Skein.Relative.FlatBall
import Canon.Lemmas.Skein.Relative.IsoNarrow
import Canon.Lemmas.Skein.Relative.OffCocores
import Canon.Lemmas.Skein.RelativeKauffman.Kink
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Box
import Canon.Lemmas.Skein.Kauffman.TrivialUnionRelation
import Canon.Lemmas.Skein.LinkingSign.Meridian
import Canon.Lemmas.Skein.NLinkLinking
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.Topology.LocalDegree

/-!
# Removing a trivial component in a convex region

In the relative Kauffman skein module of a region of `ℝ³` with convex interior the relation
`L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` holds for every relative framed link `L`.  So the skein and
framing relations, with the relation of the empty link, already give the relations removing a
trivial component.

A trivial knot in a ball which misses a link may be moved, in the complement of the link made
thin, to any other such ball: shrink it, straighten it, turn it and carry it along a broken line
which misses the cores, a set of dimension one.  So it may be put beside a rectangle of the link,
where the relation comes from a curl.  A link without rectangles is carried into a small ball by
a homothety, and the relation is the one of `ℝ³`.

## Main results

* `Skein.RelTrivialMove.eqvGen_union`: any two trivial components of a link are moved onto each
  other.
* `Skein.Directed.RelKauffmanSkeinModule.trivialComponentRelations_eq_bot_of_convex`: in a region of
  `ℝ³` with convex interior the relations removing a trivial component vanish.
* `Skein.Directed.RelKauffmanSkeinModule.trivialComponentRelations_eq_bot_cylinder`: they vanish in
  the cylinder over the unit disc.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace RelTrivialMove

open RelKauffmanCylinder (E3)

variable {N : Set (EuclideanSpace ℝ (Fin 3))} {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
  {n m : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {a₀ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-! ### Orientations and balls -/

/-- A smooth map preserves the orientations `euclidean 3` and `o` as soon as its Jacobian has
everywhere the sign of the Jacobian of an oriented coordinate ball for `o`. -/
theorem preserves_of_det_mul_pos {o : Manifold.Orientation 𝓘(ℝ, E3) E3} {φ : E3 → E3}
    (hφ : IsOrientedBall o φ) {f : E3 → E3}
    (h : ∀ x, 0 < (fderiv ℝ f x).det * (fderiv ℝ φ 0).det) :
    (Manifold.Orientation.euclidean 3).Preserves o f := by
  intro x
  have hd := Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos (f := f) (x := x)
  have hd0 := Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos (f := φ) (x := 0)
  rcases Manifold.Orientation.eq_euclidean_or_eq_neg o with rfl | rfl
  · exact hd.2 ((pos_iff_pos_of_mul_pos (h x)).2 (hd0.1 (hφ.2.1 0)))
  · have hne : ¬ 0 < (fderiv ℝ φ 0).det := fun hp =>
      (hd0.2 hp).not_neg (hφ.2.1 0)
    have hx : ¬ 0 < (fderiv ℝ f x).det := fun hp => hne ((pos_iff_pos_of_mul_pos (h x)).1 hp)
    have hbij : Function.Bijective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) f x) := by
      rw [mfderiv_eq_fderiv]
      have hdet : (fderiv ℝ f x).det ≠ 0 := fun h0 => by simpa [h0] using h x
      exact ((fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero hdet).bijective
    exact ((Manifold.Orientation.euclidean 3).preservesAt_or_neg
      (Manifold.Orientation.euclidean 3) hbij).resolve_left fun hp => hx (hd.1 hp)

/-- The Jacobians of two oriented coordinate balls have the same sign at all points. -/
theorem det_mul_det_pos {o : Manifold.Orientation 𝓘(ℝ, E3) E3} {φ ψ : E3 → E3}
    (hφ : IsOrientedBall o φ) (hψ : IsOrientedBall o ψ) (x y : E3) :
    0 < (fderiv ℝ ψ y).det * (fderiv ℝ φ x).det := by
  have hd := Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos (f := φ) (x := x)
  have hd' := Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos (f := ψ) (x := y)
  have hne : ∀ {g : E3 → E3}, IsOrientedBall o g → ∀ z, (fderiv ℝ g z).det ≠ 0 := fun hg z =>
    BallStandard.det_ne_zero_of_injective (hg.injective_fderiv z)
  rcases Manifold.Orientation.eq_euclidean_or_eq_neg o with rfl | rfl
  · exact mul_pos (hd'.1 (hψ.2.1 y)) (hd.1 (hφ.2.1 x))
  · refine mul_pos_of_neg_of_neg ?_ ?_
    · exact lt_of_le_of_ne (not_lt.1 fun hp => (hd'.2 hp).not_neg (hψ.2.1 y)) (hne hψ y)
    · exact lt_of_le_of_ne (not_lt.1 fun hp => (hd.2 hp).not_neg (hφ.2.1 x)) (hne hφ x)

/-- The standard ball lies in the closed ball of radius `6` about the origin. -/
theorem norm_le_six {x : E3} (hx : x ∈ standardBall) : ‖x‖ ≤ 6 :=
  BallStandard.norm_le_six_of_mem_standardBall hx

/-- The standard ball is star-shaped about the origin. -/
theorem smul_mem_standardBall {x : E3} (hx : x ∈ standardBall) {s : ℝ} (hs : |s| ≤ 1) :
    s • x ∈ standardBall := fun i => by
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hx i)

/-! ### Elementary moves -/

/-- A link and a trivial component, as a subset. -/
def unionBall (φ : E3 → E3) (L : Set E3) : Set E3 :=
  φ '' standardAnnulus ∪ L

/-- A smooth family of embedded standard balls in the interior of the region which miss a
relative link moves a trivial component beside it by an isotopy. -/
theorem relBandIsotopic_of_ball_family (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ b a₀)
    {G : ℝ → E3 → E3} (hG : ContDiff ℝ ∞ fun q : ℝ × E3 => G q.1 q.2)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (G u) standardBall)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ standardBall, Function.Injective (fderiv ℝ (G u) x))
    (hN : ∀ u ∈ Icc (0 : ℝ) 1, G u '' standardBall ⊆ interior N)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (G u '' standardBall) (bandSet b ∪ arcSet a₀)) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ (unionBall (G 0) (bandSet b ∪ arcSet a₀))
      (unionBall (G 1) (bandSet b ∪ arcSet a₀)) := by
  have hband : ∀ (u : ℝ), u ∈ Icc (0 : ℝ) 1 →
      IsBandFamily 𝓘(ℝ, E3) fun _ : Fin 1 => fun p => G u (tiltedBand 0 p) := fun u hu => by
    have hs : ContDiff ℝ ∞ (G u) := hG.comp (contDiff_const.prodMk contDiff_id)
    have hsub : bandSet (fun _ : Fin 1 => tiltedBand 0) ⊆ standardBall := by
      rintro x ⟨-, s, t, ht, rfl⟩
      exact tiltedBand_mem_standardBall 0 ht
    exact (isBandFamily_tiltedBand 0).comp_of_injOn hs.contMDiff ((hinj u hu).mono hsub)
      (fun x hx => by rw [mfderiv_eq_fderiv]; exact himm u hu x (hsub hx))
      fun x _ => BoundarylessManifold.isInteriorPoint
  have key := h.relIsotopic_of_band_family (n' := 1)
    (F := fun u _ p => G u (tiltedBand 0 p))
    (fun _ => (hG.comp (contDiff_fst.prodMk
      ((contDiff_tiltedBand_apply 0).comp contDiff_snd))).contMDiff)
    hband (fun u hu _ s t ht => hN u hu ⟨_, tiltedBand_mem_standardBall 0 ht, rfl⟩)
    (fun u hu => (hd u hu).mono_left (bandSet_comp_tiltedBand_subset (G u) 0))
  simpa only [unionBall, bandSet_comp_tiltedBand_zero] using key

/-- **Narrowing beside a fixed band.**  Closed bands which miss a relative link stay fixed while
the link is narrowed. -/
theorem relBandIsotopic_narrow_beside (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ b a₀) {c : ℝ}
    {w : ℝ → ℝ} (ht : IsTaper c w) {n' : ℕ} {T : Fin n' → ℝ × ℝ → E3}
    (hT : IsBandFamily 𝓘(ℝ, E3) T) (hTN : ∀ i s t, |t| ≤ 1 → T i (s, t) ∈ interior N)
    (hd : Disjoint (bandSet T) (bandSet b ∪ arcSet a₀)) :
    Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ (bandSet T ∪ (bandSet b ∪ arcSet a₀))
      (bandSet T ∪ narrowSet c w b a₀) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, σ = Real.smoothTransition := ⟨_, rfl⟩
  have hσc : ContDiff ℝ ∞ σ := hσ ▸ Real.smoothTransition.contDiff
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u => hσ ▸
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have htap : ∀ u, IsTaper ((1 - σ u) * 1 + σ u * c) fun s => (1 - σ u) * 1 + σ u * w s :=
    fun u => isTaper_one.convex ht (hσI u)
  refine ⟨n' + n, m, fun u => Fin.append T (thinBand ((1 - σ u) * 1 + σ u * c) b),
    fun u => KRel.narrowArc (fun _ s => (1 - σ u) * 1 + σ u * w s) a₀,
    contMDiff_bands_append (F := fun _ => T) (F' := fun u => thinBand ((1 - σ u) * 1 + σ u * c) b)
      (contMDiff_bands_const hT) (fun i => ?_), fun j => ?_, fun u _ => ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        ((q.2.1, ((1 - σ q.1) * 1 + σ q.1 * c) * q.2.2) : ℝ × ℝ) :=
      contDiff_snd.fst.prodMk ((((contDiff_const.sub (hσc.comp contDiff_fst)).mul
        contDiff_const).add ((hσc.comp contDiff_fst).mul contDiff_const)).mul contDiff_snd.snd)
    refine ((h.1.1 i).comp h1.contMDiff).congr fun q => ?_
    simp [thinBand, widthAffine]
  · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        ((q.2.1, ((1 - σ q.1) * 1 + σ q.1 * w q.2.1) * q.2.2) : ℝ × ℝ) :=
      contDiff_snd.fst.prodMk ((((contDiff_const.sub (hσc.comp contDiff_fst)).mul
        contDiff_const).add ((hσc.comp contDiff_fst).mul
          (ht.contDiff.comp contDiff_snd.fst))).mul contDiff_snd.snd)
    refine (h.2.2.1 j).comp h1.contMDiff.contMDiffOn ?_
    rintro ⟨u, s, t⟩ ⟨-, hs, ht'⟩
    refine ⟨hs, abs_le.1 ?_⟩
    rw [abs_mul, abs_of_pos ((htap u).width_pos s hs)]
    exact mul_le_one₀ ((htap u).width_le_one s hs) (abs_nonneg _) (abs_le.2 ht')
  · exact (h.narrow_of_isTaper (htap u)).append_bands hT hTN
      (hd.mono_right (narrowSet_subset (htap u)))
  · have e0 : σ 0 = 0 := hσ ▸ Real.smoothTransition.zero_of_nonpos le_rfl
    simp only [bandSet_append, union_assoc, e0]
    norm_num [thinBand_one, KRel.narrowArc_one]
  · have e1 : σ 1 = 1 := hσ ▸ Real.smoothTransition.one_of_one_le le_rfl
    simp only [bandSet_append, union_assoc, e1]
    norm_num [narrowSet]

/-! ### A small ball -/

/-- The affine picture of the standard ball: centre `c`, size `r`, linear part `A`. -/
def affineBall (c : E3) (r : ℝ) (A : E3 →L[ℝ] E3) (x : E3) : E3 :=
  c + r • A x

/-- The affine picture of the standard ball is small with its size. -/
theorem affineBall_mem_closedBall (c : E3) {r : ℝ} (hr : 0 ≤ r) (A : E3 →L[ℝ] E3) {x : E3}
    (hx : x ∈ standardBall) : affineBall c r A x ∈ closedBall c (r * (‖A‖ * 6)) := by
  rw [affineBall, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left
    ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_left (norm_le_six hx) (norm_nonneg _))) hr

/-- For small sizes a quantity proportional to the size is small. -/
theorem eventually_mul_le (C : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r * C ≤ ρ := by
  have h : Tendsto (fun r : ℝ => r * C) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) (f := fun r : ℝ => r * C)
    simpa using this
  exact h.eventually (Iic_mem_nhds hρ)

/-- **Shrinking and straightening.**  A trivial component in a ball which misses the link is
moved onto every small affine picture with the centre and the differential of the ball. -/
theorem eventually_eqvGen_linearise (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ b a₀)
    {o : Manifold.Orientation 𝓘(ℝ, E3) E3} {φ : E3 → E3} (hφ : IsOrientedBall o φ)
    (hφN : φ '' standardBall ⊆ interior N)
    (hd : Disjoint (φ '' standardBall) (bandSet b ∪ arcSet a₀)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Relation.EqvGen (Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ)
      (unionBall φ (bandSet b ∪ arcSet a₀))
      (unionBall (affineBall (φ 0) r (fderiv ℝ φ 0)) (bandSet b ∪ arcSet a₀)) := by
  have hφc : ContDiff ℝ ∞ φ := hφ.contDiff
  have h0 : (0 : E3) ∈ standardBall := fun i => by simp
  set D : E3 →L[ℝ] E3 := fderiv ℝ φ 0 with hDdef
  let e : E3 ≃L[ℝ] E3 := D.toContinuousLinearEquivOfDetNeZero
    (BallStandard.det_ne_zero_of_injective (hφ.injective_fderiv 0))
  have he : ∀ y, e y = D y := fun y =>
    ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply _ _ y
  set K : ℝ := ‖(e.symm : E3 →L[ℝ] E3)‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hKD : ∀ y, ‖y‖ ≤ K * ‖D y‖ := fun y => by
    calc ‖y‖ = ‖(e.symm : E3 →L[ℝ] E3) (D y)‖ := by rw [← he]; simp
      _ ≤ ‖(e.symm : E3 →L[ℝ] E3)‖ * ‖D y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖D y‖ := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (norm_nonneg _)
  -- near the origin the differential is close to the one at the origin
  obtain ⟨δ, hδ, hclose⟩ : ∃ δ > 0, ∀ y ∈ ball (0 : E3) δ,
      ‖fderiv ℝ φ y - D‖ ≤ 1 / (2 * K) := by
    obtain ⟨δ, hδ, h'⟩ := Metric.continuousAt_iff.1
      (hφc.continuous_fderiv (by simp)).continuousAt (1 / (2 * K)) (by positivity)
    exact ⟨δ, hδ, fun y hy => by simpa [dist_eq_norm] using (h' hy).le⟩
  have hLip : ∀ y ∈ ball (0 : E3) δ, ∀ y' ∈ ball (0 : E3) δ,
      ‖(φ y - D y) - (φ y' - D y')‖ ≤ 1 / (2 * K) * ‖y - y'‖ := by
    intro y hy y' hy'
    have := (convex_ball (0 : E3) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => φ z - D z) (f' := fun z => fderiv ℝ φ z - D)
      (fun z _ => (((hφc.differentiable (by simp)) z).hasFDerivAt.sub
        D.hasFDerivAt).hasFDerivWithinAt) hclose hy' hy
    simpa using this
  -- a closed ball about the centre free of the link
  obtain ⟨ρ, hρ, hfree⟩ : ∃ ρ > 0, closedBall (φ 0) ρ ⊆ interior N \ (bandSet b ∪ arcSet a₀) := by
    have hL : IsClosed (bandSet b ∪ arcSet a₀) := h.isCompact_union.isClosed
    exact nhds_basis_closedBall.mem_iff.1 ((isOpen_interior.sdiff hL).mem_nhds
      ⟨hφN ⟨0, h0, rfl⟩, Set.disjoint_left.1 hd ⟨0, h0, rfl⟩⟩)
  filter_upwards [self_mem_nhdsWithin, eventually_mul_le 7 hδ,
    eventually_mul_le ((‖D‖ + 1 / (2 * K)) * 6) hρ, eventually_mul_le 1 one_pos]
    with r (hr0 : 0 < r) hrδ hrρ hr1
  have hrx : ∀ x ∈ standardBall, r • x ∈ ball (0 : E3) δ := fun x hx => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_le_six hx, norm_nonneg x]
  -- shrink
  have hshrink : Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ (unionBall φ (bandSet b ∪ arcSet a₀))
      (unionBall (fun x => φ (r • x)) (bandSet b ∪ arcSet a₀)) := by
    have hs : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - u * (1 - r) ∧ 1 - u * (1 - r) ≤ 1 := fun u hu =>
      ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ standardBall,
        (1 - u * (1 - r)) • x ∈ standardBall := fun u hu x hx =>
      smul_mem_standardBall hx (abs_le.2 ⟨by linarith [(hs u hu).1], (hs u hu).2⟩)
    have key := relBandIsotopic_of_ball_family h (G := fun u x => φ ((1 - u * (1 - r)) • x))
      (hφc.comp ((contDiff_const.sub (contDiff_fst.mul contDiff_const)).smul contDiff_snd))
      (fun u hu x hx y hy hxy =>
        smul_right_injective E3 (hs u hu).1.ne' (hφ.2.2 (hmem u hu x hx) (hmem u hu y hy) hxy))
      (fun u hu x hx => by
        have hd1 : HasFDerivAt (fun z => φ ((1 - u * (1 - r)) • z))
            ((fderiv ℝ φ ((1 - u * (1 - r)) • x)).comp
              ((1 - u * (1 - r)) • ContinuousLinearMap.id ℝ E3)) x :=
          HasFDerivAt.comp (f := fun z : E3 => (1 - u * (1 - r)) • z) x
            ((hφc.differentiable (by simp)) _).hasFDerivAt
            ((hasFDerivAt_id x).const_smul (1 - u * (1 - r)))
        rw [hd1.fderiv]
        intro v w hvw
        exact smul_right_injective E3 (hs u hu).1.ne'
          (hφ.injective_fderiv _ (by simpa using hvw)))
      (fun u hu => by rintro _ ⟨x, hx, rfl⟩; exact hφN ⟨_, hmem u hu x hx, rfl⟩)
      (fun u hu => hd.mono_left (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, hmem u hu x hx, rfl⟩))
    simpa using key
  -- straighten
  have hH : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ standardBall,
      (1 - u) • φ (r • x) + u • affineBall (φ 0) r D x ∈ closedBall (φ 0) ρ := by
    intro u hu x hx
    refine (convex_closedBall (φ 0) ρ) ?_ ?_ (sub_nonneg.2 hu.2) hu.1 (by ring)
    · have h1 := hLip _ (hrx x hx) 0 (mem_ball_self hδ)
      rw [map_zero, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg hr0.le] at h1
      rw [mem_closedBall, dist_eq_norm]
      have h2 : ‖φ (r • x) - φ 0‖ ≤ ‖φ (r • x) - D (r • x) - φ 0‖ + ‖D (r • x)‖ := by
        refine le_trans (le_of_eq ?_) (norm_add_le _ _)
        congr 1
        abel
      have h3 := D.le_opNorm (r • x)
      rw [norm_smul, Real.norm_of_nonneg hr0.le] at h3
      have h4 : 0 < 1 / (2 * K) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (norm_le_six hx)
        (mul_nonneg (add_nonneg (norm_nonneg D) h4.le) hr0.le)]
    · refine closedBall_subset_closedBall ?_ (affineBall_mem_closedBall _ hr0.le D hx)
      have h4 : 0 < 1 / (2 * K) := by positivity
      nlinarith
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y z : E3, (‖z‖ ≤ 1 / (2 * K) * ‖y‖) →
      D y + (1 - u) • z = 0 → y = 0 := by
    intro u hu y z hz hsum
    have h1 : ‖D y‖ ≤ ‖z‖ := by
      rw [eq_neg_of_add_eq_zero_left hsum, norm_neg, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 hu.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.1])
    have h2 : ‖y‖ ≤ 1 / 2 * ‖y‖ := by
      calc ‖y‖ ≤ K * ‖D y‖ := hKD y
        _ ≤ K * (1 / (2 * K) * ‖y‖) := mul_le_mul_of_nonneg_left (h1.trans hz) hK0.le
        _ = 1 / 2 * ‖y‖ := by field_simp
    exact norm_le_zero_iff.1 (by linarith)
  have hline : Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ
      (unionBall (fun x => φ (r • x)) (bandSet b ∪ arcSet a₀))
      (unionBall (affineBall (φ 0) r D) (bandSet b ∪ arcSet a₀)) := by
    have hG : ContDiff ℝ ∞ fun q : ℝ × E3 =>
        (1 - q.1) • φ (r • q.2) + q.1 • (φ 0 + r • D q.2) :=
      ((contDiff_const.sub contDiff_fst).smul (hφc.comp (contDiff_snd.const_smul r))).add
        (contDiff_fst.smul (contDiff_const.add ((D.contDiff.comp contDiff_snd).const_smul r)))
    have key := relBandIsotopic_of_ball_family h
      (G := fun u x => (1 - u) • φ (r • x) + u • affineBall (φ 0) r D x) hG ?_ ?_
      (fun u hu => by rintro _ ⟨x, hx, rfl⟩; exact (hfree (hH u hu x hx)).1)
      (fun u hu => Set.disjoint_left.2 (by rintro _ ⟨x, hx, rfl⟩; exact (hfree (hH u hu x hx)).2))
    · simpa using key
    · intro u hu x hx y hy hxy
      have hz := hLip _ (hrx x hx) _ (hrx y hy)
      have h0 := hpos u hu (r • x - r • y) _ hz (by
        simp only [affineBall] at hxy
        rw [map_sub, map_smul, map_smul]
        linear_combination (norm := module) hxy)
      exact smul_right_injective E3 hr0.ne' (sub_eq_zero.1 h0)
    · intro u hu x hx
      have hd1 : HasFDerivAt (fun z => (1 - u) • φ (r • z) + u • affineBall (φ 0) r D z)
          ((1 - u) • ((fderiv ℝ φ (r • x)).comp (r • ContinuousLinearMap.id ℝ E3)) +
            u • (r • D)) x :=
        ((((hφc.differentiable (by simp)) (r • x)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul r)).const_smul (1 - u)).add
            (((D.hasFDerivAt.const_smul r).const_add (φ 0)).const_smul u)
      rw [hd1.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h0 := hpos u hu (r • v) ((fderiv ℝ φ (r • x) - D) (r • v))
        (((fderiv ℝ φ (r • x) - D).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hclose _ (hrx x hx)) (norm_nonneg _))) (by
          simp only [add_apply, smul_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
          rw [sub_apply, map_smul D]
          linear_combination (norm := module) hv)
      exact (smul_eq_zero.1 h0).resolve_left hr0.ne'
  exact (Relation.EqvGen.rel _ _ hshrink).trans _ _ _ (Relation.EqvGen.rel _ _ hline)

/-- **Turning a small trivial component.**  Two small affine pictures with the same centre off
the link, whose linear parts have Jacobians of one sign, are moved onto each other. -/
theorem eventually_eqvGen_turn (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ b a₀) {c : E3}
    (hc : c ∈ interior N) (hcL : c ∉ bandSet b ∪ arcSet a₀) {A B : E3 →L[ℝ] E3}
    (hAB : 0 < A.det * B.det) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Relation.EqvGen (Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ)
      (unionBall (affineBall c r A) (bandSet b ∪ arcSet a₀))
      (unionBall (affineBall c r B) (bandSet b ∪ arcSet a₀)) := by
  obtain ⟨ρ, hρ, hfree⟩ : ∃ ρ > 0, closedBall c ρ ⊆ interior N \ (bandSet b ∪ arcSet a₀) :=
    nhds_basis_closedBall.mem_iff.1 ((isOpen_interior.sdiff h.isCompact_union.isClosed).mem_nhds
      ⟨hc, hcL⟩)
  -- linear maps close to each other
  have hseg : ∀ (P Q : E3 →L[ℝ] E3), (∀ u ∈ Icc (0 : ℝ) 1, ((1 - u) • P + u • Q).det ≠ 0) →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), Relation.EqvGen (Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ)
        (unionBall (affineBall c r P) (bandSet b ∪ arcSet a₀))
        (unionBall (affineBall c r Q) (bandSet b ∪ arcSet a₀)) := by
    intro P Q hdet
    filter_upwards [self_mem_nhdsWithin, eventually_mul_le ((‖P‖ + ‖Q‖) * 6) hρ]
      with r (hr0 : 0 < r) hrρ
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ standardBall,
        affineBall c r ((1 - u) • P + u • Q) x ∈ closedBall c ρ := fun u hu x hx =>
      closedBall_subset_closedBall (by
        have h1 : ‖(1 - u) • P + u • Q‖ ≤ ‖P‖ + ‖Q‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
            rw [norm_smul, Real.norm_of_nonneg (by linarith [hu.1, hu.2])] <;>
            exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hu.1, hu.2])
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by norm_num))
          hr0.le).trans hrρ) (affineBall_mem_closedBall c hr0.le _ hx)
    have hinj : ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective ((1 - u) • P + u • Q) := fun u hu =>
      (((1 - u) • P + u • Q).toContinuousLinearEquivOfDetNeZero (hdet u hu)).injective
    have key := relBandIsotopic_of_ball_family h
      (G := fun u => affineBall c r ((1 - u) • P + u • Q))
      (by
        simp only [affineBall, add_apply, smul_apply]
        fun_prop)
      (fun u hu x _ y _ hxy => hinj u hu
        (smul_right_injective E3 hr0.ne' (add_left_cancel hxy)))
      (fun u hu x _ => by
        have hd : HasFDerivAt (affineBall c r ((1 - u) • P + u • Q))
            (r • ((1 - u) • P + u • Q)) x :=
          ((ContinuousLinearMap.hasFDerivAt _).const_smul r).const_add c
        rw [hd.fderiv]
        intro v w hvw
        exact hinj u hu (smul_right_injective E3 hr0.ne' hvw))
      (fun u hu => by rintro _ ⟨x, hx, rfl⟩; exact (hfree (hmem u hu x hx)).1)
      (fun u hu => Set.disjoint_left.2 (by
        rintro _ ⟨x, hx, rfl⟩; exact (hfree (hmem u hu x hx)).2))
    refine Relation.EqvGen.rel _ _ ?_
    have e0 : (1 - (0 : ℝ)) • P + (0 : ℝ) • Q = P := by module
    have e1 : (1 - (1 : ℝ)) • P + (1 : ℝ) • Q = Q := by module
    simpa only [e0, e1] using key
  -- a path of invertible linear maps
  have hB : B.det ≠ 0 := fun h0 => by simp [h0] at hAB
  let eB : E3 ≃L[ℝ] E3 := B.toContinuousLinearEquivOfDetNeZero hB
  have heB : (eB : E3 →L[ℝ] E3) = B := ContinuousLinearMap.ext fun y =>
    B.toContinuousLinearEquivOfDetNeZero_apply hB y
  set C : E3 →L[ℝ] E3 := (eB.symm : E3 →L[ℝ] E3).comp A with hCdef
  have hBC : B.comp C = A := ContinuousLinearMap.ext fun y => by
    rw [hCdef, ← heB]; simp
  have hmul : ∀ P Q : E3 →L[ℝ] E3, (P.comp Q).det = P.det * Q.det := fun P Q =>
    map_mul LinearMap.det (P : E3 →ₗ[ℝ] E3) (Q : E3 →ₗ[ℝ] E3)
  have hC : 0 < C.det := by
    rw [← hBC, hmul] at hAB
    nlinarith [mul_self_pos.2 hB]
  obtain ⟨γ, hγ, hγ0, hγ1, hγd⟩ := ContinuousLinearMap.exists_path_of_det_pos C hC
  let δ : ℝ → E3 →L[ℝ] E3 := fun t => B.comp (γ t)
  have hδc : Continuous δ := continuous_const.clm_comp hγ
  have hδd : ∀ t, (δ t).det ≠ 0 := fun t => by
    rw [hmul]
    exact mul_ne_zero hB (hγd t)
  have hP := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).induction₂'
    (fun t t' => ∀ᶠ r in 𝓝[>] (0 : ℝ), Relation.EqvGen (Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ)
      (unionBall (affineBall c r (δ t)) (bandSet b ∪ arcSet a₀))
      (unionBall (affineBall c r (δ t')) (bandSet b ∪ arcSet a₀))) ?_
    (fun _ _ _ _ _ _ hxy hyz => (hxy.and hyz).mono fun r hr => hr.1.trans _ _ _ hr.2)
    (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  · simpa [δ, hγ0, hγ1, hBC] using hP
  · intro t₀ _
    have hopen : IsOpen {P : E3 →L[ℝ] E3 | P.det ≠ 0} :=
      isOpen_ne_fun ContinuousLinearMap.continuous_det continuous_const
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen (δ t₀) (hδd t₀)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hδc.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (δ t₀) hη))] with t (ht : δ t ∈ Metric.ball (δ t₀) η)
    have h1 := hseg (δ t₀) (δ t) fun u hu => hball
      ((convex_ball (δ t₀) η) (mem_ball_self hη) ht (sub_nonneg.2 hu.2) hu.1 (by ring))
    exact ⟨h1, h1.mono fun r hr => hr.symm _ _⟩

/-- **Carrying a small trivial component.**  A small affine picture is carried along a segment
which misses the link. -/
theorem eventually_eqvGen_segment (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ b a₀) {p q : E3}
    (hpq : segment ℝ p q ⊆ interior N \ (bandSet b ∪ arcSet a₀)) {A : E3 →L[ℝ] E3}
    (hA : A.det ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Relation.EqvGen (Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ)
      (unionBall (affineBall p r A) (bandSet b ∪ arcSet a₀))
      (unionBall (affineBall q r A) (bandSet b ∪ arcSet a₀)) := by
  have hseg : IsCompact (segment ℝ p q) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨ρ, hρ, hsub⟩ :=
    hseg.exists_cthickening_subset_open (isOpen_interior.sdiff h.isCompact_union.isClosed) hpq
  filter_upwards [self_mem_nhdsWithin, eventually_mul_le (‖A‖ * 6) hρ] with r (hr0 : 0 < r) hrρ
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ standardBall,
      affineBall ((1 - u) • p + u • q) r A x ∈ interior N \ (bandSet b ∪ arcSet a₀) :=
    fun u hu x hx => hsub (mem_cthickening_of_dist_le _ _ ρ _
      ⟨1 - u, u, sub_nonneg.2 hu.2, hu.1, by ring, rfl⟩
      ((mem_closedBall.1 (affineBall_mem_closedBall _ hr0.le A hx)).trans hrρ))
  have hinj : Function.Injective A := (A.toContinuousLinearEquivOfDetNeZero hA).injective
  have key := relBandIsotopic_of_ball_family h
    (G := fun u => affineBall ((1 - u) • p + u • q) r A)
    (by simp only [affineBall]; fun_prop)
    (fun u _ x _ y _ hxy => hinj (smul_right_injective E3 hr0.ne' (add_left_cancel hxy)))
    (fun u _ x _ => by
      have hd : HasFDerivAt (affineBall ((1 - u) • p + u • q) r A) (r • A) x :=
        ((ContinuousLinearMap.hasFDerivAt _).const_smul r).const_add _
      rw [hd.fderiv]
      intro v w hvw
      exact hinj (smul_right_injective E3 hr0.ne' hvw))
    (fun u hu => by rintro _ ⟨x, hx, rfl⟩; exact (hmem u hu x hx).1)
    (fun u hu => Set.disjoint_left.2 (by rintro _ ⟨x, hx, rfl⟩; exact (hmem u hu x hx).2))
  refine Relation.EqvGen.rel _ _ ?_
  simpa using key

/-! ### A generic turning point -/

/-- **A broken line off the cores.**  In an open set, two points off the cores of a relative link
are joined by two segments which miss the cores. -/
theorem exists_turn_point (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ b a₀) {U : Set E3} (hU : IsOpen U)
    (hne : U.Nonempty) {p q : E3} (hp : p ∉ relCoreSet b a₀) (hq : q ∉ relCoreSet b a₀) :
    ∃ z ∈ U, Disjoint (segment ℝ p z) (relCoreSet b a₀) ∧
      Disjoint (segment ℝ z q) (relCoreSet b a₀) := by
  set cone : E3 → Set E3 := fun c =>
    (⋃ i, (fun v : ℝ × ℝ => c + v.2 • (b i (v.1, 0) - c)) '' univ) ∪
      ⋃ j, (fun v : ℝ × ℝ => c + v.2 • (a₀ j (v.1, 0) - c)) '' (Icc (0 : ℝ) 1 ×ˢ univ) with hcone
  have hfin : (Module.finrank ℝ (ℝ × ℝ) : ENNReal) = 2 := by simp
  have hdim : ∀ c, dimH (cone c) ≤ 2 := by
    intro c
    rw [hcone, dimH_union, dimH_iUnion, dimH_iUnion]
    refine max_le (iSup_le fun i => ?_) (iSup_le fun j => ?_)
    · rw [image_univ]
      refine (ContDiff.dimH_range_le ?_).trans_eq hfin
      exact contDiff_const.add (contDiff_snd.smul
        ((((contMDiff_iff_contDiff.1 (h.1.1 i)).of_le (by simp)).comp
          (contDiff_fst.prodMk contDiff_const)).sub contDiff_const))
    · have hd : ContDiffOn ℝ 1 (fun v : ℝ × ℝ => c + v.2 • (a₀ j (v.1, 0) - c))
          (Icc (0 : ℝ) 1 ×ˢ univ) := by
        refine contDiffOn_const.add (contDiff_snd.contDiffOn.smul (ContDiffOn.sub ?_
          contDiffOn_const))
        exact ((contMDiffOn_iff_contDiffOn.1 (h.2.2.1 j)).of_le (by simp)).comp
          (contDiff_fst.prodMk contDiff_const).contDiffOn fun v hv => ⟨hv.1, by norm_num⟩
      refine (hd.dimH_image_le ((convex_Icc 0 1).prod convex_univ) Subset.rfl).trans ?_
      refine (dimH_mono (subset_univ _)).trans (le_of_eq ?_)
      rw [Real.dimH_univ_eq_finrank, hfin]
  have hbad : dimH (cone p ∪ cone q) < Module.finrank ℝ E3 := by
    rw [dimH_union, finrank_euclideanSpace_fin]
    exact lt_of_le_of_lt (max_le (hdim p) (hdim q)) (by norm_num)
  obtain ⟨z, hz, hzU⟩ := (dense_compl_of_dimH_lt_finrank hbad).exists_mem_open hU hne
  have hkey : ∀ c, c ∉ relCoreSet b a₀ → z ∉ cone c →
      Disjoint (segment ℝ c z) (relCoreSet b a₀) := by
    intro c hc hzc
    refine Set.disjoint_left.2 ?_
    rintro y ⟨α, β, -, -, hab, rfl⟩ hy
    have hβ : β ≠ 0 := by
      rintro rfl
      rw [add_zero] at hab
      subst hab
      simp only [one_smul, zero_smul, add_zero] at hy
      exact hc hy
    have hz' : ∀ y : E3, α • c + β • z = y → z = c + β⁻¹ • (y - c) := by
      rintro y rfl
      obtain rfl : α = 1 - β := by linarith
      match_scalars <;> field_simp
      ring
    apply hzc
    rcases hy with ⟨i, s, hs⟩ | ⟨j, s, hs0, hs1, hs⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, (s, β⁻¹), trivial, (hz' _ hs.symm).symm⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, (s, β⁻¹), ⟨⟨hs0, hs1⟩, trivial⟩, (hz' _ hs.symm).symm⟩)
  refine ⟨z, hzU, hkey p hp fun hh => hz (Or.inl hh), ?_⟩
  rw [segment_symm]
  exact hkey q hq fun hh => hz (Or.inr hh)

/-- **Two trivial components of one link.**  In a region with convex interior, two trivial
components in balls which miss a relative link are moved onto each other by isotopies. -/
theorem eqvGen_union (hN : Convex ℝ (interior N)) (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ b a₀)
    {o : Manifold.Orientation 𝓘(ℝ, E3) E3} {φ ψ : E3 → E3} (hφ : IsOrientedBall o φ)
    (hφN : φ '' standardBall ⊆ interior N)
    (hφd : Disjoint (φ '' standardBall) (bandSet b ∪ arcSet a₀)) (hψ : IsOrientedBall o ψ)
    (hψN : ψ '' standardBall ⊆ interior N)
    (hψd : Disjoint (ψ '' standardBall) (bandSet b ∪ arcSet a₀)) :
    Relation.EqvGen (Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ)
      (unionBall φ (bandSet b ∪ arcSet a₀)) (unionBall ψ (bandSet b ∪ arcSet a₀)) := by
  have h0 : (0 : E3) ∈ standardBall := fun i => by simp
  have hcoreL : relCoreSet b a₀ ⊆ bandSet b ∪ arcSet a₀ :=
    (relCoreSet_subset_narrowSet isTaper_one).trans narrowSet_one.subset
  have hp : φ 0 ∉ bandSet b ∪ arcSet a₀ := Set.disjoint_left.1 hφd ⟨0, h0, rfl⟩
  have hq : ψ 0 ∉ bandSet b ∪ arcSet a₀ := Set.disjoint_left.1 hψd ⟨0, h0, rfl⟩
  obtain ⟨z, hzN, hz1, hz2⟩ := exists_turn_point h isOpen_interior ⟨φ 0, hφN ⟨0, h0, rfl⟩⟩
    (fun hh => hp (hcoreL hh)) (fun hh => hq (hcoreL hh))
  set P : Set E3 := segment ℝ (φ 0) z ∪ segment ℝ z (ψ 0) with hP
  have hPc : IsClosed P := by
    refine IsCompact.isClosed (IsCompact.union ?_ ?_) <;>
      (rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop))
  have hPN : P ⊆ interior N := union_subset
    (hN.segment_subset (hφN ⟨0, h0, rfl⟩) hzN) (hN.segment_subset hzN (hψN ⟨0, h0, rfl⟩))
  -- narrow the link off the broken line
  obtain ⟨c, w, htap, hd⟩ := exists_isTaper_forall_disjoint
    (b := fun _ => b) (a := fun _ => a₀)
    (fun i => (h.1.1 i).continuous.comp continuous_snd)
    (fun j => (h.2.2.1 j).continuousOn.comp continuous_snd.continuousOn fun x hx => hx.2)
    (J := Icc (0 : ℝ) 1) isCompact_Icc (fun _ _ => h.1.2.1) hPc
    (fun _ _ j t ht => by
      have hb := fun s (hs : s = (0 : ℝ) ∨ s = 1) => (h.2.2.2.2.2.2.1 j (s, t)
        ⟨by rcases hs with rfl | rfl <;> simp, ht⟩).2.2 hs
      have hout : ∀ x, x ∈ regionBoundary 𝓘(ℝ, E3) N → x ∉ P := fun x hx hxP =>
        (mem_diff_regionBoundary_iff.2 ⟨hPN hxP, BoundarylessManifold.isInteriorPoint⟩).2 hx
      exact ⟨hout _ (hb 0 (Or.inl rfl)), hout _ (hb 1 (Or.inr rfl))⟩)
    (fun _ _ => (hz1.union_left hz2).symm)
  have hd0 : Disjoint (narrowSet c w b a₀) P := hd 0 ⟨le_rfl, zero_le_one⟩
  have h' := h.narrow_of_isTaper htap
  have hsub : narrowSet c w b a₀ ⊆ bandSet b ∪ arcSet a₀ := narrowSet_subset htap
  -- narrowing beside each of the two components
  have hbeside : ∀ {χ : E3 → E3}, IsOrientedBall o χ → χ '' standardBall ⊆ interior N →
      Disjoint (χ '' standardBall) (bandSet b ∪ arcSet a₀) →
      Relation.EqvGen (Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ) (unionBall χ (bandSet b ∪ arcSet a₀))
        (unionBall χ (narrowSet c w b a₀)) := by
    intro χ hχ hχN hχd
    have key := relBandIsotopic_narrow_beside h htap (SkeinModule.isBandFamily_comp_tiltedBand hχ 0)
      (fun _ s t ht => hχN ⟨_, tiltedBand_mem_standardBall 0 ht, rfl⟩)
      (hχd.mono_left (bandSet_comp_tiltedBand_subset χ 0))
    rw [bandSet_comp_tiltedBand_zero] at key
    exact Relation.EqvGen.rel _ _ key
  have hne : ∀ {χ : E3 → E3}, IsOrientedBall o χ → (fderiv ℝ χ 0).det ≠ 0 := fun hχ =>
    BallStandard.det_ne_zero_of_injective (hχ.injective_fderiv 0)
  have hmemP : ∀ x ∈ P, x ∉ narrowSet c w b a₀ := fun x hx hxn =>
    Set.disjoint_left.1 hd0 hxn hx
  obtain ⟨r, ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ :=
    (((((eventually_eqvGen_linearise h' hφ hφN (hφd.mono_right hsub)).and
      (eventually_eqvGen_segment h' (p := φ 0) (q := z) (A := fderiv ℝ φ 0)
        (fun x hx => ⟨hPN (Or.inl hx), hmemP x (Or.inl hx)⟩) (hne hφ))).and
      (eventually_eqvGen_segment h' (p := z) (q := ψ 0) (A := fderiv ℝ φ 0)
        (fun x hx => ⟨hPN (Or.inr hx), hmemP x (Or.inr hx)⟩) (hne hφ))).and
      (eventually_eqvGen_turn h' (hψN ⟨0, h0, rfl⟩)
        (hmemP _ (Or.inr (right_mem_segment ℝ z (ψ 0)))) (A := fderiv ℝ φ 0) (B := fderiv ℝ ψ 0)
        (det_mul_det_pos hψ hφ 0 0))).and
      (eventually_eqvGen_linearise h' hψ hψN (hψd.mono_right hsub))).exists
  exact (hbeside hφ hφN hφd).trans _ _ _ (e1.trans _ _ _ (e2.trans _ _ _ (e3.trans _ _ _
    (e4.trans _ _ _ ((e5.symm _ _).trans _ _ _ ((hbeside hψ hψN hψd).symm _ _))))))

end RelTrivialMove

namespace Directed.RelKauffmanSkeinModule

open RelTrivialMove ArcSurgery StripSurgery

open RelKauffmanCylinder (E3)

variable {N : Set (EuclideanSpace ℝ (Fin 3))} {k : ℕ} {ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
  {n m : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {a₀ : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **A trivial component of a link with rectangles.**  It may be moved beside a rectangle, and
is removed there by the curl relation. -/
theorem mk_union_of_arc (hN : Convex ℝ (interior N)) (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ b a₀)
    {o : Manifold.Orientation 𝓘(ℝ, E3) E3} (R : Type*) [CommRing R] (a x : Rˣ) {φ : E3 → E3}
    (hφ : IsOrientedBall o φ) (hφN : φ '' standardBall ⊆ interior N)
    (hφd : Disjoint (φ '' standardBall) (bandSet b ∪ arcSet a₀)) (j₀ : Fin m)
    {L T : Directed.RelLink 𝓘(ℝ, E3) N ξ} (hL : L.1 = bandSet b ∪ arcSet a₀)
    (hT : T.1 = unionBall φ (bandSet b ∪ arcSet a₀)) :
    mk o N ξ R a x T =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o N ξ R a x L := by
  -- the link with the trivial component, and a flat ball along its rectangle
  have h' := h.append_bands (SkeinModule.isBandFamily_comp_tiltedBand hφ 0)
    (fun _ s t ht => hφN ⟨_, tiltedBand_mem_standardBall 0 ht, rfl⟩)
    (hφd.mono_left (bandSet_comp_tiltedBand_subset φ 0))
  set b' := Fin.append (fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) b with hb'
  have hset : ∀ A : Set E3, bandSet b' ∪ A = unionBall φ (bandSet b ∪ A) := fun A => by
    rw [hb', bandSet_append, bandSet_comp_tiltedBand_zero, unionBall, union_assoc]
  have hsub : bandSet b ⊆ bandSet b' := by
    rw [hb', bandSet_append]; exact subset_union_right
  obtain ⟨ε, χ, hε, hε', hχ, -, hχN, hflat, hplane⟩ :=
    h'.exists_flatBall o finrank_euclideanSpace_fin j₀ (t₀ := 1 / 2) (c := 1 / 7) (by norm_num)
      (by norm_num) (by norm_num)
  have ht := isTaper_taperFun (s₀ := 1 / 14) hε (by linarith : ε ≤ 1)
  set w := taperFun (1 / 14) ε with hw
  have hwε : ∀ s ∈ Icc ((1 : ℝ) / 2 - 3 * (1 / 7)) (1 / 2 + 3 * (1 / 7)), w s = ε := fun s hs =>
    taperFun_eq (by norm_num) (by linarith [hs.1]) (by linarith [hs.2])
  have g' := ArcUnit.isArcWide_narrowArc h' j₀ (by norm_num) (by norm_num) (by norm_num) hε hε'
    hχ hχN hflat hplane (w := fun _ => w) (fun _ => ht.contDiff) (fun _ => ht.width_pos)
    (fun _ => ht.width_le_one) (fun _ => ⟨ht.width_zero, ht.width_one⟩) hwε
  have g := ArcUnit.isArcWide_narrowArc h j₀ (by norm_num) (by norm_num) (by norm_num) hε hε'
    hχ hχN hflat (fun y hy hyL => hplane y hy (hyL.imp (fun z => hsub z) id))
    (w := fun _ => w) (fun _ => ht.contDiff) (fun _ => ht.width_pos)
    (fun _ => ht.width_le_one) (fun _ => ⟨ht.width_zero, ht.width_one⟩) hwε
  -- narrowing the rectangles
  have ht1 : IsTaper 1 w :=
    ⟨one_pos, le_rfl, ht.contDiff, ht.width_pos, ht.width_le_one, ht.width_zero, ht.width_one⟩
  have hnar : ∀ {n' : ℕ} {c : Fin n' → ℝ × ℝ → E3}, IsRelLinkParam 𝓘(ℝ, E3) N ξ c a₀ →
      Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ (bandSet c ∪ arcSet a₀)
        (bandSet c ∪ arcSet (KRel.narrowArc (fun _ => w) a₀)) := fun {n' c} hc => by
    have key := hc.relBandIsotopic_narrowSet isTaper_one ht1 isClosed_empty
      (disjoint_empty _) (disjoint_empty _)
    rwa [sdiff_empty, narrowSet_one, narrowSet, thinBand_one] at key
  set ℓ : Fin 0 → ℝ × ℝ → E3 := Fin.elim0 with hℓ
  have hdia : ∀ p ∈ stripSet Curl.bump ℓ, 1 / 2 ≤ |p 0 + 1 / 4| + |p 1 + 1 / 4| :=
    fun _ hp => Curl.le_of_mem_stripSet_bump _ hp
  have hZ := Curl.isStripOn_bump ℓ
  have hZ1 := Curl.isStripOn_curlLoop hZ hdia ⟨zero_le_one, le_rfl⟩
  -- the link with a bump in the plane of the rectangle lies in the link
  have hbump : surgerySet b (KRel.narrowArc (fun _ => w) a₀) χ j₀ (1 / 2) (1 / 7) 1 Curl.bump ℓ ⊆
      bandSet b ∪ arcSet a₀ := by
    rw [surgerySet_eq g hZ, stripSet, iUnion_of_empty, union_empty]
    refine union_subset (sdiff_subset.trans (union_subset_union_right _
      (ArcUnit.arcSet_narrowArc_subset a₀ (fun _ => ht.width_pos) fun _ => ht.width_le_one))) ?_
    rintro _ ⟨_, ⟨⟨t, s⟩, ⟨ht', hs⟩, rfl⟩, rfl⟩
    have hm := hZ.mem t ht' s (abs_le.2 hs)
    have e : Curl.bump (t, s) = !₂[Curl.bump (t, s) 0, Curl.bump (t, s) 1, 0] := by
      ext i
      fin_cases i <;> simp [Curl.bump, Curl.strip]
    have hy := abs_le.1 (hm 1)
    have h0 := abs_le.1 (hm 0)
    rw [e, hflat _ h0 _ hy]
    refine Or.inr ⟨j₀, _, _, ?_, ?_, ?_, rfl⟩
    · linarith [h0.1]
    · linarith [h0.2]
    · rw [abs_le]
      constructor <;> nlinarith
  -- the trivial component goes into the loop of the curl
  obtain ⟨-, -, β, hβ, hβN, hβd, hβu⟩ := isRelTrivialUnion_surgery g hZ hZ1
    (g.isOrientedBall.comp_euclidean Curl.isOrientedBall_curlLoopChart
      Curl.curlLoopChart_image_subset) Curl.curlLoopChart_image_subset
    (Curl.disjoint_curlLoopChart hdia) (Curl.stripSet_curlLoop_one _ _)
  have pb := isRelLinkParam_surgery g hZ
  have hmove := eqvGen_union hN pb hφ hφN (hφd.mono_right hbump) hβ hβN hβd
  have ebump : surgerySet b' (KRel.narrowArc (fun _ => w) a₀) χ j₀ (1 / 2) (1 / 7) 1 Curl.bump ℓ =
      unionBall φ (surgerySet b (KRel.narrowArc (fun _ => w) a₀) χ j₀ (1 / 2) (1 / 7) 1
        Curl.bump ℓ) := by
    simp only [surgerySet, bands, bandSet_append, hb', bandSet_comp_tiltedBand_zero, unionBall,
      union_assoc]
  have hflatT : Relation.EqvGen (Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ) T.1
      (surgeryRelLink g' (isStripOn_flat ℓ)).1 := by
    refine Relation.EqvGen.rel _ _ ?_
    rw [show (surgeryRelLink g' (isStripOn_flat ℓ)).1 = _ from surgerySet_flat g' ℓ, hT, ← hset]
    exact hnar h'
  have hflatL : Relation.EqvGen (Directed.RelBandIsotopic 𝓘(ℝ, E3) N ξ)
      (surgeryRelLink g (isStripOn_flat ℓ)).1 L.1 := by
    refine (Relation.EqvGen.rel _ _ ?_).symm _ _
    rw [show (surgeryRelLink g (isStripOn_flat ℓ)).1 = _ from surgerySet_flat g ℓ, hL]
    exact hnar h
  calc mk o N ξ R a x T = mk o N ξ R a x (surgeryRelLink g' (isStripOn_flat ℓ)) :=
        mk_eq_mk_of_eqvGen o R a x hflatT
    _ = mk o N ξ R a x (surgeryRelLink g' hZ) :=
        (kauffman_mk_surgery_eq g' R a x (Curl.stripIsotopic_bump ℓ) hZ (isStripOn_flat ℓ)).symm
    _ = mk o N ξ R a x (surgeryRelLink g hZ1) := by
        refine mk_eq_mk_of_eqvGen o R a x ?_
        simp only [surgeryRelLink]
        rw [ebump, hβu, union_comm]
        exact hmove
    _ = _ := by
        rw [mk_surgery_bump_curlLoop R a x g hZ1, mk_eq_mk_of_eqvGen o R a x hflatL]

/-- **A trivial component of a nonempty link without rectangles.**  The link is carried into a
small ball by a homothety, where the relation is the one of `ℝ³`. -/
theorem mk_union_of_noArc (hN : Convex ℝ (interior N))
    {a₀ : Fin 0 → ℝ × ℝ → E3} (h : IsRelLinkParam 𝓘(ℝ, E3) N ξ b a₀)
    {o : Manifold.Orientation 𝓘(ℝ, E3) E3} (R : Type*) [CommRing R] (a x : Rˣ) {φ : E3 → E3}
    (hφ : IsOrientedBall o φ) (hφN : φ '' standardBall ⊆ interior N)
    (hφd : Disjoint (φ '' standardBall) (bandSet b ∪ arcSet a₀))
    {L T : Directed.RelLink 𝓘(ℝ, E3) N ξ} (hne : L.1.Nonempty) (hL : L.1 = bandSet b ∪ arcSet a₀)
    (hT : T.1 = unionBall φ (bandSet b ∪ arcSet a₀)) :
    mk o N ξ R a x T =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o N ξ R a x L := by
  have h0 : (0 : E3) ∈ standardBall := fun i => by simp
  have harc : arcSet a₀ = ∅ := eq_empty_of_forall_notMem fun _ ⟨j, _⟩ => j.elim0
  rw [harc, union_empty] at hφd hL hT
  have hk : ∀ i : Fin k, False := fun i => (h.2.2.2.2.2.2.2.2 i).elim fun j _ => j.elim0
  -- the empty link
  let e₀ : Fin 0 → ℝ × ℝ → E3 := Fin.elim0
  have he : IsRelLinkParam 𝓘(ℝ, E3) N ξ e₀ a₀ :=
    ⟨HalfPlaneBand.isBandFamily_elim0, fun i => i.elim0, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      fun i => i.elim0, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, fun i => (hk i).elim⟩
  have he0 : bandSet e₀ ∪ arcSet a₀ = (∅ : Set E3) := by
    rw [harc, union_empty]
    exact eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  -- the differential at the centre
  set c : E3 := φ 0 with hc
  have hcN : c ∈ interior N := hφN ⟨0, h0, rfl⟩
  set D : E3 →L[ℝ] E3 := fderiv ℝ φ 0 with hD
  have hD0 : D.det ≠ 0 := BallStandard.det_ne_zero_of_injective (hφ.injective_fderiv 0)
  let e : E3 ≃L[ℝ] E3 := D.toContinuousLinearEquivOfDetNeZero hD0
  have hDe : ∀ y, D (e.symm y) = y := fun y => by
    rw [← ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply D hD0]
    exact e.apply_symm_apply y
  -- the bands of the two links
  set T₁ : Fin 1 → ℝ × ℝ → E3 := fun _ p => φ (tiltedBand 0 p) with hT₁
  have hT₁b : IsBandFamily 𝓘(ℝ, E3) T₁ := SkeinModule.isBandFamily_comp_tiltedBand hφ 0
  have hb2 : IsBandFamily 𝓘(ℝ, E3) (Fin.append T₁ b) :=
    hT₁b.append h.1 (hφd.mono_left (bandSet_comp_tiltedBand_subset φ 0))
  have hT2 : T.1 = bandSet (Fin.append T₁ b) := by
    rw [hT, bandSet_append, hT₁, bandSet_comp_tiltedBand_zero, unionBall]
  have hTN : ∀ y ∈ T.1, y ∈ interior N := by
    rw [hT]
    rintro y (⟨z, hz, rfl⟩ | ⟨i, s, t, ht, rfl⟩)
    · rw [← bandSet_tiltedBand_zero] at hz
      obtain ⟨i, s, t, ht, rfl⟩ := hz
      exact hφN ⟨_, tiltedBand_mem_standardBall 0 ht, rfl⟩
    · exact h.2.1 i s t ht
  have hLT : L.1 ⊆ T.1 := by
    rw [hL, hT]; exact subset_union_right
  -- the scale of the links, and the size of the small box
  obtain ⟨μ, hμ, hμK⟩ : ∃ μ > (0 : ℝ), ∀ y ∈ T.1, μ * ‖e.symm (y - c)‖ ≤ 3 := by
    have hcomp : IsCompact T.1 := by
      obtain ⟨n', m', b', a', hp', e'⟩ := T.2
      exact e' ▸ hp'.isCompact_union
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
      (f := fun y => e.symm (y - c)) (by fun_prop)
    refine ⟨3 / (|C| + 1), by positivity, fun y hy => ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [hC y hy, le_abs_self C]
  obtain ⟨ρ, hρ, hfree⟩ :=
    nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hcN)
  obtain ⟨l, ⟨hl1, hl2⟩, (hl0 : 0 < l)⟩ := (((eventually_mul_le μ one_pos).and
    (eventually_mul_le (2 * (‖D‖ * 6)) hρ)).and self_mem_nhdsWithin).exists
  -- the embedding of space in the small box
  set j : E3 → E3 := fun p => affineBall c l D (RelKauffmanCylinder.boxMap 0 1 p) with hj
  have hjc : ContDiff ℝ ∞ j :=
    contDiff_const.add ((D.contDiff.comp (RelKauffmanCylinder.contDiff_boxMap 0 1)).const_smul l)
  have hjinj : Function.Injective j := fun p q hpq =>
    RelKauffmanCylinder.injective_boxMap 0 one_ne_zero (e.injective (by
      have := smul_right_injective E3 hl0.ne' (add_left_cancel hpq)
      simpa [e] using this))
  have hjN : range j ⊆ interior N := by
    rintro _ ⟨p, rfl⟩
    have hx : (2 : ℝ)⁻¹ • RelKauffmanCylinder.boxMap 0 1 p ∈ standardBall := fun i => by
      rw [PiLp.smul_apply, RelKauffmanCylinder.boxMap_apply, smul_eq_mul, one_mul]
      simp only [PiLp.zero_apply, add_zero]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      linarith [abs_compressLine_lt one_pos (p i)]
    have hle : l * (‖(2 : ℝ) • D‖ * 6) ≤ ρ := by
      rw [norm_smul, Real.norm_two]
      linarith
    have hm := closedBall_subset_closedBall hle
      (affineBall_mem_closedBall c hl0.le ((2 : ℝ) • D) hx)
    have e2 : affineBall c l ((2 : ℝ) • D) ((2 : ℝ)⁻¹ • RelKauffmanCylinder.boxMap 0 1 p) =
        j p := by
      simp [j, affineBall]
    exact hfree (e2 ▸ hm)
  have hjo : (Manifold.Orientation.euclidean 3).Preserves o j := fun p => by
    have hA : (Manifold.Orientation.euclidean 3).Preserves o (affineBall c l D) :=
      preserves_of_det_mul_pos hφ fun y => by
        have hd : HasFDerivAt (affineBall c l D) (l • D) y :=
          ((ContinuousLinearMap.hasFDerivAt _).const_smul l).const_add c
        rw [hd.fderiv, ← hD]
        have e3 : (l • D).det = l ^ 3 * D.det := by
          simp [ContinuousLinearMap.det, LinearMap.det_smul]
        rw [e3, mul_assoc]
        exact mul_pos (pow_pos hl0 3) (mul_self_pos.2 hD0)
    have hAc : ContDiff ℝ ∞ (affineBall c l D) := contDiff_const.add (D.contDiff.const_smul l)
    exact (hA _).comp (RelKauffmanCylinder.preserves_boxMap 0 one_pos p)
      (hAc.contMDiff.mdifferentiableAt (by simp))
      ((RelKauffmanCylinder.contDiff_boxMap 0 1).contMDiff.mdifferentiableAt (by simp))
  -- the links in the chart
  set G : E3 →L[ℝ] E3 := μ • (e.symm : E3 →L[ℝ] E3) with hG
  set F : E3 → E3 := fun y => G (y - c) with hF
  have hFc : ContDiff ℝ ∞ F := G.contDiff.comp (contDiff_id.sub contDiff_const)
  have hFinj : Function.Injective F := fun y y' hyy =>
    sub_left_injective (e.symm.injective (smul_right_injective E3 hμ.ne' hyy))
  have hjF : ∀ y ∈ T.1, j (F y) = c + (l * μ) • (y - c) := fun y hy => by
    have hm : F y ∈ standardBall := fun i => by
      refine le_trans (PiLp.norm_apply_le (F y) i) ?_
      simpa [F, G, norm_smul, abs_of_pos hμ] using hμK y hy
    simp only [j, RelKauffmanCylinder.boxMap_of_mem_standardBall 0 1 hm, one_smul, add_zero,
      affineBall]
    simp [F, G, hDe, smul_smul, map_smul]
  have hFb : ∀ {n' : ℕ} {d : Fin n' → ℝ × ℝ → E3}, IsBandFamily 𝓘(ℝ, E3) d →
      IsBandFamily 𝓘(ℝ, E3) fun i p => F (d i p) := fun hd =>
    hd.comp_of_leftInverse (g := fun y => c + μ⁻¹ • D y) hFc.contMDiff
      (ContDiff.contMDiff (by fun_prop)) fun y => by
        simp [F, G, hDe, smul_smul, inv_mul_cancel₀ hμ.ne', map_smul]
  let C : FramedLink 𝓘(ℝ, E3) E3 := ⟨bandSet fun i p => F (b i p), n, _, hFb h.1, rfl⟩
  let C' : FramedLink 𝓘(ℝ, E3) E3 :=
    ⟨bandSet fun i p => F (Fin.append T₁ b i p), 1 + n, _, hFb hb2, rfl⟩
  have hC : (C : Set E3) = F '' L.1 := by rw [hL]; exact bandSet_comp F b
  have hC' : (C' : Set E3) = F '' T.1 := by rw [hT2]; exact bandSet_comp F _
  have hU : IsTrivialUnion (Manifold.Orientation.euclidean 3) C C' := by
    refine ⟨F ∘ φ, ⟨(hFc.comp hφ.contDiff).contMDiff, fun p => ?_, hFinj.comp_injOn hφ.2.2⟩,
      ?_, ?_⟩
    · rw [Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos]
      have hd : HasFDerivAt (F ∘ φ) (G.comp (fderiv ℝ φ p)) p := by
        have := (G.hasFDerivAt (x := φ p - c)).comp p
          (((hφ.contDiff.differentiable (by simp)) p).hasFDerivAt.sub_const c)
        exact this
      rw [hd.fderiv]
      have hmul : ∀ P Q : E3 →L[ℝ] E3, (P.comp Q).det = P.det * Q.det := fun P Q =>
        map_mul LinearMap.det (P : E3 →ₗ[ℝ] E3) (Q : E3 →ₗ[ℝ] E3)
      rw [hmul]
      have hDG : D.det * G.det = μ ^ 3 := by
        rw [← hmul, show D.comp G = μ • ContinuousLinearMap.id ℝ E3 from
          ContinuousLinearMap.ext fun y => by simp [G, hDe]]
        simp [ContinuousLinearMap.det, LinearMap.det_smul]
      have hpos := mul_pos (det_mul_det_pos hφ hφ 0 p) (pow_pos hμ 3)
      rw [← hDG, ← hD] at hpos
      have : 0 < (G.det * (fderiv ℝ φ p).det) * (D.det * D.det) := by
        calc (0 : ℝ) < _ := hpos
          _ = _ := by ring
      exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hD0)).1 this
    · rw [hC, image_comp, disjoint_image_iff hFinj, hL]
      exact hφd
    · rw [hC', hC, hT, hL, unionBall, image_union, image_comp, union_comm]
  -- the linear map from the module of space
  have hd0 : Disjoint (range j) (bandSet e₀ ∪ arcSet a₀) := by
    rw [he0]; exact disjoint_empty _
  have hrel := he.isRelLink_image_union hjc.contMDiff hjinj hjo hjN hd0
  obtain ⟨Φ, hΦ, -⟩ := KauffmanLinkModule.existsUnique_linearMap (Manifold.Orientation.euclidean 3)
    R a x (fun K : FramedLink 𝓘(ℝ, E3) E3 => mk o N ξ R a x ⟨_, hrel K⟩)
    (fun K K' hiso => mk_eq_mk_of_quot_eq o N ξ R a x
      (he.quot_mk_image_union_eq hjc.contMDiff hjinj hjo hjN hd0 hiso))
    (fun Lp Lm L0 Li hq => mk_add_mk_eq o N ξ R a x
      (he.isRelKauffmanQuadruple_image_union hjc.contMDiff hjinj hjo hjN hd0 hq))
    (fun K K' ht => mk_eq_smul_mk o N ξ R a x
      (he.isRelFramingTwist_image_union hjc.contMDiff hjinj hjo hjN hd0 ht))
  have key := congrArg Φ (KauffmanSphere.mk_trivialUnion_of_nonempty a x
    (by rw [hC]; exact hne.image F) hU)
  rw [map_smul, hΦ, hΦ] at key
  -- the homotheties
  have hmove : ∀ {M : Directed.RelLink 𝓘(ℝ, E3) N ξ} {n' : ℕ} {d : Fin n' → ℝ × ℝ → E3},
      IsBandFamily 𝓘(ℝ, E3) d → M.1 = bandSet d → M.1 ⊆ T.1 → ∀ K : FramedLink 𝓘(ℝ, E3) E3,
        (K : Set E3) = F '' M.1 → mk o N ξ R a x M = mk o N ξ R a x ⟨_, hrel K⟩ := by
    intro M n' d hd hM hMT K hK
    have hs : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - u * (1 - l * μ) ∧ 1 - u * (1 - l * μ) ≤ 1 :=
      fun u hu => ⟨by nlinarith [hu.1, hu.2, mul_pos hl0 hμ],
        by nlinarith [hu.1, hu.2, mul_pos hl0 hμ]⟩
    have key := he.relIsotopic_of_band_family (n' := n')
      (F := fun u i p => c + (1 - u * (1 - l * μ)) • (d i p - c))
      (fun i => ContDiff.contMDiff (by
        have hdi : ContDiff ℝ ∞ (d i) := contMDiff_iff_contDiff.1 (hd.1 i)
        exact contDiff_const.add ((contDiff_const.sub (contDiff_fst.mul contDiff_const)).smul
          ((hdi.comp contDiff_snd).sub contDiff_const))))
      (fun u hu => hd.comp_of_leftInverse
        (f := fun y => c + (1 - u * (1 - l * μ)) • (y - c))
        (g := fun y => c + (1 - u * (1 - l * μ))⁻¹ • (y - c))
        (ContDiff.contMDiff (by fun_prop)) (ContDiff.contMDiff (by fun_prop)) fun y => by
          simp [smul_smul, inv_mul_cancel₀ (hs u hu).1.ne'])
      (fun u hu i s t ht => by
        have hy : d i (s, t) ∈ interior N := hTN _ (hMT (hM ▸ ⟨i, s, t, ht, rfl⟩))
        have := hN hcN hy (sub_nonneg.2 (hs u hu).2) (hs u hu).1.le (by ring)
        convert this using 1
        module)
      (fun u hu => by rw [he0]; exact disjoint_empty _)
    refine mk_eq_mk_of_relIsotopic o N ξ R a x ?_
    simp only [hK, he0, union_empty] at key ⊢
    convert key using 1
    · rw [hM]
      congr 1
      funext i p
      simp
    · rw [image_image, hM, bandSet_comp (fun y => c + (1 - 1 * (1 - l * μ)) • (y - c)) d]
      refine image_congr fun y hy => ?_
      rw [hjF y (hMT (hM ▸ hy))]
      congr 2
      ring
  rw [hmove hb2 hT2 Subset.rfl C' hC', hmove h.1 hL hLT C hC]
  exact key

/-- **A trivial component is removed from every link.**  In a region of `ℝ³` with convex interior
the skein and framing relations, with the relation of the empty link, give
`L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` for every relative framed link `L`. -/
theorem mk_eq_smul_of_isRelTrivialUnion_of_convex (hN : Convex ℝ (interior N))
    (o : Manifold.Orientation 𝓘(ℝ, E3) E3) (R : Type*) [CommRing R] (a x : Rˣ)
    {L T : Directed.RelLink 𝓘(ℝ, E3) N ξ} (h : Directed.IsRelTrivialUnion o N ξ L.1 T.1) :
    mk o N ξ R a x T =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o N ξ R a x L := by
  rcases L.1.eq_empty_or_nonempty with he | hne
  · have := congrArg (fun v => ((x⁻¹ : Rˣ) : R) • v) (smul_mk_eq_smul_mk_empty o N ξ R a x he h)
    simpa only [← mul_trivialFactor R a x, smul_smul, ← mul_assoc, Units.inv_mul, one_mul,
      one_smul] using this
  obtain ⟨-, -, φ, hφ, hφN, hd, e⟩ := id h
  obtain ⟨n, m, b, a₀, hp, hL⟩ := L.2
  rw [hL] at hd
  have hT : T.1 = unionBall φ (bandSet b ∪ arcSet a₀) := by rw [e, hL, unionBall, union_comm]
  rcases m with _ | m
  · exact mk_union_of_noArc hN hp R a x hφ hφN hd hne hL hT
  · exact mk_union_of_arc hN hp R a x hφ hφN hd 0 hL hT

/-- **In a region of `ℝ³` with convex interior the relations removing a trivial component
vanish.** -/
theorem trivialComponentRelations_eq_bot_of_convex (hN : Convex ℝ (interior N))
    (o : Manifold.Orientation 𝓘(ℝ, E3) E3) (R : Type*) [CommRing R] (a x : Rˣ) :
    trivialComponentRelations o N ξ R a x = ⊥ :=
  Submodule.span_eq_bot.2 <| by
    rintro _ ⟨L, T, h, rfl⟩
    rw [mk_eq_smul_of_isRelTrivialUnion_of_convex hN o R a x h, sub_self]

/-- The cylinder over the unit disc is convex, and so is its interior. -/
theorem convex_interior_cylinder :
    Convex ℝ (interior {p : E3 | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}) := by
  refine Convex.interior fun p hp q hq u v hu hv huv => ⟨?_, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hp.1, hq.1, mul_nonneg hu hv, sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1),
      mul_le_mul_of_nonneg_left hp.1 hu, mul_le_mul_of_nonneg_left hq.1 hv]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hp.2.1, hq.2.1]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hp.2.2, hq.2.2]

/-- In the cylinder over the unit disc the relations removing a trivial component vanish. -/
theorem trivialComponentRelations_eq_bot_cylinder (o : Manifold.Orientation 𝓘(ℝ, E3) E3)
    (ξ : Fin k → ℝ → E3) (R : Type*) [CommRing R] (a x : Rˣ) :
    trivialComponentRelations o {p : E3 | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ξ R a x =
      ⊥ :=
  trivialComponentRelations_eq_bot_of_convex convex_interior_cylinder o R a x

end Directed.RelKauffmanSkeinModule

end Skein
