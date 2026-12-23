import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCap
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Compress
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressionBand
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Deletion
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# A compression along an interior disc makes the surface smaller

The surface compressed along the disc of a compression chart is the surface cut along the rim and
capped at the centres of the two new discs. So its weight is smaller when the rim bounds no disc in
the surface.

## Main results

* `Canon.IsCompressionChart.connectedComponentIn_compressed_of_sphere`: a new sphere is the whole
  compressed surface;
* `Canon.IsCompressionChart.surfaceWeight_compressed_lt`,
  `Canon.IsCompressionChart.surfaceMeasure_compressed_lt`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] {S : Set M}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M}

/-- The rim of the disc of a compression. -/
def compressionRim (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M) : Set M :=
  e '' (sphere 0 1 ×ˢ {0})

/-- The centres of the two discs of a compression. -/
def compressionCentres (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M) : Set M :=
  {e (0, centreHeight), e (0, -centreHeight)}

open Classical in
/-- Moves the cut surface onto the compressed one without the centres. -/
def toCompressed (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M) (x : M) : M :=
  if x ∈ e.target then e (bandToDisc (e.symm x)) else x

open Classical in
/-- Moves the compressed surface without the centres back to the cut one. -/
def ofCompressed (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M) (x : M) : M :=
  if x ∈ e.target then e (discToBand (e.symm x)) else x

/-- A point of the circle is a unit vector of the plane. -/
theorem norm_repr_circle (u : Circle) :
    ‖Complex.orthonormalBasisOneI.repr (u : ℂ)‖ = 1 :=
  (Complex.orthonormalBasisOneI.repr.norm_map _).trans (Circle.norm_coe u)

/-- The order isomorphism of the line with the interval keeps zero. -/
theorem orderIsoIooNegOneOne_zero : ((orderIsoIooNegOneOne ℝ 0 : Ioo (-1 : ℝ) 1) : ℝ) = 0 := by
  simp [orderIsoIooNegOneOne, Set.codRestrict]

variable [ChartedSpace (EuclideanHalfSpace 3) M]

namespace IsCompressionChart

variable (he : IsCompressionChart S e)
include he

/-- The centres lie in the chart. -/
theorem centre_mem_source {c : ℝ} (hc : |c| = centreHeight) :
    ((0, c) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ e.source :=
  he.mem_source (by simp) (by
    have := centreHeight.lt
    simp only [hc]
    linarith)

/-- A point of the surface in the chart is on the band, at height zero only on the rim. -/
theorem band_coordinates {x : M} (hxS : x ∈ S) (hxt : x ∈ e.target) :
    ‖(e.symm x).1‖ = 1 ∧ |(e.symm x).2| < 1 ∧ (x ∉ compressionRim e → (e.symm x).2 ≠ 0) := by
  have h1 := (he.mem_iff _ (e.map_target hxt)).1 (by rwa [e.right_inv hxt])
  refine ⟨h1, (he.norm_lt_of_mem_source (e.map_target hxt)).2, fun hr h0 => hr ?_⟩
  exact ⟨e.symm x, ⟨by simpa using h1, h0⟩, e.right_inv hxt⟩

/-- A point of the compressed surface in the chart is on the model, on the axis only at the
centres. -/
theorem disc_coordinates {y : M} (hy : y ∈ compressed S e) (hyt : y ∈ e.target) :
    ‖(e.symm y).1‖ ^ 2 = compressionProfile (e.symm y).2 ∧ |(e.symm y).2| < 1 ∧
      (y ∉ compressionCentres e → (e.symm y).1 ≠ 0) := by
  have h := (mem_compressed_iff (e.map_target hyt)).1 (by rwa [e.right_inv hyt])
  refine ⟨h, (he.norm_lt_of_mem_source (e.map_target hyt)).2, fun hc h0 => hc ?_⟩
  rcases sq_norm_eq_compressionProfile_iff.1 h with ⟨h1, -⟩ | ⟨-, h2⟩
  · simp [h0] at h1
  · rw [← e.right_inv hyt, show e.symm y = (0, (e.symm y).2) from Prod.ext h0 rfl]
    rw [h0, norm_zero, zero_pow two_ne_zero] at h2
    rcases h2 with h2 | h2 <;> simp [compressionCentres, centreHeight, h2]

/-- The cut surface goes to the compressed one without the centres. -/
theorem mapsTo_toCompressed :
    MapsTo (toCompressed e) (S \ compressionRim e) (compressed S e \ compressionCentres e) := by
  rintro x ⟨hxS, hxr⟩
  by_cases hxt : x ∈ e.target
  · obtain ⟨h1, ht1, h0⟩ := he.band_coordinates hxS hxt
    obtain ⟨hη, hne, hle, hlt⟩ := bandToDisc_mem h1 (h0 hxr) ht1
    have hsrc := he.mem_source (hle.trans_lt one_lt_two) hlt
    rw [toCompressed, if_pos hxt]
    refine ⟨(mem_compressed_iff hsrc).2 hη, ?_⟩
    rintro (h | h)
    · exact hne (congrArg Prod.fst (e.injOn hsrc (he.centre_mem_source
        (abs_of_pos centreHeight.pos)) h))
    · exact hne (congrArg Prod.fst (e.injOn hsrc (he.centre_mem_source
        (by rw [abs_neg, abs_of_pos centreHeight.pos])) (mem_singleton_iff.1 h)))
  · rw [toCompressed, if_neg hxt]
    refine ⟨(mem_compressed_iff_of_notMem hxt).2 hxS, ?_⟩
    rintro (rfl | rfl) <;>
      exact hxt (e.map_source (he.centre_mem_source (by simp [abs_of_pos centreHeight.pos])))

/-- The compressed surface without the centres goes back to the cut one. -/
theorem mapsTo_ofCompressed :
    MapsTo (ofCompressed e) (compressed S e \ compressionCentres e) (S \ compressionRim e) := by
  rintro y ⟨hy, hyc⟩
  by_cases hyt : y ∈ e.target
  · obtain ⟨hη, ht1, h0⟩ := he.disc_coordinates hy hyt
    obtain ⟨h1, hne, hlt⟩ := discToBand_mem hη (h0 hyc) ht1
    have hsrc := he.mem_source (by rw [h1]; exact one_lt_two) hlt
    rw [ofCompressed, if_pos hyt]
    refine ⟨(he.mem_iff _ hsrc).2 h1, ?_⟩
    rintro ⟨q, ⟨hq1, hq0⟩, hq⟩
    have hqs : q ∈ e.source := he.mem_source (by
      rw [show ‖q.1‖ = 1 by simpa using hq1]
      exact one_lt_two) (by simp [mem_singleton_iff.1 hq0])
    rw [e.injOn hqs hsrc hq] at hq0
    exact hne hq0
  · rw [ofCompressed, if_neg hyt]
    refine ⟨(mem_compressed_iff_of_notMem hyt).1 hy, ?_⟩
    rintro ⟨q, ⟨hq1, hq0⟩, rfl⟩
    exact hyt (e.map_source (he.mem_source (by
      rw [show ‖q.1‖ = 1 by simpa using hq1]
      exact one_lt_two) (by simp [mem_singleton_iff.1 hq0])))

/-- Off a compact part of the chart the surface and the compressed one are high on the band. -/
theorem exists_isClosed_high [T2Space M] : ∃ K : Set M, IsClosed K ∧ K ⊆ e.target ∧
    (∀ x ∈ S ∩ e.target, x ∉ K → 3 / 4 ≤ |(e.symm x).2|) ∧
    ∀ x ∈ compressed S e ∩ e.target, x ∉ K → 3 / 4 ≤ |(e.symm x).2| := by
  set B : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)
  have hBs : B ⊆ e.source := fun p hp => he.mem_source
    ((show ‖p.1‖ ≤ 1 by simpa using hp.1).trans_lt one_lt_two)
    ((abs_le.2 hp.2).trans_lt (by norm_num))
  have key : ∀ x ∈ e.target, ‖(e.symm x).1‖ ≤ 1 → x ∉ e '' B → 3 / 4 ≤ |(e.symm x).2| :=
    fun x hx hn hK => not_lt.1 fun h => hK ⟨e.symm x, ⟨by simpa using hn, abs_le.1 h.le⟩,
      e.right_inv hx⟩
  refine ⟨e '' B, (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
    (e.continuousOn.mono hBs)).isClosed, (e.mapsTo.mono_left hBs).image_subset,
    fun x ⟨hxS, hxt⟩ => key x hxt (he.band_coordinates hxS hxt).1.le,
    fun x ⟨hx, hxt⟩ => key x hxt ?_⟩
  have h := (he.disc_coordinates hx hxt).1
  nlinarith [norm_nonneg (e.symm x).1, compressionProfile.le_one (e.symm x).2]

/-- The map to the compressed surface is continuous on the cut surface. -/
theorem continuousOn_toCompressed [T2Space M] :
    ContinuousOn (toCompressed e) (S \ compressionRim e) := by
  rintro x ⟨hxS, hxr⟩
  by_cases hxt : x ∈ e.target
  · obtain ⟨h1, ht1, h0⟩ := he.band_coordinates hxS hxt
    obtain ⟨-, -, hle, hlt⟩ := bandToDisc_mem h1 (h0 hxr) ht1
    refine ((((e.continuousAt (he.mem_source (hle.trans_lt one_lt_two) hlt)).comp
      (continuousAt_bandToDisc (h0 hxr))).comp (e.continuousAt_symm hxt)).congr
      ?_).continuousWithinAt
    filter_upwards [e.open_target.mem_nhds hxt] with y hy
    simp [toCompressed, hy]
  · obtain ⟨K, hK, hKt, hhigh, -⟩ := he.exists_isClosed_high
    refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (by simp [toCompressed, hxt])
    filter_upwards [inter_mem_nhdsWithin _ (hK.isOpen_compl.mem_nhds fun h => hxt (hKt h))]
      with y ⟨⟨hyS, _⟩, hyK⟩
    by_cases hyt : y ∈ e.target
    · simp [toCompressed, hyt, bandToDisc_of_le (hhigh y ⟨hyS, hyt⟩ hyK)]
    · simp [toCompressed, hyt]

/-- The map back is continuous on the compressed surface without the centres. -/
theorem continuousOn_ofCompressed [T2Space M] :
    ContinuousOn (ofCompressed e) (compressed S e \ compressionCentres e) := by
  rintro y ⟨hy, hyc⟩
  by_cases hyt : y ∈ e.target
  · obtain ⟨hη, ht1, h0⟩ := he.disc_coordinates hy hyt
    obtain ⟨h1, -, hlt⟩ := discToBand_mem hη (h0 hyc) ht1
    have hne : (e.symm y).2 ≠ 0 := fun h => by
      have := centreHeight_lt_of_ne_zero hη (h0 hyc)
      rw [h, abs_zero] at this
      exact absurd this (not_lt.2 centreHeight.pos.le)
    refine ((((e.continuousAt (he.mem_source (by rw [h1]; exact one_lt_two) hlt)).comp
      (continuousAt_discToBand (h0 hyc) hne)).comp (e.continuousAt_symm hyt)).congr
      ?_).continuousWithinAt
    filter_upwards [e.open_target.mem_nhds hyt] with z hz
    simp [ofCompressed, hz]
  · obtain ⟨K, hK, hKt, -, hhigh⟩ := he.exists_isClosed_high
    refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (by simp [ofCompressed, hyt])
    filter_upwards [inter_mem_nhdsWithin _ (hK.isOpen_compl.mem_nhds fun h => hyt (hKt h))]
      with z ⟨⟨hz, _⟩, hzK⟩
    by_cases hzt : z ∈ e.target
    · simp [ofCompressed, hzt, discToBand_of_le (he.disc_coordinates hz hzt).1
        (hhigh z ⟨hz, hzt⟩ hzK)]
    · simp [ofCompressed, hzt]

/-- The surface cut along the rim is the compressed surface without the centres. -/
def cutHomeomorph [T2Space M] :
    (S \ compressionRim e : Set M) ≃ₜ (compressed S e \ compressionCentres e : Set M) where
  toFun := he.mapsTo_toCompressed.restrict
  invFun := he.mapsTo_ofCompressed.restrict
  left_inv := fun ⟨x, hxS, hxr⟩ => Subtype.ext <| by
    show ofCompressed e (toCompressed e x) = x
    by_cases hxt : x ∈ e.target
    · obtain ⟨h1, ht1, h0⟩ := he.band_coordinates hxS hxt
      obtain ⟨-, -, hle, hlt⟩ := bandToDisc_mem h1 (h0 hxr) ht1
      have hsrc := he.mem_source (hle.trans_lt one_lt_two) hlt
      rw [toCompressed, if_pos hxt, ofCompressed, if_pos (e.map_source hsrc), e.left_inv hsrc,
        discToBand_bandToDisc h1 (h0 hxr) ht1, e.right_inv hxt]
    · rw [toCompressed, if_neg hxt, ofCompressed, if_neg hxt]
  right_inv := fun ⟨y, hy, hyc⟩ => Subtype.ext <| by
    show toCompressed e (ofCompressed e y) = y
    by_cases hyt : y ∈ e.target
    · obtain ⟨hη, ht1, h0⟩ := he.disc_coordinates hy hyt
      obtain ⟨h1, -, hlt⟩ := discToBand_mem hη (h0 hyc) ht1
      have hsrc := he.mem_source (by rw [h1]; exact one_lt_two) hlt
      rw [ofCompressed, if_pos hyt, toCompressed, if_pos (e.map_source hsrc), e.left_inv hsrc,
        bandToDisc_discToBand hη (h0 hyc) ht1, e.right_inv hyt]
    · rw [ofCompressed, if_neg hyt, toCompressed, if_neg hyt]
  continuous_toFun := he.continuousOn_toCompressed.mapsToRestrict _
  continuous_invFun := he.continuousOn_ofCompressed.mapsToRestrict _

/-- The point of the chart over a point of the circle and a real number, on the band. -/
theorem collarPoint_mem (z : Circle × ℝ) :
    (Complex.orthonormalBasisOneI.repr z.1, (orderIsoIooNegOneOne ℝ z.2 : ℝ)) ∈ e.source :=
  he.mem_source ((norm_repr_circle z.1).trans_lt one_lt_two)
      (abs_lt.2 (orderIsoIooNegOneOne ℝ z.2).2)

/-- The band round the rim, as a collar in the surface. -/
def bandCollar : C(Circle × ℝ, S) :=
  ⟨fun z => ⟨e (Complex.orthonormalBasisOneI.repr z.1, (orderIsoIooNegOneOne ℝ z.2 : ℝ)),
      (he.mem_iff _ (he.collarPoint_mem z)).2 (norm_repr_circle z.1)⟩,
    (e.continuousOn.comp_continuous
      ((Complex.orthonormalBasisOneI.repr.continuous.comp
        (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp
          ((orderIsoIooNegOneOne ℝ).toHomeomorph.continuous.comp continuous_snd)))
      he.collarPoint_mem).subtype_mk _⟩

/-- The band round the rim is a collar. -/
theorem isOpenEmbedding_bandCollar : IsOpenEmbedding he.bandCollar := by
  let g : Circle × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun z =>
    (Complex.orthonormalBasisOneI.repr z.1, (orderIsoIooNegOneOne ℝ z.2 : ℝ))
  have hg : IsEmbedding g :=
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.isEmbedding.comp
      IsEmbedding.subtypeVal).prodMap
      (IsEmbedding.subtypeVal.comp (orderIsoIooNegOneOne ℝ).toHomeomorph.isEmbedding)
  refine ⟨IsEmbedding.of_comp he.bandCollar.continuous continuous_subtype_val ?_, ?_⟩
  · exact e.isOpenEmbedding_restrict.isEmbedding.comp (hg.codRestrict e.source he.collarPoint_mem)
  · convert e.open_target.preimage continuous_subtype_val using 1
    ext ⟨x, hxS⟩
    constructor
    · rintro ⟨z, hz⟩
      rw [← hz]
      exact e.map_source (he.collarPoint_mem z)
    · intro (hxt : x ∈ e.target)
      obtain ⟨h1, ht1, -⟩ := he.band_coordinates hxS hxt
      refine ⟨(⟨Complex.orthonormalBasisOneI.repr.symm (e.symm x).1, ?_⟩,
        (orderIsoIooNegOneOne ℝ).symm ⟨(e.symm x).2, abs_lt.1 ht1⟩), Subtype.ext ?_⟩
      · exact mem_sphere_zero_iff_norm.2
          ((Complex.orthonormalBasisOneI.repr.symm.norm_map _).trans h1)
      · show e (Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm _),
          ((orderIsoIooNegOneOne ℝ ((orderIsoIooNegOneOne ℝ).symm _) : Ioo (-1 : ℝ) 1) : ℝ)) = x
        rw [LinearIsometryEquiv.apply_symm_apply, OrderIso.apply_symm_apply]
        exact e.right_inv hxt

/-- The middle of the collar is the rim. -/
theorem image_bandCollar : Subtype.val '' (he.bandCollar '' (univ ×ˢ {0})) = compressionRim e := by
  have h0 := orderIsoIooNegOneOne_zero
  ext x
  constructor
  · rintro ⟨-, ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩, rfl⟩
    obtain rfl : s = 0 := hs
    refine ⟨(Complex.orthonormalBasisOneI.repr (u : ℂ), 0),
      ⟨mem_sphere_zero_iff_norm.2 (norm_repr_circle u), rfl⟩, ?_⟩
    show _ = e (_, _)
    rw [h0]
  · rintro ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩
    obtain rfl : t = 0 := ht
    refine ⟨_, ⟨(⟨Complex.orthonormalBasisOneI.repr.symm v, ?_⟩, 0), ⟨mem_univ _, rfl⟩, rfl⟩, ?_⟩
    · exact mem_sphere_zero_iff_norm.2
        ((Complex.orthonormalBasisOneI.repr.symm.norm_map v).trans (mem_sphere_zero_iff_norm.1 hv))
    · show e (Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm v),
        ((orderIsoIooNegOneOne ℝ 0 : Ioo (-1 : ℝ) 1) : ℝ)) = _
      rw [LinearIsometryEquiv.apply_symm_apply, h0]

/-- The compressed surface is the surface cut along the band round the rim and capped, as soon as
it has the centres of its caps inside. -/
theorem exists_isCutAndCap [T2Space M]
    (hcentre : ∀ y : compressed S e, y.val ∈ compressionCentres e →
      y ∈ manifoldInterior 2 (compressed S e)) :
    ∃ j p q, IsCutAndCap (Y := compressed S e) he.isOpenEmbedding_bandCollar j p q := by
  set c := he.bandCollar
  have hc := he.isOpenEmbedding_bandCollar
  have hrest : ∀ x : S, x ∈ Collar.rest c ↔ x.val ∈ S \ compressionRim e := by
    intro x
    rw [← he.image_bandCollar, Set.mem_sdiff, Subtype.val_injective.mem_set_image]
    exact ⟨fun h => ⟨x.2, h⟩, And.right⟩
  have hmem : ∀ {t : ℝ}, |t| = centreHeight → e (0, t) ∈ compressed S e := by
    intro t ht
    refine (mem_compressed_iff (he.centre_mem_source ht)).2 ?_
    rw [← compressionProfile.apply_abs, ht, centreHeight.compressionProfile_eq]
    simp
  let p : compressed S e := ⟨e (0, centreHeight), hmem (abs_of_pos centreHeight.pos)⟩
  let q : compressed S e := ⟨e (0, -centreHeight),
    hmem (by rw [abs_neg, abs_of_pos centreHeight.pos])⟩
  have hpq : ∀ y : compressed S e, y.val ∈ compressionCentres e ↔ y ∈ ({p, q} : Set _) := by
    intro y
    simp [compressionCentres, p, q, Subtype.ext_iff]
  let H := he.cutHomeomorph
  let h : Collar.rest c ≃ₜ (({p, q} : Set (compressed S e))ᶜ : Set (compressed S e)) :=
    { toFun := fun x => ⟨⟨(H ⟨x.1.1, (hrest x.1).1 x.2⟩).1, (H _).2.1⟩,
        fun hy => (H ⟨x.1.1, (hrest x.1).1 x.2⟩).2.2 ((hpq _).2 hy)⟩
      invFun := fun y => ⟨⟨(H.symm ⟨y.1.1, y.1.2, fun hy => y.2 ((hpq _).1 hy)⟩).1, (H.symm _).2.1⟩,
        (hrest _).2 (H.symm ⟨y.1.1, y.1.2, fun hy => y.2 ((hpq _).1 hy)⟩).2⟩
      left_inv := fun x => by
        refine Subtype.ext (Subtype.ext ?_)
        show (H.symm ⟨(H ⟨x.1.1, (hrest x.1).1 x.2⟩).1, _⟩).1 = x.1.1
        exact congrArg Subtype.val (H.symm_apply_apply ⟨x.1.1, (hrest x.1).1 x.2⟩)
      right_inv := fun y => by
        refine Subtype.ext (Subtype.ext ?_)
        show (H ⟨(H.symm ⟨y.1.1, y.1.2, fun hy => y.2 ((hpq _).1 hy)⟩).1, _⟩).1 = y.1.1
        exact congrArg Subtype.val
          (H.apply_symm_apply ⟨y.1.1, y.1.2, fun hy => y.2 ((hpq _).1 hy)⟩)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let j : C(Collar.rest c, compressed S e) :=
    ⟨fun x => (h x).1, continuous_subtype_val.comp h.continuous⟩
  have hint : ∀ {t : ℝ} (ht : |t| = centreHeight),
      (⟨e (0, t), hmem ht⟩ : compressed S e) ∈ manifoldInterior 2 (compressed S e) :=
    fun {t} ht => hcentre _ (by
      show e (0, t) ∈ ({e (0, centreHeight), e (0, -centreHeight)} : Set M)
      rcases abs_choice t with h | h
      · simp [← ht, h]
      · simp [← ht, h])
  have htend : ∀ (J : Set ℝ) (hJ : (0 : ℝ) ∉ J) (t₀ : ℝ) (ht₀ : |t₀| = centreHeight),
      Tendsto (fun z : Circle × J => bandToDisc ((Complex.orthonormalBasisOneI.repr z.1 :
        EuclideanSpace ℝ (Fin 2)), ((orderIsoIooNegOneOne ℝ (z.2 : ℝ)) : ℝ))) (towardWall J)
        (𝓝 (0, t₀)) →
      Tendsto (fun z => j (Collar.side hc hJ z)) (towardWall J) (𝓝 ⟨e (0, t₀), hmem ht₀⟩) := by
    intro J hJ t₀ ht₀ hlim
    refine tendsto_subtype_rng.2 (((e.continuousAt (he.centre_mem_source ht₀)).tendsto.comp
      hlim).congr fun z => ?_)
    show _ = toCompressed e (e (Complex.orthonormalBasisOneI.repr (z.1 : ℂ),
      ((orderIsoIooNegOneOne ℝ (z.2 : ℝ)) : ℝ)))
    rw [toCompressed, if_pos (e.map_source (he.collarPoint_mem (z.1, z.2)))]
    exact congrArg (fun w => e (bandToDisc w)) (e.left_inv (he.collarPoint_mem (z.1, z.2))).symm
  have hnorm : ∀ {J : Set ℝ}, ∀ᶠ z : Circle × J in towardWall J,
      ‖(Complex.orthonormalBasisOneI.repr z.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    Eventually.of_forall fun z => norm_repr_circle z.1
  have hzero : ∀ {J : Set ℝ},
      Tendsto (fun z : Circle × J => ((orderIsoIooNegOneOne ℝ (z.2 : ℝ)) : ℝ))
      (towardWall J) (𝓝 0) := by
    intro J
    have : Continuous fun s : ℝ => ((orderIsoIooNegOneOne ℝ s) : ℝ) :=
      continuous_subtype_val.comp (orderIsoIooNegOneOne ℝ).toHomeomorph.continuous
    exact (this.tendsto' 0 0 orderIsoIooNegOneOne_zero).comp tendsto_comap
  have hr0 := orderIsoIooNegOneOne_zero
  refine ⟨j, p, q, {
    isOpenEmbedding := (Set.toFinite {p, q}).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp
      h.isOpenEmbedding
    ne := fun hpq => by
      have := congrArg Prod.snd (e.injOn (he.centre_mem_source (abs_of_pos centreHeight.pos))
        (he.centre_mem_source (by rw [abs_neg, abs_of_pos centreHeight.pos]))
        (congrArg Subtype.val hpq))
      simp only at this
      linarith [centreHeight.pos]
    mem_interior_left := hint (abs_of_pos centreHeight.pos)
    mem_interior_right := hint (by rw [abs_neg, abs_of_pos centreHeight.pos])
    range_eq := (range_comp Subtype.val h).trans
      (by rw [h.surjective.range_eq, image_univ, Subtype.range_coe])
    tendsto_left := htend _ (by simp) centreHeight (abs_of_pos centreHeight.pos)
      ((tendsto_bandToDisc hnorm hzero).1 (Eventually.of_forall fun z => by
        exact hr0.symm.trans_lt
          (Subtype.coe_lt_coe.2 ((orderIsoIooNegOneOne ℝ).lt_iff_lt.2 z.2.2))))
    tendsto_right := htend _ (by simp) (-centreHeight)
      (by rw [abs_neg, abs_of_pos centreHeight.pos])
      ((tendsto_bandToDisc hnorm hzero).2 (Eventually.of_forall fun z => by
        exact (Subtype.coe_lt_coe.2 ((orderIsoIooNegOneOne ℝ).lt_iff_lt.2 z.2.2)).trans_eq hr0)) }⟩

/-- A disc in the surface bounded by the middle of the band bounds the rim there. -/
theorem boundsDiscIn_rim (hd : BoundsDiscIn univ (he.bandCollar '' (univ ×ˢ {0}))) :
    BoundsDiscIn S (e '' (sphere 0 1 ×ˢ {0})) := by
  obtain ⟨d, hd₁, -, hd₃⟩ := hd
  refine ⟨Subtype.val ∘ d, IsEmbedding.subtypeVal.comp hd₁,
    range_subset_iff.2 fun a => (d a).2, ?_⟩
  rw [image_comp, hd₃, he.image_bandCollar]
  rfl

/-- If compressing a connected surface along a rim that bounds no disc in it gives a sphere
component, the compressed surface is that sphere. -/
theorem connectedComponentIn_compressed_of_sphere [T2Space M] (hS : IsConnected S)
    (hS' : IsTopologicalManifoldWithBoundary 2 (compressed S e))
    (hcentre : ∀ y : compressed S e, y.val ∈ compressionCentres e →
      y ∈ manifoldInterior 2 (compressed S e))
    (hno : ¬ BoundsDiscIn S (e '' (sphere 0 1 ×ˢ {0}))) {x : M} (hx : x ∈ compressed S e)
    (φ : connectedComponentIn (compressed S e) x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    connectedComponentIn (compressed S e) x = compressed S e := by
  have := hS'.locallyPathConnectedSpace
  have := isConnected_iff_connectedSpace.1 hS
  obtain ⟨j, p, q, hcut⟩ := he.exists_isCutAndCap hcentre
  have := hcut.connectedSpace_of_sphere (fun hd => hno (he.boundsDiscIn_rim hd)) (y := ⟨x, hx⟩)
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      ((Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm).trans φ))
  rw [connectedComponentIn_eq_image hx, PreconnectedSpace.connectedComponent_eq_univ, image_univ,
    Subtype.range_coe]

/-- A compression of a compact surface along a rim that bounds no disc in it lowers the weight, as
soon as the new surface is a compact surface with the centres of its caps inside, whose closed
components without homomorphisms to `ℤ/2` are known to be spheres. -/
theorem surfaceWeight_compressed_lt_of_isCompact [T2Space M]
    (hS : IsTopologicalManifoldWithBoundary 2 S) (hSc : IsCompact S)
    (hS' : IsTopologicalManifoldWithBoundary 2 (compressed S e))
    (hSc' : IsCompact (compressed S e))
    (hcentre : ∀ y : compressed S e, y.val ∈ compressionCentres e →
      y ∈ manifoldInterior 2 (compressed S e))
    (hno : ¬ BoundsDiscIn S (e '' (sphere 0 1 ×ˢ {0})))
    (hsphere : ∀ y : compressed S e, manifoldBoundary 2 (connectedComponent y) = ∅ →
      homTwoCard (connectedComponent y) = 1 →
        Nonempty (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    surfaceWeight (compressed S e) < surfaceWeight S := by
  have := isCompact_iff_compactSpace.1 hSc
  have := isCompact_iff_compactSpace.1 hSc'
  obtain ⟨j, p, q, hcut⟩ := he.exists_isCutAndCap hcentre
  exact hcut.surfaceWeight_lt hS hS' (fun hd => hno (he.boundsDiscIn_rim hd)) hsphere

/-- A compression along a rim that bounds no disc in the surface lowers the weight, as soon as the
new closed components without homomorphisms to `ℤ/2` are known to be spheres. -/
theorem surfaceWeight_compressed_lt [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (hS : IsSmoothTwoSidedSurface S) (hS' : IsSmoothTwoSidedSurface (compressed S e))
    (hno : ¬ BoundsDiscIn S (e '' (sphere 0 1 ×ˢ {0})))
    (hsphere : ∀ y : compressed S e, manifoldBoundary 2 (connectedComponent y) = ∅ →
      homTwoCard (connectedComponent y) = 1 →
        Nonempty (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    surfaceWeight (compressed S e) < surfaceWeight S := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  refine he.surfaceWeight_compressed_lt_of_isCompact hS.isTopologicalManifoldWithBoundary
    hS.1.isCompact hS'.isTopologicalManifoldWithBoundary hS'.1.isCompact (fun y hy => ?_) hno
    hsphere
  refine not_not.1 fun hb => ?_
  have hyb := (hS'.mem_boundary_iff y).1 hb
  rw [manifoldBoundary_eq_boundary] at hyb
  refine (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 3)).le_bot
    ⟨he.target_subset ?_, hyb⟩
  rcases hy with h | h
  · exact h ▸ e.map_source (he.centre_mem_source (abs_of_pos centreHeight.pos))
  · exact (show (y : M) = _ from h) ▸ e.map_source (he.centre_mem_source
      (by rw [abs_neg, abs_of_pos centreHeight.pos]))

/-- A compression along a rim that bounds no disc in the surface makes the surface smaller. -/
theorem surfaceMeasure_compressed_lt [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    (hS : IsSmoothTwoSidedSurface S) (hS' : IsSmoothTwoSidedSurface (compressed S e))
    (hno : ¬ BoundsDiscIn S (e '' (sphere 0 1 ×ˢ {0})))
    (hsphere : ∀ y : compressed S e, manifoldBoundary 2 (connectedComponent y) = ∅ →
      homTwoCard (connectedComponent y) = 1 →
        Nonempty (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    surfaceMeasure (compressed S e) < surfaceMeasure S := by
  rw [surfaceMeasure, surfaceMeasure, Prod.Lex.toLex_lt_toLex]
  exact Or.inl (he.surfaceWeight_compressed_lt hS hS' hno hsphere)

end IsCompressionChart

end Canon
