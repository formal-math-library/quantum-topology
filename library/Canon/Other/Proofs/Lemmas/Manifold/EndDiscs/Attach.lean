import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Disc
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph

/-!
# Discs to be attached at the ends of a surface

For a family of bands round all the ends, the surface is cut down to the union of the part outside
the discs and the bands, and a family of plane discs, punctured at their centres, is mapped onto
the upper halves of the bands.

## Main definitions

* `EndSystem`: the bands round the ends;
* `EndSystem.inner`: the outer part with the bands;
* `EndSystem.discs`: the plane discs;
* `EndSystem.gluingMap`: the identification of the punctured discs with the upper half bands.
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

/-- Bands round finitely many ends with disjoint coordinates, outside the discs of which the
surface is compact. -/
structure EndSystem (F : Type*) [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    (ι : Type) where
  /-- The coordinates at the ends. -/
  coord : ι → {z : ℂ // z ≠ 0} → F
  /-- The bands round the ends. -/
  band : ι → ℝ × ℝ → F
  /-- The parameters of the discs round the punctures. -/
  param : ι → ℂ → ℂ
  isEndCoordinate : ∀ i, IsEndCoordinate (coord i)
  isEndBand : ∀ i, IsEndBand (coord i) (band i) (param i)
  disjoint : Pairwise (Disjoint on fun i => range (coord i))
  isCompact_core : IsCompact (⋃ i, endSet (coord i) (param i) (ball 0 1))ᶜ

namespace EndSystem

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {ι : Type}
  (D : EndSystem F ι)

lemma endSet_subset_range (i : ι) (s : Set ℂ) :
    endSet (D.coord i) (D.param i) s ⊆ range (D.coord i) :=
  image_subset_range _ _

lemma eq_of_mem_range {i j : ι} {x : F} (hi : x ∈ range (D.coord i)) (hj : x ∈ range (D.coord j)) :
    i = j :=
  by_contra fun h => disjoint_left.1 (D.disjoint h) hi hj

variable [Fintype ι]

omit [Fintype ι] in
lemma isOpen_range_band (i : ι) : IsOpen (range (D.band i)) :=
  (isLocalDiffeomorph_of_bijective_mfderiv (D.isEndBand i).isAnnularBand.contMDiff
    (D.isEndBand i).isAnnularBand.bijective_mfderiv).isOpen_range

/-- The part of the surface outside the discs, together with the bands. -/
def inner : Opens F where
  carrier := (⋃ i, endSet (D.coord i) (D.param i) (closedBall 0 1))ᶜ ∪ ⋃ i, range (D.band i)
  is_open' := (isClosed_iUnion_of_finite fun i =>
      (D.isEndBand i).isClosed_endSet (D.isEndCoordinate i)).isOpen_compl.union
    (isOpen_iUnion fun i => D.isOpen_range_band i)

lemma range_band_subset_inner (i : ι) : range (D.band i) ⊆ D.inner := fun _ hx =>
  Or.inr (mem_iUnion_of_mem i hx)

/-- The plane as complex numbers. -/
def planeCoord : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

variable (ι) in
/-- The coordinate on the plane centred at the centre of the disc of an index. -/
def localCoord (i : ι) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  planeCoord x - 3 * ((Fintype.equivFin ι i : ℕ) : ℂ)

variable (ι) in
/-- Plane discs of radius one with disjoint closures, one for each index. -/
def discs : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := ⋃ i, localCoord ι i ⁻¹' ball 0 1
  is_open' := isOpen_iUnion fun i => isOpen_ball.preimage (by unfold localCoord; fun_prop)

lemma eq_of_norm_localCoord_lt {i j : ι} {x : EuclideanSpace ℝ (Fin 2)}
    (hi : ‖localCoord ι i x‖ < 1) (hj : ‖localCoord ι j x‖ < 1) : i = j := by
  refine (Fintype.equivFin ι).injective (Fin.ext (by_contra fun h => ?_))
  have hre := (Complex.abs_re_le_norm (localCoord ι i x - localCoord ι j x)).trans
    ((norm_sub_le _ _).trans (add_le_add hi.le hj.le))
  simp only [localCoord, sub_sub_sub_cancel_left] at hre
  have hd : (1 : ℝ) ≤ |((Fintype.equivFin ι j : ℕ) : ℝ) - ((Fintype.equivFin ι i : ℕ) : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne h with h' | h'
    · rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h'.le)), le_sub_iff_add_le']
      exact_mod_cast h'
    · rw [abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 h'.le)), neg_sub, le_sub_iff_add_le']
      exact_mod_cast h'
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.natCast_re, zero_mul, sub_zero, ← mul_sub, abs_mul] at hre
  norm_num at hre
  linarith

/-- The index of the disc of a point. -/
def index (b : discs ι) : ι := (mem_iUnion.1 b.2).choose

lemma norm_localCoord_index (b : discs ι) : ‖localCoord ι (index b) b‖ < 1 :=
  mem_ball_zero_iff.1 (mem_iUnion.1 b.2).choose_spec

lemma index_eq {i : ι} {b : discs ι} (h : ‖localCoord ι i b‖ < 1) : index b = i :=
  eq_of_norm_localCoord_lt (norm_localCoord_index b) h

/-- The coordinate of a point on its disc. -/
def discCoord (b : discs ι) : ℂ := localCoord ι (index b) b

lemma eventually_index_eq (b : discs ι) : ∀ᶠ y in 𝓝 b, index y = index b :=
  (((show Continuous fun y : discs ι => ‖localCoord ι (index b) y‖ by
    unfold localCoord; fun_prop).isOpen_preimage _ isOpen_Iio).mem_nhds
      (norm_localCoord_index b)) |> fun h => Filter.mem_of_superset h fun _ hy => index_eq hy

lemma continuous_discCoord : Continuous (discCoord : discs ι → ℂ) :=
  continuous_iff_continuousAt.2 fun b => ContinuousAt.congr
    (show ContinuousAt (fun y : discs ι => localCoord ι (index b) y) b by
      unfold localCoord; fun_prop)
    ((eventually_index_eq b).mono fun y hy => by rw [discCoord, hy])

/-- The band point of a point of a punctured disc. -/
def attach (b : discs ι) : D.inner :=
  ⟨D.band (index b) (planeBandCoord (discCoord b)),
    D.range_band_subset_inner _ (mem_range_self _)⟩

lemma isLocalDiffeomorphAt_attach (b : discs ι) (hb : discCoord b ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ D.attach b := by
  set i := index b
  set ζ := localCoord ι i
  have hζd : ∀ x, HasFDerivAt ζ (planeCoord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) x := fun x =>
    planeCoord.hasFDerivAt.sub_const _
  have hζ : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ ζ b :=
    isLocalDiffeomorphAt_of_injOn isOpen_univ
      (planeCoord.contDiff.sub contDiff_const).contMDiff.contMDiffOn
      (fun x _ y _ h => planeCoord.injective (sub_left_inj.1 h))
      (fun y _ => by rw [mfderiv_eq_fderiv, (hζd y).fderiv]; exact planeCoord.bijective) trivial
  have he := (D.isEndBand i).isAnnularBand
  have hg : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (D.band i ∘ planeBandCoord) (ζ b) :=
    isLocalDiffeomorphAt_of_injOn isOpen_ne
      (fun z hz => (he.comp_planeBandCoord hz).1.contMDiffWithinAt) he.injOn_comp_planeBandCoord
      (fun z hz => (he.comp_planeBandCoord hz).2) hb
  have hall := ((discs ι).isLocalDiffeomorph_val b).comp (K := 𝓡 2) (P := F)
    (hζ.comp (K := 𝓡 2) (P := F) hg)
  have hev : Subtype.val ∘ D.attach =ᶠ[𝓝 b] ((D.band i ∘ planeBandCoord) ∘ ζ) ∘ Subtype.val :=
    (eventually_index_eq b).mono fun y hy => by
      simp only [comp_apply, attach, discCoord, hy, i, ζ]
  refine (D.inner.isLocalDiffeomorph_val _).of_comp ?_ (hall.congr_of_eventuallyEq hev)
  exact IsInducing.subtypeVal.continuousAt_iff.2
    (hall.contMDiffAt.continuousAt.congr hev.symm)

lemma injOn_attach : InjOn D.attach {b : discs ι | discCoord b ≠ 0} := fun b hb b' hb' h => by
  have h' : D.band (index b) (planeBandCoord (discCoord b)) =
      D.band (index b') (planeBandCoord (discCoord b')) := congrArg Subtype.val h
  have h2 := (D.isEndBand (index b')).range_subset (mem_range_self (planeBandCoord (discCoord b')))
  rw [← h'] at h2
  have hi : index b = index b' := D.eq_of_mem_range
    ((D.isEndBand _).range_subset (mem_range_self _)) h2
  rw [← hi] at h'
  have := (D.isEndBand (index b)).isAnnularBand.injOn_comp_planeBandCoord hb hb' h'
  rw [discCoord, discCoord, ← hi] at this
  exact Subtype.ext (planeCoord.injective (sub_left_inj.1 this))

variable [Nonempty ι]

instance : Nonempty (discs ι) :=
  let i := Classical.arbitrary ι
  ⟨⟨planeCoord.symm (3 * ((Fintype.equivFin ι i : ℕ) : ℂ)), mem_iUnion.2 ⟨i, by
    simp [localCoord]⟩⟩⟩

/-- The punctured discs are identified with the upper halves of the bands. -/
def gluingMap : PartialDiffeomorph (𝓡 2) (𝓡 2) (discs ι) D.inner ∞ :=
  have hU : IsOpen {b : discs ι | discCoord b ≠ 0} := isOpen_ne.preimage continuous_discCoord
  have hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ D.attach {b : discs ι | discCoord b ≠ 0} := fun b hb =>
    (D.isLocalDiffeomorphAt_attach b hb).contMDiffAt.contMDiffWithinAt
  have hbij : ∀ b ∈ {b : discs ι | discCoord b ≠ 0},
      Bijective (mfderiv (𝓡 2) (𝓡 2) D.attach b) := fun b hb =>
    ((D.isLocalDiffeomorphAt_attach b hb).mfderivToContinuousLinearEquiv (by simp)).bijective
  { toPartialEquiv := D.injOn_attach.toPartialEquiv D.attach _
    open_source := hU
    open_target := isOpen_iff_mem_nhds.2 (by
      rintro _ ⟨b, hb, rfl⟩
      rw [← (map_nhds_and_contMDiffAt_invFunOn hU hf D.injOn_attach hb (hbij b hb)).1]
      exact Filter.image_mem_map (hU.mem_nhds hb))
    contMDiffOn_toFun := hf
    contMDiffOn_invFun := by
      rintro _ ⟨b, hb, rfl⟩
      exact (map_nhds_and_contMDiffAt_invFunOn hU hf D.injOn_attach hb
        (hbij b hb)).2.contMDiffWithinAt }

lemma gluingMap_source : (gluingMap D).source = {b | discCoord b ≠ 0} := rfl

lemma coe_gluingMap : ⇑(gluingMap D) = D.attach := rfl

end EndSystem

end Canon
