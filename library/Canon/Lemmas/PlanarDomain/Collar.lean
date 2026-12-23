/-
The polar collars of the boundary circles of a round region of the plane are planar collars.
-/
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.PlanarDomain.Region
import Canon.Lemmas.Manifold.HalfLine

/-!
# The collars of a round region

The region `region a r` is the closed unit disc with the open round discs of centres `a i` and
radii `r i` removed.  Its boundary circles have polar collars: `holeCollar` runs from the circle
of a hole into the region, `outerCollar` from the unit circle into the region.  Each is a planar
collar (`BordismB.IsPlanarCollar`), the collars have pairwise disjoint images, and together with
the interior of the region they cover it.  The hole collars preserve the standard orientation of
the plane and the outer collar reverses it, for the counterclockwise orientation of the circle.
-/

open Set Function Manifold Topology
open scoped Manifold ContDiff

noncomputable section

namespace PlanarDomain

/-- A continuous map with a left inverse that is continuous on an open set containing the range,
on which it is also a right inverse, is an open embedding. -/
theorem isOpenEmbedding_of_leftInverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → X} {W : Set Y} (hf : Continuous f) (hW : IsOpen W)
    (hg : ContinuousOn g W) (hfW : ∀ x, f x ∈ W) (hgf : ∀ x, g (f x) = x)
    (hfg : ∀ y ∈ W, f (g y) = y) : IsOpenEmbedding f := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hf (LeftInverse.injective hgf) ?_
  intro U hU
  have h : f '' U = W ∩ g ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hfW x, ?_⟩
      change g (f x) ∈ U
      rwa [hgf x]
    · rintro ⟨hy, hyU⟩
      exact ⟨g y, hyU, hfg y hy⟩
  rw [h]
  exact hg.isOpen_inter_preimage hW hU

variable {ι : Type*} {a : ι → ℂ} {r : ι → ℝ}

/-- The inverse of the polar collar of a hole, as a map of the plane to the half-infinite
cylinder. -/
def holeCollarInv (a : ℂ) (r : ℝ) (z : ℂ) : EuclideanHalfSpace 1 × Circle :=
  (halfLineMk (polarInv a r z).1, (polarInv a r z).2)

/-- The inverse of the polar collar of the unit circle, as a map of the plane to the
half-infinite cylinder. -/
def outerCollarInv (z : ℂ) : EuclideanHalfSpace 1 × Circle :=
  (halfLineMk (-(polarInv 0 1 z).1), (polarInv 0 1 z).2)

/-- The collar of the `i`-th hole of the region: the point at height `t` over `w` goes to the
point of the ray from the centre `a i` in the direction `w` at distance `r i * kappa t`. -/
def holeCollar (hr : ∀ i, 0 < r i) (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2)
    (hsep : Pairwise fun i j => 3 * r i / 2 + 3 * r j / 2 < ‖a i - a j‖) (i : ι)
    (p : EuclideanHalfSpace 1 × Circle) : region a r :=
  ⟨polar (a i) (r i) (halfLineCoord p.1, p.2),
    polar_mem_region hr ha hsep i (halfLineCoord_nonneg p.1) p.2⟩

/-- The collar of the unit circle in the region: the point at height `t` over `w` goes to the
point `kappa (-t) * w`. -/
def outerCollar (hr : ∀ i, 0 < r i) (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2)
    (p : EuclideanHalfSpace 1 × Circle) : region a r :=
  ⟨polar 0 1 (-halfLineCoord p.1, p.2),
    polar_zero_one_neg_mem_region hr ha (halfLineCoord_nonneg p.1) p.2⟩

section

variable (hr : ∀ i, 0 < r i) (ha : ∀ i, ‖a i‖ + 3 * r i / 2 < 1 / 2)
  (hsep : Pairwise fun i j => 3 * r i / 2 + 3 * r j / 2 < ‖a i - a j‖)

/-- The inverse polar map undoes the collar of a hole. -/
theorem holeCollarInv_holeCollar (i : ι) (p : EuclideanHalfSpace 1 × Circle) :
    holeCollarInv (a i) (r i) (holeCollar hr ha hsep i p) = p := by
  simp [holeCollarInv, holeCollar, polarInv_polar _ (hr i)]

/-- The collar of a hole undoes the inverse polar map near the hole. -/
theorem holeCollar_holeCollarInv (i : ι) {z : ℂ} (hz : z ∈ region a r)
    (hzi : ‖z - a i‖ < 3 * r i / 2) :
    (holeCollar hr ha hsep i (holeCollarInv (a i) (r i) z) : ℂ) = z := by
  change polar (a i) (r i)
    (halfLineCoord (halfLineMk (polarInv (a i) (r i) z).1), (polarInv (a i) (r i) z).2) = z
  rw [halfLineCoord_mk_of_nonneg (polarInv_fst_nonneg hr hz hzi)]
  exact polar_polarInv_of_mem_region hr hz hzi

/-- The inverse polar map undoes the collar of the unit circle. -/
theorem outerCollarInv_outerCollar (p : EuclideanHalfSpace 1 × Circle) :
    outerCollarInv (outerCollar (a := a) hr ha p) = p := by
  simp [outerCollarInv, outerCollar, polarInv_polar _ one_pos]

/-- The collar of the unit circle undoes the inverse polar map near the unit circle. -/
theorem outerCollar_outerCollarInv {z : ℂ} (hz : z ∈ region a r) (hz2 : 1 / 2 < ‖z‖) :
    (outerCollar (a := a) hr ha (outerCollarInv z) : ℂ) = z := by
  change polar 0 1
    (-halfLineCoord (halfLineMk (-(polarInv 0 1 z).1)), (polarInv 0 1 z).2) = z
  rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 (polarInv_zero_one_fst_nonpos hr ha hz hz2)),
    neg_neg]
  exact polar_zero_one_polarInv_of_mem_region hz hz2

/-- The collar of a hole is a planar collar in the region. -/
theorem isPlanarCollar_holeCollar (i : ι) :
    BordismB.IsPlanarCollar (region a r) (holeCollar hr ha hsep i) := by
  have hopen : IsOpen {z : ℂ | ‖z - a i‖ < 3 * r i / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  refine ⟨?_, contMDiff_polar_halfLineCoord (a i) (r i), fun p =>
    ⟨holeCollarInv (a i) (r i), ?_, holeCollarInv_holeCollar hr ha hsep i p, ?_⟩⟩
  · refine isOpenEmbedding_of_leftInverse
      (g := fun z : region a r => holeCollarInv (a i) (r i) z)
      (W := {z : region a r | ‖(z : ℂ) - a i‖ < 3 * r i / 2}) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Continuous.subtype_mk (contMDiff_polar_halfLineCoord (a i) (r i)).continuous _
    · exact hopen.preimage continuous_subtype_val
    · intro z hz
      have h1 : ContinuousAt (polarInv (a i) (r i)) (z : ℂ) :=
        continuousAt_polarInv (a i) (hr i) (by linarith [z.2.2 i, hr i]) hz
      have h2 : ContinuousAt (fun z : region a r => polarInv (a i) (r i) z) z :=
        h1.comp continuous_subtype_val.continuousAt
      exact ((continuous_halfLineMk.continuousAt.comp h2.fst).prodMk
        h2.snd).continuousWithinAt
    · intro p
      exact (norm_polar_sub_mem_Ioo (a i) (hr i) _).2
    · exact holeCollarInv_holeCollar hr ha hsep i
    · intro z hz
      exact Subtype.ext (holeCollar_holeCollarInv hr ha hsep i z.2 hz)
  · have hz0 := norm_polar_sub_mem_Ioo (a i) (hr i) (halfLineCoord p.1, p.2)
    have hsm : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (polarInv (a i) (r i))
        (holeCollar hr ha hsep i p : ℂ) := contMDiffAt_polarInv (a i) (hr i) hz0.1 hz0.2
    refine ContMDiffWithinAt.prodMk ?_ hsm.snd.contMDiffWithinAt
    rw [contMDiffWithinAt_iff_halfLineCoord_comp]
    refine hsm.fst.contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hz0.2)]
        with z hz hzi
      exact halfLineCoord_mk_of_nonneg (polarInv_fst_nonneg hr hz hzi)
    · exact halfLineCoord_mk_of_nonneg
        (polarInv_fst_nonneg hr (holeCollar hr ha hsep i p).2 hz0.2)
  · have hz0 := norm_polar_sub_mem_Ioo (a i) (hr i) (halfLineCoord p.1, p.2)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hz0.2)]
      with z hz hzi
    exact holeCollar_holeCollarInv hr ha hsep i hz hzi

/-- The collar of the unit circle is a planar collar in the region. -/
theorem isPlanarCollar_outerCollar :
    BordismB.IsPlanarCollar (region a r) (outerCollar hr ha) := by
  have hopen : IsOpen {z : ℂ | 1 / 2 < ‖z‖} := isOpen_lt continuous_const (by fun_prop)
  have hmem : ∀ p : EuclideanHalfSpace 1 × Circle,
      1 / 2 < ‖(outerCollar (a := a) hr ha p : ℂ)‖ := by
    intro p
    have h := (norm_polar_sub_mem_Ioo 0 one_pos (-halfLineCoord p.1, p.2)).1
    rwa [sub_zero] at h
  have hinv : ∀ z : ℂ, z ∈ region a r → 1 / 2 < ‖z‖ →
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (polarInv 0 1) z := by
    intro z hz hz2
    refine contMDiffAt_polarInv 0 one_pos ?_ ?_
    · rwa [sub_zero]
    · rw [sub_zero]
      linarith [hz.1]
  refine ⟨?_, contMDiff_polar_neg_halfLineCoord 0 1, fun p =>
    ⟨outerCollarInv, ?_, outerCollarInv_outerCollar hr ha p, ?_⟩⟩
  · refine isOpenEmbedding_of_leftInverse
      (g := fun z : region a r => outerCollarInv z)
      (W := {z : region a r | 1 / 2 < ‖(z : ℂ)‖}) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Continuous.subtype_mk (contMDiff_polar_neg_halfLineCoord 0 1).continuous _
    · exact hopen.preimage continuous_subtype_val
    · intro z hz
      have h2 : ContinuousAt (fun z : region a r => polarInv 0 1 z) z :=
        (hinv z z.2 hz).continuousAt.comp continuous_subtype_val.continuousAt
      exact ((continuous_halfLineMk.continuousAt.comp h2.fst.neg).prodMk
        h2.snd).continuousWithinAt
    · exact hmem
    · exact outerCollarInv_outerCollar hr ha
    · intro z hz
      exact Subtype.ext (outerCollar_outerCollarInv hr ha z.2 hz)
  · have hsm := hinv _ (outerCollar (a := a) hr ha p).2 (hmem p)
    refine ContMDiffWithinAt.prodMk ?_ hsm.snd.contMDiffWithinAt
    rw [contMDiffWithinAt_iff_halfLineCoord_comp]
    have hneg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => -(polarInv 0 1 z).1)
        (outerCollar (a := a) hr ha p : ℂ) :=
      contDiff_neg.contMDiff.contMDiffAt.comp _ hsm.fst
    refine hneg.contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (hmem p))]
        with z hz hz2
      exact halfLineCoord_mk_of_nonneg
        (neg_nonneg.2 (polarInv_zero_one_fst_nonpos hr ha hz hz2))
    · exact halfLineCoord_mk_of_nonneg
        (neg_nonneg.2 (polarInv_zero_one_fst_nonpos hr ha (outerCollar hr ha p).2 (hmem p)))
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (hmem p))]
      with z hz hz2
    exact outerCollar_outerCollarInv hr ha hz hz2

/-- The collars of two different holes have disjoint images. -/
theorem disjoint_range_holeCollar {i j : ι} (hij : i ≠ j) :
    Disjoint (range (holeCollar hr ha hsep i)) (range (holeCollar hr ha hsep j)) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, rfl⟩ ⟨q, hq⟩
  exact Set.disjoint_left.1 (disjoint_range_polar hr hsep hij) (mem_range_self _)
    ⟨_, congrArg Subtype.val hq⟩

/-- The collar of a hole and the collar of the unit circle have disjoint images. -/
theorem disjoint_range_holeCollar_outerCollar (i : ι) :
    Disjoint (range (holeCollar hr ha hsep i)) (range (outerCollar hr ha)) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, rfl⟩ ⟨q, hq⟩
  exact Set.disjoint_left.1 (disjoint_range_polar_zero_one hr ha i) (mem_range_self _)
    ⟨_, congrArg Subtype.val hq⟩

/-- Every point of the region is in the interior, on the collar of a hole, or on the collar of
the unit circle. -/
theorem mem_interior_or_mem_range [Finite ι] (z : region a r) :
    (z : ℂ) ∈ interior (region a r) ∨ (∃ i, z ∈ range (holeCollar hr ha hsep i)) ∨
      z ∈ range (outerCollar hr ha) := by
  rcases mem_openRegion_or_of_mem_region hr z.2 with h | ⟨i, w, h⟩ | ⟨w, h⟩
  · exact Or.inl (by rwa [interior_region hr])
  · refine Or.inr (Or.inl ⟨i, (halfLineMk 0, w), Subtype.ext ?_⟩)
    change polar (a i) (r i) (halfLineCoord (halfLineMk 0), w) = z
    rw [halfLineCoord_mk_of_nonneg le_rfl, h]
  · refine Or.inr (Or.inr ⟨(halfLineMk 0, w), Subtype.ext ?_⟩)
    change polar 0 1 (-halfLineCoord (halfLineMk 0), w) = z
    rw [halfLineCoord_mk_of_nonneg le_rfl, neg_zero, h]

/-- The collar of a hole preserves orientation, from the half-infinite cylinder over the
counterclockwise circle to the plane. -/
theorem preserves_holeCollar (i : ι) :
    (BordismB.halfLine.prod Surface.circleOrientation).Preserves planeOrientation
      (fun p => (holeCollar hr ha hsep i p : ℂ)) :=
  fun p => preservesAt_polar (a i) (hr i) p

/-- The collar of the unit circle reverses orientation, from the half-infinite cylinder over the
counterclockwise circle to the plane. -/
theorem reverses_outerCollar :
    (BordismB.halfLine.prod Surface.circleOrientation).Reverses planeOrientation
      (fun p => (outerCollar (a := a) hr ha p : ℂ)) :=
  fun p => preservesAt_neg_polar 0 one_pos p

end

end PlanarDomain
