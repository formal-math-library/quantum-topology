/-
The product structure of the slabs about a flat surface.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatFibres
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Basic

/-!
# The collar of a flat surface

A choice of sides of the flat discs that agrees across the arcs gives every point near the
surface a signed offset from its disc, and the segments across the discs carry it to every other
small offset.  So the slab of half width `η` about the surface is the product of the surface and
an interval.

## Main definitions and results

* `NormalSurfaces.IsSideChoice`: sides that agree across the arcs.
* `NormalSurfaces.flatSlab`: the points near the surface.
* `NormalSurfaces.flatShift`, `NormalSurfaces.flatOffset`: the motion along the segments and the
  signed offset.
* `NormalSurfaces.IsFlatCoordinates.isOpenEmbedding_flatCollar`: the collar.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {t : τ}

/-- The map onto the glued space. -/
abbrev toSpace (g : TetrahedralGluing τ) (t : τ) (y : stdSimplex ℝ (Fin 4)) : g.space :=
  Quot.mk g.Glued ⟨t, y⟩

/-- A choice of a side of every piece which reads the same across the arcs. -/
def IsSideChoice (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ)
    (ν : τ × Fin 10 × ℕ → ZMod 2) : Prop :=
  ∀ p q : τ × Fin 10 × ℕ, ∀ a b i, a ≠ b → IsPieceArc x p a b i →
    q.1 = (g.partner (p.1, a)).1 →
    IsPieceArc x q (g.partner (p.1, a)).2 (g.vertexMap (p.1, a) b) i →
      ν p + layerReversal p.2.1 b = ν q + layerReversal q.2.1 (g.vertexMap (p.1, a) b)

/-- The points of the space near the flat surface. -/
def flatSlab (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ) (R : Set ℝ) : Set g.space :=
  ⋃ t, toSpace g t '' flatBand x t R

/-- The slab meets each tetrahedron in the band. -/
theorem IsFlatCoordinates.tetrahedronPart_flatSlab (hx : IsFlatCoordinates g x) {R : Set ℝ}
    (hneg : ∀ r ∈ R, -r ∈ R) (hsmall : ∀ r ∈ R, |r| < 1 / 2) (t : τ) :
    g.tetrahedronPart t (flatSlab g x R) = flatBand x t R := by
  obtain ⟨S, hS⟩ := hx.exists_flatBand hneg hsmall
  suffices flatSlab g x R = S from this ▸ hS t
  refine Subset.antisymm ?_ fun z => ?_
  · simp only [flatSlab, iUnion_subset_iff, image_subset_iff]
    exact fun u y hy => (hS u).superset hy
  · refine Quot.inductionOn z fun p hp => ?_
    exact mem_iUnion.2 ⟨p.1, p.2, (hS p.1).subset hp, rfl⟩

/-- The flat surface is the slab of width zero. -/
theorem IsFlatCoordinates.flatSlab_singleton (hx : IsFlatCoordinates g x) :
    flatSlab g x {0} = flatSurface x g := by
  ext z
  refine Quot.inductionOn z fun p => ?_
  have h1 := hx.tetrahedronPart_flatSlab (R := {0}) (by simp) (by simp) p.1
  exact Iff.trans (Set.ext_iff.1 h1 p.2)
      (Set.ext_iff.1 (hx.tetrahedronPart_flatSurface p.1) p.2).symm

/-- A point near some disc. -/
def IsNearDisc (x : τ × Fin 10 → ℕ) (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ d : Fin 7 × ℕ, d.2 < x (p.1, d.1.castLE (by norm_num)) ∧
    |discLevel x p.1 d.1 p.2 - (d.2 + 1)| < 1 / 2

open Classical in
/-- The disc near a point. -/
noncomputable def nearDisc (x : τ × Fin 10 → ℕ) (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Fin 7 × ℕ :=
  if h : IsNearDisc x p then h.choose else (0, 0)

/-- It is the only one. -/
theorem IsFlatCoordinates.nearDisc_eq (hx : IsFlatCoordinates g x) {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) {y : stdSimplex ℝ (Fin 4)}
    (hy : |discLevel x t k y - (j + 1)| < 1 / 2) :
    IsNearDisc x ⟨t, y⟩ ∧ nearDisc x ⟨t, y⟩ = (k, j) := by
  have h : IsNearDisc x ⟨t, y⟩ := ⟨(k, j), hj, hy⟩
  refine ⟨h, ?_⟩
  rw [nearDisc, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  obtain ⟨e1, e2⟩ := hx.eq_of_near h1 hj h2 hy
  exact Prod.ext e1 e2

open Classical in
/-- A point near a disc, moved to the signed offset `r` from it. -/
noncomputable def shiftPoint (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ)
    (ν : τ × Fin 10 × ℕ → ZMod 2) (r : ℝ) (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : g.space :=
  if IsNearDisc x p then
    toSpace g p.1 (discMove x p.1 (nearDisc x p).1 ((nearDisc x p).2 + 1 +
      signedBy (ν (p.1, (nearDisc x p).1.castLE (by norm_num), (nearDisc x p).2)) r) p.2)
  else Quot.mk g.Glued p

open Classical in
/-- The signed offset of a point from the disc near it. -/
noncomputable def offsetPoint (x : τ × Fin 10 → ℕ) (ν : τ × Fin 10 × ℕ → ZMod 2)
    (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : ℝ :=
  if IsNearDisc x p then
    signedBy (ν (p.1, (nearDisc x p).1.castLE (by norm_num), (nearDisc x p).2))
      (discLevel x p.1 (nearDisc x p).1 p.2 - ((nearDisc x p).2 + 1))
  else 0

/-- The motion along the segments across the discs. -/
noncomputable def flatShift (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ)
    (ν : τ × Fin 10 × ℕ → ZMod 2) (r : ℝ) (z : g.space) : g.space :=
  shiftPoint g x ν r z.out

/-- The signed offset from the surface. -/
noncomputable def flatOffset (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ)
    (ν : τ × Fin 10 × ℕ → ZMod 2) (z : g.space) : ℝ :=
  offsetPoint x ν z.out

section

variable {ν : τ × Fin 10 × ℕ → ZMod 2} (hx : IsFlatCoordinates g x) (hν : IsSideChoice g x ν)

include hx hν

/-- Glued points have one offset and move to one point. -/
theorem IsFlatCoordinates.shiftPoint_glued {r : ℝ} (hr : |r| < 1 / 2)
    {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued p q) :
    shiftPoint g x ν r p = shiftPoint g x ν r q ∧ offsetPoint x ν p = offsetPoint x ν q := by
  obtain ⟨t, y⟩ := p
  obtain ⟨u, y'⟩ := q
  obtain ⟨a, ha, rfl, rfl⟩ := (g.glued_iff _ _).1 h
  by_cases hp : IsNearDisc x ⟨t, y⟩
  · obtain ⟨⟨k, j⟩, hj, hy⟩ := id hp
    obtain ⟨b, i, hb, hpa⟩ := hx.exists_isPieceArc_of_near hj ha hy
    obtain ⟨⟨u, k', j'⟩, hu, hq⟩ := hx.compatible.exists_isPieceArc
      (t := (g.partner (t, a)).1) (a := (g.partner (t, a)).2) (b := g.vertexMap (t, a) b) (i := i)
      (by rw [← hx.matching (t, a) b]; exact hpa.lt_arcSum)
    obtain rfl : u = (g.partner (t, a)).1 := hu
    obtain ⟨k', rfl⟩ : ∃ l : Fin 7, l.castLE (by norm_num) = k' := ⟨⟨k'.val, by
      by_contra h7
      have := hq.1
      simp only [hx.octagon _ _ (not_lt.1 h7)] at this
      omega⟩, rfl⟩
    have hlev := hx.discLevel_partner hb hpa hq ha
    have hy' : |discLevel x (g.partner (t, a)).1 k' (permPoint (g.vertexMap (t, a)) y) - (j' + 1)| <
        1 / 2 := by
      rw [hlev, abs_signedBy]
      exact hy
    obtain ⟨hp', hpe⟩ := hx.nearDisc_eq hj hy
    obtain ⟨hq', hqe⟩ := hx.nearDisc_eq hq.1 hy'
    have hside := hν (t, k.castLE (by norm_num), j)
      ((g.partner (t, a)).1, k'.castLE (by norm_num), j') a b i hb.symm hpa rfl hq
    simp only at hside
    constructor
    · simp only [shiftPoint, if_pos hp', if_pos hq', hpe, hqe]
      refine Quot.sound ((g.glued_iff _ _).2 ⟨a, discMove_eq_zero ha, rfl, ?_⟩)
      show discMove x _ k' _ _ = permPoint _ _
      rw [hx.permPoint_discMove hb hpa hq ha hy ((abs_signedBy _ r).trans_lt hr), signedBy_signedBy]
      congr 3
      linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) hside
    · simp only [offsetPoint, if_pos hp', if_pos hq', hpe, hqe, hlev, signedBy_signedBy]
      congr 1
      linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) hside
  · have hq : ¬IsNearDisc x ⟨(g.partner (t, a)).1, permPoint (g.vertexMap (t, a)) y⟩ := by
      rintro ⟨⟨k, j⟩, hj, hy⟩
      obtain ⟨k', j', hj', hy'⟩ := (hx.mem_flatBand_glued (R := {r | |r| < 1 / 2})
        (fun r hr => by simpa using hr) (fun r hr => hr) ha).1 ⟨k, j, hj, hy⟩
      exact hp ⟨(k', j'), hj', hy'⟩
    simp only [shiftPoint, offsetPoint, if_neg hp, if_neg hq, and_true]
    exact Quot.sound h

/-- The motion in a tetrahedron. -/
theorem IsFlatCoordinates.flatShift_mk {r : ℝ} (hr : |r| < 1 / 2)
    (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) :
    flatShift g x ν r (Quot.mk g.Glued p) = shiftPoint g x ν r p := by
  have h := congrArg (Quot.lift (shiftPoint g x ν r)
    fun _ _ h => (hx.shiftPoint_glued hν hr h).1) (Quot.out_eq (Quot.mk g.Glued p))
  exact h

/-- The offset in a tetrahedron. -/
theorem IsFlatCoordinates.flatOffset_mk (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) :
    flatOffset g x ν (Quot.mk g.Glued p) = offsetPoint x ν p := by
  have h := congrArg (Quot.lift (offsetPoint x ν)
    fun _ _ h => (hx.shiftPoint_glued hν (r := 0) (by norm_num) h).2)
    (Quot.out_eq (Quot.mk g.Glued p))
  exact h

variable {k : Fin 7} {j : ℕ} {y : stdSimplex ℝ (Fin 4)}
  (hj : j < x (t, k.castLE (by norm_num))) (hy : |discLevel x t k y - (j + 1)| < 1 / 2)

include hj hy

/-- The motion near a disc. -/
theorem IsFlatCoordinates.flatShift_toSpace {r : ℝ} (hr : |r| < 1 / 2) :
    flatShift g x ν r (toSpace g t y) = toSpace g t (discMove x t k
      (j + 1 + signedBy (ν (t, k.castLE (by norm_num), j)) r) y) := by
  obtain ⟨hp, hpe⟩ := hx.nearDisc_eq hj hy
  rw [hx.flatShift_mk hν hr, shiftPoint, if_pos hp, hpe]

/-- The offset near a disc. -/
theorem IsFlatCoordinates.flatOffset_toSpace :
    flatOffset g x ν (toSpace g t y) =
      signedBy (ν (t, k.castLE (by norm_num), j)) (discLevel x t k y - (j + 1)) := by
  obtain ⟨hp, hpe⟩ := hx.nearDisc_eq hj hy
  rw [hx.flatOffset_mk hν, offsetPoint, if_pos hp, hpe]

omit hν in
/-- A moved point is as far from its disc as it was moved. -/
theorem IsFlatCoordinates.discLevel_shifted {r : ℝ} (hr : |r| < 1 / 2) :
    discLevel x t k (discMove x t k (j + 1 + signedBy (ν (t, k.castLE (by norm_num), j)) r) y) -
      (j + 1) = signedBy (ν (t, k.castLE (by norm_num), j)) r := by
  rw [hx.discLevel_discMove hj hy ((abs_signedBy _ r).trans_lt hr), add_sub_cancel_left]

end

variable {ν : τ × Fin 10 × ℕ → ZMod 2} {η : ℝ}

/-- Moving within the slab: offsets and points. -/
theorem IsFlatCoordinates.flatShift_spec (hx : IsFlatCoordinates g x) (hν : IsSideChoice g x ν)
    (hη : η < 1 / 2) {z : g.space} (hz : z ∈ flatSlab g x {r | |r| ≤ η}) :
    |flatOffset g x ν z| ≤ η ∧ flatShift g x ν (flatOffset g x ν z) z = z ∧
      ∀ r : ℝ, |r| < 1 / 2 →
        flatOffset g x ν (flatShift g x ν r z) = r ∧
          (∀ r' : ℝ, |r'| < 1 / 2 →
            flatShift g x ν r' (flatShift g x ν r z) = flatShift g x ν r' z) ∧
          ∀ R : Set ℝ, r ∈ R → -r ∈ R → flatShift g x ν r z ∈ flatSlab g x R := by
  simp only [flatSlab, mem_iUnion, mem_image] at hz
  obtain ⟨t, y, ⟨k, j, hj, hjy⟩, rfl⟩ := hz
  have hy : |discLevel x t k y - (j + 1)| < 1 / 2 := (show _ ≤ η from hjy).trans_lt hη
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · rw [hx.flatOffset_toSpace hν hj hy, abs_signedBy]
    exact hjy
  · rw [hx.flatOffset_toSpace hν hj hy, hx.flatShift_toSpace hν hj hy
      ((abs_signedBy _ _).trans_lt hy), signedBy_self, hx.discMove_self hj hy]
  have hr' := (abs_signedBy (ν (t, k.castLE (by norm_num), j)) r).trans_lt hr
  have hlev := hx.discLevel_shifted (ν := ν) hj hy hr
  have hy' : |discLevel x t k (discMove x t k
      (j + 1 + signedBy (ν (t, k.castLE (by norm_num), j)) r) y) - (j + 1)| < 1 / 2 := by
    rw [hlev]
    exact hr'
  rw [hx.flatShift_toSpace hν hj hy hr]
  refine ⟨?_, fun r' hr₂ => ?_, fun R h1 h2 => ?_⟩
  · rw [hx.flatOffset_toSpace hν hj hy', hlev, signedBy_self]
  · rw [hx.flatShift_toSpace hν hj hy' hr₂, hx.flatShift_toSpace hν hj hy hr₂,
      hx.discMove_discMove hj hy ((abs_signedBy _ r').trans_lt hr₂) hr']
  · refine mem_iUnion.2 ⟨t, _, ⟨k, j, hj, ?_⟩, rfl⟩
    rw [hlev, signedBy]
    split_ifs
    exacts [h1, h2]

/-- The level is continuous. -/
theorem continuous_discLevel (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 7) :
    Continuous fun y : stdSimplex ℝ (Fin 4) => discLevel x t k y := by
  simp only [discLevel_eq_sum]
  exact continuous_finsetSum _ fun b _ =>
    ((continuous_apply b).comp continuous_subtype_val).mul continuous_const

/-- Continuity on a compact image is tested before mapping. -/
theorem continuousOn_image_of_isCompact {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] {m : A → X} (hm : Continuous m) {K : Set A} (hK : IsCompact K)
    {f : X → Y} (hf : ContinuousOn (f ∘ m) K) : ContinuousOn f (m '' K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let q : K → m '' K := fun a => ⟨m a, mem_image_of_mem m a.2⟩
  have hqc : Continuous q := (hm.comp continuous_subtype_val).subtype_mk _
  have hq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc
    fun ⟨_, a, ha, h⟩ => ⟨⟨a, ha⟩, Subtype.ext h⟩
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  exact hf.domRestrict

/-- The motion and the offset are continuous on a closed slab. -/
theorem IsFlatCoordinates.continuousOn_flatShift [Finite τ] (hx : IsFlatCoordinates g x)
    (hν : IsSideChoice g x ν) (hη : η < 1 / 2) {r : ℝ} (hr : |r| < 1 / 2) :
    ContinuousOn (flatShift g x ν r) (flatSlab g x {r | |r| ≤ η}) ∧
      ContinuousOn (flatOffset g x ν) (flatSlab g x {r | |r| ≤ η}) := by
  have := g.t2Space_space
  let K : (Σ t : τ, Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)))) →
      Set (stdSimplex ℝ (Fin 4)) := fun i =>
    {y | |discLevel x i.1 i.2.1 y - ((i.2.2 : ℕ) + 1)| ≤ η}
  have hcover : flatSlab g x {r | |r| ≤ η} = ⋃ i, toSpace g i.1 '' K i := by
    ext z
    simp only [flatSlab, flatBand, mem_iUnion, mem_image]
    constructor
    · rintro ⟨t, y, ⟨k, j, hj, hy⟩, rfl⟩
      exact ⟨⟨t, k, j, hj⟩, y, hy, rfl⟩
    · rintro ⟨⟨t, k, j⟩, y, hy, rfl⟩
      exact ⟨t, y, ⟨k, j, j.isLt, hy⟩, rfl⟩
  have hm : ∀ t, Continuous (toSpace g t) := fun t =>
    continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)))
  have hKc : ∀ i, IsCompact (K i) := fun i =>
    (isClosed_le ((continuous_discLevel x _ _).sub continuous_const).abs continuous_const).isCompact
  have hcl : ∀ i, IsClosed (toSpace g i.1 '' K i) := fun i =>
    ((hKc i).image (hm _)).isClosed
  rw [hcover]
  refine ⟨(locallyFinite_of_finite _).continuousOn_iUnion hcl fun i =>
      continuousOn_image_of_isCompact (hm _) (hKc i) ?_,
    (locallyFinite_of_finite _).continuousOn_iUnion hcl fun i =>
      continuousOn_image_of_isCompact (hm _) (hKc i) ?_⟩
  all_goals obtain ⟨t, k, j⟩ := i
  · have hr' := (abs_signedBy (ν (t, k.castLE (by norm_num), (j : ℕ))) r).trans_lt hr
    refine ContinuousOn.congr ((hm t).comp_continuousOn (f := fun y => discMove x t k ((j : ℕ) + 1 +
      signedBy (ν (t, k.castLE (by norm_num), (j : ℕ))) r) y) ?_)
      fun y hy => hx.flatShift_toSpace hν j.isLt (hy.trans_lt hη) hr
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr ?_ fun y hy => hx.coe_discMove j.isLt (hy.trans_lt hη) hr'
    refine continuousOn_levelMove.comp (continuousOn_const.prodMk
      continuous_subtype_val.continuousOn) fun y hy => ?_
    obtain ⟨hu, hv⟩ := hx.sides_pos j.isLt (hy.trans_lt hη)
    exact ((hx.isLevelSplit t k).moveDet_pos (coord_nonneg y) hu hv).ne'
  · exact ContinuousOn.congr ((continuous_signedBy _).comp
      ((continuous_discLevel x t k).sub continuous_const)).continuousOn
      fun y hy => hx.flatOffset_toSpace hν j.isLt (hy.trans_lt hη)

/-- An open slab is open. -/
theorem IsFlatCoordinates.isOpen_flatSlab (hx : IsFlatCoordinates g x) (hη : η ≤ 1 / 2) :
    IsOpen (flatSlab g x {r | |r| < η}) := by
  rw [← (isQuotientMap_quot_mk (r := g.Glued)).isOpen_preimage, isOpen_sigma_iff]
  intro t
  show IsOpen (g.tetrahedronPart t (flatSlab g x {r | |r| < η}))
  rw [hx.tetrahedronPart_flatSlab (fun r hr => by simpa using hr) (fun r hr => hr.trans_le hη)]
  rw [show flatBand x t {r | |r| < η} = ⋃ (k : Fin 7) (j : ℕ)
      (_ : j < x (t, k.castLE (by norm_num))),
        {y : stdSimplex ℝ (Fin 4) | |discLevel x t k y - (j + 1)| < η} by
    ext y
    simp [flatBand]]
  exact isOpen_iUnion fun k => isOpen_iUnion fun j => isOpen_iUnion fun _ =>
    isOpen_lt ((continuous_discLevel x t k).sub continuous_const).abs continuous_const

/-- A number of absolute value below `η` for every real number. -/
noncomputable def collarHeight (η r : ℝ) : ℝ :=
  η * (orderIsoIooNegOneOne ℝ r : ℝ)

/-- It is below `η`. -/
theorem abs_collarHeight_lt (hη : 0 < η) (r : ℝ) : |collarHeight η r| < η := by
  rw [collarHeight, abs_mul, abs_of_pos hη]
  exact mul_lt_of_lt_one_right hη (abs_lt.2 (orderIsoIooNegOneOne ℝ r).2)

/-- The heights are a homeomorphism onto the interval. -/
theorem isEmbedding_collarHeight (hη : 0 < η) : IsEmbedding (collarHeight η) :=
  (Homeomorph.mulLeft₀ η hη.ne').isEmbedding.comp
    (IsEmbedding.subtypeVal.comp (orderIsoIooNegOneOne ℝ).toHomeomorph.isEmbedding)

/-- The collar of the flat surface. -/
noncomputable def flatCollar (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ)
    (ν : τ × Fin 10 × ℕ → ZMod 2) (η : ℝ) (q : flatSurface x g × ℝ) : g.space :=
  flatShift g x ν (collarHeight η q.2) q.1

/-- **The collar.**  It is an open embedding onto the open slab, carrying the surface to itself. -/
theorem IsFlatCoordinates.isOpenEmbedding_flatCollar [Finite τ] (hx : IsFlatCoordinates g x)
    (hν : IsSideChoice g x ν) (hη : 0 < η) (hη' : η < 1 / 2) :
    IsOpenEmbedding (flatCollar g x ν η) ∧
      range (flatCollar g x ν η) = flatSlab g x {r | |r| < η} ∧
        ∀ z, flatCollar g x ν η (z, 0) = z := by
  have := g.t2Space_space
  have := g.compactSpace_space
  set W := flatSlab g x {r | |r| ≤ η}
  have hSW : ∀ z ∈ flatSurface x g, z ∈ W ∧ flatShift g x ν 0 z = z := fun z hz => by
    rw [← hx.flatSlab_singleton] at hz
    have h0 : z ∈ flatSlab g x {r | |r| ≤ 0} := by
      simpa [flatSlab, flatBand] using hz
    have hsub : flatSlab g x {r | |r| ≤ 0} ⊆ W := iUnion_mono fun t => image_mono
      fun y ⟨k, j, hj, hy⟩ => ⟨k, j, hj, le_trans (show _ ≤ (0 : ℝ) from hy) hη.le⟩
    obtain ⟨h1, h2, -⟩ := hx.flatShift_spec hν (η := 0) (by norm_num) h0
    rw [abs_nonpos_iff.1 h1] at h2
    exact ⟨hsub h0, h2⟩
  have hproj : ∀ z ∈ W, flatShift g x ν 0 z ∈ flatSurface x g := fun z hz => by
    rw [← hx.flatSlab_singleton]
    exact ((hx.flatShift_spec hν hη' hz).2.2 0 (by norm_num)).2.2 _ rfl (by simp)
  let F : W → flatSurface x g × Icc (-η) η := fun z =>
    (⟨_, hproj z z.2⟩, ⟨flatOffset g x ν z, abs_le.1 (hx.flatShift_spec hν hη' z.2).1⟩)
  have hsmall : ∀ r : Icc (-η) η, |(r : ℝ)| < 1 / 2 := fun r => (abs_le.2 r.2).trans_lt hη'
  have hinW : ∀ (z : flatSurface x g) (r : Icc (-η) η), flatShift g x ν r z ∈ W := fun z r =>
    ((hx.flatShift_spec hν hη' (hSW z z.2).1).2.2 r (hsmall r)).2.2 _ (abs_le.2 r.2)
      (show |-(r : ℝ)| ≤ η by rw [abs_neg]; exact abs_le.2 r.2)
  let H : flatSurface x g × Icc (-η) η → W := fun q => ⟨_, hinW q.1 q.2⟩
  have hFH : ∀ q, F (H q) = q := fun q => by
    obtain ⟨h1, h2, -⟩ := (hx.flatShift_spec hν hη' (hSW q.1 q.1.2).1).2.2 q.2 (hsmall q.2)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext h1)
    exact (h2 0 (by norm_num)).trans (hSW q.1 q.1.2).2
  have hHF : ∀ z, H (F z) = z := fun z => by
    obtain ⟨h1, h2, h3⟩ := hx.flatShift_spec hν hη' z.2
    exact Subtype.ext (((h3 0 (by norm_num)).2.1 _ (h1.trans_lt hη')).trans h2)
  have hWc : IsClosed W := by
    rw [← (isQuotientMap_quot_mk (r := g.Glued)).isClosed_preimage, isClosed_sigma_iff]
    intro t
    show IsClosed (g.tetrahedronPart t (flatSlab g x {r | |r| ≤ η}))
    rw [hx.tetrahedronPart_flatSlab (R := {r | |r| ≤ η})
      (fun r hr => show |-r| ≤ η by rw [abs_neg]; exact hr)
      fun r hr => (show |r| ≤ η from hr).trans_lt hη']
    rw [show flatBand x t {r | |r| ≤ η} = ⋃ (k : Fin 7) (j : Fin (x (t, k.castLE (by norm_num)))),
        {y : stdSimplex ℝ (Fin 4) | |discLevel x t k y - ((j : ℕ) + 1)| ≤ η} by
      ext y
      simp [flatBand, Fin.exists_iff]]
    exact isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun j =>
      isClosed_le ((continuous_discLevel x t k).sub continuous_const).abs continuous_const
  have : CompactSpace W := isCompact_iff_compactSpace.1 hWc.isCompact
  have hFc : Continuous F := by
    obtain ⟨h1, h2⟩ := hx.continuousOn_flatShift hν hη' (r := 0) (by norm_num)
    exact ((continuousOn_iff_continuous_domRestrict.1 h1).subtype_mk _).prodMk
      ((continuousOn_iff_continuous_domRestrict.1 h2).subtype_mk _)
  let e : W ≃ₜ flatSurface x g × Icc (-η) η :=
    Continuous.homeoOfEquivCompactToT2
      (f := (⟨F, H, hHF, hFH⟩ : W ≃ flatSurface x g × Icc (-η) η)) hFc
  let j : flatSurface x g × ℝ → flatSurface x g × Icc (-η) η :=
    Prod.map id fun r => ⟨collarHeight η r, abs_le.1 (abs_collarHeight_lt hη r).le⟩
  have hj : IsEmbedding j :=
    IsEmbedding.id.prodMap (.of_comp ((isEmbedding_collarHeight hη).continuous.subtype_mk _)
      continuous_subtype_val (isEmbedding_collarHeight hη))
  have hrange : range (flatCollar g x ν η) = flatSlab g x {r | |r| < η} := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨⟨z, r⟩, rfl⟩
      have hr := abs_collarHeight_lt hη r
      exact ((hx.flatShift_spec hν hη' (hSW z z.2).1).2.2 _ (hr.trans hη')).2.2 _ hr
        (show |-collarHeight η r| < η by rwa [abs_neg])
    · have hzW : z ∈ W := iUnion_mono (fun t => image_mono fun y
        (hy : y ∈ flatBand x t {r | |r| < η}) =>
          let ⟨k, i, hi, hy⟩ := hy
          (⟨k, i, hi, le_of_lt (show _ < η from hy)⟩ : y ∈ flatBand x t {r | |r| ≤ η})) hz
      have hoff : |flatOffset g x ν z| < η := by
        simp only [flatSlab, mem_iUnion, mem_image] at hz
        obtain ⟨t, y, ⟨k, i, hi, hy⟩, rfl⟩ := hz
        rw [hx.flatOffset_toSpace hν hi ((show _ < η from hy).trans hη'), abs_signedBy]
        exact hy
      refine ⟨(⟨_, hproj z hzW⟩, (orderIsoIooNegOneOne ℝ).symm ⟨flatOffset g x ν z / η, ?_⟩), ?_⟩
      · rw [mem_Ioo, lt_div_iff₀ hη, div_lt_one hη, neg_one_mul]
        exact abs_lt.1 hoff
      · simp only [flatCollar, collarHeight, OrderIso.apply_symm_apply, mul_div_cancel₀ _ hη.ne']
        exact congrArg Subtype.val (hHF ⟨z, hzW⟩)
  have hemb : IsEmbedding (flatCollar g x ν η) :=
    IsEmbedding.subtypeVal.comp (e.symm.isEmbedding.comp hj)
  refine ⟨⟨hemb, by rw [hrange]; exact hx.isOpen_flatSlab hη'.le⟩, hrange, fun z => ?_⟩
  have h0 : (orderIsoIooNegOneOne ℝ 0 : ℝ) = 0 := by
    simp [orderIsoIooNegOneOne, codRestrict]
  rw [flatCollar, collarHeight, h0, mul_zero]
  exact (hSW z z.2).2

end NormalSurfaces
