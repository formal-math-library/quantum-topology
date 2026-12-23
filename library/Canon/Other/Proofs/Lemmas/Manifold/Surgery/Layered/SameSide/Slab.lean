import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SameSide.BandWalls
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Curves bounding discs below a middle surface have potentials

Below a time above all tubes the middle discs of the slabs are walls whose traces on the level
are the cores of the bands, with the same sides. So a curve bounding a disc below the middle
surface has a potential for the bands of the saddles.

## Main definitions

* `HeegaardFlow.MiddleSurface.SaddleBands.slabWalls`: the middle discs as walls.

## Main results

* `HeegaardFlow.MiddleSurface.SaddleBands.hasPotential_of_boundsSmoothDiscIn`.
-/

noncomputable section

open Set Filter Topology Function Real Metric
open scoped Manifold ContDiff

namespace Canon.HeegaardFlow.MiddleSurface.SaddleBands

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} {m : H.MiddleSurface}
  (B : m.SaddleBands) {n : ℕ} (e : Fin n ≃ H.zeros 1) {c : ℝ}

/-- The middle discs of the slabs as walls of the side below a time, the sides of positive height
chosen. -/
def slabWalls (hc : B.IsAboveTubes c) : WallSystem (Fin n) (m.sideBelow c) :=
  have hcl : ∀ (i : Fin n) {S : Set SlabDomain}, IsClosed S →
      IsClosed ((↑) ⁻¹' (B.slab (e i) c '' S) : Set (m.sideBelow c)) := fun i {S} hS =>
    have : CompactSpace SlabDomain := by
      have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      have := isCompact_iff_compactSpace.1 (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      infer_instance
    (hS.isCompact.image (B.continuous_slab (e i))).isClosed.preimage continuous_subtype_val
  have hslab : ∀ (i : Fin n), IsOpen ((↑) ⁻¹' B.openSlab (e i) c : Set (m.sideBelow c)) :=
    fun i => by
      obtain ⟨W, hW, hWeq⟩ := B.exists_isOpen_openSlab hc (e i)
      convert hW.preimage (continuous_subtype_val (p := (· ∈ m.sideBelow c))) using 1
      ext p
      simp [hWeq]
  { wall := fun i => (↑) ⁻¹' (B.slab (e i) c '' {w | (w.2 : ℝ) = 0})
    pos := fun i => (↑) ⁻¹' (B.slab (e i) c '' {w | 0 < (w.2 : ℝ) ∧ |(w.2 : ℝ)| < 1})
    nbhd := fun i => (↑) ⁻¹' B.openSlab (e i) c
    isClosed_wall := fun i => hcl i (isClosed_eq (by fun_prop) continuous_const)
    disjoint_wall := fun i j hij => disjoint_left.2 fun p ⟨w, _, hp⟩ ⟨w', _, hp'⟩ =>
      hij (e.injective (B.slab_injective (e i) hc (hp.trans hp'.symm)).1)
    isOpen_pos := fun i => by
      convert (hslab i).sdiff (hcl i (S := {w | (w.2 : ℝ) ≤ 0})
        (isClosed_le (by fun_prop) continuous_const)) using 1
      ext p
      constructor
      · rintro ⟨w, ⟨h0, h1⟩, hp⟩
        refine ⟨⟨w, h1, hp⟩, ?_⟩
        rintro ⟨w', h0', hp'⟩
        obtain ⟨-, rfl⟩ := B.slab_injective (e i) hc (hp.trans hp'.symm)
        exact h0.not_ge h0'
      · rintro ⟨⟨w, h1, hp⟩, hn⟩
        exact ⟨w, ⟨not_le.1 fun h => hn ⟨w, h, hp⟩, h1⟩, hp⟩
    disjoint_pos := fun i => disjoint_left.2 fun p ⟨w, h0, hp⟩ ⟨w', ⟨h0', _⟩, hp'⟩ => by
      obtain ⟨-, rfl⟩ := B.slab_injective (e i) hc (hp.trans hp'.symm)
      exact h0'.ne' h0
    isOpen_nbhd := hslab
    wall_subset := fun i p ⟨w, h0, hp⟩ => ⟨w, by simp [show (w.2 : ℝ) = 0 from h0], hp⟩
    isOpen_neg := fun i => by
      convert (hslab i).sdiff (hcl i (S := {w | 0 ≤ (w.2 : ℝ)})
        (isClosed_le continuous_const (by fun_prop))) using 1
      ext p
      constructor
      · rintro ⟨hp, hn⟩
        refine ⟨hp, ?_⟩
        rintro ⟨w, h0, hw⟩
        obtain ⟨w', h1', hw'⟩ := hp
        obtain ⟨-, rfl⟩ := B.slab_injective (e i) hc (hw.trans hw'.symm)
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ w.2 from h0) with h | h
        · exact hn (.inl ⟨w, h.symm, hw⟩)
        · exact hn (.inr ⟨w, ⟨h, h1'⟩, hw⟩)
      · rintro ⟨hp, hn⟩
        refine ⟨hp, ?_⟩
        rintro (⟨w, h0, hw⟩ | ⟨w, ⟨h0, -⟩, hw⟩)
        · exact hn ⟨w, (show (w.2 : ℝ) = 0 from h0).ge, hw⟩
        · exact hn ⟨w, h0.le, hw⟩ }

/-- A point of a slab which lies on the level is the foot of a point of the tube. -/
theorem norm_eq_one_of_slab_eq_collar (hc : B.IsAboveTubes c) {q : H.zeros 1} {w : SlabDomain}
    {p : m.surface.carrier} (h : B.slab q c w = m.collar (p, c)) :
    ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧
      p = m.foot (B.chartPoint q (B.slabLevel w) (B.rimVector q w.1)) := by
  have hw : (w.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 =>
    (m.mem_range_iff.1 (h ▸ mem_range_self _)).1 (B.slab_mem_lowGraph q c h0)
  rw [B.slab_eq_collar q c hw] at h
  have := m.connectedSpace
  obtain ⟨hf, ht⟩ := Prod.ext_iff.1 (m.injective h)
  refine ⟨?_, hf.symm⟩
  simp only at ht
  have hT : 0 < c - B.tubeTime q (B.slabLevel w) (B.rimVector q w.1) :=
    sub_pos.2 (hc q _ _ (B.abs_slabLevel_le_thickness w) (B.norm_rimVector q hw))
  have hw1 : ¬‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2 := fun hle => by
    linarith [B.slabTime_nonpos_of_le q (c := c) hle]
  rw [slabTime, if_neg hw1] at ht
  have h2 := mul_right_cancel₀ hT.ne' (show (2 * ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ - 1) *
    (c - B.tubeTime q (B.slabLevel w) (B.rimVector q w.1)) =
      1 * (c - B.tubeTime q (B.slabLevel w) (B.rimVector q w.1)) by linarith)
  linarith

/-- Near the core a point of a band is the boundary point of the slab of the same sign. -/
theorem exists_slab_eq_band (q : H.zeros 1) (t : ℝ) {u : ℝ}
    (hu : |Real.arctan u| < 1 / 2) :
    ∃ w : SlabDomain, B.slab q c w = m.collar (B.band q (t, u), c) ∧
      |(w.2 : ℝ)| < 1 ∧ (0 < (w.2 : ℝ) ↔ 0 < u) ∧ ((w.2 : ℝ) = 0 ↔ u = 0) := by
  set z : EuclideanSpace ℝ (Fin 2) := !₂[cos (2 * π * t), sin (2 * π * t)] with hz
  have hz1 : ‖z‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [z, sq_abs]
  set s : ℝ := 4 / 3 * Real.arctan u with hs
  have hsI : s ∈ Icc (-1 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    constructor <;> linarith
  set w : SlabDomain := (⟨z, by simp [hz1]⟩, ⟨s, hsI⟩)
  have hz0 : (w.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => by
    simp [show z = 0 from h] at hz1
  have hlev : B.slabLevel w = B.thickness * Real.arctan u := by
    rw [slabLevel, if_neg (by show ¬‖z‖ ≤ 1 / 2; rw [hz1]; norm_num)]
    show s * B.slabHeight * (1 / 2 + ‖z‖) = _
    rw [hz1, hs, slabHeight]
    ring
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [B.slab_eq_collar q c hz0, slabTime,
      if_neg (by show ¬‖z‖ ≤ 1 / 2; rw [hz1]; norm_num), hlev]
    congr 2
    · refine congrArg (fun y => m.foot ((B.chart q).symm y)) ?_
      ext l
      fin_cases l <;> simp [axialPoint, saddleTube, rimVector, w, hz1, z]
    · show _ + (2 * ‖z‖ - 1) * _ = c
      rw [hz1]
      ring
  · show |s| < 1
    rw [hs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    linarith
  · show 0 < s ↔ 0 < u
    rw [hs]
    exact ⟨fun h => Real.arctan_pos.1 (by linarith), fun h => by linarith [Real.arctan_pos.2 h]⟩
  · show s = 0 ↔ u = 0
    simp [hs]

/-- A curve bounding a disc below the middle surface has a potential for the bands of the
saddles. -/
theorem hasPotential_of_boundsSmoothDiscIn
    {hd : Pairwise fun i j => Disjoint (((B.isAnnularBand (e i)).parallel 0)).range
      (((B.isAnnularBand (e j)).parallel 0)).range}
    {δ : SimpleClosedCurve (𝓡 2) m.surface.carrier}
    (h : BoundsSmoothDiscIn m.lowSide ((fun p => m.collar (p, 0)) '' δ.range)) :
    (bandWalls (fun i => B.isAnnularBand (e i)) hd).HasPotential FreeGroup.of
      (Subtype.val : δ.range → m.surface.carrier) := by
  obtain ⟨c, hc⟩ := B.exists_isAboveTubes
  have := m.connectedSpace
  set w := bandWalls (fun i => B.isAnnularBand (e i)) hd
  let j : m.surface.carrier → m.sideBelow c :=
    fun p => ⟨m.collar (p, c), m.collar_mem_sideBelow_iff.2 le_rfl⟩
  have hwall : ∀ i p, p ∈ w.wall i ↔ j p ∈ (B.slabWalls e hc).wall i := by
    intro i p
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨v, hv, -, -, h0⟩ := B.exists_slab_eq_band (c := c) (e i) t (u := 0) (by norm_num)
      exact ⟨v, h0.2 rfl, hv⟩
    · rintro ⟨v, hv0, hv⟩
      obtain ⟨hv1, hp⟩ := B.norm_eq_one_of_slab_eq_collar hc (p := p) hv
      obtain ⟨x, hx⟩ := exists_saddleTube_eq_axialPoint (B.radius_pos (e i))
        (σ := (0 : ℝ)) (by simp [B.thickness_pos.le]) B.thickness_pos
        (B.norm_rimVector (e i) (z := (v.1 : EuclideanSpace ℝ (Fin 2)))
          (fun h0 => by simp [h0] at hv1))
      refine ⟨x, ?_⟩
      rw [show B.slabLevel v = 0 by simp [slabLevel, show (v.2 : ℝ) = 0 from hv0], chartPoint,
        ← hx, zero_div, Real.tan_zero] at hp
      exact hp.symm
  have hpos : ∀ i, ∀ p ∈ w.wall i, ∀ᶠ p' in 𝓝 p,
      (p' ∈ w.pos i ↔ j p' ∈ (B.slabWalls e hc).pos i) := by
    rintro i _ ⟨t, rfl⟩
    filter_upwards [((B.isAnnularBand (e i)).isLocalDiffeomorph.isOpenMap
      (univ ×ˢ {u : ℝ | |Real.arctan u| < 1 / 2})
      (isOpen_univ.prod (isOpen_lt (by fun_prop) continuous_const))).mem_nhds
        ⟨(t, 0), ⟨trivial, by simp⟩, rfl⟩] with p' hp'
    obtain ⟨⟨t', u⟩, ⟨-, hu⟩, rfl⟩ := hp'
    obtain ⟨v, hv, hv1, hv0, -⟩ := B.exists_slab_eq_band (c := c) (e i) t' hu
    refine ((B.isAnnularBand (e i)).apply_mem_image_prod_iff (S := Ioi 0) (q := (t', u))).trans ?_
    constructor
    · exact fun h0 => ⟨v, ⟨hv0.2 h0, hv1⟩, hv⟩
    · rintro ⟨v', ⟨h0, -⟩, hv'⟩
      obtain ⟨-, rfl⟩ := B.slab_injective (e i) hc (hv.trans hv'.symm)
      exact hv0.1 h0
  -- the disc moved up to the level
  obtain ⟨d, hdc, -, hinj, hrim, hin⟩ := h
  have hflow : ∀ z : closedBall (0 : ℂ) 1, H.flow c (d z) ∈ m.sideBelow c := fun z => by
    rw [m.sideBelow_eq, mem_preimage, H.isFlow.neg_apply]
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 z.2) with hz | hz
    · obtain ⟨p, -, hp⟩ := hrim.subset ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
      refine frontier_subset_closure ?_
      rw [m.closure_lowSide.1]
      exact ⟨(p, 0), ⟨trivial, rfl⟩, hp⟩
    · exact subset_closure (hin ⟨z, mem_ball_zero_iff.2 hz, rfl⟩)
  let g : closedBall (0 : ℂ) 1 → m.sideBelow c := fun z => ⟨H.flow c (d z), hflow z⟩
  have hg : Continuous g :=
    (H.isFlow.continuous.comp (continuous_const.prodMk
      (hdc.continuous.comp continuous_subtype_val))).subtype_mk _
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).locallyPathConnectedSpace
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain hpot := (B.slabWalls e hc).hasPotential_of_simplyConnected FreeGroup.of hg
  have hk : ∀ p : δ.range, ∃ z : closedBall (0 : ℂ) 1, d z = m.collar (↑p, 0) := fun p => by
    obtain ⟨z, hz, hz'⟩ := hrim.symm.subset ⟨p, p.2, rfl⟩
    exact ⟨⟨z, sphere_subset_closedBall hz⟩, hz'⟩
  choose k hk using hk
  have hkc : Continuous k := by
    have hE : Topology.IsClosedEmbedding fun z : closedBall (0 : ℂ) 1 => d z :=
      (hdc.continuous.comp continuous_subtype_val).isClosedEmbedding
        fun a b hab => Subtype.ext (hinj a.2 b.2 hab)
    rw [hE.isInducing.continuous_iff]
    refine (m.isLocalDiffeomorph.contMDiff.continuous.comp
      ((continuous_subtype_val (p := (· ∈ δ.range))).prodMk
        (continuous_const (y := (0 : ℝ))))).congr fun p => ?_
    exact (hk p).symm
  obtain ⟨s, hs⟩ := hpot.comp hkc
  have hgk : g ∘ k = j ∘ Subtype.val := funext fun p => Subtype.ext (by
    show H.flow c (d (k p)) = m.collar (↑p, c)
    rw [hk, m.flow_collar, add_zero])
  exact ⟨s, (hgk ▸ hs).of_comp hwall hpos continuous_subtype_val⟩

end Canon.HeegaardFlow.MiddleSurface.SaddleBands

end
