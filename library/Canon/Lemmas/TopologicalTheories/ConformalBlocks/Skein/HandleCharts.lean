/-
Coordinates on the interior of the space of a handle.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleTop
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# Coordinates on the interior of the space of a handle

Below the top the space of a handle is read by the product of the line with the surface, about
the arc by the product of the line with the plane.  The coordinates about the arc and the collar
of the top are read in them by orientation-preserving, respectively orientation-reversing, local
diffeomorphisms.

## Main definitions

* `FarTopology.ConformalBlocks.SeamDiscs.arcSide`: the coordinates about the arc off its middle.
* `FarTopology.ConformalBlocks.SeamDiscs.topPoint`: the collar of the top below the boundary.

## Main results

* `arcSide_regular`, `topPoint_regular`, `exists_seamPoint`.
-/

open BordismB BordismB.MarkedSurface Function Set Filter Topology Metric
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks.SeamDiscs

open HandleSlit

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} (K : SeamDiscs G)

/-- The product of the line and the plane, as a vector space. -/
def splitSpace : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
  Diffeomorph.mk (Equiv.refl _) (contMDiff_fst.prodMk_space contMDiff_snd)
    (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff)

/-- A function of the line with derivative not zero is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_line {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {d t : ℝ}
    (hd : HasDerivAt g d t) (h : d ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g t := by
  refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Eventually.of_forall fun x => hg.contDiffAt) hd.hasFDerivAt ⟨fun a b e => ?_, fun b => ?_⟩
  · simpa [h] using e
  · exact ⟨b / d, by simp [h]⟩

/-- The first disc keeps the orientation everywhere. -/
theorem preservesAt_P (z : ℂ) : planeOrientation.PreservesAt S.surface.orientation K.P z :=
  K.isGlueingDiscs.1.2.2.2.1.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun w _ => K.regular_P w) (mem_univ _) (mem_univ z)

/-- The second disc keeps the orientation everywhere. -/
theorem preservesAt_Q (z : ℂ) : planeOrientation.PreservesAt S.surface.orientation K.Q z :=
  K.isGlueingDiscs.2.1.2.2.2.1.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun w _ => K.regular_Q w) (mem_univ _) (mem_univ z)

/-- Off the seam the collapse is a local diffeomorphism. -/
theorem regular_collapse (G : S.Glueing p q c S') {y : S'.surface.carrier}
    (hy : y ∉ range G.seam) : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ G.collapse y := by
  obtain ⟨A, hA, -⟩ := G.preservesAt_collapse y hy
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [(isClosed_seam G).isOpen_compl.mem_nhds hy] with z hz
    exact G.contMDiffOn_collapse.contMDiffAt ((isClosed_seam G).isOpen_compl.mem_nhds hz)
  · rw [show ⇑(mfderiv (𝓡 2) (𝓡 2) G.collapse y) = A from funext fun v => (hA v).symm]
    exact A.bijective

/-- The coordinates about the arc, as points of the cylinder. -/
def arcSide (v : ℝ × ℂ) : ℝ × S.surface.carrier :=
  arcMap (fun t x => (t, x)) K.P K.Q v

/-- The point of the cylinder lies over the coordinates. -/
theorem arc_eq_place_arcSide (v : ℝ × ℂ) : K.arc v = uncurry K.place (K.arcSide v) := by
  unfold arc arcSide arcMap
  split_ifs <;> rfl

/-- The height of a point of the coordinates. -/
theorem fst_arcSide (v : ℝ × ℂ) : (K.arcSide v).1 = 1 - |v.1 - 1| := by
  unfold arcSide arcMap
  split_ifs with h
  · rw [abs_of_nonpos (by linarith)]
    simp
  · rw [abs_of_pos (by linarith)]
    show 2 - v.1 = _
    ring

/-- Off the middle of the arc the coordinates keep the orientation. -/
theorem arcSide_regular {v : ℝ × ℂ} (hv : v.1 ≠ 1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ K.arcSide v ∧
      (Manifold.lineOrientation.prod planeOrientation).PreservesAt
        (Manifold.lineOrientation.prod S.surface.orientation) K.arcSide v := by
  rcases lt_or_gt_of_ne hv with h | h
  · have he : K.arcSide =ᶠ[𝓝 v] Prod.map id K.P := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with u hu
      exact if_pos (le_of_lt (show u.1 < 1 from hu))
    have hd := ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph v.1).prodMap (K.regular_P v.2)
    refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hd he.symm,
      Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ he.symm⟩
    exact (Manifold.Orientation.preservesAt_id _ v.1).prodMap (K.preservesAt_P v.2)
      mdifferentiableAt_id ((K.regular_P v.2).mdifferentiableAt (by simp))
  · have he : K.arcSide =ᶠ[𝓝 v] Prod.map (fun t : ℝ => 2 - t) (K.Q ∘ conj) := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with u hu
      exact if_neg (not_le.2 (show 1 < u.1 from hu))
    have hg : HasDerivAt (fun t : ℝ => 2 - t) (-1) v.1 := (hasDerivAt_id _).const_sub _
    have hn := isLocalDiffeomorphAt_line (contDiff_const.sub contDiff_id) hg (by norm_num)
    have hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (conj : ℂ → ℂ) v.2 :=
      Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph v.2
    have hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (K.Q ∘ conj) v.2 :=
      IsLocalDiffeomorphAt.comp (𝓡 2) S.surface.carrier hc (K.regular_Q _)
    refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hn.prodMap hf) he.symm,
      Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ he.symm⟩
    have h₁ : Manifold.lineOrientation.PreservesAt (-Manifold.lineOrientation)
        (fun t : ℝ => 2 - t) v.1 :=
      Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hg (by norm_num) _
    have h₂ : planeOrientation.PreservesAt (-S.surface.orientation) (K.Q ∘ conj) v.2 :=
      (K.preservesAt_Q _).neg.comp (SeamDiscsExist.preservesAt_neg_conj v.2)
        ((K.regular_Q _).mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
    have := h₁.prodMap h₂ (hn.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rwa [Manifold.Orientation.neg_prod, Manifold.Orientation.prod_neg,
      Manifold.Orientation.neg_neg] at this

/-- The flat collar, between products. -/
theorem regular_flatTop {v : ℝ × ℂ} (hv : 0 < v.1) (hv' : v.1 < 1 / 2) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ flatTop v := by
  have h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (flatTop ∘ splitSpace) v :=
    IsLocalDiffeomorphAt.comp _ _ (splitSpace.isLocalDiffeomorph v)
      (isLocalDiffeomorphAt_flatTop (v := v) hv hv')
  exact IsLocalDiffeomorphAt.comp _ _ h (splitSpace.symm.isLocalDiffeomorph _)

include K in
/-- **Below the boundary the flat collar reverses the orientation.** -/
theorem preservesAt_flatTop {v : ℝ × ℂ} (hv : 0 < v.1) (hv' : v.1 < 1 / 2) :
    (Manifold.lineOrientation.prod planeOrientation).PreservesAt
      (-(Manifold.lineOrientation.prod planeOrientation)) flatTop v := by
  have hre : 0 < (3 : ℂ).re := by norm_num
  have hs : K.coord 3 ∉ range G.seam := fun h => hre.ne' (K.coord_mem_seam_iff.1 h)
  have h₁ : planeOrientation.PreservesAt planeOrientation seamTurn 3 := by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := K.P) (K.preservesAt_P _) ?_
      ((K.regular_P _).mdifferentiableAt (by simp))
      (contDiff_seamTurn.contMDiff.mdifferentiableAt (by simp))
    refine ((G.preservesAt_collapse _ hs).comp (K.preserves_coord 3)
      ((regular_collapse G hs).mdifferentiableAt (by simp))
      ((K.regular_coord 3).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre] with ζ hζ
    exact K.collapse_pos ζ hζ
  have hg : HasDerivAt (fun t : ℝ => 1 - t) (-1) (1 / 16) := (hasDerivAt_id _).const_sub _
  have h₀ : (Manifold.lineOrientation.prod planeOrientation).PreservesAt
      (-(Manifold.lineOrientation.prod planeOrientation)) flatTop (1 / 16, 3) := by
    rw [← Manifold.Orientation.neg_prod]
    refine ((Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hg (by norm_num)
      _).prodMap (p := ((1 / 16 : ℝ), (3 : ℂ))) h₁ hg.differentiableAt.mdifferentiableAt
      (contDiff_seamTurn.contMDiff.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    have hU : IsOpen {u : ℝ × ℂ | 0 < u.1 ∧ u.1 < 1 ∧ 2 < u.2.re} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)))
    filter_upwards [hU.mem_nhds (show ((1 / 16 : ℝ), (3 : ℂ)) ∈ {u : ℝ × ℂ | 0 < u.1 ∧ u.1 < 1 ∧
      2 < u.2.re} from ⟨by norm_num, by norm_num, by norm_num⟩)] with u hu
    obtain ⟨u0, u1, u2⟩ := hu
    have habs : |u.2.re| = u.2.re := abs_of_pos (by linarith)
    rw [Prod.map, flatTop, slitPoint, seamTurn,
      width_of_two_le u0.le (by linarith) (by linarith), side_of_le u0.le (by linarith), habs,
      add_sub_cancel]
  exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (U := Ioo (0 : ℝ) (1 / 2) ×ˢ univ)
    (by simp) (isPreconnected_Ioo.prod isPreconnected_univ)
    (fun u hu => regular_flatTop hu.1.1 hu.1.2) ⟨by norm_num, trivial⟩ ⟨⟨hv, hv'⟩, trivial⟩

open Classical in
/-- The collar of the top below the boundary, as a point of the cylinder. -/
def topPoint (a : ℝ × S'.surface.carrier) : ℝ × S.surface.carrier :=
  if h : ∃ ζ, K.coord ζ = a.2 then K.arcSide (flatTop (a.1, h.choose))
  else (1 - a.1, G.collapse a.2)

/-- In coordinates about the seam. -/
theorem topPoint_coord (η : ℝ) (ζ : ℂ) :
    K.topPoint (η, K.coord ζ) = K.arcSide (flatTop (η, ζ)) := by
  have h : ∃ ζ', K.coord ζ' = K.coord ζ := ⟨ζ, rfl⟩
  rw [topPoint, dif_pos h]
  obtain ⟨hr, he⟩ := K.eq_of_coord_eq h.choose_spec
  simp only [flatTop, slitPoint, hr, he]

/-- Below the boundary the collar lies over the point of the cylinder. -/
theorem top_eq_place {η : ℝ} (hη : 0 < η) (y : S'.surface.carrier) :
    K.top η y = uncurry K.place (K.topPoint (η, y)) := by
  by_cases hc : ∃ ζ, K.coord ζ = y
  · obtain ⟨ζ, rfl⟩ := hc
    rw [K.top_coord, K.slitValue_eq_arc hη, K.arc_eq_place_arcSide, K.topPoint_coord]
  · rw [K.top_of_notMem η hc, topPoint, dif_neg hc]
    rfl

/-- The height of the point of the collar. -/
theorem fst_topPoint_mem {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) {y : S'.surface.carrier}
    (hy : y ∉ range G.seam) : (K.topPoint (η, y)).1 ∈ Ioo (0 : ℝ) 1 := by
  by_cases hc : ∃ ζ, K.coord ζ = y
  · obtain ⟨ζ, rfl⟩ := hc
    have hs : side η ζ.re ≠ 0 := fun h => hy (K.coord_mem_seam ζ ((side_eq_zero hη).1 h))
    have h1 := abs_side_le hη.le ζ.re
    have h2 := abs_pos.2 hs
    rw [K.topPoint_coord, K.fst_arcSide]
    show 1 - |1 - side η ζ.re - 1| ∈ _
    rw [show 1 - side η ζ.re - 1 = -side η ζ.re by ring, abs_neg]
    exact ⟨by linarith, by linarith⟩
  · rw [topPoint, dif_neg hc]
    exact ⟨by show 0 < 1 - η; linarith, by show 1 - η < 1; linarith⟩

/-- The height of the point of the collar, on the seam as well. -/
theorem fst_topPoint_mem_Icc {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) (y : S'.surface.carrier) :
    (K.topPoint (η, y)).1 ∈ Icc (0 : ℝ) 1 := by
  by_cases hy : y ∈ range G.seam
  · obtain ⟨u, rfl⟩ := hy
    obtain ⟨θ, hθ⟩ := K.exists_coord_eq u
    rw [← hθ, K.topPoint_coord, K.fst_arcSide]
    show 1 - |1 - side η (θ * Complex.I : ℂ).re - 1| ∈ _
    rw [(side_eq_zero hη).2 (by simp)]
    norm_num
  · exact Ioo_subset_Icc_self (K.fst_topPoint_mem hη hη' hy)

/-- **Off the seam the collar reverses the orientation.** -/
theorem topPoint_regular {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 8) {y : S'.surface.carrier}
    (hy : y ∉ range G.seam) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ K.topPoint (η, y) ∧
      (Manifold.lineOrientation.prod S'.surface.orientation).PreservesAt
        (-(Manifold.lineOrientation.prod S.surface.orientation)) K.topPoint (η, y) := by
  by_cases hc : y ∈ range K.coord
  · obtain ⟨ζ, rfl⟩ := hc
    have hs : (flatTop (η, ζ)).1 ≠ 1 := fun h => hy (K.coord_mem_seam ζ ((side_eq_zero hη).1
      (show side η ζ.re = 0 by change 1 - side η ζ.re = 1 at h; linarith)))
    have hj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (Prod.map id K.coord) (η, ζ) :=
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph η).prodMap (K.regular_coord ζ)
    have he : K.topPoint ∘ Prod.map id K.coord = K.arcSide ∘ flatTop :=
      funext fun v => K.topPoint_coord v.1 v.2
    have hf := regular_flatTop (v := (η, ζ)) hη (by show η < 1 / 2; linarith)
    have hcomp : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (K.topPoint ∘ Prod.map id K.coord) (η, ζ) :=
      he ▸ IsLocalDiffeomorphAt.comp _ _ hf (K.arcSide_regular hs).1
    have hd := Manifold.isLocalDiffeomorphAt_of_comp_right hj hcomp
    refine ⟨hd, Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id K.coord)
      (w := (η, ζ)) ((Manifold.Orientation.preservesAt_id _ η).prodMap (K.preserves_coord ζ)
        mdifferentiableAt_id ((K.regular_coord ζ).mdifferentiableAt (by simp))) ?_
      (hd.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))⟩
    rw [he]
    exact (K.arcSide_regular hs).2.neg.comp
      (K.preservesAt_flatTop hη (by show η < 1 / 2; linarith))
      ((K.arcSide_regular hs).1.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  · obtain ⟨hs, hP, hQ⟩ := K.collapse_notMem_of_notMem hc
    have hg : HasDerivAt (fun t : ℝ => 1 - t) (-1) η := (hasDerivAt_id _).const_sub _
    have hn := isLocalDiffeomorphAt_line (contDiff_const.sub contDiff_id) hg (by norm_num)
    have hcol := regular_collapse G hs
    have hcl : IsClosed (K.P '' closedBall 0 2 ∪ K.Q '' closedBall 0 2) :=
      ((isCompact_closedBall _ _).image K.continuous_P).isClosed.union
        ((isCompact_closedBall _ _).image K.continuous_Q).isClosed
    have hev : ∀ᶠ y' in 𝓝 y, y' ∉ range G.seam ∧
        G.collapse y' ∉ K.P '' closedBall 0 2 ∪ K.Q '' closedBall 0 2 :=
      (((isClosed_seam G).isOpen_compl).eventually_mem hs).and
        ((continuousAt_collapse G hs).eventually (hcl.isOpen_compl.eventually_mem
          fun h => h.elim (fun ⟨z, _, hz⟩ => hP ⟨z, hz⟩) fun ⟨z, _, hz⟩ => hQ ⟨z, hz⟩))
    have he : Prod.map (fun t : ℝ => 1 - t) G.collapse =ᶠ[𝓝 (η, y)] K.topPoint := by
      filter_upwards [((continuous_snd.continuousAt (x := (η, y))).eventually hev),
        (isOpen_Ioo.preimage continuous_fst).mem_nhds
          (show ((η, y) : ℝ × S'.surface.carrier) ∈ Prod.fst ⁻¹' Ioo 0 (1 / 8) from ⟨hη, hη'⟩)]
        with a ha ha'
      obtain ⟨h0, h1⟩ : 0 < a.1 ∧ a.1 < 1 / 8 := ha'
      have h := K.top_eq_place h0 a.2
      rw [K.top_of_far h0.le h1.le ha.1 fun h => ha.2
        (h.imp (fun h => image_mono ball_subset_closedBall h)
          fun h => image_mono ball_subset_closedBall h)] at h
      obtain ⟨e, e'⟩ := K.eq_of_place_eq ⟨by linarith, by linarith⟩
        (K.fst_topPoint_mem_Icc h0 (by linarith) a.2) (by linarith) h
      exact Prod.ext e e'
    refine ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hn.prodMap hcol) he,
      Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ he⟩
    rw [← Manifold.Orientation.neg_prod]
    exact (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hg (by norm_num)
      _).prodMap (p := (η, y)) (G.preservesAt_collapse y hs) (hn.mdifferentiableAt (by simp))
      (hcol.mdifferentiableAt (by simp))

/-- **At the seam the collar is read about the arc, reversing the orientation.** -/
theorem exists_seamPoint {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 8) {y : S'.surface.carrier}
    (hy : y ∈ range G.seam) :
    ∃ g : ℝ × S'.surface.carrier → ℝ × ℂ,
      (g (η, y)).1 = 1 ∧ ‖(g (η, y)).2‖ < 1 ∧
      (∀ᶠ a in 𝓝 (η, y), uncurry K.top a = K.arc (g a)) ∧
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ g (η, y) ∧
      (Manifold.lineOrientation.prod S'.surface.orientation).PreservesAt
        (-(Manifold.lineOrientation.prod planeOrientation)) g (η, y) := by
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨θ, hθ⟩ := K.exists_coord_eq u
  rw [← hθ]
  have h0 : (θ * Complex.I : ℂ).re = 0 := by simp
  generalize (θ * Complex.I : ℂ) = ζ at h0
  have hl := K.regular_coord ζ
  have hinv : hl.localInverse (K.coord ζ) = ζ :=
    hl.localInverse_left_inv hl.localInverse_mem_target
  have hf := regular_flatTop (v := (η, ζ)) hη (by show η < 1 / 2; linarith)
  have hp : planeOrientation.PreservesAt S'.surface.orientation K.coord ζ := K.preserves_coord ζ
  have hip : S'.surface.orientation.PreservesAt planeOrientation hl.localInverse (K.coord ζ) := by
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := K.coord) (w := ζ) hp
      ((Manifold.Orientation.preservesAt_id _ ζ).congr_of_eventuallyEq ?_)
      (hl.localInverse_isLocalDiffeomorphAt.mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp))
    filter_upwards [hl.localInverse_eventuallyEq_left] with z hz
    exact hz.symm
  have hj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map id hl.localInverse) (η, K.coord ζ) :=
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph η).prodMap
      hl.localInverse_isLocalDiffeomorphAt
  refine ⟨flatTop ∘ Prod.map id hl.localInverse, ?_, ?_, ?_,
    IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) _ hj (by
      rw [show Prod.map id hl.localInverse (η, K.coord ζ) = (η, ζ) from Prod.ext rfl hinv]
      exact hf), ?_⟩
  · show 1 - side η (hl.localInverse (K.coord ζ)).re = 1
    rw [hinv, (side_eq_zero hη).2 h0, sub_zero]
  · show ‖slitPoint η (hl.localInverse (K.coord ζ))‖ < 1
    rw [hinv, norm_slitPoint hη.le (by linarith), h0]
    have h := width_lt_of_lt hη (show η ≤ 1 / 2 by linarith) (ρ := 0) (by rwa [abs_zero])
    rw [(side_eq_zero hη).2 rfl, abs_zero] at h
    linarith
  · filter_upwards [(continuous_snd.continuousAt (x := (η, K.coord ζ))).eventually
      hl.localInverse_eventuallyEq_right,
      (isOpen_lt continuous_const continuous_fst).mem_nhds
        (show ((η, K.coord ζ) : ℝ × S'.surface.carrier) ∈ {a : ℝ × S'.surface.carrier | 0 < a.1}
          from hη)] with a ha ha'
    show K.top a.1 a.2 = K.arc (flatTop (a.1, hl.localInverse a.2))
    rw [← K.slitValue_eq_arc ha', ← K.top_coord, show K.coord (hl.localInverse a.2) = a.2 from ha]
  · refine Manifold.Orientation.PreservesAt.comp (g := flatTop)
      (f := Prod.map id hl.localInverse) ?_
      ((Manifold.Orientation.preservesAt_id _ η).prodMap (p := (η, K.coord ζ)) hip
        mdifferentiableAt_id (hl.localInverse_isLocalDiffeomorphAt.mdifferentiableAt (by simp)))
      ?_ (hj.mdifferentiableAt (by simp))
    · rw [show Prod.map id hl.localInverse (η, K.coord ζ) = (η, ζ) from Prod.ext rfl hinv]
      exact K.preservesAt_flatTop hη (by show η < 1 / 2; linarith)
    · rw [show Prod.map id hl.localInverse (η, K.coord ζ) = (η, ζ) from Prod.ext rfl hinv]
      exact hf.mdifferentiableAt (by simp)

end FarTopology.ConformalBlocks.SeamDiscs

end
