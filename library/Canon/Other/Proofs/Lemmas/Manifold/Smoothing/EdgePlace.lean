import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.CollarDomain
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgeCollar
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.GridPieces
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.GridWalls
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The edges of the grid

The strip between the walls of two neighbouring cells of the grid is placed on the model strip by
a translation and, for the second direction, the exchange of the last two coordinates. There the
level of the round walls is the level of the model, and different edges have disjoint bands.

## Main definitions

* `Canon.Smoothing.edgePlace`: the placement of the model strip on an edge.
* `Canon.Smoothing.collarPoint`: the collar coordinates with a complex direction.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

attribute [-simp] Cone.planeProj_apply Cone.join_apply

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The exchange of the last two coordinates for the second direction of edges. -/
def edgeTurn (j : Fin 2) : E3 ≃ₗᵢ[ℝ] E3 :=
  if j = 0 then LinearIsometryEquiv.refl ℝ E3
  else LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)

/-- The placement of the model strip on the edge in direction `j` from the centre of index `k`. -/
def edgePlace (k : Fin 2 → ℤ) (j : Fin 2) (x : E3) : E3 :=
  edgeTurn j x + cellVec gridCentre k

theorem edgeTurn_zero_apply (j : Fin 2) (x : E3) : edgeTurn j x 0 = x 0 := by
  fin_cases j <;> simp [edgeTurn, Equiv.swap_apply_def]

theorem edgePlace_apply_zero (k : Fin 2 → ℤ) (j : Fin 2) (x : E3) : edgePlace k j x 0 = x 0 := by
  rw [edgePlace, PiLp.add_apply, cellVec_zero, add_zero, edgeTurn_zero_apply]

theorem planeProj_edgeTurn (j : Fin 2) (x : E3) :
    Cone.planeProj (edgeTurn j x) j = x 1 ∧ Cone.planeProj (edgeTurn j x) j.rev = x 2 := by
  fin_cases j <;> simp [edgeTurn, Cone.planeProj_apply, Fin.rev]

/-- The coordinates of a placed point along and across its edge. -/
theorem planeProj_edgePlace (k : Fin 2 → ℤ) (j : Fin 2) (x : E3) :
    Cone.planeProj (edgePlace k j x) j = gridCentre k j + x 1 ∧
      Cone.planeProj (edgePlace k j x) j.rev = gridCentre k j.rev + x 2 := by
  obtain ⟨h1, h2⟩ := planeProj_edgeTurn j x
  rw [edgePlace, map_add, cellVec, Cone.planeProj_join, PiLp.add_apply, PiLp.add_apply, h1, h2]
  exact ⟨add_comm _ _, add_comm _ _⟩

theorem edgePlace_injective (k : Fin 2 → ℤ) (j : Fin 2) : Injective (edgePlace k j) :=
  (add_left_injective _).comp (edgeTurn j).injective

/-- The placement as a diffeomorphism. -/
def edgePlaceDiffeomorph (k : Fin 2 → ℤ) (j : Fin 2) : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 where
  toFun := edgePlace k j
  invFun y := (edgeTurn j).symm (y - cellVec gridCentre k)
  left_inv x := by simp [edgePlace]
  right_inv y := by simp [edgePlace]
  contMDiff_toFun := ((edgeTurn j).toContinuousLinearEquiv.contDiff.add contDiff_const).contMDiff
  contMDiff_invFun := ((edgeTurn j).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_id.sub contDiff_const)).contMDiff

theorem cylinderRadius_nonneg (x : E3) : 0 ≤ cylinderRadius x := Real.sqrt_nonneg _

theorem fin_two_rev_ne (j : Fin 2) : j.rev ≠ j := by fin_cases j <;> decide

theorem eq_or_eq_rev (i j : Fin 2) : i = j ∨ i = j.rev := by fin_cases i <;> fin_cases j <;> decide

theorem norm_sq_fin_two (v : E2) (j : Fin 2) : ‖v‖ ^ 2 = v j ^ 2 + v j.rev ^ 2 := by
  fin_cases j <;> simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.rev]
  ring

/-- The distance of a placed point to the line of a cell. -/
theorem sq_cylinderRadius_edgePlace (k l : Fin 2 → ℤ) (j : Fin 2) (x : E3) :
    cylinderRadius (edgePlace k j x - cellVec gridCentre l) ^ 2 =
      (x 1 - 5 * ((l j : ℝ) - k j)) ^ 2 + (x 2 - 5 * ((l j.rev : ℝ) - k j.rev)) ^ 2 := by
  obtain ⟨h1, h2⟩ := planeProj_edgePlace k j x
  rw [cylinderRadius_sub_cellVec, norm_sq_fin_two _ j, PiLp.sub_apply, PiLp.sub_apply, h1, h2]
  simp only [gridCentre_apply]
  ring

theorem gridCentre_pairwise :
    Pairwise fun k l : Fin 2 → ℤ => 5 ≤ ‖gridCentre k - gridCentre l‖ := by
  intro k l hne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  refine le_trans ?_ (abs_apply_le_norm _ i)
  rw [PiLp.sub_apply, gridCentre_apply, gridCentre_apply, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  have : (1 : ℝ) ≤ |(k i : ℝ) - l i| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
  linarith

theorem two_le_cylinderRadius_edgePlace {k l : Fin 2 → ℤ} {j : Fin 2} {x : E3} (h1 : 0 < x 1)
    (h5 : x 1 < 5) (h2 : |x 2| < 1 / 4) (hl : l ≠ k) (hl' : l ≠ k + Pi.single j 1) :
    2 ≤ cylinderRadius (edgePlace k j x - cellVec gridCentre l) := by
  have hsq := sq_cylinderRadius_edgePlace k l j x
  obtain ⟨h2l, h2r⟩ := abs_lt.1 h2
  have h0 : 0 ≤ cylinderRadius (edgePlace k j x - cellVec gridCentre l) := Real.sqrt_nonneg _
  by_cases ho : l j.rev = k j.rev
  · have hj : l j - k j ≤ -1 ∨ 2 ≤ l j - k j := by
      by_contra h
      push Not at h
      have hne : j.rev ≠ j := fin_two_rev_ne j
      rcases (by omega : l j = k j ∨ l j = k j + 1) with e | e
      · refine hl (funext fun i => ?_)
        rcases eq_or_eq_rev i j with r | r <;>
          rw [r] <;> assumption
      · refine hl' (funext fun i => ?_)
        rcases eq_or_eq_rev i j with r | r <;>
          rw [r, Pi.add_apply]
        · rw [Pi.single_eq_same]; exact e
        · rw [Pi.single_eq_of_ne hne, add_zero]; exact ho
    rcases hj with h | h
    · have : (l j : ℝ) - k j ≤ -1 := by exact_mod_cast h
      nlinarith
    · have : (2 : ℝ) ≤ (l j : ℝ) - k j := by exact_mod_cast h
      nlinarith
  · rcases lt_or_gt_of_ne ho with h | h
    · have : (l j.rev : ℝ) - k j.rev ≤ -1 := by exact_mod_cast (by omega : l j.rev - k j.rev ≤ -1)
      nlinarith
    · have : (1 : ℝ) ≤ (l j.rev : ℝ) - k j.rev := by
        exact_mod_cast (by omega : 1 ≤ l j.rev - k j.rev)
      nlinarith

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] {e : (Fin 2 → ℤ) → E3 → N}
  (W : ∀ k, CellWall (e k))

/-- On an edge the round level is the level of the model. -/
theorem roundLevel_edgePlace (k : Fin 2 → ℤ) (j : Fin 2) {x : E3} (h1 : 0 < x 1) (h5 : x 1 < 5)
    (h2 : |x 2| < 1 / 4) :
    roundLevel gridCentre W (edgePlace k j x) =
      edgeLevel (W k).width (W (k + Pi.single j 1)).width x := by
  set l' := k + Pi.single j 1
  have hne : j.rev ≠ j := fin_two_rev_ne j
  have hA : cylinderRadius (edgePlace k j x - cellVec gridCentre k) =
      ‖Cone.planeProj x - 0‖ := by
    refine (sq_eq_sq₀ (cylinderRadius_nonneg _) (norm_nonneg _)).1 ?_
    rw [sq_cylinderRadius_edgePlace, norm_planeProj_sub]
    simp
  have hB : cylinderRadius (edgePlace k j x - cellVec gridCentre l') =
      ‖Cone.planeProj x - farCentre‖ := by
    refine (sq_eq_sq₀ (cylinderRadius_nonneg _) (norm_nonneg _)).1 ?_
    rw [sq_cylinderRadius_edgePlace, norm_planeProj_sub]
    simp [l', Pi.single_eq_of_ne hne, farCentre]
  have hend : endTerm (edgePlace k j x) = endTerm x := by
    rw [endTerm, endTerm, edgePlace_apply_zero]
  have hkl : k ≠ l' := fun h => by simpa [l'] using congrFun h j
  have hzero : ∀ {l}, 2 ≤ cylinderRadius (edgePlace k j x - cellVec gridCentre l) →
      wallTerm (W l).width (cylinderRadius (edgePlace k j x - cellVec gridCentre l)) = 0 :=
    fun {l} h => wallTerm_of_le (W l).width_pos (by linarith [(W l).width_le])
  rw [roundLevel, edgeLevel, hend, wallTermAbout, wallTermAbout, ← hA, ← hB]
  congr 1
  rw [sub_sub]
  congr 1
  by_cases hnear : ∃ l, cylinderRadius (edgePlace k j x - cellVec gridCentre l) < 5 / 2
  · obtain ⟨l, hl⟩ := hnear
    rw [roundTerm_of_near gridCentre_pairwise W hl]
    by_cases hlk : l = k
    · subst hlk
      rw [hzero (l := l') (not_lt.1 fun h => hkl
        (eq_of_near gridCentre_pairwise hl (h.trans (by norm_num)))), add_zero]
    · have hk0 := hzero (l := k) (not_lt.1 fun h => hlk
        (eq_of_near gridCentre_pairwise hl (h.trans (by norm_num))))
      by_cases hll : l = l'
      · subst hll
        rw [hk0, zero_add]
      · rw [hk0, hzero (two_le_cylinderRadius_edgePlace h1 h5 h2 hlk hll),
          hzero (l := l') (not_lt.1 fun h => hll
            (eq_of_near gridCentre_pairwise hl (h.trans (by norm_num)))), add_zero]
  · push Not at hnear
    rw [roundTerm, cellwise_of_far hnear, hzero (by linarith [hnear k]),
      hzero (by linarith [hnear l']), add_zero]
    rfl

/-- The strip of an edge lies outside all inner cylinders. -/
theorem one_lt_cylinderRadius_edgePlace (k : Fin 2 → ℤ) (j : Fin 2) {x : E3}
    (hx : x ∈ edgeDomain (W k).width (W (k + Pi.single j 1)).width) (l : Fin 2 → ℤ) :
    1 < cylinderRadius (edgePlace k j x - cellVec gridCentre l) := by
  by_contra h
  rw [not_lt] at h
  have hlo : -1 < roundLevel gridCentre W (edgePlace k j x) := by
    rw [roundLevel_edgePlace W k j hx.1 hx.2.1 hx.2.2.1]; exact hx.2.2.2
  have hnn : 0 ≤ endTerm (edgePlace k j x) := ramp_nonneg _
  have hl : cylinderRadius (edgePlace k j x - cellVec gridCentre l) < 5 / 2 := by linarith
  rw [roundLevel, roundTerm_of_near gridCentre_pairwise W hl,
    wallTerm_of_ge (W l).width_pos (by linarith [(W l).width_le])] at hlo
  linarith

/-- The band of an edge lies in the domain of the chart of the walls, outside all inner
cylinders. -/
theorem edgePlace_mem_of_mem_edgeBand (k : Fin 2 → ℤ) (j : Fin 2) {x : E3}
    (hx : x ∈ edgeBand (W k).width (W (k + Pi.single j 1)).width) :
    edgePlace k j x ∈ gridDomain gridCentre W ∧
      ∀ l, 1 < cylinderRadius (edgePlace k j x - cellVec gridCentre l) := by
  have hlev := roundLevel_edgePlace W k j hx.1.1 hx.1.2.1 hx.1.2.2.1
  have hlo : -1 < roundLevel gridCentre W (edgePlace k j x) := by rw [hlev]; exact hx.1.2.2.2
  have hhi : roundLevel gridCentre W (edgePlace k j x) < 1 := by rw [hlev]; exact hx.2
  refine ⟨?_, one_lt_cylinderRadius_edgePlace W k j hx.1⟩
  by_cases ht : 11 / 5 < |edgePlace k j x 0|
  · exact .inl ht
  · rw [roundLevel, endTerm, ramp_of_nonpos (by linarith [not_lt.1 ht]), sub_zero] at hlo hhi
    exact .inr (exists_band_of_roundTerm gridCentre_pairwise W ⟨by linarith, by linarith⟩)

/-- The bands of different edges are disjoint. -/
theorem eq_of_edgePlace_eq {k k' : Fin 2 → ℤ} {j j' : Fin 2} {x x' : E3} {a b a' b' : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hc : 0 < a') (hc' : a' ≤ 1 / 2) (hd : 0 < b') (hd' : b' ≤ 1 / 2)
    (hx : x ∈ edgeDomain a b) (hx' : x' ∈ edgeDomain a' b')
    (h : edgePlace k j x = edgePlace k' j' x') : k = k' ∧ j = j' := by
  have hside : ∀ {a b : ℝ}, 0 < a → a ≤ 1 / 2 → 0 < b → b ≤ 1 / 2 → ∀ {x : E3},
      x ∈ edgeDomain a b → 3 / 4 < x 1 ∧ x 1 < 17 / 4 := fun {a b} ha ha' hb hb' {x} hx => by
    constructor <;> by_contra hh
    · exact hx.2.2.2.not_ge (edgeLevel_le_neg_one ha ha' hb hb' hx.2.2.1
        (.inl ⟨by linarith [hx.1], not_lt.1 hh⟩))
    · exact hx.2.2.2.not_ge (edgeLevel_le_neg_one ha ha' hb hb' hx.2.2.1
        (.inr (.inl ⟨not_lt.1 hh, by linarith [hx.2.1]⟩)))
  obtain ⟨s1, s2⟩ := hside ha ha' hb hb' hx
  obtain ⟨s1', s2'⟩ := hside hc hc' hd hd' hx'
  obtain ⟨t1, t2⟩ := abs_lt.1 hx.2.2.1
  obtain ⟨t1', t2'⟩ := abs_lt.1 hx'.2.2.1
  obtain ⟨h1, h2⟩ := planeProj_edgePlace k j x
  obtain ⟨h1', h2'⟩ := planeProj_edgePlace k' j' x'
  rw [h] at h1 h2
  have hint : ∀ {m n : ℤ}, |5 * (m : ℝ) - 5 * n| < 5 → m = n := fun {m n} hmn => by
    by_contra hne
    have : (1 : ℝ) ≤ |(m : ℝ) - n| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at hmn
    linarith
  simp only [gridCentre_apply] at h1 h2 h1' h2'
  by_cases hj : j = j'
  · subst hj
    refine ⟨funext fun i => ?_, rfl⟩
    rcases eq_or_eq_rev i j with r | r <;>
      rw [r] <;> refine hint (abs_lt.2 ⟨?_, ?_⟩) <;> linarith
  · obtain rfl : j' = j.rev := (eq_or_eq_rev j' j).resolve_left (Ne.symm hj)
    simp only [Fin.rev_rev] at h2'
    exfalso
    rcases lt_trichotomy (k j) (k' j) with hk | hk | hk
    · have : (k j : ℝ) + 1 ≤ k' j := by exact_mod_cast hk
      linarith
    · rw [hk] at h1
      linarith
    · have : (k' j : ℝ) + 1 ≤ k j := by exact_mod_cast hk
      linarith

/-- The identification of complex numbers with the plane. -/
def planeOfComplex : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

/-- The point of the strip with given level and complex direction. -/
def collarPoint (a b : ℝ) (p : ℂ × ℝ) : E3 :=
  edgeCollar a b (Cone.join (p.2, planeOfComplex p.1))

theorem mem_edgeTarget_of_collarDomain {p : ℂ × ℝ} (hp : p ∈ collarDomain) :
    Cone.join (p.2, planeOfComplex p.1) ∈ edgeTarget := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · rw [Cone.join_apply]; simpa using abs_lt.2 ⟨h3, h4⟩
  all_goals rw [Cone.planeProj_join, LinearIsometryEquiv.norm_map]
  · linarith
  · linarith

theorem collarPoint_spec {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    {p : ℂ × ℝ} (hp : p ∈ collarDomain) :
    collarPoint a b p ∈ edgeBand a b ∧ edgeLevel a b (collarPoint a b p) = p.2 ∧
      1 + 4 * collarPoint a b p 2 = ‖p.1‖ ∧
      edgeCoord a b (collarPoint a b p) = Cone.join (p.2, planeOfComplex p.1) := by
  obtain ⟨hmem, hcoord⟩ := edgeCollar_mem ha ha' hb hb' (mem_edgeTarget_of_collarDomain hp)
  refine ⟨hmem, ?_, ?_, hcoord⟩
  · rw [collarPoint, edgeLevel_edgeCollar ha ha' hb hb' (mem_edgeTarget_of_collarDomain hp)]
    simp [Cone.join_apply]
  · have := norm_planeProj_edgeCoord ha ha' hb hb' hmem
    rw [hcoord, Cone.planeProj_join, LinearIsometryEquiv.norm_map] at this
    exact this.symm

theorem injOn_collarPoint {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    InjOn (collarPoint a b) collarDomain := fun p hp q hq h => by
  have := congrArg (edgeCoord a b) h
  rw [(collarPoint_spec ha ha' hb hb' hp).2.2.2, (collarPoint_spec ha ha' hb hb' hq).2.2.2] at this
  have h0 := congrArg (fun z : E3 => z 0) this
  have h1 := congrArg Cone.planeProj this
  simp only [Cone.planeProj_join] at h1
  exact Prod.ext (planeOfComplex.injective h1) (by simpa [Cone.join_apply] using h0)

theorem continuousOn_collarPoint {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b)
    (hb' : b ≤ 1 / 2) : ContinuousOn (collarPoint a b) collarDomain := fun p hp =>
  ((isLocalDiffeomorphAt_edgeCollar ha ha' hb hb'
    (mem_edgeTarget_of_collarDomain hp)).contMDiffAt.continuousAt.comp
      (f := fun p : ℂ × ℝ => Cone.join (p.2, planeOfComplex p.1))
      (by fun_prop)).continuousWithinAt

end Canon.Smoothing

end
