import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.EllipseTube

/-!
# The domain with the first ellipse drawn in

The collapse of the tube and the raised chart agree on the boundary of the tube. Together they
carry the quadrant domain without the ellipse quarter onto the half-space without the segment, and
are the chart away from the side of the ellipse.

## Main definitions

* `Canon.SeifertHandle.firstMap`, `Canon.SeifertHandle.firstInv`: the map and its inverse.
-/

noncomputable section

open Set

namespace Canon.SeifertHandle

/-- Outside the tube: push onto the side, take the chart, raise over the tent. -/
def outerMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let q := ellipseChartFun (p.1, pushDown (tubeProfile p.1 p.2.2) p.2.1, p.2.2)
  (q.1, q.2.1, pushUp (tentProfile q.1 q.2.1) q.2.2)

/-- The inverse of `outerMap`. -/
def outerInv (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let p := ellipseChartInv (q.1, q.2.1, pushDown (tentProfile q.1 q.2.1) q.2.2)
  (p.1, pushUp (tubeProfile p.1 p.2.2) p.2.1, p.2.2)

open scoped Classical in
/-- The map drawing in the first ellipse. -/
def firstMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := if p ∈ diamondTube then collapse p else outerMap p

open scoped Classical in
/-- The inverse of `firstMap`. -/
def firstInv (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := if q ∈ tent then collapseInv q else outerInv q

theorem tubeProfile_le {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : 1 / 20 ≤ |ellipseSize p.1 p.2.2 - 1| + p.2.1) : tubeProfile p.1 p.2.2 ≤ p.2.1 :=
  max_le hp.2.1 (by linarith)

theorem pushed_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : 1 / 20 ≤ |ellipseSize p.1 p.2.2 - 1| + p.2.1) :
    (p.1, pushDown (tubeProfile p.1 p.2.2) p.2.1, p.2.2) ∈ box :=
  ⟨hp.1, (pushDown_spec (tubeProfile_mem _ _) (tubeProfile_le hp h)).1, hp.2.2⟩

theorem outerMap_spec {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : 1 / 20 ≤ |ellipseSize p.1 p.2.2 - 1| + p.2.1) :
    tentProfile (outerMap p).1 (outerMap p).2.1 ≤ (outerMap p).2.2 ∧ outerMap p ∈ halfSpace ∧
      outerMap p ∉ firstSegment ∧ outerInv (outerMap p) = p := by
  have hq := ellipseChartFun_mem (pushed_mem hp h)
  obtain ⟨hle, hinv, -⟩ := pushUp_spec
    (tentProfile_mem (ellipseChartFun (p.1, pushDown (tubeProfile p.1 p.2.2) p.2.1, p.2.2)).1
      (ellipseChartFun (p.1, pushDown (tubeProfile p.1 p.2.2) p.2.1, p.2.2)).2.1) hq
  refine ⟨hle, (tentProfile_mem _ _).1.trans hle, fun hs => ?_, ?_⟩
  · obtain ⟨h0, hX, hT⟩ := hs
    have : 0 < tentProfile (outerMap p).1 (outerMap p).2.1 := by
      rw [tentProfile, hT, sub_self, abs_zero, max_eq_right (show (0 : ℝ) ≤ 1 / 2 - 0 by norm_num),
        max_eq_right (show 0 ≤ 1 - |bandAcross (outerMap p).1| by linarith)]
      exact mul_pos (by norm_num) (mul_pos (by linarith) (by norm_num))
    have hle' : tentProfile (outerMap p).1 (outerMap p).2.1 ≤ (outerMap p).2.2 := hle
    linarith
  · simp only [outerInv, outerMap]
    rw [hinv]
    simp only [Prod.mk.eta, ellipseChartInv_ellipseChartFun (pushed_mem hp h)]
    rw [(pushDown_spec (tubeProfile_mem _ _) (tubeProfile_le hp h)).2.1]

theorem outerInv_spec {q : ℝ × ℝ × ℝ} (h : tentProfile q.1 q.2.1 ≤ q.2.2) :
    outerInv q ∈ box ∧
      1 / 20 ≤ |ellipseSize (outerInv q).1 (outerInv q).2.2 - 1| + (outerInv q).2.1 ∧
        outerMap (outerInv q) = q := by
  obtain ⟨hd, hu, -⟩ := pushDown_spec (tentProfile_mem q.1 q.2.1) h
  have hm : (q.1, q.2.1, pushDown (tentProfile q.1 q.2.1) q.2.2) ∈ halfSpace := hd
  set p := ellipseChartInv (q.1, q.2.1, pushDown (tentProfile q.1 q.2.1) q.2.2) with hp
  obtain ⟨hle, hinv, -⟩ := pushUp_spec (tubeProfile_mem p.1 p.2.2) (ellipseChartInv_mem hm).2.1
  refine ⟨⟨(ellipseChartInv_mem hm).1, (tubeProfile_mem _ _).1.trans hle,
    (ellipseChartInv_mem hm).2.2⟩, ?_, ?_⟩
  · show 1 / 20 ≤ |ellipseSize p.1 p.2.2 - 1| + pushUp (tubeProfile p.1 p.2.2) p.2.1
    linarith [le_max_right (0 : ℝ) (1 / 20 - |ellipseSize p.1 p.2.2 - 1|),
      show tubeProfile p.1 p.2.2 = max 0 (1 / 20 - |ellipseSize p.1 p.2.2 - 1|) from rfl]
  · simp only [outerMap, outerInv, ← hp]
    rw [hinv]
    simp only [Prod.mk.eta, hp, ellipseChartFun_ellipseChartInv hm, hu]

theorem outerInv_notMem_firstArc {q : ℝ × ℝ × ℝ} (h : tentProfile q.1 q.2.1 ≤ q.2.2) :
    outerInv q ∉ firstArc := fun ⟨h1, h2⟩ => by
  have := (outerInv_spec h).2.1
  rw [h1, h2, sub_self, abs_zero] at this
  linarith

theorem collapse_eq_outerMap {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : |ellipseSize p.1 p.2.2 - 1| + p.2.1 = 1 / 20) : collapse p = outerMap p := by
  obtain ⟨u, v, φ⟩ := p
  obtain ⟨hu, hv, hφ⟩ := hp
  simp only at h hu hv hφ
  set N := ellipseSize u φ with hN
  have hx : |N - 1| ≤ 1 / 20 := by linarith
  have hg : tubeProfile u φ = v := by rw [tubeProfile, max_eq_right (by linarith)]; linarith
  have hd : pushDown (tubeProfile u φ) v = 0 :=
    (pushDown_spec (tubeProfile_mem u φ) hg.le).2.2.2 hg.symm
  obtain ⟨hx0, hx1⟩ := abs_le.1 hx
  have huN := (abs_le.1 ((le_ellipseSize (u := u) (φ := φ)).1)).2
  have hside : ellipseChartFun (u, 0, φ) = (N - 2 / 3, φ, 0) := by
    rw [ellipseChartFun_side hu hφ, ellipseLevelHalf, if_pos (by linarith)]
  have hband : bandHeight (N - 2 / 3) = 3 / 4 * N := by
    rw [bandHeight_of_abs_le (by rw [bandAcross, abs_le]; constructor <;> linarith)]
    ring
  simp only [collapse, outerMap, hd, hside, tentPoint, h, ← hN]
  rw [show 1 / 3 + (N - 1) / (1 / 20) * (1 + 20 * (1 / 20)) / 40 = N - 2 / 3 by ring, hband]
  have hN0 : N ≠ 0 := by linarith
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show 3 / 4 * N * (1 / 2 + 20 * (1 / 20) * (φ / (3 / 4 * N) - 1 / 2)) = φ
    field_simp
    ring
  · show _ = pushUp (tentProfile (N - 2 / 3) φ) 0
    have hφN : φ / (3 / 4 * N) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg hφ.1 (by linarith), (div_le_one (by linarith)).2 ?_⟩
      have := (le_ellipseSize (u := u) (φ := φ)).2
      rw [abs_of_nonneg (by linarith [hφ.1])] at this
      linarith
    have hD : |φ / (3 / 4 * N) - 1 / 2| ≤ 1 / 2 :=
      abs_le.2 ⟨by linarith [hφN.1], by linarith [hφN.2]⟩
    rw [pushUp, tentProfile, hband, show bandAcross (N - 2 / 3) = 20 * (N - 1) by
      rw [bandAcross]; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20),
      max_eq_right (show (0 : ℝ) ≤ 1 - 20 * |N - 1| by linarith),
      max_eq_right (show (0 : ℝ) ≤ 1 / 2 - |φ / (3 / 4 * N) - 1 / 2| by linarith),
      max_eq_right (show (0 : ℝ) ≤ 1 - 10 * 0 by norm_num), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]
    ring

theorem tentPoint_collapse {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (ht : p ∈ diamondTube)
    (hA : p ∉ firstArc) : collapse p ∈ tent ∧ collapse p ∈ halfSpace ∧ collapse p ∉ firstSegment :=
  let ⟨hr, hω, htm, _, _⟩ := tube_coords hp ht hA
  tentPoint_mem hr hω htm

theorem collapseInv_eq_outerInv {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) (ht : q ∈ tent)
    (hS : q ∉ firstSegment) (h : tentProfile q.1 q.2.1 ≤ q.2.2) :
    collapseInv q = outerInv q := by
  obtain ⟨hb, htu, hA, he⟩ := collapse_collapseInv hq ht hS
  have hτ : q.2.2 = tentProfile q.1 q.2.1 := le_antisymm ht.1 h
  rw [tentProfile, max_eq_right (by linarith [ht.2.1]), max_eq_right (by linarith [ht.2.2])] at hτ
  obtain ⟨hr, hω, htm, -, -⟩ := tube_coords hb htu hA
  have hroot := tentRoot_tentPoint hr hω htm
  rw [show tentPoint _ _ _ = collapse (collapseInv q) from rfl, he] at hroot
  have h1 : tentRoot |bandAcross q.1| |q.2.1 / bandHeight q.1 - 1 / 2| (10 * q.2.2) = 1 :=
    tentRoot_eq (by linarith [ht.2.1]) (by linarith [ht.2.2]) zero_le_one
      (by rw [hτ]; ring) (abs_nonneg _)
  rw [h1] at hroot
  have hsum : |ellipseSize (collapseInv q).1 (collapseInv q).2.2 - 1| + (collapseInv q).2.1 =
      1 / 20 := by linarith
  have := collapse_eq_outerMap hb hsum
  rw [he] at this
  rw [this, (outerMap_spec hb hsum.ge).2.2.2, ← this]

theorem firstMap_of_outside {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : 1 / 20 ≤ |ellipseSize p.1 p.2.2 - 1| + p.2.1) : firstMap p = outerMap p := by
  by_cases ht : p ∈ diamondTube
  · rw [firstMap, if_pos ht, collapse_eq_outerMap hp (le_antisymm ht h)]
  · rw [firstMap, if_neg ht]

theorem firstInv_of_outside {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) (hS : q ∉ firstSegment)
    (h : tentProfile q.1 q.2.1 ≤ q.2.2) : firstInv q = outerInv q := by
  by_cases ht : q ∈ tent
  · rw [firstInv, if_pos ht, collapseInv_eq_outerInv hq ht hS h]
  · rw [firstInv, if_neg ht]

theorem tentProfile_le_of_notMem {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) (ht : q ∉ tent) :
    tentProfile q.1 q.2.1 ≤ q.2.2 := by
  by_contra h
  rw [not_le] at h
  have hpos : 0 < tentProfile q.1 q.2.1 := lt_of_le_of_lt hq h
  refine ht ⟨h.le, ?_, ?_⟩
  · by_contra hc
    rw [tentProfile, max_eq_left (by linarith [not_le.1 hc])] at hpos
    simp at hpos
  · by_contra hc
    rw [tentProfile, max_eq_left (b := 1 / 2 - _) (by linarith [not_le.1 hc])] at hpos
    simp at hpos

theorem firstMap_spec {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (hA : p ∉ firstArc) :
    firstMap p ∈ halfSpace ∧ firstMap p ∉ firstSegment ∧ firstInv (firstMap p) = p := by
  by_cases ht : p ∈ diamondTube
  · obtain ⟨h1, h2, h3⟩ := tentPoint_collapse hp ht hA
    rw [firstMap, if_pos ht]
    exact ⟨h2, h3, by rw [firstInv, if_pos h1, collapseInv_collapse hp ht hA]⟩
  · have h : 1 / 20 ≤ |ellipseSize p.1 p.2.2 - 1| + p.2.1 := (not_le.1 ht).le
    obtain ⟨h1, h2, h3, h4⟩ := outerMap_spec hp h
    rw [firstMap, if_neg ht]
    exact ⟨h2, h3, by rw [firstInv_of_outside h2 h3 h1, h4]⟩

theorem firstInv_spec {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) (hS : q ∉ firstSegment) :
    firstInv q ∈ box ∧ firstInv q ∉ firstArc ∧ firstMap (firstInv q) = q := by
  by_cases ht : q ∈ tent
  · obtain ⟨h1, h2, h3, h4⟩ := collapse_collapseInv hq ht hS
    rw [firstInv, if_pos ht]
    exact ⟨h1, h3, by rw [firstMap, if_pos h2, h4]⟩
  · have h := tentProfile_le_of_notMem hq ht
    obtain ⟨h1, h2, h3⟩ := outerInv_spec h
    rw [firstInv, if_neg ht]
    exact ⟨h1, outerInv_notMem_firstArc h, by rw [firstMap_of_outside h1 h2, h3]⟩

theorem continuous_tubeProfile : Continuous fun p : ℝ × ℝ × ℝ => tubeProfile p.1 p.2.2 := by
  unfold tubeProfile ellipseSize; fun_prop

theorem continuous_tentProfile : Continuous fun q : ℝ × ℝ × ℝ => tentProfile q.1 q.2.1 := by
  have h : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 / bandHeight q.1 :=
    (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.1).div
      (by unfold bandHeight; fun_prop) fun q => (bandHeight_pos _).ne'
  unfold tentProfile bandAcross
  fun_prop

theorem continuous_pushDown {X : Type*} [TopologicalSpace X] {g v : X → ℝ} (hg : Continuous g)
    (hv : Continuous v) (h : ∀ x, g x ≤ 1 / 20) : Continuous fun x => pushDown (g x) (v x) :=
  hv.sub (hg.mul (continuous_const.max ((continuous_const.sub hv).div (continuous_const.sub hg)
    fun x => by linarith [h x])))

theorem continuous_outerMap : Continuous outerMap := by
  have hq : Continuous fun p : ℝ × ℝ × ℝ =>
      ellipseChartFun (p.1, pushDown (tubeProfile p.1 p.2.2) p.2.1, p.2.2) :=
    continuous_ellipseChartFun.comp (continuous_fst.prodMk ((continuous_pushDown
      continuous_tubeProfile (by fun_prop) fun p => (tubeProfile_mem _ _).2).prodMk (by fun_prop)))
  have hG := continuous_tentProfile.comp hq
  unfold outerMap pushUp
  simp only
  exact (by fun_prop : Continuous fun p => (ellipseChartFun _).1).prodMk
    ((by fun_prop : Continuous fun p => (ellipseChartFun _).2.1).prodMk
      ((by fun_prop : Continuous fun p => (ellipseChartFun _).2.2).add
        (hG.mul (by fun_prop : Continuous fun p => max 0 (1 - 10 * (ellipseChartFun _).2.2)))))

theorem continuousOn_outerInv :
    ContinuousOn outerInv {q | tentProfile q.1 q.2.1 ≤ q.2.2} := by
  have hd : Continuous fun q : ℝ × ℝ × ℝ =>
      (q.1, q.2.1, pushDown (tentProfile q.1 q.2.1) q.2.2) :=
    continuous_fst.prodMk ((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.1).prodMk
      (continuous_pushDown continuous_tentProfile (by fun_prop) fun q => (tentProfile_mem _ _).2))
  have hp := continuousOn_ellipseChartInv.comp (hd.continuousOn
    (s := {q | tentProfile q.1 q.2.1 ≤ q.2.2}))
    fun q hq => (show (0 : ℝ) ≤ pushDown (tentProfile q.1 q.2.1) q.2.2 from
      (pushDown_spec (tentProfile_mem _ _) hq).1)
  have hc : Continuous fun p : ℝ × ℝ × ℝ => (p.1, pushUp (tubeProfile p.1 p.2.2) p.2.1, p.2.2) := by
    unfold pushUp tubeProfile ellipseSize; fun_prop
  exact hc.comp_continuousOn hp

theorem continuousOn_collapse : ContinuousOn collapse ((box \ firstArc) ∩ diamondTube) := by
  have hN : Continuous fun p : ℝ × ℝ × ℝ => ellipseSize p.1 p.2.2 := by
    unfold ellipseSize; fun_prop
  have hne : ∀ p ∈ (box \ firstArc) ∩ diamondTube,
      |ellipseSize p.1 p.2.2 - 1| + p.2.1 ≠ 0 ∧ 3 / 4 * ellipseSize p.1 p.2.2 ≠ 0 := by
    rintro p ⟨⟨hp, hA⟩, ht⟩
    obtain ⟨⟨hr, -⟩, -, -, hN, -⟩ := tube_coords hp ht hA
    exact ⟨fun h => by rw [h] at hr; linarith, fun h => by linarith⟩
  have hω := ((hN.sub (continuous_const (y := (1 : ℝ)))).continuousOn
    (s := (box \ firstArc) ∩ diamondTube)).div
    ((hN.sub (continuous_const (y := (1 : ℝ)))).abs.add
      (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.1)
      |>.continuousOn) fun p hp => (hne p hp).1
  have ht := ((by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.2).continuousOn
    (s := (box \ firstArc) ∩ diamondTube)).div (continuous_const.mul hN).continuousOn
      fun p hp => (hne p hp).2
  have hT : Continuous fun x : ℝ × ℝ × ℝ => tentPoint x.1 x.2.1 x.2.2 := by
    unfold tentPoint bandHeight; fun_prop
  exact hT.comp_continuousOn (((continuous_const.mul
    ((hN.sub (continuous_const (y := (1 : ℝ)))).abs.add
    (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.1))).continuousOn).prodMk (hω.prodMk ht))

theorem continuousOn_collapseInv :
    ContinuousOn collapseInv ((halfSpace \ firstSegment) ∩ tent) := by
  have hX : Continuous fun q : ℝ × ℝ × ℝ => bandAcross q.1 := by unfold bandAcross; fun_prop
  have hT : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 / bandHeight q.1 :=
    (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.1).div
      (by unfold bandHeight; fun_prop) fun q => (bandHeight_pos _).ne'
  have hr : Continuous fun q : ℝ × ℝ × ℝ =>
      tentRoot |bandAcross q.1| |q.2.1 / bandHeight q.1 - 1 / 2| (10 * q.2.2) := by
    unfold tentRoot; fun_prop
  have hne : ∀ q ∈ (halfSpace \ firstSegment) ∩ tent,
      0 < tentRoot |bandAcross q.1| |q.2.1 / bandHeight q.1 - 1 / 2| (10 * q.2.2) :=
    fun q hq => (tent_root_spec hq.1.1 hq.2 hq.1.2).1
  have hω := ((continuous_const.mul hX : Continuous fun q : ℝ × ℝ × ℝ =>
    (2 : ℝ) * bandAcross q.1).continuousOn (s := (halfSpace \ firstSegment) ∩ tent)).div
    ((continuous_const.add hr : Continuous fun q : ℝ × ℝ × ℝ => (1 : ℝ) + _).continuousOn)
    fun q hq => ne_of_gt (add_pos one_pos (hne q hq))
  have ht := (continuousOn_const (c := (1 / 2 : ℝ))).add
    (((hT.sub (continuous_const (y := (1 / 2 : ℝ)))).continuousOn
      (s := (halfSpace \ firstSegment) ∩ tent)).div hr.continuousOn fun q hq => (hne q hq).ne')
  have hF : Continuous fun x : ℝ × ℝ × ℝ => ((1 + x.1 * x.2.1 / 20) * √(1 - x.2.2 ^ 2),
      x.1 * (1 - |x.2.1|) / 20, 3 / 4 * (1 + x.1 * x.2.1 / 20) * x.2.2) := by fun_prop
  exact hF.comp_continuousOn (hr.continuousOn.prodMk (hω.prodMk ht))

theorem continuousOn_firstMap : ContinuousOn firstMap (box \ firstArc) := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ => |ellipseSize p.1 p.2.2 - 1| + p.2.1 := by
    unfold ellipseSize; fun_prop
  refine continuousOn_of_cover (A := diamondTube)
    (B := {p | 1 / 20 ≤ |ellipseSize p.1 p.2.2 - 1| + p.2.1}) (isClosed_le hc continuous_const)
    (isClosed_le continuous_const hc)
    (fun p _ => le_total (|ellipseSize p.1 p.2.2 - 1| + p.2.1) (1 / 20)) ?_ ?_
  · exact continuousOn_collapse.congr fun p hp => by rw [firstMap, if_pos hp.2]
  · exact continuous_outerMap.continuousOn.congr fun p hp =>
      firstMap_of_outside hp.1.1 hp.2

theorem continuousOn_firstInv : ContinuousOn firstInv (halfSpace \ firstSegment) := by
  have hT : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 / bandHeight q.1 :=
    (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.1).div
      (by unfold bandHeight; fun_prop) fun q => (bandHeight_pos _).ne'
  have htent : IsClosed tent := by
    refine (isClosed_le (by fun_prop) continuous_tentProfile).inter
      (((isClosed_le (?_ : Continuous fun q : ℝ × ℝ × ℝ => |bandAcross q.1|)
        continuous_const)).inter
        (isClosed_le ((hT.sub continuous_const).abs) continuous_const))
    unfold bandAcross; fun_prop
  refine continuousOn_of_cover (A := tent) (B := {q | tentProfile q.1 q.2.1 ≤ q.2.2}) htent
    (isClosed_le continuous_tentProfile (by fun_prop))
    (fun q hq => or_iff_not_imp_left.2 (tentProfile_le_of_notMem hq.1)) ?_ ?_
  · exact continuousOn_collapseInv.congr fun q hq => by rw [firstInv, if_pos hq.2]
  · exact (continuousOn_outerInv.mono inter_subset_right).congr fun q hq =>
      firstInv_of_outside hq.1.1 hq.1.2 hq.2

theorem firstInv_eq_ellipseChartInv {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) (hρ : q.1 ≤ 0) :
    q ∉ firstSegment ∧ firstInv q = ellipseChartInv q := by
  have hX : 1 < |bandAcross q.1| := by
    rw [bandAcross, abs_of_neg (by linarith)]; linarith
  have hS : q ∉ firstSegment := fun h => by linarith [h.2.1]
  have ht : q ∉ tent := fun h => by linarith [h.2.1]
  have hG : tentProfile q.1 q.2.1 = 0 := by
    rw [tentProfile, max_eq_left (by linarith)]; ring
  refine ⟨hS, ?_⟩
  rw [firstInv, if_neg ht, outerInv, hG, pushDown_zero]
  simp only [Prod.mk.eta]
  set p := ellipseChartInv q with hp
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show pushUp (tubeProfile p.1 p.2.2) p.2.1 = p.2.1
  by_cases hg : tubeProfile p.1 p.2.2 = 0
  · rw [hg, pushUp_zero]
  rcases le_total (1 / 10) p.2.1 with hv | hv
  · rw [pushUp, max_eq_left (by linarith)]; ring
  exfalso
  have hN : |ellipseSize p.1 p.2.2 - 1| ≤ 1 / 20 := by
    by_contra hc
    exact hg (max_eq_left (by linarith [not_le.1 hc]))
  obtain ⟨h0, h1⟩ := abs_le.1 hN
  have : 0 < (ellipseChartFun p).1 := ellipseChartFun_pos (u := p.1) (v := p.2.1) (φ := p.2.2)
    (ellipseChartInv_mem hq) hv ⟨by linarith, by linarith⟩
  rw [hp, ellipseChartFun_ellipseChartInv hq] at this
  linarith

theorem firstMap_eq_ellipseChartFun {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hρ : (ellipseChartFun p).1 ≤ 0) : p ∉ firstArc ∧ firstMap p = ellipseChartFun p := by
  obtain ⟨hS, he⟩ := firstInv_eq_ellipseChartInv (ellipseChartFun_mem hp) hρ
  rw [ellipseChartInv_ellipseChartFun hp] at he
  obtain ⟨-, h1, h2⟩ := firstInv_spec (ellipseChartFun_mem hp) hS
  rw [he] at h1 h2
  exact ⟨h1, h2⟩

theorem firstMap_pos_iff {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (hA : p ∉ firstArc) :
    0 < (firstMap p).1 ↔ 0 < (ellipseChartFun p).1 := by
  constructor
  · intro h
    by_contra hc
    rw [(firstMap_eq_ellipseChartFun hp (not_lt.1 hc)).2] at h
    exact hc h
  · intro h
    by_contra hc
    obtain ⟨hm, hS, he⟩ := firstMap_spec hp hA
    rw [(firstInv_eq_ellipseChartInv hm (not_lt.1 hc)).2] at he
    rw [← he, ellipseChartFun_ellipseChartInv hm] at h
    exact hc h

end Canon.SeifertHandle

end
