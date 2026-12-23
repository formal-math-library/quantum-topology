/-
The zero level of a simplexwise affine function is radial after moving the cone points onto it.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.CellHomeo
import Canon.Lemmas.Manifold3.Transport

/-!
# Radial spheres from levels

A function which is affine on every simplex and vanishes at no vertex cuts each triangle in at
most a segment and each tetrahedron in at most a plane section.  A map of every tetrahedron to
itself which fixes the boundary and takes the barycentre to a point of the section turns the
section into the cone over its boundary.  Hence a bad sphere which is such a level gives a bad
sphere radial over a trace.

## Main definitions

* `EquivariantSphere.height`: the affine function with given values at the vertices.
* `EquivariantSphere.levelSet`: its zero set in the polyhedron.
* `EquivariantSphere.recentre`: the map of a simplex moving the cone point.

## Main results

* `EquivariantSphere.exists_isRadialNear_of_levelSet`: a bad level gives a bad radial sphere.
-/

open Set Filter Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*} {T : Set (Finset V)} {a : V → ℝ} {s F : Finset V} {p w z : V → ℝ}
  {b b' : V → ℝ}

/-- The function which is affine on every simplex and has the values `a` at the vertices. -/
def height (a : V → ℝ) (p : V → ℝ) : ℝ :=
  ∑ᶠ v, p v * a v

/-- The zero set of the height in the polyhedron. -/
def levelSet (T : Set (Finset V)) (a : V → ℝ) : Set (V → ℝ) :=
  {p ∈ polyhedron T | height a p = 0}

/-- On a simplex the height is the weighted mean of the values at its vertices. -/
theorem height_eq_sum (hp : p ∈ cell s) : height a p = ∑ v ∈ s, p v * a v :=
  finsum_eq_sum_of_support_subset _ fun v hv => by
    by_contra hs
    exact hv (by simp [hp.1 v (fun h => hs (Finset.mem_coe.2 h))])

/-- The height is affine along the segments of a simplex. -/
theorem height_affine_comb (hp : p ∈ cell s) (hw : w ∈ cell s) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    height a (t • p + (1 - t) • w) = t * height a p + (1 - t) * height a w := by
  have hm : t • p + (1 - t) • w ∈ cell s := by
    refine ⟨fun v hv => by simp [hp.1 v hv, hw.1 v hv], fun v => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg h0 (hp.2.1 v)) (mul_nonneg (sub_nonneg.2 h1) (hw.2.1 v))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp.2.2, hw.2.2]
      ring
  rw [height_eq_sum hm, height_eq_sum hp, height_eq_sum hw, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- A height of one sign at the vertices has that sign on the simplex. -/
theorem height_pos (hp : p ∈ cell s) (ha : ∀ v ∈ s, 0 < a v) : 0 < height a p := by
  rw [height_eq_sum hp]
  obtain ⟨v, hv, hpv⟩ : ∃ v ∈ s, p v ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hp.2.2]; exact one_ne_zero)
  exact Finset.sum_pos' (fun u hu => mul_nonneg (hp.2.1 u) (ha u hu).le)
    ⟨v, hv, mul_pos ((hp.2.1 v).lt_of_ne (Ne.symm hpv)) (ha v hv)⟩

/-- The height of the negated values. -/
theorem height_neg (hp : p ∈ cell s) : height (-a) p = -height a p := by
  simp [height_eq_sum hp, Finset.sum_neg_distrib]

/-- A zero in a simplex needs both signs at its vertices. -/
theorem exists_neg_pos_of_height_eq_zero (ha : ∀ v, a v ≠ 0) (hp : p ∈ cell s)
    (h : height a p = 0) : (∃ u ∈ s, a u < 0) ∧ ∃ v ∈ s, 0 < a v := by
  constructor
  · by_contra hc
    push Not at hc
    exact (height_pos hp fun v hv => (hc v hv).lt_of_ne (ha v).symm).ne' h
  · by_contra hc
    push Not at hc
    have := height_pos (a := -a) hp fun v hv => neg_pos.2 ((hc v hv).lt_of_ne (ha v))
    rw [height_neg hp, h, neg_zero] at this
    exact this.false

/-- The share of the way from `b` to the boundary. -/
def shareFrom (s : Finset V) (b w : V → ℝ) : ℝ :=
  if h : s.Nonempty then s.sup' h fun v => 1 - w v / b v else 0

/-- The map of a simplex which keeps the boundary and moves `b` to `b'`, linear on each ray. -/
def recentre (s : Finset V) (b b' w : V → ℝ) : V → ℝ :=
  w + (1 - shareFrom s b w) • (b' - b)

/-- The share bounds the deficit of each coordinate. -/
theorem le_shareFrom {v : V} (hv : v ∈ s) : 1 - w v / b v ≤ shareFrom s b w := by
  rw [shareFrom, dif_pos ⟨v, hv⟩]
  exact Finset.le_sup' (fun u => 1 - w u / b u) hv

/-- The share is the deficit of some coordinate. -/
theorem exists_eq_shareFrom (hs : s.Nonempty) : ∃ v ∈ s, shareFrom s b w = 1 - w v / b v := by
  rw [shareFrom, dif_pos hs]
  obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_sup' hs fun v => 1 - w v / b v
  exact ⟨v, hv, he⟩

/-- The share depends continuously on the point. -/
theorem continuous_shareFrom (s : Finset V) (b : V → ℝ) : Continuous (shareFrom s b) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [funext fun w => show shareFrom (∅ : Finset V) b w = 0 by simp [shareFrom]] using
      continuous_const
  · rw [funext fun w => show shareFrom s b w = s.sup' hs fun v => 1 - w v / b v from dif_pos hs]
    exact continuous_iff_continuousAt.2 fun w => Filter.Tendsto.finset_sup'_nhds_apply hs fun v _ =>
      Continuous.tendsto (by fun_prop) w

/-- The recentring is continuous. -/
theorem continuous_recentre (s : Finset V) (b b' : V → ℝ) : Continuous (recentre s b b') :=
  continuous_id.add ((continuous_const.sub (continuous_shareFrom s b)).smul continuous_const)

/-- The share from the barycentre is the radius. -/
theorem shareFrom_centre (s : Finset V) (w : V → ℝ) : shareFrom s (centre s) w = radius s w := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [shareFrom, radius]
  · rw [shareFrom, radius, dif_pos hs, dif_pos hs]
    exact Finset.sup'_congr hs rfl fun v hv => by
      rw [centre_of_mem hv, div_inv_eq_mul, mul_comm]

/-- The share is at most one. -/
theorem shareFrom_le_one (hw : w ∈ cell s) (hb : ∀ v ∈ s, 0 < b v) : shareFrom s b w ≤ 1 := by
  obtain ⟨v, hv, he⟩ := exists_eq_shareFrom (b := b) (w := w) (nonempty_of_mem_cell hw)
  linarith [div_nonneg (hw.2.1 v) (hb v hv).le]

/-- On the boundary the share is one. -/
theorem shareFrom_of_mem_rim (hw : w ∈ rim s) (hb : ∀ v ∈ s, 0 < b v) : shareFrom s b w = 1 := by
  obtain ⟨hc, v, hv, h0⟩ := hw
  refine (shareFrom_le_one hc hb).antisymm ?_
  simpa [h0] using le_shareFrom (w := w) (b := b) hv

/-- The recentring fixes the boundary. -/
theorem recentre_of_mem_rim (hw : w ∈ rim s) (hb : ∀ v ∈ s, 0 < b v) :
    recentre s b b' w = w := by
  simp [recentre, shareFrom_of_mem_rim hw hb]

/-- The recentring keeps the simplex. -/
theorem recentre_mem_cell (hw : w ∈ cell s) (hb : b ∈ cell s) (hb' : b' ∈ cell s)
    (hpos : ∀ v ∈ s, 0 < b v) : recentre s b b' w ∈ cell s := by
  refine ⟨fun v hv => by simp [recentre, hw.1 v hv, hb.1 v hv, hb'.1 v hv], fun v => ?_, ?_⟩
  · by_cases hv : v ∈ s
    · have h1 : (1 - shareFrom s b w) * b v ≤ w v := by
        have := le_shareFrom (w := w) (b := b) hv
        rw [← le_div_iff₀ (hpos v hv)]
        linarith
      have h2 : 0 ≤ (1 - shareFrom s b w) * b' v :=
        mul_nonneg (sub_nonneg.2 (shareFrom_le_one hw hpos)) (hb'.2.1 v)
      simp only [recentre, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
      linarith
    · simp [recentre, hw.1 v hv, hb.1 v hv, hb'.1 v hv]
  · simp only [recentre, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hw.2.2, hb.2.2, hb'.2.2]
    ring

/-- The recentring keeps the share. -/
theorem shareFrom_recentre (hw : w ∈ cell s) (hpos : ∀ v ∈ s, 0 < b v)
    (hpos' : ∀ v ∈ s, 0 < b' v) : shareFrom s b' (recentre s b b' w) = shareFrom s b w := by
  have hs := nonempty_of_mem_cell hw
  have hcoord : ∀ v ∈ s, 1 - recentre s b b' w v / b' v =
      shareFrom s b w - (shareFrom s b w - (1 - w v / b v)) * (b v / b' v) := fun v hv => by
    have := (hpos v hv).ne'
    have := (hpos' v hv).ne'
    simp only [recentre, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv, he⟩ := exists_eq_shareFrom (b := b') (w := recentre s b b' w) hs
    rw [he, hcoord v hv, sub_le_self_iff]
    exact mul_nonneg (sub_nonneg.2 (le_shareFrom hv)) (div_nonneg (hpos v hv).le (hpos' v hv).le)
  · obtain ⟨v, hv, he⟩ := exists_eq_shareFrom (b := b) (w := w) hs
    refine le_trans ?_ (le_shareFrom hv)
    rw [hcoord v hv, ← he, sub_self, zero_mul, sub_zero]

/-- Recentrings in opposite directions are inverse. -/
theorem recentre_recentre (hw : w ∈ cell s) (hpos : ∀ v ∈ s, 0 < b v)
    (hpos' : ∀ v ∈ s, 0 < b' v) : recentre s b' b (recentre s b b' w) = w := by
  rw [recentre, shareFrom_recentre hw hpos hpos', recentre, add_assoc, ← smul_add,
    sub_add_sub_cancel, sub_self, smul_zero, add_zero]

/-- A simplex which meets the level has a level point with all coordinates positive. -/
theorem exists_pos_height_eq_zero (ha : ∀ v, a v ≠ 0) (hp : p ∈ cell s) (h : height a p = 0) :
    ∃ z ∈ cell s, (∀ v ∈ s, 0 < z v) ∧ height a z = 0 := by
  classical
  have hs := nonempty_of_mem_cell hp
  have hc := centre_mem_cell hs
  obtain ⟨⟨u, hu, hau⟩, v, hv, hav⟩ := exists_neg_pos_of_height_eq_zero ha hp h
  have key : ∀ v ∈ s, height a (centre s) * a v ≤ 0 →
      ∃ z ∈ cell s, (∀ v ∈ s, 0 < z v) ∧ height a z = 0 := by
    intro v hv hsign
    have hev : (Pi.single v 1 : V → ℝ) ∈ cell s :=
      ⟨fun u hu => Pi.single_eq_of_ne (ne_of_mem_of_not_mem hv hu).symm _,
        fun u => by by_cases huv : u = v <;> simp [huv], by simp [hv]⟩
    have hev0 : height a (Pi.single v 1) = a v := by
      rw [height_eq_sum hev, Finset.sum_eq_single v (fun u _ huv => by simp [huv]) (absurd hv)]
      simp
    have hden : a v - height a (centre s) ≠ 0 := by
      intro he
      rw [sub_eq_zero] at he
      rw [← he] at hsign
      exact (mul_self_pos.2 (ha v)).not_ge hsign
    set t := a v / (a v - height a (centre s)) with ht
    have ht01 : 0 < t ∧ t ≤ 1 := by
      rcases (ha v).lt_or_gt with hneg | hpos
      · have hc0 : 0 ≤ height a (centre s) := nonneg_of_mul_nonpos_left hsign hneg
        exact ⟨div_pos_of_neg_of_neg hneg (by linarith),
          (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
      · have hc0 : height a (centre s) ≤ 0 := by
          by_contra hcon
          exact (mul_pos (lt_of_not_ge hcon) hpos).not_ge hsign
        exact ⟨div_pos hpos (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    refine ⟨t • centre s + (1 - t) • Pi.single v 1, ⟨fun u hu => ?_, fun u => ?_, ?_⟩,
      fun u hu => ?_, ?_⟩
    · simp [centre_of_notMem hu, hev.1 u hu]
    · exact add_nonneg (mul_nonneg ht01.1.le (hc.2.1 u))
        (mul_nonneg (sub_nonneg.2 ht01.2) (hev.2.1 u))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hc.2.2, hev.2.2]
      ring
    · refine add_pos_of_pos_of_nonneg (mul_pos ht01.1 ?_)
        (mul_nonneg (sub_nonneg.2 ht01.2) (hev.2.1 u))
      rw [centre_of_mem hu]
      exact inv_pos.2 (by exact_mod_cast hs.card_pos)
    · rw [height_affine_comb hc hev ht01.1.le ht01.2, hev0, ht]
      field_simp
      ring
  rcases le_total 0 (height a (centre s)) with h0 | h0
  · exact key u hu (mul_nonpos_of_nonneg_of_nonpos h0 hau.le)
  · exact key v hv (mul_nonpos_of_nonpos_of_nonneg h0 hav.le)

/-- An edge meets the level at most once. -/
theorem subsingleton_levelSet_inter_cell (ha : ∀ v, a v ≠ 0) (hF : F.card ≤ 2) :
    (levelSet T a ∩ cell F).Subsingleton := by
  classical
  rintro p ⟨⟨-, hp0⟩, hp⟩ q ⟨⟨-, hq0⟩, hq⟩
  obtain ⟨⟨u, hu, hau⟩, v, hv, hav⟩ := exists_neg_pos_of_height_eq_zero ha hp hp0
  have huv : u ≠ v := fun h => (hau.trans hav).ne (congrArg a h)
  have hFe : F = {u, v} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv))
    (by rw [Finset.card_pair huv]; exact hF)).symm
  subst hFe
  have hval : ∀ r ∈ cell ({u, v} : Finset V), height a r = 0 →
      r u * (a u - a v) = -a v ∧ r u + r v = 1 := fun r hr hr0 => by
    have h1 : r u + r v = 1 := (Finset.sum_pair huv).symm.trans hr.2.2
    rw [height_eq_sum hr, Finset.sum_pair huv] at hr0
    refine ⟨?_, h1⟩
    have h2 : r v = 1 - r u := by linarith
    rw [h2] at hr0
    linarith [show r u * (a u - a v) = r u * a u - r u * a v from mul_sub _ _ _,
      show (1 - r u) * a v = a v - r u * a v by ring]
  obtain ⟨hpu, hp1⟩ := hval p hp hp0
  obtain ⟨hqu, hq1⟩ := hval q hq hq0
  have hu' : p u = q u := mul_right_cancel₀ (sub_ne_zero.2 (hau.trans hav).ne)
    (hpu.trans hqu.symm)
  funext r
  by_cases hru : r = u
  · rw [hru, hu']
  by_cases hrv : r = v
  · rw [hrv]
    linarith
  rw [hp.1 r (by simp [hru, hrv]), hq.1 r (by simp [hru, hrv])]

/-- The level in a triangle with one vertex on its side is a segment. -/
theorem isArcPiece_of_lone [DecidableEq V] {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hsj : a i * a j < 0) (hsk : a i * a k < 0) (hsub : cell {i, j, k} ⊆ polyhedron T) :
    IsArcPiece {i, j, k} (levelSet T a ∩ cell {i, j, k}) := by
  have hsum : ∀ r : V → ℝ, ∑ v ∈ ({i, j, k} : Finset V), r v = r i + (r j + r k) := fun r => by
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
  -- the coordinates of the two ends
  set P := a i / (a i - a j) with hP
  set Q := a i / (a i - a k) with hQ
  have hi : a i ≠ 0 := left_ne_zero_of_mul hsj.ne
  have hdj : a i - a j ≠ 0 := fun h => (mul_self_pos.2 hi).not_gt (by
    rw [sub_eq_zero] at h
    nth_rewrite 2 [h]
    exact hsj)
  have hdk : a i - a k ≠ 0 := fun h => (mul_self_pos.2 hi).not_gt (by
    rw [sub_eq_zero] at h
    nth_rewrite 2 [h]
    exact hsk)
  have hbound : ∀ x : ℝ, a i * x < 0 → a i - x ≠ 0 →
      0 < a i / (a i - x) ∧ a i / (a i - x) < 1 := fun x hx hd => by
    rcases hi.lt_or_gt with hneg | hpos
    · have : 0 < x := pos_of_mul_neg_right hx hneg.le
      exact ⟨div_pos_of_neg_of_neg hneg (by linarith),
        (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
    · have : x < 0 := neg_of_mul_neg_right hx hpos.le
      exact ⟨div_pos hpos (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  obtain ⟨hP0, hP1⟩ := hbound (a j) hsj hdj
  obtain ⟨hQ0, hQ1⟩ := hbound (a k) hsk hdk
  rw [← hP] at hP0 hP1
  rw [← hQ] at hQ0 hQ1
  let γ : ℝ → V → ℝ := fun t =>
    Pi.single i (1 - (1 - t) * P - t * Q) + (Pi.single j ((1 - t) * P) + Pi.single k (t * Q))
  have γi : ∀ t, γ t i = 1 - (1 - t) * P - t * Q := fun t => by
    simp [γ, hij, hik]
  have γj : ∀ t, γ t j = (1 - t) * P := fun t => by simp [γ, hij.symm, hjk]
  have γk : ∀ t, γ t k = t * Q := fun t => by simp [γ, hik.symm, hjk.symm]
  have γo : ∀ t v, v ≠ i → v ≠ j → v ≠ k → γ t v = 0 := fun t v h1 h2 h3 => by
    simp [γ, h1, h2, h3]
  have γipos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < γ t i := fun t ⟨h0, h1⟩ => by
    rw [γi]
    rcases h0.eq_or_lt with rfl | h0
    · linarith
    · have h2 : (1 - t) * P ≤ (1 - t) := mul_le_of_le_one_right (by linarith) hP1.le
      have h3 : t * Q < t := mul_lt_of_lt_one_right h0 hQ1
      linarith
  have γcell : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cell ({i, j, k} : Finset V) := fun t ht => by
    refine ⟨fun v hv => ?_, fun v => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact γo t v hv.1 hv.2.1 hv.2.2
    · by_cases h1 : v = i
      · rw [h1]
        exact (γipos t ht).le
      by_cases h2 : v = j
      · rw [h2, γj]
        exact mul_nonneg (sub_nonneg.2 ht.2) hP0.le
      by_cases h3 : v = k
      · rw [h3, γk]
        exact mul_nonneg ht.1 hQ0.le
      rw [γo t v h1 h2 h3]
    · rw [hsum, γi, γj, γk]
      ring
  have himage : γ '' Icc 0 1 = levelSet T a ∩ cell ({i, j, k} : Finset V) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨⟨hsub (γcell t ht), ?_⟩, γcell t ht⟩
      rw [height_eq_sum (γcell t ht), hsum, γi, γj, γk, hP, hQ]
      field_simp
      ring
    · rintro p ⟨⟨-, hp0⟩, hp⟩
      rw [height_eq_sum hp, hsum] at hp0
      have h1 : p i + (p j + p k) = 1 := (hsum p).symm.trans hp.2.2
      have hpi : p i = 1 - p j - p k := by linarith
      rw [hpi] at hp0
      have hlin : p j / P + p k / Q = 1 := by
        rw [hP, hQ, div_div_eq_mul_div, div_div_eq_mul_div, ← add_div, div_eq_one_iff_eq hi]
        linarith
      have hj0 : 0 ≤ p j / P := div_nonneg (hp.2.1 j) hP0.le
      have hk0 : 0 ≤ p k / Q := div_nonneg (hp.2.1 k) hQ0.le
      have htj : (1 - p k / Q) * P = p j := by
        rw [show 1 - p k / Q = p j / P by linarith, div_mul_cancel₀ _ hP0.ne']
      have htk : p k / Q * Q = p k := div_mul_cancel₀ _ hQ0.ne'
      refine ⟨p k / Q, ⟨hk0, by linarith⟩, funext fun v => ?_⟩
      by_cases h1 : v = i
      · rw [h1, γi, htj, htk, hpi]
      by_cases h2 : v = j
      · rw [h2, γj, htj]
      by_cases h3 : v = k
      · rw [h3, γk, htk]
      rw [γo _ v h1 h2 h3, hp.1 v (by simp [h1, h2, h3])]
  refine ⟨γ, Continuous.continuousOn ?_, fun t _ t' _ h => ?_, himage, inter_subset_right,
    fun t ht => ⟨?_, ?_⟩⟩
  · exact continuous_pi fun v => by
      simp only [γ, Pi.add_apply, Pi.single_apply]
      split_ifs <;> fun_prop
  · have := congrFun h k
    rw [γk, γk] at this
    exact mul_right_cancel₀ hQ0.ne' this
  · rintro ⟨-, v, hv, h0⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact absurd h0 (γipos t ht).ne'
    · rw [γj, mul_eq_zero, or_iff_left hP0.ne', sub_eq_zero] at h0
      exact Or.inr h0.symm
    · rw [γk, mul_eq_zero, or_iff_left hQ0.ne'] at h0
      exact Or.inl h0
  · rintro (rfl | rfl)
    · exact ⟨γcell 0 ht, k, by simp, by rw [γk, zero_mul]⟩
    · exact ⟨γcell 1 ht, j, by simp, by rw [γj, sub_self, zero_mul]⟩

/-- The level in a triangle is empty or one arc. -/
theorem exists_pieces_levelSet (ha : ∀ v, a v ≠ 0) (hF : F.card = 3)
    (hsub : cell F ⊆ polyhedron T) :
    ∃ S : Set (Set (V → ℝ)), S.Finite ∧ (∀ A ∈ S, IsArcPiece F A ∨ IsCirclePiece F A) ∧
      S.PairwiseDisjoint id ∧ ⋃₀ S = levelSet T a ∩ cell F := by
  classical
  rcases (levelSet T a ∩ cell F).eq_empty_or_nonempty with he | ⟨p, ⟨-, hp0⟩, hp⟩
  · exact ⟨∅, finite_empty, by simp, pairwiseDisjoint_empty, by rw [he, sUnion_empty]⟩
  refine ⟨{levelSet T a ∩ cell F}, finite_singleton _, ?_, pairwiseDisjoint_singleton _ _,
    sUnion_singleton _⟩
  simp only [mem_singleton_iff, forall_eq]
  left
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hF
  obtain ⟨⟨u, hu, hau⟩, v, hv, hav⟩ := exists_neg_pos_of_height_eq_zero ha hp hp0
  have hsign : ∀ i j k : V, (a i * a j < 0 ∧ a i * a k < 0) → i ≠ j → i ≠ k → j ≠ k →
      ({x, y, z} : Finset V) = {i, j, k} →
      IsArcPiece {x, y, z} (levelSet T a ∩ cell ({x, y, z} : Finset V)) := fun i j k h h1 h2 h3 e => by
    rw [e] at hsub ⊢
    exact isArcPiece_of_lone h1 h2 h3 h.1 h.2 hsub
  rcases (ha x).lt_or_gt with hx | hx <;> rcases (ha y).lt_or_gt with hy | hy <;>
    rcases (ha z).lt_or_gt with hz | hz
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> linarith
  · exact hsign z x y ⟨mul_neg_of_pos_of_neg hz hx, mul_neg_of_pos_of_neg hz hy⟩ hxz.symm hyz.symm
      hxy (by ext; simp; tauto)
  · exact hsign y x z ⟨mul_neg_of_pos_of_neg hy hx, mul_neg_of_pos_of_neg hy hz⟩ hxy.symm hyz
      hxz (by ext; simp; tauto)
  · exact hsign x y z ⟨mul_neg_of_neg_of_pos hx hy, mul_neg_of_neg_of_pos hx hz⟩ hxy hxz hyz rfl
  · exact hsign x y z ⟨mul_neg_of_pos_of_neg hx hy, mul_neg_of_pos_of_neg hx hz⟩ hxy hxz hyz rfl
  · exact hsign y x z ⟨mul_neg_of_neg_of_pos hy hx, mul_neg_of_neg_of_pos hy hz⟩ hxy.symm hyz
      hxz (by ext; simp; tauto)
  · exact hsign z x y ⟨mul_neg_of_neg_of_pos hz hx, mul_neg_of_neg_of_pos hz hy⟩ hxz.symm hyz.symm
      hxy (by ext; simp; tauto)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> linarith

/-- **Levels become radial**: a bad sphere which is the zero level of an affine interpolation
without zero at a vertex gives a bad sphere which is radial over a trace. -/
theorem exists_isRadialNear_of_levelSet (hT : IsManifoldComplex T) (ha : ∀ v, a v ≠ 0)
    (hc : IsCompact (levelSet T a)) (hint : levelSet T a ⊆ interiorPart T)
    (hbad : IsBadSphere T (levelSet T a)) :
    ∃ S τ, IsBadSphere T S ∧ IsRadialNear T S τ ∧ IsTrace T τ := by
  classical
  -- the new cone points
  let z : Finset V → V → ℝ := fun s =>
    if h : ∃ z ∈ cell s, (∀ v ∈ s, 0 < z v) ∧ height a z = 0 then h.choose else centre s
  have hz : ∀ s : Finset V, s.Nonempty → z s ∈ cell s ∧ ∀ v ∈ s, 0 < z s v := fun s hs => by
    by_cases h : ∃ z ∈ cell s, (∀ v ∈ s, 0 < z v) ∧ height a z = 0
    · simp only [z, dif_pos h]
      exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
    · simp only [z, dif_neg h]
      exact ⟨centre_mem_cell hs, fun v hv => by
        rw [centre_of_mem hv]; exact inv_pos.2 (by exact_mod_cast hs.card_pos)⟩
  have hcpos : ∀ s : Finset V, s.Nonempty → ∀ v ∈ s, 0 < centre s v := fun s hs v hv => by
    rw [centre_of_mem hv]; exact inv_pos.2 (by exact_mod_cast hs.card_pos)
  let φ : Finset V → (V → ℝ) → V → ℝ := fun s => recentre s (centre s) (z s)
  have hne : ∀ s : Finset V, s.card = 3 + 1 → s.Nonempty := fun s hs =>
    Finset.card_pos.1 (by omega)
  have hφ : ∀ s : Finset V, s.card = 3 + 1 → BijOn (φ s) (cell s) (cell s) ∧
      ContinuousOn (φ s) (cell s) ∧ EqOn (φ s) id (rim s) := fun s hs => by
    refine ⟨InvOn.bijOn (f' := recentre s (z s) (centre s))
      ⟨fun w hw => recentre_recentre hw (hcpos s (hne s hs)) (hz s (hne s hs)).2,
        fun w hw => recentre_recentre hw (hz s (hne s hs)).2 (hcpos s (hne s hs))⟩
      (fun w hw => recentre_mem_cell hw (centre_mem_cell (hne s hs)) (hz s (hne s hs)).1
        (hcpos s (hne s hs)))
      (fun w hw => recentre_mem_cell hw (hz s (hne s hs)).1 (centre_mem_cell (hne s hs))
        (hz s (hne s hs)).2), (continuous_recentre _ _ _).continuousOn,
      fun w hw => recentre_of_mem_rim hw (hcpos s (hne s hs))⟩
  obtain ⟨H, hH⟩ := ((isCellHomeo_id 3).extendStep hφ).exists_homeomorph hT.finite_star
    fun t ht => (hT.card_eq t ht).le
  set Z := levelSet T a with hZ
  set S : Set (V → ℝ) := Subtype.val '' (H ⁻¹' (Subtype.val ⁻¹' Z)) with hS
  have hmemS : ∀ p (hp : p ∈ polyhedron T), p ∈ S ↔ (H ⟨p, hp⟩ : V → ℝ) ∈ Z := fun p hp =>
    ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun h => ⟨⟨p, hp⟩, h, rfl⟩⟩
  have hfix : ∀ (w : polyhedron T) (F : Finset V), F.card ≤ 3 → (w : V → ℝ) ∈ cell F →
      H w = w := fun w F hF hw =>
    Subtype.ext ((hH w).trans (extendStep_of_card_le hw hF))
  refine ⟨S, Z ∩ skeleton T 3, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- badness is kept by homeomorphisms of the polyhedron
    obtain ⟨c, hco, hcS, hcb⟩ := hbad
    refine ⟨H.symm ∘ c, H.symm.isOpenEmbedding.comp hco, ?_, fun hb => hcb ?_⟩
    · rw [hS, ← hcS, preimage_image_eq _ Subtype.val_injective,
        show (fun x => (H.symm ∘ c) (x, 0)) = H.symm ∘ fun x => c (x, 0) from rfl,
        range_comp H.symm, Homeomorph.image_symm]
    · refine (Manifold3.Transport.boundsBall_image_iff H.symm).1 ?_
      rwa [← range_comp]
  · -- the skeleton is fixed
    ext p
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, F, hF, hFT, hqF⟩
      rw [mem_preimage, hfix q F hF hqF] at hq
      exact ⟨hq, F, hF, hFT, hqF⟩
    · rintro ⟨hpZ, F, hF, hFT, hpF⟩
      refine ⟨(hmemS p hpZ.1).2 ?_, F, hF, hFT, hpF⟩
      rwa [hfix ⟨p, hpZ.1⟩ F hF hpF]
  · -- radial on each tetrahedron
    intro s hs
    refine ⟨0, ⟨le_rfl, zero_lt_one⟩, fun t ht x hx => ?_⟩
    have hs4 : s.card = 3 + 1 := hT.card_eq s hs
    have hrad : radial s t x ∈ cell s := radial_mem_cell hx.1 ht.1.le ht.2
    have hpoly : ∀ w ∈ cell s, w ∈ polyhedron T := fun w hw => mem_iUnion₂.2 ⟨s, hs, hw⟩
    have himage : φ s (radial s t x) = t • x + (1 - t) • z s := by
      simp only [φ, recentre, shareFrom_centre, radius_radial (hne s hs4) ht.1.le,
        radius_eq_one_of_mem_rim hx, mul_one]
      simp only [radial, smul_sub]
      abel
    rw [hmemS _ (hpoly _ hrad), hH,
      extendStep_of_card_eq (hφ s hs4).2.2 hrad hs4, himage]
    have hskel : x ∈ skeleton T 3 := by
      obtain ⟨hxc, v, hv, h0⟩ := hx
      refine ⟨s.erase v, ?_, ⟨s, hs, Finset.erase_subset _ _⟩,
        mem_cell_of_subset hxc (Finset.erase_subset _ _) fun u hu => ?_⟩
      · rw [Finset.card_erase_of_mem hv]
        omega
      · by_cases huv : u = v
        · rw [huv, h0]
        · exact hxc.1 u fun hus => hu (Finset.mem_erase.2 ⟨huv, hus⟩)
    have hh := height_affine_comb (a := a) hx.1 (hz s (hne s hs4)).1 ht.1.le ht.2
    by_cases hex : ∃ z ∈ cell s, (∀ v ∈ s, 0 < z v) ∧ height a z = 0
    · have hz0 : height a (z s) = 0 := by
        simp only [z, dif_pos hex]
        exact hex.choose_spec.2.2
      have hmem : t • x + (1 - t) • z s ∈ cell s := himage ▸ (hφ s hs4).1.mapsTo hrad
      rw [hz0, mul_zero, add_zero] at hh
      constructor
      · rintro ⟨-, h⟩
        exact ⟨⟨hpoly x hx.1, (mul_eq_zero.1 (hh.symm.trans h)).resolve_left ht.1.ne'⟩, hskel⟩
      · rintro ⟨⟨-, h⟩, -⟩
        exact ⟨hpoly _ hmem, by rw [hh, h, mul_zero]⟩
    · have hnz : ∀ p ∈ cell s, height a p ≠ 0 := fun p hp h =>
        hex (exists_pos_height_eq_zero ha hp h)
      refine iff_of_false (fun h => hnz _ (himage ▸ (hφ s hs4).1.mapsTo hrad) h.2) fun h => hnz x hx.1 h.1.2
  · -- the trace
    have hfinZ : {t : T | ((Subtype.val ⁻¹' cell (t : Finset V) : Set (polyhedron T)) ∩
        Subtype.val ⁻¹' Z).Nonempty}.Finite :=
      (locallyFinite_cell hT.finite_star).finite_nonempty_inter_compact
        (Topology.IsInducing.subtypeVal.isCompact_preimage' hc fun p hp => ⟨⟨p, hp.1⟩, rfl⟩)
    let faces : Set (Finset V) :=
      ⋃ t ∈ {t : T | ((Subtype.val ⁻¹' cell (t : Finset V) : Set (polyhedron T)) ∩
        Subtype.val ⁻¹' Z).Nonempty}, ↑(t : Finset V).powerset
    have hfaces : faces.Finite := hfinZ.biUnion fun t _ => Finset.finite_toSet _
    have hmem : ∀ p ∈ Z, ∀ F : Finset V, (∃ s ∈ T, F ⊆ s) → p ∈ cell F → F ∈ faces := by
      rintro p hp F ⟨s, hs, hFs⟩ hpF
      exact mem_iUnion₂.2 ⟨⟨s, hs⟩, ⟨⟨p, hp.1⟩, cell_mono hFs hpF, hp⟩,
        Finset.mem_powerset.2 hFs⟩
    refine ⟨?_, inter_subset_right, inter_subset_left.trans hint, ?_, ?_, ?_⟩
    · have heq : Z ∩ skeleton T 3 =
          ⋃ F ∈ faces ∩ {F | F.card ≤ 3 ∧ ∃ s ∈ T, F ⊆ s}, Z ∩ cell F := by
        ext p
        rw [mem_iUnion₂]
        exact ⟨fun ⟨hp, F, hF, hFT, hpF⟩ => ⟨F, ⟨hmem p hp F hFT hpF, hF, hFT⟩, hp, hpF⟩,
          fun ⟨F, ⟨_, hF, hFT⟩, hp, hpF⟩ => ⟨hp, F, hF, hFT, hpF⟩⟩
      rw [heq]
      exact (hfaces.subset inter_subset_left).isCompact_biUnion fun F _ =>
        hc.inter_right (isClosed_cell F)
    · rintro p ⟨hp, F, -, -, hpF⟩ v hv
      have hvF : v ∈ F := by
        by_contra h
        simp [hpF.1 v h] at hv
      have hall : ∀ u ∈ F, u ≠ v → p u = 0 := fun u hu huv => by
        have h1 : ∑ r ∈ F.erase v, p r = 0 := by
          have := Finset.add_sum_erase F p hvF
          rw [hpF.2.2, hv] at this
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hpF.2.1 r).1 h1 u
          (Finset.mem_erase.2 ⟨huv, hu⟩)
      have h0 := hp.2
      rw [height_eq_sum hpF, Finset.sum_eq_single v (fun u hu huv => by simp [hall u hu huv])
        (absurd hvF), hv, one_mul] at h0
      exact ha v h0
    · refine ((hfaces.subset inter_subset_left).biUnion
        (s := faces ∩ {F | F.card ≤ 2}) (t := fun F => Z ∩ cell F) fun F hF =>
        (subsingleton_levelSet_inter_cell ha hF.2).finite).subset ?_
      rintro p ⟨⟨hp, -⟩, F, hF, hFT, hpF⟩
      exact mem_iUnion₂.2 ⟨F, ⟨hmem p hp F hFT hpF, hF⟩, hp, hpF⟩
    · rintro F hF ⟨s, hs, hFs⟩
      obtain ⟨P, hP, hPk, hPd, hPu⟩ := exists_pieces_levelSet ha hF fun p hp =>
        mem_iUnion₂.2 ⟨s, hs, cell_mono hFs hp⟩
      refine ⟨P, hP, hPk, hPd, hPu.trans (Set.ext fun p => ?_)⟩
      exact ⟨fun ⟨h, hpF⟩ => ⟨⟨h, F, hF.le, ⟨s, hs, hFs⟩, hpF⟩, hpF⟩,
        fun ⟨⟨h, _⟩, hpF⟩ => ⟨h, hpF⟩⟩

end EquivariantSphere
