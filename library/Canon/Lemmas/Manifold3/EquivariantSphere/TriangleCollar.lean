/-
Straightening arcs in a triangle to chords with radial ends.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Jordan.DiscChords
import Canon.Lemmas.Manifold3.EquivariantSphere.CellHomeo

/-!
# Collared chords in a triangle

A triangle is read as the unit disc by a map which takes the radius to the norm and rays from the
barycentre to radii, so each of its sides becomes an arc shorter than a half circle.  Disjoint arcs
across the triangle, also those with both ends on one side, are carried by a homeomorphism fixing
the boundary onto chords with radial ends.

## Main definitions

* `EquivariantSphere.planeMap`, `EquivariantSphere.discMap`: the triangle as a disc.

## Main results

* `EquivariantSphere.bijOn_discMap`, `EquivariantSphere.discMap_radial`.
* `EquivariantSphere.mem_segment_of_one_le_chordLevel`: the arc cut off by a chord of one side.
* `EquivariantSphere.exists_triangle_collaring`: straightening to collared chords.
-/

open Set Topology Metric ComplexConjugate

noncomputable section

namespace EquivariantSphere

variable {V : Type*}

/-- Three vectors of the plane with sum zero, attached to the vertices of a triangle. -/
def corner (F : Finset V) (v : V) : ℂ :=
  open scoped Classical in
  if h : v ∈ F then
    if (F.equivFin ⟨v, h⟩ : ℕ) = 0 then 1
    else if (F.equivFin ⟨v, h⟩ : ℕ) = 1 then Complex.I else -1 - Complex.I
  else 0

/-- The affine map of a triangle to the plane with the barycentre at zero. -/
def planeMap (F : Finset V) (w : V → ℝ) : ℂ :=
  ∑ v ∈ F, w v • corner F v

/-- The triangle as the disc: the radius becomes the norm, the direction is kept. -/
def discMap (F : Finset V) (w : V → ℝ) : ℂ :=
  (radius F w / ‖planeMap F w‖) • planeMap F w

variable {F e : Finset V} {w z p q x : V → ℝ}

/-- The plane map in the coordinates of the three vertices. -/
theorem exists_planeMap_eq [DecidableEq V] (hF : F.card = 3) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F = {a, b, c} ∧
      ∀ w : V → ℝ, planeMap F w = ⟨w a - w c, w b - w c⟩ := by
  let e : Fin 3 → V := fun i => (F.equivFin.symm (Fin.cast hF.symm i) : F).1
  have hinj : Function.Injective e :=
    Subtype.val_injective.comp (F.equivFin.symm.injective.comp (Fin.cast_injective _))
  have hmem : ∀ i, e i ∈ F := fun i => (F.equivFin.symm (Fin.cast hF.symm i)).2
  have himg : Finset.univ.image e = F := Finset.eq_of_subset_of_card_le
    (fun v hv => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv; exact hmem i)
    (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hF])
  have hcorner : ∀ i : Fin 3, corner F (e i) =
      if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then Complex.I else -1 - Complex.I := fun i => by
    have he : F.equivFin ⟨e i, hmem i⟩ = Fin.cast hF.symm i := by simp [e]
    rw [corner, dif_pos (hmem i), he, Fin.val_cast]
  refine ⟨e 0, e 1, e 2, hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide), ?_,
    fun w => ?_⟩
  · conv_lhs => rw [← himg]
    ext v
    simp [Fin.exists_fin_succ, eq_comm]
  · rw [planeMap, ← Finset.sum_congr himg fun _ _ => rfl,
      Finset.sum_image fun i _ j _ h => hinj h, Fin.sum_univ_three, hcorner, hcorner, hcorner]
    apply Complex.ext <;> simp <;> ring

/-- The barycentre goes to zero. -/
theorem planeMap_centre (hF : F.card = 3) : planeMap F (centre F) = 0 := by
  classical
  obtain ⟨a, b, c, -, -, -, hFabc, h⟩ := exists_planeMap_eq hF
  rw [h, centre_of_mem (by simp [hFabc]), centre_of_mem (by simp [hFabc]),
    centre_of_mem (by simp [hFabc])]
  simp
  rfl

/-- The plane map is linear. -/
theorem planeMap_combination (u t : ℝ) (p q : V → ℝ) :
    planeMap F (u • p + t • q) = u • planeMap F p + t • planeMap F q := by
  simp only [planeMap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

/-- The plane map takes rays to rays. -/
theorem planeMap_radial (hF : F.card = 3) (t : ℝ) (p : V → ℝ) :
    planeMap F (radial F t p) = t • planeMap F p := by
  rw [radial, planeMap_combination, planeMap_centre hF, smul_zero, add_zero]

/-- The plane map is continuous. -/
theorem continuous_planeMap (F : Finset V) : Continuous (planeMap F) := by
  unfold planeMap
  fun_prop

/-- The plane map is injective on the triangle. -/
theorem injOn_planeMap (hF : F.card = 3) : InjOn (planeMap F) (cell F) := fun w hw z hz hwz => by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl, h⟩ := exists_planeMap_eq hF
  rw [h, h, Complex.mk.injEq] at hwz
  have hs : ∀ y ∈ cell ({a, b, c} : Finset V), y a + (y b + y c) = 1 := fun y hy => by
    have := hy.2.2
    rwa [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at this
  have hc : w c = z c := by linarith [hs w hw, hs z hz, hwz.1, hwz.2]
  funext v
  by_cases hv : v ∈ ({a, b, c} : Finset V)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [by linarith [hwz.1], by linarith [hwz.2], hc]
  · rw [hw.1 v hv, hz.1 v hv]

/-- Only the barycentre goes to zero. -/
theorem planeMap_eq_zero_iff (hF : F.card = 3) (hw : w ∈ cell F) :
    planeMap F w = 0 ↔ w = centre F :=
  ⟨fun h => injOn_planeMap hF hw
    (centre_mem_cell (Finset.card_pos.1 (by omega))) (h.trans (planeMap_centre hF).symm),
    fun h => h ▸ planeMap_centre hF⟩

/-- A boundary point does not go to zero. -/
theorem planeMap_ne_zero (hF : F.card = 3) (hp : p ∈ rim F) : planeMap F p ≠ 0 := fun h => by
  have h1 := radius_eq_one_of_mem_rim hp
  have h0 := radius_radial (z := p) (Finset.card_pos.1 (by omega : 0 < F.card)) le_rfl
  rw [show radial F 0 p = centre F by simp [radial], zero_mul] at h0
  rw [(planeMap_eq_zero_iff hF hp.1).1 h, h0] at h1
  exact zero_ne_one h1

/-- The norm of the disc map is the radius. -/
theorem norm_discMap (hF : F.card = 3) (hw : w ∈ cell F) : ‖discMap F w‖ = radius F w := by
  rw [discMap, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg (radius_nonneg hw)]
  by_cases h : planeMap F w = 0
  · have h0 := radius_radial (z := w) (Finset.card_pos.1 (by omega : 0 < F.card)) le_rfl
    rw [show radial F 0 w = centre F by simp [radial], zero_mul] at h0
    rw [h, norm_zero, mul_zero, (planeMap_eq_zero_iff hF hw).1 h, h0]
  · exact div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)

/-- The disc map of a point on a ray. -/
theorem discMap_radial (hF : F.card = 3) (hp : p ∈ rim F) {t : ℝ} (ht : 0 ≤ t) :
    discMap F (radial F t p) = t • discMap F p := by
  rw [discMap, discMap, planeMap_radial hF, radius_radial (Finset.card_pos.1 (by omega)) ht,
    radius_eq_one_of_mem_rim hp, mul_one, norm_smul, Real.norm_of_nonneg ht, smul_smul, smul_smul]
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · congr 1
    field_simp

/-- A boundary point goes to the circle. -/
theorem norm_discMap_rim (hF : F.card = 3) (hp : p ∈ rim F) : ‖discMap F p‖ = 1 :=
  (norm_discMap hF hp.1).trans (radius_eq_one_of_mem_rim hp)

/-- Boundary points with proportional images are equal. -/
theorem eq_of_planeMap_eq_smul (hF : F.card = 3) (hp : p ∈ rim F) (hq : q ∈ rim F) {k : ℝ}
    (hk : 0 ≤ k) (h : planeMap F p = k • planeMap F q) : p = q := by
  rcases le_or_gt k 1 with hk1 | hk1
  · have he : p = radial F k q := injOn_planeMap hF hp.1 (radial_mem_cell hq.1 hk hk1)
      (h.trans (planeMap_radial hF k q).symm)
    have h1 := radius_eq_one_of_mem_rim hp
    rw [he, radius_radial (Finset.card_pos.1 (by omega)) hk, radius_eq_one_of_mem_rim hq,
      mul_one] at h1
    rw [he, h1]
    simp [radial]
  · have he : q = radial F k⁻¹ p := injOn_planeMap hF hq.1
      (radial_mem_cell hp.1 (inv_nonneg.2 hk) (inv_le_one_of_one_le₀ hk1.le))
      (by rw [planeMap_radial hF, h, inv_smul_smul₀ (one_pos.trans hk1).ne'])
    have h1 := radius_eq_one_of_mem_rim hq
    rw [he, radius_radial (Finset.card_pos.1 (by omega)) (inv_nonneg.2 hk),
      radius_eq_one_of_mem_rim hp, mul_one] at h1
    rw [he, h1]
    simp [radial]

/-- The boundary is taken injectively to the circle. -/
theorem injOn_discMap_rim (hF : F.card = 3) : InjOn (discMap F) (rim F) := fun p hp q hq h => by
  simp only [discMap, radius_eq_one_of_mem_rim hp, radius_eq_one_of_mem_rim hq, one_div] at h
  refine eq_of_planeMap_eq_smul hF hp hq (k := ‖planeMap F p‖ * ‖planeMap F q‖⁻¹) (by positivity) ?_
  rw [mul_smul, ← h, smul_inv_smul₀ (norm_ne_zero_iff.2 (planeMap_ne_zero hF hp))]

/-- **The triangle is a disc.** -/
theorem bijOn_discMap (hF : F.card = 3) :
    BijOn (discMap F) (cell F) (closedBall 0 1) := by
  classical
  have hne : F.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨fun w hw => mem_closedBall_zero_iff.2 ((norm_discMap hF hw).trans_le (radius_le_one hw)),
    fun w hw z hz h => ?_, fun y hy => ?_⟩
  · have hr : radius F w = radius F z := by rw [← norm_discMap hF hw, h, norm_discMap hF hz]
    rcases eq_or_ne (radius F w) 0 with h0 | h0
    · rw [eq_centre_of_radius_eq_zero hw h0, eq_centre_of_radius_eq_zero hz (hr ▸ h0)]
    have hpw := rimPoint_mem_rim hw h0
    have hpz := rimPoint_mem_rim hz (hr ▸ h0)
    rw [← radial_rimPoint hw, ← radial_rimPoint hz, discMap_radial hF hpw (radius_nonneg hw),
      discMap_radial hF hpz (radius_nonneg hz), ← hr] at h
    rw [← radial_rimPoint hw, ← radial_rimPoint hz, ← hr,
      injOn_discMap_rim hF hpw hpz (smul_right_injective ℂ h0 h)]
  · rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨centre F, centre_mem_cell hne, by simp [discMap, planeMap_centre hF]⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl, hf⟩ := exists_planeMap_eq hF
    -- a boundary point in the direction of `y`
    set k := min (min y.re y.im) 0
    set S := y.re - k + (y.im - k + -k)
    have hk : k ≤ y.re ∧ k ≤ y.im ∧ k ≤ 0 :=
      ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        min_le_right _ _⟩
    have hS : 0 < S := by
      by_contra hS
      exact hy0 (Complex.ext (by simp only [Complex.zero_re, S] at *; linarith)
        (by simp only [Complex.zero_im, S] at *; linarith))
    let u : V → ℝ := fun v => if v = a then (y.re - k) / S else if v = b then (y.im - k) / S
      else if v = c then -k / S else 0
    have hua : u a = (y.re - k) / S := if_pos rfl
    have hub : u b = (y.im - k) / S := by simp [u, hab.symm]
    have huc : u c = -k / S := by simp [u, hac.symm, hbc.symm]
    have hu : u ∈ rim ({a, b, c} : Finset V) := by
      refine ⟨⟨fun v hv => ?_, fun v => ?_, ?_⟩, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [u, hv.1, hv.2.1, hv.2.2]
      · simp only [u]
        split_ifs <;> first | exact le_rfl | exact div_nonneg (by linarith) hS.le
      · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, hua, hub, huc, ← add_div,
          ← add_div, div_self hS.ne']
      · rcases min_choice (min y.re y.im) 0 with h | h
        · rcases min_choice y.re y.im with h' | h'
          · exact ⟨a, by simp, by simp [hua, k, h.trans h']⟩
          · exact ⟨b, by simp, by simp [hub, k, h.trans h']⟩
        · exact ⟨c, by simp, by simp [huc, k, h]⟩
    have hfu : planeMap {a, b, c} u = S⁻¹ • y := by
      rw [hf, hua, hub, huc]
      apply Complex.ext <;> simp <;> ring
    have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 hy
    refine ⟨radial {a, b, c} ‖y‖ u, radial_mem_cell hu.1 (norm_nonneg y) hy1, ?_⟩
    rw [discMap_radial hF hu (norm_nonneg y), discMap, radius_eq_one_of_mem_rim hu, hfu, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hS.le), smul_smul, smul_smul]
    convert one_smul ℝ y using 2
    have := norm_ne_zero_iff.2 hy0
    field_simp

/-- The disc map is continuous. -/
theorem continuousOn_discMap (hF : F.card = 3) : ContinuousOn (discMap F) (cell F) := by
  intro w hw
  by_cases h : planeMap F w = 0
  · have h0 : radius F w = 0 := by rw [← norm_discMap hF hw]; simp [discMap, h]
    rw [ContinuousWithinAt, show discMap F w = 0 by simp [discMap, h]]
    refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun u hu =>
      (norm_discMap hF hu).le) ?_
    exact h0 ▸ (continuous_radius F).continuousWithinAt
  · exact (((continuous_radius F).continuousWithinAt.div
      (continuous_planeMap F).norm.continuousWithinAt (norm_ne_zero_iff.2 h)).smul
      (continuous_planeMap F).continuousWithinAt)

/-- A side of the triangle lies in its boundary. -/
theorem cell_side_subset_rim (hF : F.card = 3) (he : e ⊆ F) (hec : e.card = 2) :
    cell e ⊆ rim F := fun p hp => by
  obtain ⟨v, hvF, hve⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := e) (t := F) (by omega)
  exact ⟨cell_mono he hp, v, hvF, hp.1 v hve⟩

/-- Two different points of one side are not opposite on the circle. -/
theorem discMap_side_independent (hF : F.card = 3) (he : e ⊆ F) (hec : e.card = 2)
    (hp : p ∈ cell e) (hq : q ∈ cell e) (hne : p ≠ q) :
    (conj (discMap F p) * discMap F q).im ≠ 0 := by
  classical
  have hpr := cell_side_subset_rim hF he hec hp
  have hqr := cell_side_subset_rim hF he hec hq
  intro h
  simp only [discMap, radius_eq_one_of_mem_rim hpr, radius_eq_one_of_mem_rim hqr, one_div] at h
  set P := planeMap F p
  set Q := planeMap F q
  have hP : P ≠ 0 := planeMap_ne_zero hF hpr
  have hQ : Q ≠ 0 := planeMap_ne_zero hF hqr
  have h' : (conj P * Q).im = 0 := by
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal] at h
    rw [show ((‖P‖⁻¹ : ℝ) : ℂ) * conj P * (((‖Q‖⁻¹ : ℝ) : ℂ) * Q) =
      ((‖P‖⁻¹ * ‖Q‖⁻¹ : ℝ) : ℂ) * (conj P * Q) by push_cast; ring, Complex.im_ofReal_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (by simp [hP, hQ])
  have hQP : Q = ((conj P * Q).re / Complex.normSq P) • P := by
    have hn : (Complex.normSq P : ℂ) ≠ 0 := by simp [hP]
    rw [Complex.real_smul, Complex.ofReal_div, show ((conj P * Q).re : ℂ) = conj P * Q from
      Complex.ext rfl (by simp only [Complex.ofReal_im, h']), eq_comm, div_mul_eq_mul_div,
      div_eq_iff hn, ← Complex.mul_conj P]
    ring
  set k := (conj P * Q).re / Complex.normSq P
  rcases le_or_gt 0 k with hk | hk
  · exact hne (eq_of_planeMap_eq_smul hF hqr hpr hk hQP).symm
  · -- otherwise the barycentre lies on the side
    have hk' : 0 < 1 - k := by linarith
    set m := (-k / (1 - k)) • p + (1 / (1 - k)) • q
    have hm : m ∈ cell e := by
      refine ⟨fun v hv => by simp [m, hp.1 v hv, hq.1 v hv], fun v => ?_, ?_⟩
      · simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg (div_nonneg (by linarith) hk'.le) (hp.2.1 v))
          (mul_nonneg (by positivity) (hq.2.1 v))
      · simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hp.2.2, hq.2.2, mul_one, ← add_div]
        rw [div_eq_one_iff_eq hk'.ne']
        ring
    refine planeMap_ne_zero hF (cell_side_subset_rim hF he hec hm) ?_
    rw [planeMap_combination, ← show Q = planeMap F q from rfl, hQP, smul_smul, ← add_smul]
    convert zero_smul ℝ P using 2
    ring

/-- A boundary point seen at level at least one from two points of a side lies between them. -/
theorem mem_segment_of_one_le_chordLevel (hF : F.card = 3) (he : e ⊆ F) (hec : e.card = 2)
    (hp : p ∈ cell e) (hq : q ∈ cell e) (hne : p ≠ q) (hx : x ∈ rim F)
    (h : 1 ≤ Jordan.chordLevel (discMap F p) (discMap F q) (discMap F x)) :
    x ∈ segment ℝ p q := by
  classical
  have hpr := cell_side_subset_rim hF he hec hp
  have hqr := cell_side_subset_rim hF he hec hq
  obtain ⟨α, β, hxe, -, hpos⟩ := Jordan.exists_combination_chordLevel (norm_discMap_rim hF hpr)
    (norm_discMap_rim hF hqr) (discMap_side_independent hF he hec hp hq hne) (discMap F x)
  obtain ⟨hα, hβ⟩ := hpos (norm_discMap_rim hF hx).le h
  simp only [discMap, radius_eq_one_of_mem_rim hpr, radius_eq_one_of_mem_rim hqr,
    radius_eq_one_of_mem_rim hx, one_div, smul_smul] at hxe
  set u := α * ‖planeMap F p‖⁻¹
  set t := β * ‖planeMap F q‖⁻¹
  have hX : ‖planeMap F x‖ ≠ 0 := norm_ne_zero_iff.2 (planeMap_ne_zero hF hx)
  have hu : 0 ≤ u := by positivity
  have ht : 0 ≤ t := by positivity
  have hut : 0 < u + t := by
    refine (add_nonneg hu ht).lt_of_ne fun h0 => ?_
    obtain ⟨hu0, ht0⟩ := (add_eq_zero_iff_of_nonneg hu ht).1 h0.symm
    rw [hu0, ht0, zero_smul, zero_smul, add_zero, smul_eq_zero] at hxe
    exact hxe.elim (inv_ne_zero hX) (planeMap_ne_zero hF hx)
  set m := (u / (u + t)) • p + (t / (u + t)) • q
  have hsum : u / (u + t) + t / (u + t) = 1 := by rw [← add_div, div_self hut.ne']
  have hm : m ∈ segment ℝ p q :=
    ⟨_, _, div_nonneg hu hut.le, div_nonneg ht hut.le, hsum, rfl⟩
  have hme : m ∈ cell e := by
    refine ⟨fun v hv => by simp [m, hp.1 v hv, hq.1 v hv], fun v => ?_, ?_⟩
    · simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (div_nonneg hu hut.le) (hp.2.1 v))
        (mul_nonneg (div_nonneg ht hut.le) (hq.2.1 v))
    · simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp.2.2, hq.2.2, mul_one, hsum]
  refine (eq_of_planeMap_eq_smul hF hx (cell_side_subset_rim hF he hec hme)
    (k := (u + t) * ‖planeMap F x‖) (by positivity) ?_) ▸ hm
  rw [planeMap_combination, smul_add, smul_smul, smul_smul,
    show (u + t) * ‖planeMap F x‖ * (u / (u + t)) = ‖planeMap F x‖ * u by field_simp,
    show (u + t) * ‖planeMap F x‖ * (t / (u + t)) = ‖planeMap F x‖ * t by field_simp,
    mul_smul ‖planeMap F x‖ u, mul_smul ‖planeMap F x‖ t, ← smul_add, ← hxe, smul_inv_smul₀ hX]

/-- **Straightening with radial ends.** Disjoint arcs across a triangle are carried by a
homeomorphism fixing its boundary onto collared chords, and their chords in the disc are
disjoint. -/
theorem exists_triangle_collaring (hF : F.card = 3) {ι : Type*} [Finite ι] {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) {γ : ι → ℝ → V → ℝ} (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (hi : ∀ i, InjOn (γ i) (Icc 0 1)) (hm : ∀ i, MapsTo (γ i) (Icc 0 1) (cell F))
    (hrim : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ rim F ↔ t = 0 ∨ t = 1)
    (hdisj : Pairwise fun i j => Disjoint (γ i '' Icc 0 1) (γ j '' Icc 0 1)) :
    ∃ φ : (V → ℝ) → V → ℝ, BijOn φ (cell F) (cell F) ∧ ContinuousOn φ (cell F) ∧
      EqOn φ id (rim F) ∧
      (∀ i, φ '' (γ i '' Icc 0 1) = cell F ∩ discMap F ⁻¹'
        Jordan.collaredChord r (discMap F (γ i 0)) (discMap F (γ i 1))) ∧
      Pairwise fun i j => Disjoint (segment ℝ (discMap F (γ i 0)) (discMap F (γ i 1)))
        (segment ℝ (discMap F (γ j 0)) (discMap F (γ j 1))) := by
  classical
  have := Fintype.ofFinite ι
  have hne : F.Nonempty := Finset.card_pos.1 (by omega)
  have : Nonempty (V → ℝ) := ⟨0⟩
  have hb := bijOn_discMap hF
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hiff : ∀ w ∈ cell F, discMap F w ∈ ball (0 : ℂ) 1 ↔ w ∉ rim F := fun w hw => by
    rw [mem_ball_zero_iff, norm_discMap hF hw]
    refine ⟨fun h hr => h.ne (radius_eq_one_of_mem_rim hr),
      fun h => (radius_le_one hw).lt_of_ne fun h1 => h ?_⟩
    have := rimPoint_mem_rim hw (by rw [h1]; exact one_ne_zero)
    rwa [← radial_rimPoint hw, h1, show radial F 1 (rimPoint F w) = rimPoint F w by simp [radial]]
  have hend : ∀ i, γ i 0 ∈ rim F ∧ γ i 1 ∈ rim F := fun i =>
    ⟨(hrim i 0 h01).2 (Or.inl rfl), (hrim i 1 h11).2 (Or.inr rfl)⟩
  have hsub : ∀ i, γ i '' Icc 0 1 ⊆ cell F := fun i => (hm i).image_subset
  obtain ⟨g, hg, hgL, hseg⟩ := Jordan.exists_homeomorph_collaredChords Finset.univ hr hr1
    (p := fun i => discMap F (γ i 0)) (q := fun i => discMap F (γ i 1))
    (L := fun i => discMap F '' (γ i '' Icc 0 1))
    (fun i _ => ⟨discMap F ∘ γ i, (continuousOn_discMap hF).comp (hc i) (hm i),
      hb.injOn.comp (hi i) (hm i), image_comp (discMap F) (γ i) _, rfl, rfl⟩)
    (fun i _ => ⟨norm_discMap_rim hF (hend i).1, norm_discMap_rim hF (hend i).2⟩)
    (fun i _ => by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      by_cases hr : γ i t ∈ rim F
      · rcases (hrim i t ht).1 hr with rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
      · exact Or.inl ((hiff _ (hm i ht)).2 hr))
    (fun i _ j _ hij => (hdisj hij).image hb.injOn (hsub i) (hsub j))
  have hgball : MapsTo g (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun y hy => by
    by_cases hy' : y ∈ ball (0 : ℂ) 1
    · exact ball_subset_closedBall (Jordan.mapsTo_of_fix_compl g hg hy')
    · rwa [hg y hy']
  have hgball' : MapsTo g.symm (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun y hy => by
    have hs : ∀ z, z ∉ ball (0 : ℂ) 1 → g.symm z = z := fun z hz =>
      g.injective (by rw [g.apply_symm_apply, hg z hz])
    by_cases hy' : y ∈ ball (0 : ℂ) 1
    · exact ball_subset_closedBall (Jordan.mapsTo_of_fix_compl g.symm hs hy')
    · rwa [hs y hy']
  let inv := Function.invFunOn (discMap F) (cell F)
  have hinv : ∀ y ∈ closedBall (0 : ℂ) 1, inv y ∈ cell F ∧ discMap F (inv y) = y := fun y hy =>
    Function.invFunOn_pos (hb.surjOn hy)
  have hinvc : ContinuousOn inv (closedBall 0 1) :=
    hb.image_eq ▸ Jordan.continuousOn_invFunOn (isCompact_cell F) (continuousOn_discMap hF) hb.injOn
  let φ : (V → ℝ) → V → ℝ := fun w => inv (g (discMap F w))
  have hφ : ∀ w ∈ cell F, φ w ∈ cell F ∧ discMap F (φ w) = g (discMap F w) := fun w hw =>
    hinv _ (hgball (hb.mapsTo hw))
  refine ⟨φ, ⟨fun w hw => (hφ w hw).1, fun w hw z hz h => ?_, fun w hw => ?_⟩, ?_, fun w hw => ?_,
    fun i => ?_, fun i j hij => hseg i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩
  · refine hb.injOn hw hz (g.injective ?_)
    rw [← (hφ w hw).2, h, (hφ z hz).2]
  · obtain ⟨hz, hze⟩ := hinv _ (hgball' (hb.mapsTo hw))
    refine ⟨_, hz, hb.injOn (hφ _ hz).1 hw ?_⟩
    rw [(hφ _ hz).2, hze, g.apply_symm_apply]
  · exact hinvc.comp (g.continuous.comp_continuousOn (continuousOn_discMap hF))
      fun w hw => hgball (hb.mapsTo hw)
  · refine hb.injOn (hφ w hw.1).1 hw.1 ?_
    rw [(hφ w hw.1).2, hg _ (fun h => (hiff w hw.1).1 h hw), id]
  · rw [← hgL i (Finset.mem_univ i)]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(hφ w (hsub i hw)).1, _, mem_image_of_mem _ hw, ((hφ w (hsub i hw)).2).symm⟩
    · rintro ⟨hy, _, ⟨w, hw, rfl⟩, hwy⟩
      exact ⟨w, hw, hb.injOn (hφ w (hsub i hw)).1 hy ((hφ w (hsub i hw)).2.trans hwy)⟩

/-- A collared chord may be read from either end. -/
theorem collaredChord_comm (r : ℝ) (x y : ℂ) :
    Jordan.collaredChord r y x = Jordan.collaredChord r x y := by
  simp only [Jordan.collaredChord, segment_symm ℝ (r • y) (r • x), segment_symm ℝ y (r • y),
    segment_symm ℝ (r • x) x]
  ac_rfl

end EquivariantSphere

end
