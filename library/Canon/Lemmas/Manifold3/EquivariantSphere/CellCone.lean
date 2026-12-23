/-
The cone structure of a simplex over its boundary.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.Setting
import Mathlib.Topology.Order.Lattice

/-!
# The cone structure of a simplex

A simplex is the cone over its boundary from its barycentre: its points are
`radial s t p` with `p` on the boundary and `t` between zero and one.  A map of the boundary
extends over the simplex by keeping `t`, compatibly with composition.

## Main definitions

* `EquivariantSphere.radius`, `EquivariantSphere.rimPoint`: the two coordinates of the cone.
* `EquivariantSphere.coneMap`: the extension of a map of the boundary over the simplex.

## Main results

* `EquivariantSphere.coneMap_radial`: the extension commutes with `radial`.
* `EquivariantSphere.continuousOn_coneMap`: the extension is continuous.
-/

open Set Filter Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*}

/-- The share of the way from the barycentre to the boundary. -/
def radius (s : Finset V) (w : V → ℝ) : ℝ :=
  if h : s.Nonempty then s.sup' h fun v => 1 - s.card * w v else 0

/-- The boundary point on the ray through a point of the simplex. -/
def rimPoint (s : Finset V) (w : V → ℝ) : V → ℝ :=
  centre s + (radius s w)⁻¹ • (w - centre s)

/-- The cone of a map of the boundary. -/
def coneMap (s : Finset V) (h : (V → ℝ) → (V → ℝ)) (w : V → ℝ) : V → ℝ :=
  radial s (radius s w) (h (rimPoint s w))

variable {s g : Finset V} {w z : V → ℝ}

/-- A simplex has a vertex. -/
theorem nonempty_of_mem_cell (hw : w ∈ cell s) : s.Nonempty := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp [cell] at hw
  · exact h

/-- A face of a simplex. -/
theorem cell_mono (hsg : s ⊆ g) : cell s ⊆ cell g := fun _ hw =>
  ⟨fun v hv => hw.1 v fun h => hv (hsg h), hw.2.1,
    (Finset.sum_subset hsg fun v _ hv => hw.1 v hv).symm.trans hw.2.2⟩

/-- A point with coordinates supported in a smaller set of vertices lies in the smaller
simplex. -/
theorem mem_cell_of_subset (hw : w ∈ cell g) (hsg : s ⊆ g) (h : ∀ v, v ∉ s → w v = 0) :
    w ∈ cell s :=
  ⟨h, hw.2.1, (Finset.sum_subset hsg fun v _ hv => h v hv).trans hw.2.2⟩

/-- A barycentric coordinate is at most one. -/
theorem le_one_of_mem_cell (hw : w ∈ cell s) (v : V) : w v ≤ 1 := by
  by_cases hv : v ∈ s
  · exact hw.2.2 ▸ Finset.single_le_sum (fun u _ => hw.2.1 u) hv
  · rw [hw.1 v hv]
    exact zero_le_one

/-- A simplex is closed. -/
theorem isClosed_cell (s : Finset V) : IsClosed (cell s) := by
  have h : cell s = (⋂ v ∈ {v | v ∉ s}, {w | w v = 0}) ∩ ((⋂ v, {w | 0 ≤ w v}) ∩
      {w | ∑ v ∈ s, w v = 1}) := by
    ext w
    simp [cell]
  rw [h]
  exact (isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const).inter
    ((isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
      (isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const))

/-- The value of the barycentre at a vertex. -/
theorem centre_of_mem {v : V} (hv : v ∈ s) : centre s v = (s.card : ℝ)⁻¹ :=
  indicator_of_mem (Finset.mem_coe.2 hv) _

/-- The value of the barycentre off the vertices. -/
theorem centre_of_notMem {v : V} (hv : v ∉ s) : centre s v = 0 :=
  indicator_of_notMem (fun h => hv (Finset.mem_coe.1 h)) _

/-- The barycentre lies in the simplex. -/
theorem centre_mem_cell (hs : s.Nonempty) : centre s ∈ cell s := by
  refine ⟨fun v => centre_of_notMem, fun v => ?_, ?_⟩
  · by_cases hv : v ∈ s
    · rw [centre_of_mem hv]
      positivity
    · rw [centre_of_notMem hv]
  · rw [Finset.sum_congr rfl fun v hv => centre_of_mem hv, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (by exact_mod_cast hs.card_pos.ne')]

/-- A point of a ray, seen from the barycentre. -/
theorem radial_eq (s : Finset V) (t : ℝ) (p : V → ℝ) :
    radial s t p = centre s + t • (p - centre s) := by
  simp only [radial, smul_sub, sub_smul, one_smul]
  abel

/-- The radius bounds the deficit of each coordinate. -/
theorem le_radius {v : V} (hv : v ∈ s) : 1 - s.card * w v ≤ radius s w := by
  rw [radius, dif_pos ⟨v, hv⟩]
  exact Finset.le_sup' (fun u => 1 - s.card * w u) hv

/-- The radius is the deficit of some coordinate. -/
theorem exists_eq_radius (hs : s.Nonempty) : ∃ v ∈ s, radius s w = 1 - s.card * w v := by
  rw [radius, dif_pos hs]
  obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_sup' hs fun v => 1 - (s.card : ℝ) * w v
  exact ⟨v, hv, he⟩

/-- The radius depends continuously on the point. -/
theorem continuous_radius (s : Finset V) : Continuous (radius s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [funext fun w => show radius (∅ : Finset V) w = 0 by simp [radius]] using
      continuous_const
  · rw [funext fun w => show radius s w = s.sup' hs fun v => 1 - (s.card : ℝ) * w v from
      dif_pos hs]
    exact continuous_iff_continuousAt.2 fun w => Filter.Tendsto.finset_sup'_nhds_apply hs fun v _ =>
      Continuous.tendsto (by fun_prop) w

/-- The radius is not negative on the simplex. -/
theorem radius_nonneg (hw : w ∈ cell s) : 0 ≤ radius s w := by
  by_contra hneg
  push Not at hneg
  have h : ∑ v ∈ s, (1 - (s.card : ℝ) * w v) < 0 :=
    Finset.sum_neg (fun v hv => (le_radius hv).trans_lt hneg) (nonempty_of_mem_cell hw)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2.2] at h
  simp at h

/-- The radius is at most one on the simplex. -/
theorem radius_le_one (hw : w ∈ cell s) : radius s w ≤ 1 := by
  obtain ⟨v, -, he⟩ := exists_eq_radius (w := w) (nonempty_of_mem_cell hw)
  have : 0 ≤ (s.card : ℝ) * w v := mul_nonneg (Nat.cast_nonneg _) (hw.2.1 v)
  linarith

/-- Only the barycentre has radius zero. -/
theorem eq_centre_of_radius_eq_zero (hw : w ∈ cell s) (h : radius s w = 0) : w = centre s := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast (nonempty_of_mem_cell hw).card_pos
  have hall : ∀ v ∈ s, 1 - (s.card : ℝ) * w v = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonpos fun v hv => (le_radius hv).trans h.le).1 ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw.2.2]
    simp
  funext v
  by_cases hv : v ∈ s
  · rw [centre_of_mem hv]
    field_simp
    linarith [hall v hv]
  · rw [centre_of_notMem hv, hw.1 v hv]

/-- On the boundary the radius is one. -/
theorem radius_eq_one_of_mem_rim (hw : w ∈ rim s) : radius s w = 1 := by
  obtain ⟨hc, v, hv, h0⟩ := hw
  refine (radius_le_one hc).antisymm ?_
  simpa [h0] using le_radius (w := w) hv

/-- The radius of a point of a ray. -/
theorem radius_radial (hs : s.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    radius s (radial s t z) = t * radius s z := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hcoord : ∀ v ∈ s, 1 - (s.card : ℝ) * radial s t z v = t * (1 - s.card * z v) :=
    fun v hv => by
      simp only [radial, Pi.add_apply, Pi.smul_apply, smul_eq_mul, centre_of_mem hv]
      field_simp
      ring
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv, he⟩ := exists_eq_radius (w := radial s t z) hs
    rw [he, hcoord v hv]
    exact mul_le_mul_of_nonneg_left (le_radius hv) ht
  · obtain ⟨v, hv, he⟩ := exists_eq_radius (w := z) hs
    rw [he, ← hcoord v hv]
    exact le_radius hv

/-- The points of a ray to the boundary lie in the simplex. -/
theorem radial_mem_cell (hz : z ∈ cell s) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    radial s t z ∈ cell s := by
  have hc := centre_mem_cell (nonempty_of_mem_cell hz)
  refine ⟨fun v hv => ?_, fun v => ?_, ?_⟩
  · simp [radial, centre_of_notMem hv, hz.1 v hv]
  · simp only [radial, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg h0 (hz.2.1 v)) (mul_nonneg (sub_nonneg.2 h1) (hc.2.1 v))
  · simp only [radial, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hz.2.2, hc.2.2]
    ring

/-- The boundary point of a point other than the barycentre lies on the boundary. -/
theorem rimPoint_mem_rim (hw : w ∈ cell s) (h : radius s w ≠ 0) : rimPoint s w ∈ rim s := by
  have hr : 0 < radius s w := (radius_nonneg hw).lt_of_ne h.symm
  have hs := nonempty_of_mem_cell hw
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hcoord : ∀ v ∈ s, rimPoint s w v =
      (radius s w - (1 - s.card * w v)) / (radius s w * s.card) := fun v hv => by
    simp only [rimPoint, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, centre_of_mem hv]
    field_simp
    ring
  have hoff : ∀ v ∉ s, rimPoint s w v = 0 := fun v hv => by
    simp [rimPoint, centre_of_notMem hv, hw.1 v hv]
  refine ⟨⟨hoff, fun v => ?_, ?_⟩, ?_⟩
  · by_cases hv : v ∈ s
    · rw [hcoord v hv]
      exact div_nonneg (sub_nonneg.2 (le_radius hv)) (by positivity)
    · rw [hoff v hv]
  · simp only [rimPoint, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hw.2.2,
      (centre_mem_cell hs).2.2]
    simp
  · obtain ⟨v, hv, he⟩ := exists_eq_radius (w := w) hs
    exact ⟨v, hv, by rw [hcoord v hv, ← he, sub_self, zero_div]⟩

/-- A point is the point of its ray at its radius. -/
theorem radial_rimPoint (hw : w ∈ cell s) : radial s (radius s w) (rimPoint s w) = w := by
  rw [radial_eq]
  by_cases h : radius s w = 0
  · rw [h, zero_smul, add_zero, eq_centre_of_radius_eq_zero hw h]
  · rw [rimPoint, add_sub_cancel_left, smul_inv_smul₀ h, add_sub_cancel]

/-- The boundary point of a point of a ray. -/
theorem rimPoint_radial (hz : z ∈ rim s) {t : ℝ} (ht : 0 < t) :
    rimPoint s (radial s t z) = z := by
  rw [rimPoint, radius_radial (nonempty_of_mem_cell hz.1) ht.le, radius_eq_one_of_mem_rim hz,
    mul_one, radial_eq, add_sub_cancel_left, inv_smul_smul₀ ht.ne', add_sub_cancel]

variable {h h' : (V → ℝ) → (V → ℝ)}

/-- The cone of a map commutes with `radial`. -/
theorem coneMap_radial (hz : z ∈ rim s) {t : ℝ} (ht : 0 ≤ t) :
    coneMap s h (radial s t z) = radial s t (h z) := by
  rw [coneMap, radius_radial (nonempty_of_mem_cell hz.1) ht, radius_eq_one_of_mem_rim hz, mul_one]
  rcases ht.eq_or_lt with rfl | ht
  · simp [radial]
  · rw [rimPoint_radial hz ht]

/-- On the boundary the cone of a map is the map. -/
theorem coneMap_of_mem_rim (hw : w ∈ rim s) : coneMap s h w = h w := by
  simp [coneMap, rimPoint, radial, radius_eq_one_of_mem_rim hw]

/-- The cone of a map of the boundary maps the simplex to itself. -/
theorem mapsTo_coneMap (hh : MapsTo h (rim s) (rim s)) :
    MapsTo (coneMap s h) (cell s) (cell s) := fun w hw => by
  by_cases hr : radius s w = 0
  · simpa [coneMap, radial, hr] using centre_mem_cell (nonempty_of_mem_cell hw)
  · exact radial_mem_cell (hh (rimPoint_mem_rim hw hr)).1 (radius_nonneg hw) (radius_le_one hw)

/-- Cones compose. -/
theorem coneMap_coneMap (hh : MapsTo h (rim s) (rim s)) (hw : w ∈ cell s) :
    coneMap s h' (coneMap s h w) = coneMap s (h' ∘ h) w := by
  by_cases hr : radius s w = 0
  · have hc : radius s (centre s) = 0 := eq_centre_of_radius_eq_zero hw hr ▸ hr
    simp [coneMap, radial, hr, hc]
  · exact coneMap_radial (hh (rimPoint_mem_rim hw hr)) (radius_nonneg hw)

/-- The cone of the identity is the identity. -/
theorem coneMap_of_eqOn_id (hh : EqOn h id (rim s)) (hw : w ∈ cell s) : coneMap s h w = w := by
  by_cases hr : radius s w = 0
  · simpa [coneMap, radial, hr] using (eq_centre_of_radius_eq_zero hw hr).symm
  · rw [coneMap, hh (rimPoint_mem_rim hw hr), id, radial_rimPoint hw]

/-- The cone of a map continuous on the boundary is continuous on the simplex. -/
theorem continuousOn_coneMap (hh : ContinuousOn h (rim s)) (hm : MapsTo h (rim s) (rim s)) :
    ContinuousOn (coneMap s h) (cell s) := by
  intro w hw
  have hrc : ContinuousOn (radius s) (cell s) := (continuous_radius s).continuousOn
  by_cases hr : radius s w = 0
  · rw [ContinuousWithinAt, show coneMap s h w = centre s by simp [coneMap, radial, hr]]
    refine tendsto_pi_nhds.2 fun v => ?_
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (by simpa [ContinuousWithinAt, hr] using hrc w hw)
    filter_upwards [self_mem_nhdsWithin] with u hu
    by_cases hu0 : radius s u = 0
    · simp [coneMap, radial, hu0]
    · have hu1 := hm (rimPoint_mem_rim hu hu0)
      have hc := centre_mem_cell (nonempty_of_mem_cell hu)
      simp only [coneMap, radial_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        add_sub_cancel_left, Real.norm_eq_abs, abs_mul, abs_of_nonneg (radius_nonneg hu)]
      refine mul_le_of_le_one_right (radius_nonneg hu) (abs_sub_le_iff.2 ⟨?_, ?_⟩)
      · linarith [le_one_of_mem_cell hu1.1 v, hc.2.1 v]
      · linarith [le_one_of_mem_cell hc v, hu1.1.2.1 v]
  · have hcont : ContinuousWithinAt (rimPoint s) (cell s) w :=
      continuousWithinAt_const.add
        (((hrc w hw).inv₀ hr).smul (continuousWithinAt_id.sub continuousWithinAt_const))
    have hne : ∀ᶠ u in 𝓝[cell s] w, rimPoint s u ∈ rim s := by
      filter_upwards [self_mem_nhdsWithin, (hrc w hw).eventually_ne hr] with u hu hu0
      exact rimPoint_mem_rim hu hu0
    exact ((hrc w hw).smul ((hh _ (rimPoint_mem_rim hw hr)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hcont, hne⟩))).add
        ((continuousWithinAt_const.sub (hrc w hw)).smul continuousWithinAt_const)

end EquivariantSphere
