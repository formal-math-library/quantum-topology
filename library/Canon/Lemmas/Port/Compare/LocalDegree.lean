/-
The two forms of local degree one, on punctured balls and on small spheres.
-/
import Canon.Lemmas.Topology.LocalDegreeNormed
import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation

/-!
# Local degree one on punctured balls and on small spheres

`IsOrientationPreservingAt g p` asks for a deformation of `y ↦ g y - g p` on a punctured ball
around `p`, `Port.IsOrientationPreservingAt g p` for one on each small sphere around `p`.  They
agree for maps that are continuous near `p`.

## Main results

* `Port.Compare.portPreservingAt_of_preservingAt`: the punctured-ball form gives the sphere form.
* `Port.Compare.preservingAt_of_portPreservingAt`: for a map continuous near the point, the sphere form
  gives the punctured-ball form.
-/

open Metric Filter Topology Set

namespace Port.Compare

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {p : EuclideanSpace ℝ (Fin n)}

/-- A map of local degree one on a punctured ball has local degree one on all small spheres. -/
theorem portPreservingAt_of_preservingAt (h : _root_.IsOrientationPreservingAt g p) :
    Port.IsOrientationPreservingAt g p := by
  obtain ⟨ε, hε, hF⟩ := h.exists_sphere_homotopy
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  obtain ⟨F, hFc, hFne, hF0, hF1⟩ := hF r hr.1 hr.2
  refine ⟨⟨fun u => ⟨F (0, u), hFne _⟩, (hFc.comp (by fun_prop)).subtype_mk _⟩, hF0, ?_⟩
  have h1 : (ContinuousMap.mk (fun u => (⟨F (0, u), hFne _⟩ :
        {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})) ((hFc.comp (by fun_prop)).subtype_mk _)).Homotopic
      ⟨fun u => ⟨F (1, u), hFne _⟩, (hFc.comp (by fun_prop)).subtype_mk _⟩ :=
    ⟨⟨⟨fun q => ⟨F q, hFne q⟩, hFc.subtype_mk _⟩, fun u => rfl, fun u => rfl⟩⟩
  refine h1.trans (NonvanishingHomotopy.homotopic_of_segment fun t ht u => ?_)
  change (1 - t) • F (1, u) + t • (u : EuclideanSpace ℝ (Fin n)) ≠ 0
  rw [hF1 u, smul_smul, ← add_smul]
  refine smul_ne_zero ?_ (ne_of_mem_sphere u.2 one_ne_zero)
  rcases ht.1.eq_or_lt with h0 | h0
  · simp [← h0, hr.1.ne']
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hr.1.le) h0).ne'

/-- For a map that is continuous near the point, local degree one on all small spheres gives a
deformation on a whole punctured ball. -/
theorem preservingAt_of_portPreservingAt (hc : ∀ᶠ y in 𝓝 p, ContinuousAt g y)
    (h : Port.IsOrientationPreservingAt g p) : _root_.IsOrientationPreservingAt g p := by
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.1 hc
  obtain ⟨a, ha, hab⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 h
  set ε := min δ a with hεdef
  have hε : 0 < ε := lt_min hδ ha
  set r₀ := ε / 2 with hr₀def
  have hr₀ : 0 < r₀ := half_pos hε
  have hr₀ε : r₀ < ε := half_lt_self hε
  obtain ⟨F, hF, ⟨G⟩⟩ := hab (show r₀ ∈ Ioo 0 a from ⟨hr₀, hr₀ε.trans_le (min_le_right _ _)⟩)
  -- the three families: along the radius, the given deformation, and scaling
  have hpos : ∀ y : ↥(ball p ε \ {p}), 0 < ‖(y : EuclideanSpace ℝ (Fin n)) - p‖ := fun y =>
    norm_pos_iff.2 (sub_ne_zero.2 y.2.2)
  have hlt : ∀ y : ↥(ball p ε \ {p}), ‖(y : EuclideanSpace ℝ (Fin n)) - p‖ < ε := fun y =>
    mem_ball_iff_norm.1 y.2.1
  have hdir : ∀ y : ↥(ball p ε \ {p}),
      ‖(y : EuclideanSpace ℝ (Fin n)) - p‖⁻¹ • ((y : EuclideanSpace ℝ (Fin n)) - p) ∈
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun y => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos y).ne']
  have hdirc : Continuous fun y : ↥(ball p ε \ {p}) =>
      ‖(y : EuclideanSpace ℝ (Fin n)) - p‖⁻¹ • ((y : EuclideanSpace ℝ (Fin n)) - p) :=
    (Continuous.inv₀ (by fun_prop) fun y => (hpos y).ne').smul (by fun_prop)
  let dir : C(↥(ball p ε \ {p}), sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ⟨fun y => ⟨_, hdir y⟩, hdirc.subtype_mk hdir⟩
  have hrad : ∀ y : ↥(ball p ε \ {p}), ‖(y : EuclideanSpace ℝ (Fin n)) - p‖ •
      (dir y : EuclideanSpace ℝ (Fin n)) = (y : EuclideanSpace ℝ (Fin n)) - p := fun y =>
    smul_inv_smul₀ (hpos y).ne' _
  let rad : unitInterval × ↥(ball p ε \ {p}) → ℝ := fun q =>
    (1 - (q.1 : ℝ)) * ‖(q.2 : EuclideanSpace ℝ (Fin n)) - p‖ + q.1 * r₀
  have hradmem : ∀ q, rad q ∈ Ioo 0 ε := by
    intro q
    have h0 : (0 : ℝ) ≤ q.1 := q.1.2.1
    have h1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
    constructor
    · change 0 < (1 - (q.1 : ℝ)) * _ + q.1 * r₀
      rcases h0.eq_or_lt with h2 | h2
      · rw [← h2]
        simpa using hpos q.2
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hpos q.2).le) (mul_pos h2 hr₀)
    · have e1 := hlt q.2
      have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e1.le)
      rcases h0.eq_or_lt with h2 | h2
      · change (1 - (q.1 : ℝ)) * _ + q.1 * r₀ < ε
        rw [← h2]
        simpa using e1
      · change (1 - (q.1 : ℝ)) * _ + q.1 * r₀ < ε
        nlinarith [mul_lt_mul_of_pos_left hr₀ε h2]
  have hval : ∀ q : unitInterval × ↥(ball p ε \ {p}),
      g (p + rad q • (dir q.2 : EuclideanSpace ℝ (Fin n))) - g p ≠ 0 := by
    intro q
    obtain ⟨F', hF', -⟩ := hab ⟨(hradmem q).1, (hradmem q).2.trans_le (min_le_right _ _)⟩
    rw [← hF' (dir q.2)]
    exact (F' (dir q.2)).2
  have hgc : Continuous fun q : unitInterval × ↥(ball p ε \ {p}) =>
      g (p + rad q • (dir q.2 : EuclideanSpace ℝ (Fin n))) := by
    rw [continuous_iff_continuousAt]
    intro q
    refine ContinuousAt.comp (g := g) (hδball ?_) (by fun_prop)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hradmem q).1.le,
      norm_eq_of_mem_sphere (dir q.2), mul_one]
    exact (hradmem q).2.trans_le (min_le_left _ _)
  let H₁ : C(unitInterval × ↥(ball p ε \ {p}), {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) :=
    ⟨fun q => ⟨g (p + rad q • (dir q.2 : EuclideanSpace ℝ (Fin n))) - g p, hval q⟩,
      (hgc.sub continuous_const).subtype_mk _⟩
  let φ : C(↥(ball p ε \ {p}), {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) :=
    H₁.comp ⟨fun y => (0, y), by fun_prop⟩
  let ψ : C(↥(ball p ε \ {p}), {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) :=
    ⟨fun y => ⟨(y : EuclideanSpace ℝ (Fin n)) - p, sub_ne_zero.2 y.2.2⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  refine ⟨hc.self_of_nhds, ε, hε, φ, ψ, fun y => ?_, fun y => rfl, ?_⟩
  · change g (p + rad (0, y) • (dir y : EuclideanSpace ℝ (Fin n))) - g p = _
    simp only [rad, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, hrad y,
      add_sub_cancel]
  have e1 : φ.Homotopic (F.comp dir) := by
    refine ⟨⟨H₁, fun y => rfl, fun y => Subtype.ext ?_⟩⟩
    change g (p + rad (1, y) • (dir y : EuclideanSpace ℝ (Fin n))) - g p = (F (dir y) : _)
    simp only [rad, hF (dir y), Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  have e2 : (F.comp dir).Homotopic ((Port.sphereToPunctured n).comp dir) :=
    ContinuousMap.Homotopic.comp ⟨G⟩ (ContinuousMap.Homotopic.refl dir)
  refine e1.trans (e2.trans (NonvanishingHomotopy.homotopic_of_segment fun t ht y => ?_))
  change (1 - t) • (dir y : EuclideanSpace ℝ (Fin n)) +
    t • ((y : EuclideanSpace ℝ (Fin n)) - p) ≠ 0
  rw [← hrad y, smul_smul, ← add_smul]
  refine smul_ne_zero ?_ (ne_of_mem_sphere (dir y).2 one_ne_zero)
  rcases ht.1.eq_or_lt with h0 | h0
  · simp [← h0]
  · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 ht.2) (mul_pos h0 (hpos y))).ne'

end Port.Compare
