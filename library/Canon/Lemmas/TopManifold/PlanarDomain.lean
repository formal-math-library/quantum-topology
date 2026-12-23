/-
Round planar domains: a closed disc with finitely many round holes is a surface with boundary.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.Manifold3.HeegaardManifold

/-!
# Round planar domains

A subset of the complex plane that, near each of its points, is a closed round disc or the
complement of an open round disc is a surface with boundary, and its boundary points are the
points on the circles.  This applies to a closed disc with finitely many round holes whose closed
discs are pairwise disjoint and lie in the open disc, conditions stated on the centres and the
radii; the product of such a domain with the circle is a three-manifold whose boundary consists of
the tori over the circles.

## Main results

* `TopManifold.mem_boundary_iff_of_forall_mem_iff_norm_sub_le`,
  `TopManifold.mem_boundary_iff_of_forall_mem_iff_le_norm_sub`: the local statements, for a set
  that is a closed disc, or the complement of an open disc, near a point.
* `TopManifold.isTopologicalManifold_of_roundHoles`, `TopManifold.boundary_of_roundHoles`: a closed
  disc with finitely many round holes is a surface, with the circles as boundary.
* `TopManifold.isTopologicalManifold_prod_circle_of_roundHoles`,
  `TopManifold.boundary_prod_circle_of_roundHoles`: its product with the circle is a
  three-manifold, with the tori over the circles as boundary.
-/

open Set Metric Topology

namespace TopManifold

variable {S : Set ℂ}

/-- Near a point around which the set `S` is the closed disc of centre `a` and radius `r`, there is
a partial homeomorphism of `S` to the closed unit disc, the restriction of `w ↦ (w - a) / r`. -/
theorem exists_closedBall_chart_of_forall_mem_iff_norm_sub_le (z : S) {a : ℂ} {r : ℝ}
    (hr : 0 < r) {U : Set ℂ} (hU : IsOpen U) (hzU : (z : ℂ) ∈ U)
    (h : ∀ w ∈ U, w ∈ S ↔ ‖w - a‖ ≤ r) :
    ∃ Φ : OpenPartialHomeomorph S (closedBall (0 : ℂ) 1), z ∈ Φ.source ∧
      ‖(Φ z : ℂ)‖ = ‖(z : ℂ) - a‖ / r := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hb₀ : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hV : IsOpen {u : ℂ | a + r * u ∈ U} := hU.preimage (by fun_prop)
  have hnorm : ∀ w : ℂ, ‖(w - a) / r‖ = ‖w - a‖ / r := fun w => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hback : ∀ w : ℂ, a + r * ((w - a) / r) = w := fun w => by
    field_simp
    ring
  have hf : ∀ w : ℂ, w ∈ S → w ∈ U →
      (w - a) / r ∈ closedBall (0 : ℂ) 1 ∧ (w - a) / r ∈ {u : ℂ | a + r * u ∈ U} := by
    intro w hw hwU
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, hnorm, div_le_one hr]
      exact (h w hwU).1 hw
    · rw [mem_ofPred_eq, hback]
      exact hwU
  have hg : ∀ u : ℂ, u ∈ closedBall (0 : ℂ) 1 → u ∈ {u : ℂ | a + r * u ∈ U} →
      a + r * u ∈ S ∧ a + r * u ∈ U := by
    intro u hu huV
    refine ⟨(h _ huV).2 ?_, huV⟩
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
    nlinarith
  refine ⟨subtypeChart (fun w : ℂ => (w - a) / r) (fun u : ℂ => a + r * u) U
    {u : ℂ | a + r * u ∈ U} z ⟨0, hb₀⟩ hU hV hf hg (fun w _ _ => hback w)
    (fun u _ _ => by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hr0]) (by fun_prop)
    (by fun_prop), hzU, ?_⟩
  rw [subtypeChart_apply hzU, hnorm]

/-- Near a point around which the set `S` is the complement of the open disc of centre `a` and
radius `r`, there is a partial homeomorphism of `S` to the closed unit disc, the restriction of
`w ↦ r / (w - a)`. -/
theorem exists_closedBall_chart_of_forall_mem_iff_le_norm_sub (z : S) {a : ℂ} {r : ℝ}
    (hr : 0 < r) {U : Set ℂ} (hU : IsOpen U) (hzU : (z : ℂ) ∈ U)
    (h : ∀ w ∈ U, w ∈ S ↔ r ≤ ‖w - a‖) :
    ∃ Φ : OpenPartialHomeomorph S (closedBall (0 : ℂ) 1), z ∈ Φ.source ∧
      ‖(Φ z : ℂ)‖ = r / ‖(z : ℂ) - a‖ := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hb₀ : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hgc : ContinuousOn (fun u : ℂ => a + r / u) {u : ℂ | u ≠ 0} :=
    continuousOn_const.add (continuousOn_const.div continuousOn_id fun u hu => hu)
  have hV : IsOpen ({u : ℂ | u ≠ 0} ∩ (fun u : ℂ => a + r / u) ⁻¹' U) :=
    hgc.isOpen_inter_preimage isOpen_ne hU
  have hnorm : ∀ w : ℂ, ‖(r : ℂ) / (w - a)‖ = r / ‖w - a‖ := fun w => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hne : ∀ w : ℂ, w ∈ S → w ∈ U → w - a ≠ 0 := by
    intro w hw hwU
    rw [← norm_pos_iff]
    exact lt_of_lt_of_le hr ((h w hwU).1 hw)
  have hback : ∀ w : ℂ, w - a ≠ 0 → a + r / (r / (w - a)) = w := fun w hw => by
    field_simp
    ring
  have hf : ∀ w : ℂ, w ∈ S → w ∈ U → (r : ℂ) / (w - a) ∈ closedBall (0 : ℂ) 1 ∧
      (r : ℂ) / (w - a) ∈ {u : ℂ | u ≠ 0} ∩ (fun u : ℂ => a + r / u) ⁻¹' U := by
    intro w hw hwU
    have hwa := hne w hw hwU
    refine ⟨?_, div_ne_zero hr0 hwa, ?_⟩
    · rw [mem_closedBall_zero_iff, hnorm, div_le_one (norm_pos_iff.2 hwa)]
      exact (h w hwU).1 hw
    · rw [mem_preimage, hback w hwa]
      exact hwU
  have hg : ∀ u : ℂ, u ∈ closedBall (0 : ℂ) 1 →
      u ∈ {u : ℂ | u ≠ 0} ∩ (fun u : ℂ => a + r / u) ⁻¹' U → a + r / u ∈ S ∧ a + r / u ∈ U := by
    rintro u hu ⟨hu0, huV⟩
    have hu0' : u ≠ 0 := hu0
    refine ⟨(h _ huV).2 ?_, huV⟩
    rw [add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
      le_div_iff₀ (norm_pos_iff.2 hu0')]
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
    nlinarith
  refine ⟨subtypeChart (fun w : ℂ => (r : ℂ) / (w - a)) (fun u : ℂ => a + r / u) U
    ({u : ℂ | u ≠ 0} ∩ (fun u : ℂ => a + r / u) ⁻¹' U) z ⟨0, hb₀⟩ hU hV hf hg
    (fun w hw hwU => hback w (hne w hw hwU)) ?_ ?_ (hgc.mono fun u hu => hu.2.1), hzU, ?_⟩
  · rintro u - ⟨hu0, -⟩
    have hu0' : u ≠ 0 := hu0
    rw [add_sub_cancel_left]
    field_simp
  · refine continuousOn_const.div (by fun_prop) ?_
    rintro w ⟨hw, hwU⟩
    exact hne w hw hwU
  · rw [subtypeChart_apply hzU, hnorm]

/-- Around a point near which the set `S` is the closed disc of centre `a` and radius `r`, the set
`S` has a chart into the closed half-plane. -/
theorem exists_halfSpaceChart_of_forall_mem_iff_norm_sub_le (z : S) {a : ℂ} {r : ℝ}
    (hr : 0 < r) {U : Set ℂ} (hU : IsOpen U) (hzU : (z : ℂ) ∈ U)
    (h : ∀ w ∈ U, w ∈ S ↔ ‖w - a‖ ≤ r) :
    ∃ Φ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), z ∈ Φ.source := by
  obtain ⟨Ψ, hz, -⟩ := exists_closedBall_chart_of_forall_mem_iff_norm_sub_le z hr hU hzU h
  obtain ⟨Φ, hΦ⟩ := Manifold3.exists_complexClosedBall_chart (Ψ z)
  exact ⟨Ψ.trans Φ, hz, hΦ⟩

/-- A point near which the set `S` is the closed disc of centre `a` and radius `r` is a boundary
point of `S` exactly when it lies on the circle. -/
theorem mem_boundary_iff_of_forall_mem_iff_norm_sub_le (z : S) {a : ℂ} {r : ℝ}
    (hr : 0 < r) {U : Set ℂ} (hU : IsOpen U) (hzU : (z : ℂ) ∈ U)
    (h : ∀ w ∈ U, w ∈ S ↔ ‖w - a‖ ≤ r) :
    z ∈ boundary 2 S ↔ ‖(z : ℂ) - a‖ = r := by
  obtain ⟨Ψ, hz, hn⟩ := exists_closedBall_chart_of_forall_mem_iff_norm_sub_le z hr hU hzU h
  rw [← mem_boundary_iff_of_mem_openPartialHomeomorph_source Ψ hz, boundary_complexClosedBall,
    mem_ofPred_eq, hn, div_eq_one_iff_eq hr.ne']

/-- Around a point near which the set `S` is the complement of the open disc of centre `a` and
radius `r`, the set `S` has a chart into the closed half-plane. -/
theorem exists_halfSpaceChart_of_forall_mem_iff_le_norm_sub (z : S) {a : ℂ} {r : ℝ}
    (hr : 0 < r) {U : Set ℂ} (hU : IsOpen U) (hzU : (z : ℂ) ∈ U)
    (h : ∀ w ∈ U, w ∈ S ↔ r ≤ ‖w - a‖) :
    ∃ Φ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), z ∈ Φ.source := by
  obtain ⟨Ψ, hz, -⟩ := exists_closedBall_chart_of_forall_mem_iff_le_norm_sub z hr hU hzU h
  obtain ⟨Φ, hΦ⟩ := Manifold3.exists_complexClosedBall_chart (Ψ z)
  exact ⟨Ψ.trans Φ, hz, hΦ⟩

/-- A point near which the set `S` is the complement of the open disc of centre `a` and radius `r`
is a boundary point of `S` exactly when it lies on the circle. -/
theorem mem_boundary_iff_of_forall_mem_iff_le_norm_sub (z : S) {a : ℂ} {r : ℝ}
    (hr : 0 < r) {U : Set ℂ} (hU : IsOpen U) (hzU : (z : ℂ) ∈ U)
    (h : ∀ w ∈ U, w ∈ S ↔ r ≤ ‖w - a‖) :
    z ∈ boundary 2 S ↔ ‖(z : ℂ) - a‖ = r := by
  obtain ⟨Ψ, hz, hn⟩ := exists_closedBall_chart_of_forall_mem_iff_le_norm_sub z hr hU hzU h
  have hpos : 0 < ‖(z : ℂ) - a‖ := lt_of_lt_of_le hr ((h _ hzU).1 z.2)
  rw [← mem_boundary_iff_of_mem_openPartialHomeomorph_source Ψ hz, boundary_complexClosedBall,
    mem_ofPred_eq, hn, div_eq_one_iff_eq hpos.ne']
  exact eq_comm

/-! ### A closed disc with round holes -/

/-- A closed disc of centre `b` and radius `r` lies in the open disc of centre `a` and radius `R`
when `‖b - a‖ + r < R`. -/
theorem norm_sub_lt_of_norm_sub_le_of_add_lt {a b z : ℂ} {r R : ℝ} (h : ‖b - a‖ + r < R)
    (hz : ‖z - b‖ ≤ r) : ‖z - a‖ < R := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub z b a
  linarith

/-- The closed discs of centres `b`, `b'` and radii `r`, `r'` are disjoint when
`r + r' < ‖b - b'‖`: a point of the first is at distance more than `r'` from `b'`. -/
theorem lt_norm_sub_of_norm_sub_le_of_add_lt {b b' z : ℂ} {r r' : ℝ} (h : r + r' < ‖b - b'‖)
    (hz : ‖z - b‖ ≤ r) : r' < ‖z - b'‖ := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub b z b'
  rw [norm_sub_rev b z] at h1
  linarith

section RoundHoles

variable {J : Type*} [Finite J] {a₀ : ℂ} {R : ℝ} {b : J → ℂ} {r : J → ℝ}

/-- The local form of a closed disc with finitely many round holes, whose closed discs are
pairwise disjoint and lie in the open disc: each point has a chart into the closed half-plane, and
it is a boundary point exactly when it lies on one of the circles. -/
theorem exists_halfSpaceChart_and_mem_boundary_iff_of_roundHoles (hR : 0 < R) (hr : ∀ j, 0 < r j)
    (hS : ∀ z, z ∈ S ↔ ‖z - a₀‖ ≤ R ∧ ∀ j, r j ≤ ‖z - b j‖)
    (hin : ∀ j, ‖b j - a₀‖ + r j < R) (hdisj : ∀ j k, j ≠ k → r j + r k < ‖b j - b k‖) (z : S) :
    (∃ Φ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), z ∈ Φ.source) ∧
      (z ∈ boundary 2 S ↔ ‖(z : ℂ) - a₀‖ = R ∨ ∃ j, ‖(z : ℂ) - b j‖ = r j) := by
  have hz := (hS z).1 z.2
  have hin : ∀ j (w : ℂ), ‖w - b j‖ ≤ r j → ‖w - a₀‖ < R := fun j w hw =>
    norm_sub_lt_of_norm_sub_le_of_add_lt (hin j) hw
  have hdisj : ∀ j k, j ≠ k → ∀ w : ℂ, ‖w - b j‖ ≤ r j → r k < ‖w - b k‖ := fun j k hjk w hw =>
    lt_norm_sub_of_norm_sub_le_of_add_lt (hdisj j k hjk) hw
  have hopen : ∀ j, IsOpen {w : ℂ | r j < ‖w - b j‖} := fun j =>
    isOpen_lt continuous_const (by fun_prop)
  have hopen₀ : IsOpen {w : ℂ | ‖w - a₀‖ < R} := isOpen_lt (by fun_prop) continuous_const
  by_cases h1 : ‖(z : ℂ) - a₀‖ = R
  · -- on the outer circle
    have hU : IsOpen (⋂ j, {w : ℂ | r j < ‖w - b j‖}) := isOpen_iInter_of_finite hopen
    have hzU : (z : ℂ) ∈ ⋂ j, {w : ℂ | r j < ‖w - b j‖} := by
      refine mem_iInter.2 fun j => ?_
      by_contra hj
      exact (hin j z (not_lt.1 hj)).ne h1
    have h : ∀ w ∈ ⋂ j, {w : ℂ | r j < ‖w - b j‖}, w ∈ S ↔ ‖w - a₀‖ ≤ R := by
      intro w hw
      rw [hS]
      exact and_iff_left fun j => (mem_iInter.1 hw j).le
    exact ⟨exists_halfSpaceChart_of_forall_mem_iff_norm_sub_le z hR hU hzU h,
      (mem_boundary_iff_of_forall_mem_iff_norm_sub_le z hR hU hzU h).trans
        ⟨fun h => Or.inl h, fun _ => h1⟩⟩
  by_cases h2 : ∃ j, ‖(z : ℂ) - b j‖ = r j
  · -- on the circle of a hole
    obtain ⟨j, hj⟩ := h2
    have hU : IsOpen ({w : ℂ | ‖w - a₀‖ < R} ∩ ⋂ k, {w : ℂ | k ≠ j → r k < ‖w - b k‖}) := by
      refine hopen₀.inter (isOpen_iInter_of_finite fun k => ?_)
      by_cases hk : k = j
      · simp [hk]
      · simpa [hk] using hopen k
    have hzU : (z : ℂ) ∈ {w : ℂ | ‖w - a₀‖ < R} ∩ ⋂ k, {w : ℂ | k ≠ j → r k < ‖w - b k‖} :=
      ⟨hin j z hj.le, mem_iInter.2 fun k hk => hdisj j k (Ne.symm hk) z hj.le⟩
    have h : ∀ w ∈ {w : ℂ | ‖w - a₀‖ < R} ∩ ⋂ k, {w : ℂ | k ≠ j → r k < ‖w - b k‖},
        w ∈ S ↔ r j ≤ ‖w - b j‖ := by
      rintro w ⟨hw₀, hw⟩
      rw [hS]
      constructor
      · exact fun h => h.2 j
      · intro hwj
        refine ⟨le_of_lt hw₀, fun k => ?_⟩
        by_cases hk : k = j
        · rw [hk]
          exact hwj
        · exact (mem_iInter.1 hw k hk).le
    refine ⟨exists_halfSpaceChart_of_forall_mem_iff_le_norm_sub z (hr j) hU hzU h,
      (mem_boundary_iff_of_forall_mem_iff_le_norm_sub z (hr j) hU hzU h).trans
        ⟨fun h => Or.inr ⟨j, h⟩, fun _ => hj⟩⟩
  · -- an interior point
    have h2' : ∀ j, r j < ‖(z : ℂ) - b j‖ := fun j =>
      lt_of_le_of_ne (hz.2 j) fun h => h2 ⟨j, h.symm⟩
    have hU : IsOpen ({w : ℂ | ‖w - a₀‖ < R} ∩ ⋂ j, {w : ℂ | r j < ‖w - b j‖}) :=
      hopen₀.inter (isOpen_iInter_of_finite hopen)
    have hzU : (z : ℂ) ∈ {w : ℂ | ‖w - a₀‖ < R} ∩ ⋂ j, {w : ℂ | r j < ‖w - b j‖} :=
      ⟨lt_of_le_of_ne hz.1 h1, mem_iInter.2 h2'⟩
    have h : ∀ w ∈ {w : ℂ | ‖w - a₀‖ < R} ∩ ⋂ j, {w : ℂ | r j < ‖w - b j‖},
        w ∈ S ↔ ‖w - a₀‖ ≤ R := by
      rintro w ⟨hw₀, hw⟩
      rw [hS]
      exact ⟨fun h => h.1, fun h => ⟨h, fun j => (mem_iInter.1 hw j).le⟩⟩
    refine ⟨exists_halfSpaceChart_of_forall_mem_iff_norm_sub_le z hR hU hzU h,
      (mem_boundary_iff_of_forall_mem_iff_norm_sub_le z hR hU hzU h).trans
        ⟨fun h => Or.inl h, ?_⟩⟩
    rintro (h | h)
    · exact h
    · exact absurd h h2

/-- A closed disc with finitely many round holes, whose closed discs are pairwise disjoint and lie
in the open disc, is a surface with boundary. -/
theorem isTopologicalManifold_of_roundHoles (hR : 0 < R) (hr : ∀ j, 0 < r j)
    (hS : ∀ z, z ∈ S ↔ ‖z - a₀‖ ≤ R ∧ ∀ j, r j ≤ ‖z - b j‖)
    (hin : ∀ j, ‖b j - a₀‖ + r j < R) (hdisj : ∀ j k, j ≠ k → r j + r k < ‖b j - b k‖) :
    IsTopologicalManifold 2 S :=
  isTopologicalManifold_of_forall_exists_chart fun z =>
    (exists_halfSpaceChart_and_mem_boundary_iff_of_roundHoles hR hr hS hin hdisj z).1

/-- The boundary of a closed disc with finitely many round holes, whose closed discs are pairwise
disjoint and lie in the open disc, consists of the outer circle and the circles of the holes. -/
theorem boundary_of_roundHoles (hR : 0 < R) (hr : ∀ j, 0 < r j)
    (hS : ∀ z, z ∈ S ↔ ‖z - a₀‖ ≤ R ∧ ∀ j, r j ≤ ‖z - b j‖)
    (hin : ∀ j, ‖b j - a₀‖ + r j < R) (hdisj : ∀ j k, j ≠ k → r j + r k < ‖b j - b k‖) :
    boundary 2 S = {z : S | ‖(z : ℂ) - a₀‖ = R ∨ ∃ j, ‖(z : ℂ) - b j‖ = r j} := by
  ext z
  exact (exists_halfSpaceChart_and_mem_boundary_iff_of_roundHoles hR hr hS hin hdisj z).2

/-- The product of the circle and a closed disc with finitely many round holes, whose closed discs
are pairwise disjoint and lie in the open disc, is a three-manifold with boundary. -/
theorem isTopologicalManifold_prod_circle_of_roundHoles (hR : 0 < R) (hr : ∀ j, 0 < r j)
    (hS : ∀ z, z ∈ S ↔ ‖z - a₀‖ ≤ R ∧ ∀ j, r j ≤ ‖z - b j‖)
    (hin : ∀ j, ‖b j - a₀‖ + r j < R) (hdisj : ∀ j k, j ≠ k → r j + r k < ‖b j - b k‖) :
    IsTopologicalManifold 3 (S × Circle) :=
  (isTopologicalManifold_of_roundHoles hR hr hS hin hdisj).prod (k := 2) (m := 1)
    exists_chart_circle

/-- The boundary of the product of the circle and a closed disc with finitely many round holes,
whose closed discs are pairwise disjoint and lie in the open disc, consists of the tori over the
outer circle and over the circles of the holes. -/
theorem boundary_prod_circle_of_roundHoles (hR : 0 < R) (hr : ∀ j, 0 < r j)
    (hS : ∀ z, z ∈ S ↔ ‖z - a₀‖ ≤ R ∧ ∀ j, r j ≤ ‖z - b j‖)
    (hin : ∀ j, ‖b j - a₀‖ + r j < R) (hdisj : ∀ j k, j ≠ k → r j + r k < ‖b j - b k‖) :
    boundary 3 (S × Circle) =
      {p : S × Circle | ‖(p.1 : ℂ) - a₀‖ = R ∨ ∃ j, ‖(p.1 : ℂ) - b j‖ = r j} := by
  ext ⟨z, u⟩
  have hz := exists_halfSpaceChart_and_mem_boundary_iff_of_roundHoles hR hr hS hin hdisj z
  have h := mem_boundary_prod_iff (k := 2) (m := 1) (y := z) (x := u) hz.1
    (exists_chart_circle u)
  change (z, u) ∈ boundary 3 (S × Circle) ↔ _ at h
  rw [h, hz.2]
  rfl

end RoundHoles

end TopManifold
