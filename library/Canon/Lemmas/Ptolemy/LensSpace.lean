/-
A lens space triangulated by four tetrahedra with a point of its Ptolemy variety.
-/
import Canon.Lemmas.ExtendedBloch.RegulatorHom
import Canon.Lemmas.FiniteTypeFoundations.BlochWignerHom
import Canon.Lemmas.Ptolemy.CollapseSignsPairing
import Canon.Lemmas.Ptolemy.SixteenCellQuotient
import Canon.Lemmas.Manifold3.SphereCover
import Canon.Manifold.Orientation.ModelChange
import Canon.Ptolemy.Variety

/-!
# A lens space with four tetrahedra

The multiplication by the quaternion `i` permutes the sixteen tetrahedra of the boundary of the
cross polytope. The quotient is the lens space `L(4, 1)`, glued from four tetrahedra in the order
of their vertices, all of one sign. The cross-ratios `-1` form a point of its Ptolemy variety for
every `n`, whose regulator for one subsimplex in each tetrahedron is `π²` modulo `4π²`.

## Main definitions and results

* `Ptolemy.LensSpace.gluing`, `Ptolemy.LensSpace.triangulation`: the triangulation.
* `Ptolemy.LensSpace.exists_hasCollapseSigns_one`: all signs are `1` for one orientation.
* `Ptolemy.LensSpace.logarithm`, `Ptolemy.LensSpace.exp_logarithm_mem`: the point.
* `Ptolemy.LensSpace.sum_regulatorHom_single`: the regulator of its flattenings.
-/

noncomputable section

open Metric Set Topology
open scoped Quaternion Manifold Real

namespace Ptolemy.LensSpace

/-! ### The gluing -/

/-- Four tetrahedra; each face is glued to its partner in the order of the vertices. -/
def gluing : TetrahedralGluing (Fin 4) where
  partner f := (![f.1 - 1, f.1 + 1, f.1 + 1, f.1 - 1] f.2, ![1, 0, 3, 2] f.2)
  vertexMap f := ![Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 2 3] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The gluing preserves the order of the vertices. -/
lemma isOrdered : gluing.IsOrdered := by
  unfold TetrahedralGluing.IsOrdered
  decide

/-- The labels of a tetrahedron of the sixteen-cell: its edge in the plane of the first two
coordinates, and that in the plane of the last two, begin where a quarter turn maps begin to end. -/
def labels (T : SixteenCell.Cell) : Equiv.Perm (Fin 4) :=
  (if T 0 = T 1 then 1 else Equiv.swap 0 1) * if T 2 = T 3 then 1 else Equiv.swap 2 3

/-- The number of quarter turns from the positive quadrant to a given one. -/
def quadrant (a b : Bool) : Fin 4 := cond b (cond a 0 1) (cond a 3 2)

/-- The quarter turn of both planes. -/
def turn (T : SixteenCell.Cell) : SixteenCell.Cell := ![!T 1, T 0, !T 3, T 2]

/-- The orbit of a tetrahedron under the quarter turns. -/
def orbit (T : SixteenCell.Cell) : Fin 4 := quadrant (T 2) (T 3) - quadrant (T 0) (T 1)

/-- The tetrahedron of an orbit with its first edge in the positive quadrant. -/
def lift : Fin 4 → SixteenCell.Cell :=
  ![![true, true, true, true], ![true, true, false, true], ![true, true, false, false],
    ![true, true, true, false]]

/-- The unit quaternion `i`. -/
def unitI : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨(Complex.I : ℂ), by
    have h := Quaternion.normSq_eq_norm_mul_self ((Complex.I : ℂ) : ℍ[ℝ])
    rw [Quaternion.normSq_def'] at h
    simp only [Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
      Quaternion.imK_coeComplex, Complex.I_re, Complex.I_im] at h
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg ((Complex.I : ℂ) : ℍ[ℝ])]⟩

lemma unitI_pow_four : unitI ^ 4 = 1 :=
  Subtype.ext ((map_pow Quaternion.ofComplex Complex.I 4).symm.trans (by simp))

instance : Finite (Subgroup.zpowers unitI) :=
  (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, unitI_pow_four⟩).finite_zpowers

/-- The multiplication by `i` turns the tetrahedra and keeps the labels. -/
lemma toQuaternion_turn (T : SixteenCell.Cell) (x : stdSimplex ℝ (Fin 4)) :
    SixteenCell.toQuaternion (SixteenCell.point labels ⟨turn T, x⟩) =
      unitI * SixteenCell.toQuaternion (SixteenCell.point labels ⟨T, x⟩) := by
  have hs : ∀ b, SixteenCell.sgn (!b) = -SixteenCell.sgn b := fun b => by
    cases b <;> simp [SixteenCell.sgn]
  have hl : (labels (turn T)).symm = ![(labels T).symm 1, (labels T).symm 0, (labels T).symm 3,
      (labels T).symm 2] := by revert T; decide
  have hp : SixteenCell.point labels ⟨turn T, x⟩ =
      ![-SixteenCell.point labels ⟨T, x⟩ 1, SixteenCell.point labels ⟨T, x⟩ 0,
        -SixteenCell.point labels ⟨T, x⟩ 3, SixteenCell.point labels ⟨T, x⟩ 2] := by
    funext i
    show SixteenCell.sgn (turn T i) * x ((labels (turn T)).symm i) = _
    rw [hl]
    fin_cases i <;> simp [turn, hs, SixteenCell.point]
  rw [hp]
  ext <;> simp [unitI]

lemma toQuaternion_iterate_turn (k : ℕ) (T : SixteenCell.Cell) (x : stdSimplex ℝ (Fin 4)) :
    SixteenCell.toQuaternion (SixteenCell.point labels ⟨turn^[k] T, x⟩) =
      (unitI ^ k : sphere (0 : ℍ[ℝ]) 1) *
        SixteenCell.toQuaternion (SixteenCell.point labels ⟨T, x⟩) := by
  induction k generalizing T with
  | zero => exact (one_mul _).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, toQuaternion_turn, ← mul_assoc, pow_succ]
    rfl

lemma orbit_iterate_turn (k : ℕ) (T : SixteenCell.Cell) : orbit (turn^[k] T) = orbit T := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    revert T
    decide

/-- The sixteen-cell covers the gluing. -/
def covering : SixteenCell.Covering labels (Subgroup.zpowers unitI) gluing where
  orbit := orbit
  lift := lift
  orbit_lift := by decide
  exists_turn hq T := by
    obtain ⟨k, rfl⟩ := (isOfFinOrder_iff_pow_eq_one.2
      ⟨4, by norm_num, unitI_pow_four⟩).mem_powers_iff_mem_zpowers.2 hq
    exact ⟨turn^[k] T, orbit_iterate_turn k T, toQuaternion_iterate_turn k T⟩
  exists_lift T := by
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, turn^[k] T = lift (orbit T) := by revert T; decide
    exact ⟨unitI ^ (k : ℕ), pow_mem (Subgroup.mem_zpowers _) _, fun x => by
      rw [← hk]; exact toQuaternion_iterate_turn k T x⟩
  partner_orbit := by decide
  vertexMap_orbit := by decide

/-- The lens space `L(4, 1)`, charted over the half-space. -/
abbrev Space : Type :=
  Manifold.OverHalfSpace 3 (Manifold3.SphereQuotient (Subgroup.zpowers unitI))

/-- The gluing triangulates the lens space, which is its own collapse. -/
def triangulation : gluing.space ≃ₜ BoundaryCollapse Space :=
  covering.triangulation

/-- All tetrahedra have the same sign. -/
lemma eq_of_hasCollapseSigns {o : Manifold.Orientation (𝓡∂ 3) Space} {ε : Fin 4 → ℤ}
    (hε : HasCollapseSigns o gluing triangulation ε) (t : Fin 4) : ε t = ε 0 := by
  have h : ∀ t, ε (t + 1) = ε t := fun t => by
    simpa [gluing] using hε.partner_eq_neg isOrdered (t, 1)
  have h1 := h 0
  have h2 := h 1
  have h3 := h 2
  fin_cases t
  exacts [rfl, h1, h2.trans h1, h3.trans (h2.trans h1)]

/-- For one of the orientations of the lens space all signs are `1`. -/
theorem exists_hasCollapseSigns_one :
    ∃ o : Manifold.Orientation (𝓡∂ 3) Space, HasCollapseSigns o gluing triangulation 1 := by
  let o := Manifold.OverHalfSpace.orientation 3
    (Manifold3.SphereQuotient.orientation (Subgroup.zpowers unitI))
  obtain ⟨ε, hε, -⟩ := existsUnique_hasCollapseSigns_of_compactSpace o gluing triangulation
  rcases hε.eq_one_or_neg_one 0 with h | h
  · obtain rfl : ε = 1 := funext fun t => (eq_of_hasCollapseSigns hε t).trans h
    exact ⟨o, hε⟩
  · obtain rfl : ε = -1 := funext fun t => (eq_of_hasCollapseSigns hε t).trans h
    exact ⟨-o, by simpa using hε.neg_orientation⟩

/-! ### The point of the Ptolemy variety -/

/-- Logarithms of `1, 1, -1, -1`, the numbers at the edges between the two circles. -/
def sheet : Fin 4 → ℂ := ![0, 0, π * Complex.I, π * Complex.I]

/-- Logarithms of the numbers of the point: the edge `0 1` has the number `2`, the edge `2 3` the
number `1`, and every edge is counted with the product of the coordinates at its two ends. -/
def logarithm {n : ℕ} (t : Fin 4) (p : Index n) : ℂ :=
  (p.1 0 * p.1 1 : ℕ) * Complex.log 2 + (p.1 0 * p.1 2 + p.1 1 * p.1 3 : ℕ) * sheet t +
    (p.1 0 * p.1 3 : ℕ) * sheet (t + 1) + (p.1 1 * p.1 2 : ℕ) * sheet (t - 1)

/-- They are equal at identified points. -/
theorem logarithm_glue {n : ℕ} (f : Fin 4 × Fin 4) (p q : Index n) (hp : p.1 f.2 = 0)
    (hq : ∀ k, q.1 (gluing.vertexMap f k) = p.1 k) :
    logarithm f.1 p = logarithm (gluing.partner f).1 q := by
  obtain ⟨t, a⟩ := f
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have h3 := hq 3
  fin_cases a
  · change q.1 1 = _ at h0
    change q.1 0 = _ at h1
    change q.1 2 = _ at h2
    change q.1 3 = _ at h3
    change logarithm t p = logarithm (t - 1) q
    simp [logarithm, h0, h1, h2, h3, show p.1 0 = 0 from hp]
    ring
  · change q.1 1 = _ at h0
    change q.1 0 = _ at h1
    change q.1 2 = _ at h2
    change q.1 3 = _ at h3
    change logarithm t p = logarithm (t + 1) q
    simp [logarithm, h0, h1, h2, h3, show p.1 1 = 0 from hp]
    ring
  · change q.1 0 = _ at h0
    change q.1 1 = _ at h1
    change q.1 3 = _ at h2
    change q.1 2 = _ at h3
    change logarithm t p = logarithm (t + 1) q
    simp [logarithm, h0, h1, h2, h3, show p.1 2 = 0 from hp]
    ring
  · change q.1 0 = _ at h0
    change q.1 1 = _ at h1
    change q.1 3 = _ at h2
    change q.1 2 = _ at h3
    change logarithm t p = logarithm (t - 1) q
    simp [logarithm, h0, h1, h2, h3, show p.1 3 = 0 from hp]
    ring

/-- The entries of the flattening of every subsimplex of a tetrahedron. -/
def entries (t : Fin 4) : ℂ × ℂ :=
  (sheet (t + 1) + sheet (t - 1) - 2 * sheet t, Complex.log 2 - 2 * sheet t)

theorem logarithm_point {n : ℕ} (t : Fin 4) (α : SubsimplexIndex n) :
    logarithm t (α.point 0 3 (by decide)) + logarithm t (α.point 1 2 (by decide)) -
          logarithm t (α.point 0 2 (by decide)) - logarithm t (α.point 1 3 (by decide)) =
        (entries t).1 ∧
      logarithm t (α.point 0 1 (by decide)) + logarithm t (α.point 2 3 (by decide)) -
          logarithm t (α.point 0 2 (by decide)) - logarithm t (α.point 1 3 (by decide)) =
        (entries t).2 := by
  constructor <;>
  · simp [logarithm, entries, SubsimplexIndex.point]
    ring

/-- The two entries are logarithms of `-1` and `2`. -/
theorem exp_entries (t : Fin 4) :
    Complex.exp (entries t).1 = -1 ∧ Complex.exp (entries t).2 = 2 := by
  have h2 : Complex.exp (2 * (π * Complex.I)) = 1 := by
    rw [← mul_assoc]; exact Complex.exp_two_pi_mul_I
  have hl : Complex.exp (Complex.log 2) = 2 := Complex.exp_log two_ne_zero
  fin_cases t <;> simp [entries, sheet, Complex.exp_sub, Complex.exp_pi_mul_I, h2, hl]

/-- The exponentials of the logarithms form a point of the variety. -/
theorem exp_logarithm_mem (n : ℕ) :
    (fun t (p : Index n) => Complex.exp (logarithm t p)) ∈ variety gluing n := by
  refine ⟨isOrdered, fun t p => Complex.exp_ne_zero _,
    fun f p q hp hq => congrArg Complex.exp (logarithm_glue f p q hp hq), fun t α => ?_⟩
  obtain ⟨e₁, e₂⟩ := logarithm_point t α
  simp only [← Complex.exp_add]
  rw [eq_add_of_sub_eq (eq_add_of_sub_eq e₁), eq_add_of_sub_eq (eq_add_of_sub_eq e₂), add_assoc,
    add_assoc, Complex.exp_add, Complex.exp_add (entries t).2, ← add_mul, (exp_entries t).1,
    (exp_entries t).2, show (-1 + 2 : ℂ) = 1 by norm_num, one_mul, add_comm]

lemma dilog_neg_one : Complex.dilog (-1) = -((π : ℂ) ^ 2 / 12) := by
  have hr := Complex.dilog_exp_mul_I_re Real.pi_pos.le (by linarith [Real.pi_pos])
  have hi := Complex.dilog_exp_mul_I_im π
  rw [Complex.exp_pi_mul_I] at hr hi
  rw [Hyperbolic.lobachevsky_pi_div_two, mul_zero] at hi
  refine Complex.ext (hr.trans ?_) (hi.trans ?_)
  · rw [← Complex.ofReal_pow, show (12 : ℂ) = (12 : ℝ) by norm_num, ← Complex.ofReal_div,
      Complex.neg_re, Complex.ofReal_re]
    ring
  · rw [← Complex.ofReal_pow, show (12 : ℂ) = (12 : ℝ) by norm_num, ← Complex.ofReal_div,
      Complex.neg_im, Complex.ofReal_im, neg_zero]

/-- **The value.** The regulators of flattenings with these entries, one for each tetrahedron, have
the sum `π²` modulo `4π²`. -/
theorem sum_regulatorHom_single {w : Fin 4 → ExtendedBloch.Cover} (hw : ∀ t, (w t).1 = entries t) :
    ∑ t, ExtendedBloch.regulatorHom (ExtendedBloch.PreBlochGroup.mk (Finsupp.single (w t) 1)) =
      QuotientAddGroup.mk ((π : ℂ) ^ 2) := by
  have hz : ∀ t, (w t).proj = -1 := fun t => by
    rw [ExtendedBloch.Cover.proj, hw]
    exact (exp_entries t).1
  have hr : ∀ t, ExtendedBloch.regulatorHom (ExtendedBloch.PreBlochGroup.mk
      (Finsupp.single (w t) 1)) = QuotientAddGroup.mk (-((π : ℂ) ^ 2 / 12) +
        (entries t).1 * Complex.log 2 - (entries t).1 * (entries t).2 / 2 - (π : ℂ) ^ 2 / 6) :=
    fun t => by
      rw [ExtendedBloch.regulatorHom_mk, Finsupp.sum_single_index (zero_zsmul _), one_zsmul,
        ExtendedBloch.regulator, hz, hw, dilog_neg_one, show (1 - -1 : ℂ) = 2 by norm_num]
  rw [Finset.sum_congr rfl fun t _ => hr t]
  let q : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2) := QuotientAddGroup.mk' _
  refine (map_sum q _ _).symm.trans (congrArg q ?_)
  simp only [Fin.sum_univ_four, entries, sheet]
  simp
  linear_combination (-2 * (π : ℂ) ^ 2) * Complex.I_sq

/-- The class of `π²` modulo `4π²` has order `4`. -/
theorem zsmul_mk_pi_sq_eq_zero_iff {k : ℤ} :
    k • (QuotientAddGroup.mk ((π : ℂ) ^ 2) : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) = 0 ↔
      4 ∣ k := by
  have hπ : (π : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, ← mul_assoc, mul_left_inj' hπ]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [mul_comm]; exact_mod_cast hm.symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; ring⟩

end Ptolemy.LensSpace

end
