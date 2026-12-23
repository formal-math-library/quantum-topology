/-
A finite CW structure on real projective three-space.
-/
import Canon.Lemmas.Manifold3.ProjectiveCover
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# The cells of real projective three-space

Real projective three-space has one cell in each dimension `0`, …, `3`: the points whose last
non-zero homogeneous coordinate is the coordinate of that index.  The cell of dimension `k` sends
a point `x` of the unit ball of `ℝᵏ` to the line through `(x, 1 - ‖x‖, 0, …)`.

## Main results

* `Manifold3.exists_finite_cwComplex_projectiveSpace`: the finite CW structure.
-/

open Metric Set Topology
open scoped Quaternion

noncomputable section

namespace Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The vector `(x, 1 - ‖x‖, 0, …)` of `ℝ⁴` for a point `x` of `ℝᵏ`. -/
def cellVector (k : ℕ) (x : Fin k → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun j => if h : (j : ℕ) < k then x ⟨j, h⟩ else if (j : ℕ) = k then 1 - ‖x‖ else 0

/-- The coordinates of the cell vector. -/
theorem cellVector_apply (k : ℕ) (x : Fin k → ℝ) (j : Fin 4) :
    cellVector k x j =
      if h : (j : ℕ) < k then x ⟨j, h⟩ else if (j : ℕ) = k then 1 - ‖x‖ else 0 :=
  rfl

/-- The cell vector is never zero. -/
theorem cellVector_ne_zero {k : ℕ} (hk : k < 4) (x : Fin k → ℝ) : cellVector k x ≠ 0 := by
  intro h
  have hj : ∀ j, cellVector k x j = 0 := fun j => by rw [h]; rfl
  have hx : x = 0 := funext fun i => by
    have := hj ⟨i, i.2.trans hk⟩
    rwa [cellVector_apply, dif_pos i.2] at this
  have := hj ⟨k, hk⟩
  rw [cellVector_apply, dif_neg (lt_irrefl k), if_pos rfl, hx, norm_zero, sub_zero] at this
  exact one_ne_zero this

/-- The cell vector is continuous in the point. -/
theorem continuous_cellVector (k : ℕ) : Continuous (cellVector k) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  split_ifs
  exacts [continuous_apply _, continuous_const.sub continuous_norm, continuous_const]

/-- The point of projective space of a vector of `ℝ⁴`, a base point for the zero vector. -/
def lineClass (w : EuclideanSpace ℝ (Fin 4)) : SphereQuotient Quaternion.signSubgroup :=
  if h : w = 0 then SphereQuotient.mk _ 1
  else projectiveCover ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h)⟩

/-- A unit vector represents its class. -/
theorem lineClass_coe (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    lineClass (p : EuclideanSpace ℝ (Fin 4)) = projectiveCover p := by
  have hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have h0 : (p : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => by simp [h] at hp
  rw [lineClass, dif_neg h0]
  congr 1
  ext1
  simp [hp]

/-- The class of a unit vector is determined up to a non-zero factor of a representing vector. -/
theorem exists_coe_eq_smul {w : EuclideanSpace ℝ (Fin 4)} (hw : w ≠ 0)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : projectiveCover p = lineClass w) :
    ∃ c : ℝ, c ≠ 0 ∧ (p : EuclideanSpace ℝ (Fin 4)) = c • w := by
  rw [lineClass, dif_neg hw] at h
  rcases projectiveCover_eq_iff.1 h with h' | h'
  · exact ⟨‖w‖⁻¹, inv_ne_zero (norm_ne_zero_iff.2 hw), by rw [← h']⟩
  · refine ⟨-‖w‖⁻¹, neg_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 hw)), ?_⟩
    have h2 : ‖w‖⁻¹ • w = -(p : EuclideanSpace ℝ (Fin 4)) := by
      rw [← coe_neg_sphere, ← h']
    rw [neg_smul, h2, neg_neg]

/-- The class of a vector is continuous off the zero vector. -/
theorem continuousOn_lineClass : ContinuousOn lineClass {(0 : EuclideanSpace ℝ (Fin 4))}ᶜ := by
  rw [continuousOn_iff_continuous_restrict]
  have : Continuous fun w : ({(0 : EuclideanSpace ℝ (Fin 4))}ᶜ : Set _) =>
      projectiveCover ⟨‖(w : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (w : EuclideanSpace ℝ (Fin 4)),
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm w.2)⟩ :=
    contMDiff_projectiveCover.continuous.comp (Continuous.subtype_mk
      (((continuous_norm.comp continuous_subtype_val).inv₀ fun w => norm_ne_zero_iff.2 w.2).smul
        continuous_subtype_val) _)
  refine this.congr fun w => ?_
  rw [Set.restrict_apply, lineClass, dif_neg (mem_compl_singleton_iff.1 w.2)]

/-- The affine coordinates `w j / w k`, pushed into the unit ball. -/
def cellCoord {k : ℕ} (hk : k < 4) (w : EuclideanSpace ℝ (Fin 4)) : Fin k → ℝ :=
  (1 + ‖fun i : Fin k => w ⟨i, i.2.trans hk⟩ / w ⟨k, hk⟩‖)⁻¹ •
    fun i : Fin k => w ⟨i, i.2.trans hk⟩ / w ⟨k, hk⟩

/-- The pushed affine coordinates do not depend on the representing vector. -/
theorem cellCoord_smul {k : ℕ} (hk : k < 4) {c : ℝ} (hc : c ≠ 0)
    (w : EuclideanSpace ℝ (Fin 4)) : cellCoord hk (c • w) = cellCoord hk w := by
  unfold cellCoord
  simp only [PiLp.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

/-- The points whose last non-zero coordinate has index `k`. -/
def cellTarget (k : ℕ) : Set (SphereQuotient Quaternion.signSubgroup) :=
  {y | ∀ p, projectiveCover p = y → (∀ j : Fin 4, k < (j : ℕ) →
    (p : EuclideanSpace ℝ (Fin 4)) j = 0) ∧
      ∃ j : Fin 4, (j : ℕ) = k ∧ (p : EuclideanSpace ℝ (Fin 4)) j ≠ 0}

/-- The coordinates of a representative of a point of projective space. -/
def cellInverse {k : ℕ} (hk : k < 4) (y : SphereQuotient Quaternion.signSubgroup) : Fin k → ℝ :=
  cellCoord hk ((projectiveCover_surjective y).choose : EuclideanSpace ℝ (Fin 4))

/-- The inverse read on a unit vector. -/
theorem cellInverse_projectiveCover {k : ℕ} (hk : k < 4)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    cellInverse hk (projectiveCover p) = cellCoord hk (p : EuclideanSpace ℝ (Fin 4)) := by
  unfold cellInverse
  have hq := (projectiveCover_surjective (projectiveCover p)).choose_spec
  generalize (projectiveCover_surjective (projectiveCover p)).choose = q at hq ⊢
  rcases projectiveCover_eq_iff.1 hq with rfl | rfl
  · rfl
  · rw [coe_neg_sphere, ← neg_one_smul ℝ (q : EuclideanSpace ℝ (Fin 4)),
      cellCoord_smul hk (by norm_num)]

/-- The class of a cell vector of a point of the open ball lies in the open cell. -/
theorem lineClass_cellVector_mem {k : ℕ} (hk : k < 4) {x : Fin k → ℝ} (hx : ‖x‖ < 1) :
    lineClass (cellVector k x) ∈ cellTarget k := by
  intro p hp
  obtain ⟨c, hc, hpc⟩ := exists_coe_eq_smul (cellVector_ne_zero hk x) hp
  refine ⟨fun j hj => ?_, ⟨k, hk⟩, rfl, ?_⟩
  · rw [hpc, PiLp.smul_apply, cellVector_apply, dif_neg (by omega), if_neg (by omega), smul_zero]
  · rw [hpc, PiLp.smul_apply, cellVector_apply, dif_neg (lt_irrefl k), if_pos rfl, smul_eq_mul]
    exact mul_ne_zero hc (by linarith)

/-- A point of an open cell is the class of the cell vector of its coordinates, which lie in the
open ball. -/
theorem cellVector_cellCoord {k : ℕ} (hk : k < 4) {y : SphereQuotient Quaternion.signSubgroup}
    (hy : y ∈ cellTarget k) :
    ‖cellInverse hk y‖ < 1 ∧ lineClass (cellVector k (cellInverse hk y)) = y := by
  obtain ⟨p, rfl⟩ := projectiveCover_surjective y
  rw [cellInverse_projectiveCover]
  obtain ⟨hz, j, hj, hne⟩ := hy p rfl
  obtain rfl : j = ⟨k, hk⟩ := Fin.ext hj
  set q : Fin k → ℝ := fun i =>
    (p : EuclideanSpace ℝ (Fin 4)) ⟨i, i.2.trans hk⟩ / (p : EuclideanSpace ℝ (Fin 4)) ⟨k, hk⟩
    with hq
  have hpos : 0 < 1 + ‖q‖ := by positivity
  have hnorm : ‖cellCoord hk (p : EuclideanSpace ℝ (Fin 4))‖ = ‖q‖ / (1 + ‖q‖) := by
    unfold cellCoord
    rw [← hq, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, div_eq_inv_mul]
  have hlt : ‖cellCoord hk (p : EuclideanSpace ℝ (Fin 4))‖ < 1 := by
    rw [hnorm, div_lt_one hpos]
    linarith
  refine ⟨hlt, ?_⟩
  set c : ℝ := ((1 + ‖q‖) * (p : EuclideanSpace ℝ (Fin 4)) ⟨k, hk⟩)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero (mul_ne_zero hpos.ne' hne)
  have hvec : cellVector k (cellCoord hk (p : EuclideanSpace ℝ (Fin 4))) =
      c • (p : EuclideanSpace ℝ (Fin 4)) := by
    ext i
    rw [PiLp.smul_apply, cellVector_apply, smul_eq_mul, hc]
    split_ifs with h1 h2
    · show ((1 + ‖q‖)⁻¹ • q) ⟨i, h1⟩ = _
      rw [Pi.smul_apply, smul_eq_mul, hq]
      field_simp
    · obtain rfl : i = ⟨k, hk⟩ := Fin.ext h2
      rw [hnorm]
      field_simp
      ring
    · rw [hz i (by omega), mul_zero]
  rw [hvec]
  have hw : c • (p : EuclideanSpace ℝ (Fin 4)) ≠ 0 := smul_ne_zero hc0 fun h => hne (by rw [h]; rfl)
  obtain ⟨r, hr⟩ := projectiveCover_surjective (lineClass (c • (p : EuclideanSpace ℝ (Fin 4))))
  obtain ⟨d, hd, hrd⟩ := exists_coe_eq_smul hw hr
  rw [← hr, projectiveCover_eq_iff]
  have hn : |d * c| = 1 := by
    have := congrArg norm hrd
    rwa [smul_smul, norm_smul, mem_sphere_zero_iff_norm.1 r.2, mem_sphere_zero_iff_norm.1 p.2,
      mul_one, Real.norm_eq_abs, eq_comm] at this
  rcases (abs_eq zero_le_one).1 hn with h1 | h1
  · exact Or.inl (Subtype.ext (by rw [hrd, smul_smul, h1, one_smul]))
  · refine Or.inr (Subtype.ext ?_)
    rw [coe_neg_sphere, hrd, smul_smul, h1, neg_one_smul, neg_neg]

/-- The characteristic map of the cell of dimension `k`. -/
def projectiveCell (k : ℕ) (hk : k < 4) :
    PartialEquiv (Fin k → ℝ) (SphereQuotient Quaternion.signSubgroup) where
  toFun x := lineClass (cellVector k x)
  invFun := cellInverse hk
  source := ball 0 1
  target := cellTarget k
  map_source' _ hx := lineClass_cellVector_mem hk (mem_ball_zero_iff.1 hx)
  map_target' _ hy := mem_ball_zero_iff.2 (cellVector_cellCoord hk hy).1
  right_inv' _ hy := (cellVector_cellCoord hk hy).2
  left_inv' x hx := by
    obtain ⟨p, hp⟩ := projectiveCover_surjective (lineClass (cellVector k x))
    obtain ⟨c, hc, hpc⟩ := exists_coe_eq_smul (cellVector_ne_zero hk x) hp
    rw [← hp, cellInverse_projectiveCover, hpc, cellCoord_smul hk hc]
    have h1 : 0 < 1 - ‖x‖ := by linarith [mem_ball_zero_iff.1 hx]
    have hq : (fun i : Fin k => cellVector k x ⟨i, i.2.trans hk⟩ / cellVector k x ⟨k, hk⟩) =
        (1 - ‖x‖)⁻¹ • x := funext fun i => by
      rw [cellVector_apply, cellVector_apply, dif_pos i.2, dif_neg (lt_irrefl k), if_pos rfl,
        Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    unfold cellCoord
    rw [hq, norm_smul, norm_inv, Real.norm_of_nonneg h1.le, smul_smul]
    convert one_smul ℝ x using 2
    field_simp
    ring

/-- **Real projective three-space has a finite CW structure**, with one cell in each dimension
up to three. -/
theorem exists_finite_cwComplex_projectiveSpace :
    ∃ cw : CWComplex (univ : Set (SphereQuotient Quaternion.signSubgroup)),
      RelCWComplex.Finite (univ : Set (SphereQuotient Quaternion.signSubgroup)) ∧
        ∀ k, Nonempty (cw.cell k ≃ PLift (k < 4)) := by
  have hcell : ∀ {k : ℕ}, k < 4 → ∀ y ∈ cellTarget k, ∀ m, y ∈ cellTarget m → m = k := by
    intro k hk y hy m hm
    obtain ⟨p, hp⟩ := projectiveCover_surjective y
    obtain ⟨hz, j, hj, hne⟩ := hy p hp
    obtain ⟨hz', j', hj', hne'⟩ := hm p hp
    rcases lt_trichotomy m k with h | h | h
    · exact absurd (hz' j (by omega)) hne
    · exact h
    · exact absurd (hz j' (by omega)) hne'
  have hcover : ∀ y, ∀ n, n ≤ 4 → (∀ p, projectiveCover p = y → ∀ j : Fin 4, n ≤ (j : ℕ) →
      (p : EuclideanSpace ℝ (Fin 4)) j = 0) → ∃ k, ∃ _ : k < 4, k < n ∧ y ∈ cellTarget k := by
    intro y n
    induction n with
    | zero =>
      intro _ h
      obtain ⟨p, hp⟩ := projectiveCover_surjective y
      have h0 : (p : EuclideanSpace ℝ (Fin 4)) = 0 := by
        ext j
        exact h p hp j (Nat.zero_le _)
      have := mem_sphere_zero_iff_norm.1 p.2
      rw [h0, norm_zero] at this
      exact absurd this zero_ne_one
    | succ n ih =>
      intro hn h
      obtain ⟨p, hp⟩ := projectiveCover_surjective y
      have hsign : ∀ (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (j : Fin 4),
          projectiveCover q = y → ((q : EuclideanSpace ℝ (Fin 4)) j = 0 ↔
            (p : EuclideanSpace ℝ (Fin 4)) j = 0) := fun q j hq => by
        rcases projectiveCover_eq_iff.1 (hq.trans hp.symm) with rfl | rfl
        · exact Iff.rfl
        · simp
      by_cases h0 : (p : EuclideanSpace ℝ (Fin 4)) ⟨n, hn⟩ = 0
      · obtain ⟨k, hk, hkn, hy⟩ := ih (by omega) fun q hq j hj => by
          rcases hj.eq_or_lt with h1 | h1
          · obtain rfl : j = ⟨n, hn⟩ := Fin.ext h1.symm
            exact (hsign q _ hq).2 h0
          · exact h q hq j h1
        exact ⟨k, hk, hkn.trans (Nat.lt_succ_self n), hy⟩
      · exact ⟨n, hn, Nat.lt_succ_self n, fun q hq =>
          ⟨fun j hj => h q hq j hj, ⟨n, hn⟩, rfl, fun h1 => h0 ((hsign q _ hq).1 h1)⟩⟩
  let C : ℕ → Type := fun k => PLift (k < 4)
  refine ⟨CWComplex.mkFinite _ C (fun k i => projectiveCell k i.down)
    (Filter.eventually_atTop.2 ⟨4, fun k hk => ⟨fun i => absurd i.down (by omega)⟩⟩)
    (fun k => by infer_instance) (fun _ _ => rfl)
    (fun k i => (continuousOn_lineClass.comp (continuous_cellVector k).continuousOn
      fun x _ => cellVector_ne_zero i.down x).mono (subset_univ _))
    (fun k i => ?_) ?_ ?_ ?_, CWComplex.finite_mkFinite .., fun k => ⟨Equiv.refl _⟩⟩
  · -- the inverses
    intro y hy
    obtain ⟨p, rfl⟩ := projectiveCover_surjective y
    obtain ⟨-, j, hj, hne⟩ := hy p rfl
    obtain rfl : j = ⟨k, i.down⟩ := Fin.ext hj
    refine ContinuousAt.continuousWithinAt ?_
    show ContinuousAt (cellInverse i.down) _
    rw [ContinuousAt, ← isOpenMap_projectiveCover.map_nhds_eq contMDiff_projectiveCover.continuous.continuousAt,
      Filter.tendsto_map'_iff]
    have hc : ContinuousAt (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        fun l : Fin k => (q : EuclideanSpace ℝ (Fin 4)) ⟨l, l.2.trans i.down⟩ /
          (q : EuclideanSpace ℝ (Fin 4)) ⟨k, i.down⟩) p :=
      continuousAt_pi.2 fun l =>
        (((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val).continuousAt).div
          (((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val).continuousAt) hne
    exact ((((continuousAt_const.add hc.norm).inv₀ (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne').smul hc).congr
      (Filter.Eventually.of_forall fun q => (cellInverse_projectiveCover i.down q).symm)).tendsto
  · -- disjoint
    rintro ⟨k, i⟩ - ⟨k', i'⟩ - hne
    refine Set.disjoint_left.2 ?_
    rintro y ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    have h1 := lineClass_cellVector_mem i.down (mem_ball_zero_iff.1 hx)
    have h2 := lineClass_cellVector_mem i'.down (mem_ball_zero_iff.1 hx')
    have he' : lineClass (cellVector k' x') = lineClass (cellVector k x) := he
    rw [he'] at h2
    obtain rfl : k' = k := hcell i.down _ h1 _ h2
    exact hne (by cases i; cases i'; rfl)
  · -- the frontiers
    intro k i x hx
    rw [mem_sphere_zero_iff_norm] at hx
    have hzero : ∀ p, projectiveCover p = lineClass (cellVector k x) → ∀ j : Fin 4, k ≤ (j : ℕ) →
        (p : EuclideanSpace ℝ (Fin 4)) j = 0 := by
      intro p hp j hj
      obtain ⟨c, -, hpc⟩ := exists_coe_eq_smul (cellVector_ne_zero i.down x) hp
      rw [hpc, PiLp.smul_apply, cellVector_apply, dif_neg (by omega), hx, sub_self]
      simp
    obtain ⟨m, hm, hmk, hy⟩ := hcover _ k i.down.le hzero
    exact mem_iUnion₂.2 ⟨m, hmk, mem_iUnion.2 ⟨⟨hm⟩, cellInverse hm _,
      mem_closedBall_zero_iff.2 (cellVector_cellCoord hm hy).1.le, (cellVector_cellCoord hm hy).2⟩⟩
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨m, hm, -, hy⟩ := hcover y 4 le_rfl fun p _ j hj => absurd j.2 (by omega)
    exact mem_iUnion₂.2 ⟨m, ⟨hm⟩, cellInverse hm _,
      mem_closedBall_zero_iff.2 (cellVector_cellCoord hm hy).1.le, (cellVector_cellCoord hm hy).2⟩

end Manifold3

end
