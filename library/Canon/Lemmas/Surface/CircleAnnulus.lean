import Canon.Lemmas.Surface.CircleTrack
import Canon.Lemmas.Surface.TrainTrackTangent

/-!
# Annuli about the unit circle

Closed annuli of the punctured plane about the unit circle have half-plane charts along their
boundary, and a set that holds its radial segments to the circle retracts onto the circle.

## Main results

* `CircleTrack.exists_halfPlane_chart_shell`, `CircleTrack.exists_radial_deformation`.
-/

open Filter Set Topology Real
open scoped InnerProductSpace

noncomputable section

namespace CircleTrack

open AxisTrack Surface.TrackDouble

/-- The points with norm in `[a, b]`. -/
def shell (a b : ℝ) : Set space := {x | a ≤ ‖(x : Plane)‖ ∧ ‖(x : Plane)‖ ≤ b}

/-- The closed annulus around the circle. -/
abbrev annulus : Set space := shell (3 / 4) (5 / 4)

/-- The annulus is the set of points of norm between `3 / 4` and `5 / 4`. -/
theorem image_annulus :
    Subtype.val '' annulus = {q : Plane | 3 / 4 ≤ ‖q‖ ∧ ‖q‖ ≤ 5 / 4} := by
  ext q
  refine ⟨?_, fun h => ⟨⟨q, mem_space_of_norm (by linarith [h.1]) (by linarith [h.2])⟩, h, rfl⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact hx

/-- The annulus is compact. -/
theorem isCompact_annulus : IsCompact annulus := by
  refine IsInducing.subtypeVal.isCompact_iff.2 ?_
  refine (congrArg IsCompact image_annulus).mpr ?_
  refine (isCompact_closedBall (0 : Plane) (5 / 4)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun q hq => ?_
  simpa using hq.2

/-- The circle is interior to the annulus. -/
theorem carrier_subset_interior_annulus : carrier ⊆ interior annulus := fun x hx => by
  refine interior_maximal (s := annulus)
    (t := {y : space | 3 / 4 < ‖(y : Plane)‖ ∧ ‖(y : Plane)‖ < 5 / 4})
    (fun y hy => ⟨hy.1.le, hy.2.le⟩) ((isOpen_lt continuous_const continuous_norm_coe).inter
      (isOpen_lt continuous_norm_coe continuous_const)) ?_
  show 3 / 4 < ‖(x : Plane)‖ ∧ ‖(x : Plane)‖ < 5 / 4
  rw [show ‖(x : Plane)‖ = 1 from hx]
  norm_num

/-- The chart `y ↦ (⟪n', y⟫, s (‖y‖ - r))`, with `n'` the unit normal to the left of the unit
vector `n`. -/
def boundaryChart {n : Plane} (hn : ‖n‖ = 1) {r s : ℝ} (hs : s * s = 1) :
    OpenPartialHomeomorph Plane Plane where
  toFun y := !₂[⟪turnLeft n, y⟫_ℝ, s * (‖y‖ - r)]
  invFun p := √((r + s * p 1) ^ 2 - p 0 ^ 2) • n + p 0 • turnLeft n
  source := {y | 0 < ⟪n, y⟫_ℝ}
  target := {p | |p 0| < r + s * p 1}
  map_source' y hy := by
    have hy : 0 < ⟪n, y⟫_ℝ := hy
    show |⟪turnLeft n, y⟫_ℝ| < r + s * (s * (‖y‖ - r))
    rw [← mul_assoc, hs, one_mul, add_sub_cancel]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg y) ?_
    rw [sq_abs, (decomp hn y).2]
    nlinarith
  map_target' p hp := by
    have hp : |p 0| < r + s * p 1 := hp
    show 0 < ⟪n, _⟫_ℝ
    rw [(combination hn _ _).1]
    exact sqrt_pos.2 (sub_pos.2 (sq_lt_sq.2 (hp.trans_le (le_abs_self _))))
  left_inv' y hy := by
    have hy : 0 < ⟪n, y⟫_ℝ := hy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← mul_assoc, hs, one_mul, add_sub_cancel,
      show ‖y‖ ^ 2 - ⟪turnLeft n, y⟫_ℝ ^ 2 = ⟪n, y⟫_ℝ ^ 2 by rw [(decomp hn y).2]; ring,
      sqrt_sq hy.le]
    exact (decomp hn y).1
  right_inv' p hp := by
    have hp : |p 0| < r + s * p 1 := hp
    have h0 : 0 ≤ r + s * p 1 := (abs_nonneg _).trans hp.le
    obtain ⟨-, hb, hsq⟩ := combination hn √((r + s * p 1) ^ 2 - p 0 ^ 2) (p 0)
    rw [sq_sqrt (sub_nonneg.2 (sq_le_sq.2 (hp.le.trans (le_abs_self _)))), sub_add_cancel,
      pow_left_inj₀ (norm_nonneg _) h0 two_ne_zero] at hsq
    ext i
    fin_cases i
    · simpa using hb
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hsq]
      linear_combination (p 1) * hs
  open_source := isOpen_lt continuous_const (continuous_const.inner continuous_id)
  open_target := isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.abs
    (continuous_const.add (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous))
  continuousOn_toFun := (Surface.TrackDouble.continuous_vec₂
    (continuous_const.inner continuous_id)
    (continuous_const.mul (continuous_norm.sub continuous_const))).continuousOn
  continuousOn_invFun := by
    have h0 : Continuous fun p : Plane => p 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun p : Plane => p 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact ((((continuous_const.add (continuous_const.mul h1)).pow 2).sub (h0.pow 2)).sqrt.smul
      continuous_const |>.add (h0.smul continuous_const)).continuousOn

/-- The second coordinate of a boundary chart is the signed distance to the circle of radius `r`. -/
theorem boundaryChart_apply {n : Plane} (hn : ‖n‖ = 1) {r s : ℝ} (hs : s * s = 1) (y : Plane) :
    boundaryChart hn (r := r) hs y 1 = s * (‖y‖ - r) := by
  simp [boundaryChart]

/-- A frontier point of a shell has a chart that turns the shell into a half-plane. -/
theorem exists_halfPlane_chart_shell {a b : ℝ} (hab : a < b) {x : space}
    (hx : x ∈ frontier (shell a b)) : ∃ e : OpenPartialHomeomorph space Plane,
      x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ shell a b ↔ 0 ≤ e y 1 := by
  have hxA : x ∈ shell a b :=
    ((isClosed_le continuous_const continuous_norm_coe).inter
      (isClosed_le continuous_norm_coe continuous_const)).frontier_subset hx
  have hr : ‖(x : Plane)‖ = a ∨ ‖(x : Plane)‖ = b := by
    by_contra h
    rw [not_or] at h
    refine hx.2 (interior_maximal (s := shell a b)
      (t := {y : space | a < ‖(y : Plane)‖ ∧ ‖(y : Plane)‖ < b})
      (fun y hy => ⟨hy.1.le, hy.2.le⟩) ((isOpen_lt continuous_const continuous_norm_coe).inter
        (isOpen_lt continuous_norm_coe continuous_const))
      ⟨lt_of_le_of_ne hxA.1 (Ne.symm h.1), lt_of_le_of_ne hxA.2 h.2⟩)
  set r := ‖(x : Plane)‖ with hrdef
  let s : ℝ := if r = a then 1 else -1
  have hs : s * s = 1 := by simp only [s]; split_ifs <;> norm_num
  let n : Plane := r⁻¹ • (x : Plane)
  have hr0 : 0 < r := norm_pos x
  have hn : ‖n‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, ← hrdef, inv_mul_cancel₀ hr0.ne']
  refine ⟨((space.openPartialHomeomorphSubtypeCoe ⟨x⟩).trans
    (boundaryChart hn hs (r := r))).restrOpen {y : space | |‖(y : Plane)‖ - r| < b - a}
    (isOpen_lt (continuous_norm_coe.sub continuous_const).abs continuous_const), ?_, fun y hy => ?_⟩
  · refine ⟨⟨trivial, ?_⟩, ?_⟩
    · show 0 < ⟪n, (x : Plane)⟫_ℝ
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      positivity
    · show |‖(x : Plane)‖ - r| < b - a
      rw [← hrdef, sub_self, abs_zero]; linarith
  · have hy' : |‖(y : Plane)‖ - r| < b - a := hy.2
    rw [abs_lt] at hy'
    show y ∈ shell a b ↔ 0 ≤ boundaryChart hn hs (r := r) (y : Plane) 1
    rw [boundaryChart_apply]
    show a ≤ ‖(y : Plane)‖ ∧ ‖(y : Plane)‖ ≤ b ↔ _
    simp only [s]
    rcases hr with h | h
    · rw [h] at hy' ⊢
      rw [if_pos rfl, one_mul]
      constructor <;> intros <;> (try constructor) <;> linarith
    · rw [h] at hy' ⊢
      rw [if_neg hab.ne', neg_one_mul]
      constructor <;> intros <;> (try constructor) <;> linarith

/-- A set that holds its radial segments to the circle shrinks onto the circle. -/
theorem exists_radial_deformation {A : Set space}
    (hA : ∀ x ∈ A, ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ h : (1 - t + t / ‖(x : Plane)‖) • (x : Plane) ∈ space, ⟨_, h⟩ ∈ A) :
    ∃ H : C(unitInterval × A, A), (∀ u, H (0, u) = u) ∧ (∀ u, (H (1, u) : space) ∈ carrier) ∧
      ∀ (t : unitInterval) (u : A), (u : space) ∈ carrier → H (t, u) = u := by
  let f : unitInterval × A → Plane := fun p =>
    (1 - (p.1 : ℝ) + (p.1 : ℝ) / ‖((p.2 : space) : Plane)‖) • ((p.2 : space) : Plane)
  have hf : Continuous f := by
    have hv : Continuous fun p : unitInterval × A => ((p.2 : space) : Plane) := by fun_prop
    have ht : Continuous fun p : unitInterval × A => (p.1 : ℝ) := by fun_prop
    exact ((continuous_const.sub ht).add (ht.div hv.norm fun p => (norm_pos _).ne')).smul hv
  have hm : ∀ p, ∃ h : f p ∈ space, (⟨f p, h⟩ : space) ∈ A := fun p => hA _ p.2.2 _ p.1.2
  choose hm hmA using hm
  refine ⟨⟨fun p => ⟨⟨f p, hm p⟩, hmA p⟩, (hf.subtype_mk _).subtype_mk _⟩, fun u => ?_,
    fun u => ?_, fun t u hu => ?_⟩
  · refine Subtype.ext (Subtype.ext ?_)
    show f (0, u) = _
    simp [f]
  · show ‖f (1, u)‖ = 1
    simp [f, norm_smul, (norm_pos (u : space)).ne']
  · refine Subtype.ext (Subtype.ext ?_)
    show f (t, u) = _
    simp [f, show ‖((u : space) : Plane)‖ = 1 from hu]

/-- The radial segment to the circle stays between the circle and its start. -/
theorem norm_radial (x : space) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(1 - t + t / ‖(x : Plane)‖) • (x : Plane)‖ = (1 - t) * ‖(x : Plane)‖ + t := by
  rw [norm_smul, Real.norm_of_nonneg (add_nonneg (sub_nonneg.2 ht.2)
    (div_nonneg ht.1 (norm_nonneg _))), add_mul, div_mul_cancel₀ _ (norm_pos x).ne']

/-- A side of the circle inside the annulus is connected. -/
theorem isPreconnected_annulus_inter {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsPreconnected (annulus ∩ region σ) := by
  let J : Set ℝ := {r | 3 / 4 ≤ r ∧ r ≤ 5 / 4 ∧ 0 < σ * (1 - r)}
  have hJ : Convex ℝ J := by
    have : J = Ici (3 / 4 : ℝ) ∩ Iic (5 / 4) ∩ {r | 0 < σ * (1 - r)} := by
      ext r; simp [J, and_assoc]
    rw [this]
    refine ((convex_Ici _).inter (convex_Iic _)).inter ?_
    rcases hσ with rfl | rfl
    · convert convex_Iio (𝕜 := ℝ) (1 : ℝ) using 1
      ext r; simp
    · convert convex_Ioi (𝕜 := ℝ) (1 : ℝ) using 1
      ext r; simp
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have heq : Subtype.val '' (annulus ∩ region σ) =
      (fun p : ℝ × ℝ => p.2 • (!₂[cos p.1, sin p.1] : Plane)) '' (univ ×ˢ J) := by
    ext q
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      have hr : ‖(x : Plane)‖ ≠ 0 := (norm_pos x).ne'
      let z : ℂ := ⟨(x : Plane) 0, (x : Plane) 1⟩
      have hz : ‖z‖ = ‖(x : Plane)‖ := by
        rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm,
          norm_sq_eq]
        simp [z, Complex.normSq_apply, sq]
      refine ⟨(Complex.arg z, ‖(x : Plane)‖), ⟨trivial, hx.1, hx.2, hx'⟩, ?_⟩
      ext i
      fin_cases i
      · simp [← hz, Complex.norm_mul_cos_arg, z]
      · simp [← hz, Complex.norm_mul_sin_arg, z]
    · rintro ⟨⟨θ, r⟩, ⟨-, h1, h2, h3⟩, rfl⟩
      have hn : ‖(r • (!₂[cos θ, sin θ] : Plane))‖ = r := by
        rw [norm_smul, show ‖(!₂[cos θ, sin θ] : Plane)‖ = 1 by
          rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_eq]; simp,
          mul_one, Real.norm_of_nonneg (by linarith)]
      refine ⟨⟨_, mem_space_of_norm (by linarith) (by linarith)⟩, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · show 3 / 4 ≤ ‖r • _‖; rw [hn]; exact h1
      · show ‖r • _‖ ≤ 5 / 4; rw [hn]; exact h2
      · show 0 < σ * (1 - ‖r • _‖); rw [hn]; exact h3
  exact (congrArg IsPreconnected heq).mpr ((isPreconnected_univ.prod hJ.isPreconnected).image _
    (continuous_snd.smul (Surface.TrackDouble.continuous_vec₂ (continuous_cos.comp continuous_fst)
      (continuous_sin.comp continuous_fst))).continuousOn)

/-- The annulus meets each of the two regions. -/
theorem exists_mem_annulus_inter {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (annulus ∩ region σ).Nonempty := by
  have hn : ‖pt (1 - σ / 4)‖ = 1 - σ / 4 := by
    rw [norm_pt, abs_of_pos]; rcases hσ with rfl | rfl <;> norm_num
  refine ⟨⟨pt (1 - σ / 4), mem_space_of_norm ?_ ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hn]; rcases hσ with rfl | rfl <;> norm_num
  · rw [hn]; rcases hσ with rfl | rfl <;> norm_num
  · show 3 / 4 ≤ ‖pt _‖; rw [hn]; rcases hσ with rfl | rfl <;> norm_num
  · show ‖pt _‖ ≤ 5 / 4; rw [hn]; rcases hσ with rfl | rfl <;> norm_num
  · show 0 < σ * (1 - ‖pt _‖); rw [hn]; rcases hσ with rfl | rfl <;> norm_num

/-- The annulus without the circle has two components. -/
theorem connectedComponentIn_image_annulus_diff :
    connectedComponentIn (annulus \ carrier) '' (annulus \ carrier) =
      {annulus ∩ region 1, annulus ∩ region (-1)} := by
  have hcomp : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ {x : space}, x ∈ annulus ∩ region σ →
      connectedComponentIn (annulus \ carrier) x = annulus ∩ region σ := fun {σ} hσ {x} hx => by
    refine Subset.antisymm (subset_inter ((connectedComponentIn_subset _ _).trans sdiff_subset) ?_)
      ((isPreconnected_annulus_inter hσ).subset_connectedComponentIn hx
        fun y hy => ⟨hy.1, region_subset_compl σ hy.2⟩)
    rw [← connectedComponentIn_compl hσ hx.2]
    exact connectedComponentIn_mono x fun y hy => hy.2
  ext C
  constructor
  · rintro ⟨x, ⟨hxA, hxc⟩, rfl⟩
    obtain ⟨σ, hσ, hxσ⟩ := exists_side hxc
    rw [hcomp hσ ⟨hxA, hxσ⟩]
    rcases hσ with rfl | rfl <;> simp
  · intro hC
    obtain ⟨σ, hσ, rfl⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ C = annulus ∩ region σ := by
      rcases hC with hC | hC
      · exact ⟨1, Or.inl rfl, hC⟩
      · exact ⟨-1, Or.inr rfl, hC⟩
    obtain ⟨x, hx⟩ := exists_mem_annulus_inter hσ
    exact ⟨x, ⟨hx.1, region_subset_compl σ hx.2⟩, hcomp hσ hx⟩

/-- The two sides of the annulus differ. -/
theorem inner_ne_outer : annulus ∩ region 1 ≠ annulus ∩ region (-1) := by
  intro e
  obtain ⟨x, hx⟩ := exists_mem_annulus_inter (σ := 1) (Or.inl rfl)
  have h1 : 0 < 1 * (1 - ‖(x : Plane)‖) := hx.2
  have h2 : 0 < -1 * (1 - ‖(x : Plane)‖) := (e ▸ hx : x ∈ annulus ∩ region (-1)).2
  linarith

/-- The annulus has one component. -/
theorem connectedComponentIn_image_annulus :
    connectedComponentIn annulus '' annulus = {annulus} := by
  have hconn : IsPreconnected annulus := by
    have hc : annulus = (annulus ∩ region 1 ∪ carrier) ∪ (annulus ∩ region (-1) ∪ carrier) := by
      ext x
      refine ⟨fun hx => ?_, ?_⟩
      · by_cases hxc : x ∈ carrier
        · exact Or.inl (Or.inr hxc)
        · rcases compl_subset hxc with h | h
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inr (Or.inl ⟨hx, h⟩)
      · rintro ((h | h) | (h | h))
        · exact h.1
        · exact interior_subset (carrier_subset_interior_annulus h)
        · exact h.1
        · exact interior_subset (carrier_subset_interior_annulus h)
    have hside : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → IsPreconnected (annulus ∩ region σ ∪ carrier) :=
      fun {σ} hσ => by
      refine (isPreconnected_annulus_inter hσ).subset_closure subset_union_left
        (union_subset subset_closure fun x hx => ?_)
      have hx' : ‖(x : Plane)‖ = 1 := hx
      refine mem_closure_of_tendsto (tendsto_ray_nhds (x, -σ • (x : Plane))) ?_
      filter_upwards [startsIn_radial hσ (x := x) (by rw [hx', sub_self, mul_zero]),
        (tendsto_ray_nhds (x, -σ • (x : Plane))).eventually
          (mem_interior_iff_mem_nhds.1 (carrier_subset_interior_annulus hx))] with t h1 h2
      exact ⟨h2, h1⟩
    have hp : pt 1 ∈ space := mem_space_of_norm (by norm_num [norm_pt]) (by norm_num [norm_pt])
    rw [hc]
    exact IsPreconnected.union ⟨pt 1, hp⟩ (Or.inr (by simp [carrier, norm_pt]))
      (Or.inr (by simp [carrier, norm_pt])) (hside (Or.inl rfl)) (hside (Or.inr rfl))
  obtain ⟨a, ha⟩ := exists_mem_annulus_inter (σ := 1) (Or.inl rfl)
  ext C
  refine ⟨?_, fun hC => ⟨a, ha.1, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact hconn.connectedComponentIn hx
  · exact (hconn.connectedComponentIn ha.1).trans hC.symm

/-- The circle has the direction at right angles to the radius as a tangent. -/
theorem turnLeft_mem_posTangentConeAt {x : space} (hx : x ∈ carrier) :
    turnLeft (x : Plane) ∈ posTangentConeAt
      (chartAt Plane x '' (carrier ∩ (chartAt Plane x).source)) (chartAt Plane x x) := by
  have hn : ‖(x : Plane)‖ = 1 := hx
  let c : ℝ → Plane := fun t => cos t • (x : Plane) + sin t • turnLeft (x : Plane)
  have hd : HasDerivAt c (turnLeft (x : Plane)) 0 := by
    simpa using! ((hasDerivAt_cos 0).smul_const (x : Plane)).add
      ((hasDerivAt_sin 0).smul_const (turnLeft (x : Plane)))
  have hc0 : c 0 = (x : Plane) := by simp [c]
  have h := Surface.TrainTrack.smul_deriv_mem_posTangentConeAt hd
    (s := chartAt Plane x '' (carrier ∩ (chartAt Plane x).source)) (fun t _ => ?_) zero_le_one
  · rw [one_smul, hc0] at h
    exact h
  · obtain ⟨-, -, h2⟩ := combination hn (cos t) (sin t)
    rw [cos_sq_add_sin_sq, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h2
    refine ⟨⟨c t, mem_space_of_norm (by rw [h2]; norm_num) (by rw [h2]; norm_num)⟩, ⟨h2, ?_⟩, rfl⟩
    rw [chartAt_source]; trivial

/-- The direction at right angles to the radius does not vanish. -/
theorem turnLeft_ne_zero {x : space} (hx : x ∈ carrier) : turnLeft (x : Plane) ≠ 0 := fun e => by
  obtain ⟨-, -, h2⟩ := combination (show ‖(x : Plane)‖ = 1 from hx) 0 1
  rw [e] at h2
  simp at h2

end CircleTrack
