import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rounding barycentric coordinates to a lattice

Number the vertices of a finite complex. The cumulative barycentric coordinates of a point,
multiplied by `n`, shifted by `t ∈ [0, 1)` and rounded down, are those of a lattice point of the
same face near the given one, and the mean of these points over `t` is the point itself.
-/

open Set MeasureTheory intervalIntegral Geometry

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {N : ℕ} {e : Fin N → E} {n : ℕ} {x y : E} {s : Finset E} {t : ℝ}

/-- The rounding of a shifted number is integrable in the shift. -/
theorem intervalIntegrable_floor_add (a p q : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ((⌊a + t⌋ : ℤ) : ℝ)) volume p q :=
  Monotone.intervalIntegrable fun _ _ h ↦ Int.cast_le.2 (Int.floor_le_floor (by linarith))

/-- The integral over a unit interval of the rounding of a shifted number is the number. -/
theorem integral_floor_add (a : ℝ) : ∫ t in (0 : ℝ)..1, ((⌊a + t⌋ : ℤ) : ℝ) = a := by
  have hf0 := Int.fract_nonneg a
  have hf1 := Int.fract_lt_one a
  have ha : a = (⌊a⌋ : ℝ) + Int.fract a := (Int.floor_add_fract a).symm
  set f := Int.fract a
  set k := ⌊a⌋
  have hint := intervalIntegrable_floor_add a
  have h1 : ∫ t in (0 : ℝ)..(1 - f), ((⌊a + t⌋ : ℤ) : ℝ) = (1 - f) * k := by
    rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (k : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_const]
    · simp
    · rw [uIoo_of_le (by linarith), mem_Ioo] at ht
      exact congrArg _ (Int.floor_eq_iff.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h2 : ∫ t in (1 - f)..1, ((⌊a + t⌋ : ℤ) : ℝ) = f * (k + 1) := by
    rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ ((k + 1 : ℤ) : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_const]
    · simp
    · rw [uIoo_of_le (by linarith), mem_Ioo] at ht
      exact congrArg _ (Int.floor_eq_iff.2 ⟨by push_cast; linarith [ht.1],
        by push_cast; linarith [ht.2]⟩)
  rw [← integral_add_adjacent_intervals (hint 0 (1 - f)) (hint (1 - f) 1), h1, h2, ha]
  ring

/-- The mean distance between the roundings of two shifted numbers is their distance. -/
theorem integral_abs_floor_add_sub (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, |((⌊a + t⌋ : ℤ) : ℝ) - (⌊b + t⌋ : ℤ)| = |a - b| := by
  have hint := fun c : ℝ ↦ intervalIntegrable_floor_add c 0 1
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm a b, ← this b a (le_of_lt (not_le.1 hab))]
    exact intervalIntegral.integral_congr fun t _ ↦ abs_sub_comm _ _
  rw [abs_of_nonneg (sub_nonneg.2 hab)]
  conv_rhs => rw [← integral_floor_add a, ← integral_floor_add b,
    ← intervalIntegral.integral_sub (hint a) (hint b)]
  exact intervalIntegral.integral_congr fun t _ ↦ abs_of_nonneg
    (sub_nonneg.2 (Int.cast_le.2 (Int.floor_le_floor (by linarith))))

/-- The vertices of a complex are numbered by a family. -/
structure IsVertexNumbering (K : SimplicialComplex ℝ E) {N : ℕ} (e : Fin N → E) : Prop where
  /-- No vertex has two numbers. -/
  injective : Function.Injective e
  /-- Every vertex has a number. -/
  mem_range : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ Set.range e

/-- A finite complex has a numbering of its vertices. -/
theorem exists_isVertexNumbering (hK : K.faces.Finite) :
    ∃ (N : ℕ) (e : Fin N → E), IsVertexNumbering K e := by
  classical
  let V := hK.toFinset.biUnion id
  exact ⟨V.card, fun i ↦ (V.equivFin.symm i).1,
    Subtype.val_injective.comp V.equivFin.symm.injective, fun s hs v hv ↦
      ⟨V.equivFin ⟨v, Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, hv⟩⟩, by simp⟩⟩

/-- The sum of the barycentric coordinates at the vertices with numbers at least `k`. -/
noncomputable def cumulativeBary (K : SimplicialComplex ℝ E) (e : Fin N → E) (k : ℕ) (x : E) : ℝ :=
  ∑ i : Fin N, if k ≤ (i : ℕ) then bary K (e i) x else 0

/-- The weight of a vertex after rounding. -/
noncomputable def roundedWeight (K : SimplicialComplex ℝ E) (e : Fin N → E) (n : ℕ) (x : E)
    (t : ℝ) (i : Fin N) : ℝ :=
  ((⌊n * cumulativeBary K e i x + t⌋ : ℝ) - ⌊n * cumulativeBary K e (i + 1) x + t⌋) / n

/-- The lattice point obtained by rounding the cumulative coordinates shifted by `t`. -/
noncomputable def roundedPoint (K : SimplicialComplex ℝ E) (e : Fin N → E) (n : ℕ) (x : E)
    (t : ℝ) : E :=
  ∑ i, roundedWeight K e n x t i • e i

/-- Consecutive cumulative coordinates differ by a coordinate. -/
theorem cumulativeBary_eq_add (i : Fin N) :
    cumulativeBary K e i x = bary K (e i) x + cumulativeBary K e (i + 1) x := by
  have h : ∀ j : Fin N, (if (i : ℕ) ≤ j then bary K (e j) x else 0) =
      (if j = i then bary K (e j) x else 0) +
        (if (i : ℕ) + 1 ≤ j then bary K (e j) x else 0) := fun j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · have h' : (i : ℕ) < j := h
      simp [h'.le, h.ne', Nat.succ_le_of_lt h']
    · simp
    · have h' : (j : ℕ) < i := h
      simp [h'.not_ge, h.ne, (h'.trans (Nat.lt_succ_self _)).not_ge]
  simp only [cumulativeBary]
  rw [Finset.sum_congr rfl fun j _ ↦ h j, Finset.sum_add_distrib]
  simp

/-- Beyond the last number the cumulative coordinate vanishes. -/
theorem cumulativeBary_eq_zero : cumulativeBary K e N x = 0 :=
  Finset.sum_eq_zero fun i _ ↦ if_neg (not_le.2 i.2)

variable (he : IsVertexNumbering K e)

include he in
/-- A weighted sum over the numbers is the sum over the vertices of a face of the point. -/
theorem sum_bary_smul_eq {F : Type*} [AddCommGroup F] [Module ℝ F] (hs : s ∈ K.faces)
    (hx : x ∈ convexHull ℝ (s : Set E)) (P : E → F) :
    ∑ i, bary K (e i) x • P (e i) = ∑ v ∈ s, bary K v x • P v := by
  classical
  rw [← Finset.sum_image (f := fun v ↦ bary K v x • P v) fun a _ b _ h ↦ he.injective h]
  refine (Finset.sum_subset (fun v hv ↦ ?_) fun v _ hv ↦ ?_).symm
  · obtain ⟨i, rfl⟩ := he.mem_range s hs v hv
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · rw [(bary_spec hs hx).2.1 v hv, zero_smul]

include he in
/-- The first cumulative coordinate is `1`. -/
theorem cumulativeBary_zero (hx : x ∈ K.space) : cumulativeBary K e 0 x = 1 := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  simp only [cumulativeBary, zero_le, if_true]
  have h := sum_bary_smul_eq he hs hxs fun _ ↦ (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at h
  rw [h, (bary_spec hs hxs).2.2.1]

/-- Cumulative coordinates are non-negative. -/
theorem cumulativeBary_nonneg (hx : x ∈ K.space) (k : ℕ) : 0 ≤ cumulativeBary K e k x := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  exacts [(bary_spec hs hxs).1 _, le_rfl]

include he in
/-- Cumulative coordinates are at most `1`. -/
theorem cumulativeBary_le_one (hx : x ∈ K.space) (k : ℕ) : cumulativeBary K e k x ≤ 1 := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  rw [← cumulativeBary_zero he hx]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [zero_le, if_true]
  split_ifs
  exacts [le_rfl, (bary_spec hs hxs).1 _]

/-- Rounded weights are non-negative. -/
theorem roundedWeight_nonneg (hx : x ∈ K.space) (i : Fin N) :
    0 ≤ roundedWeight K e n x t i := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  refine div_nonneg (sub_nonneg.2 (Int.cast_le.2 (Int.floor_le_floor ?_))) (Nat.cast_nonneg n)
  have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) ((bary_spec hs hxs).1 (e i))
  rw [cumulativeBary_eq_add i, mul_add]
  linarith

/-- Rounded weights vanish off a face of the point. -/
theorem roundedWeight_eq_zero (hs : s ∈ K.faces) (hx : x ∈ convexHull ℝ (s : Set E)) {i : Fin N}
    (hi : e i ∉ s) : roundedWeight K e n x t i = 0 := by
  rw [roundedWeight, cumulativeBary_eq_add i, (bary_spec hs hx).2.1 _ hi]
  simp

include he in
/-- Rounded weights have total `1`. -/
theorem sum_roundedWeight (hn : 0 < n) (hx : x ∈ K.space) (ht : t ∈ Ico (0 : ℝ) 1) :
    ∑ i, roundedWeight K e n x t i = 1 := by
  let f : ℕ → ℝ := fun k ↦ (⌊n * cumulativeBary K e k x + t⌋ : ℝ)
  have h : ∀ i : Fin N, roundedWeight K e n x t i = (f i - f (i + 1)) / n := fun i ↦ rfl
  simp only [h, ← Finset.sum_div, Fin.sum_univ_eq_sum_range fun k ↦ f k - f (k + 1),
    Finset.sum_range_sub']
  simp only [f, cumulativeBary_zero he hx, cumulativeBary_eq_zero, mul_one, mul_zero, zero_add,
    Int.floor_natCast_add, Int.floor_eq_zero_iff.2 ht]
  push_cast
  rw [add_zero, sub_zero, div_self (Nat.cast_ne_zero.2 hn.ne')]

include he in
/-- The rounded point lies in every face that contains the point. -/
theorem roundedPoint_mem (hn : 0 < n) (hs : s ∈ K.faces) (hx : x ∈ convexHull ℝ (s : Set E))
    (ht : t ∈ Ico (0 : ℝ) 1) : roundedPoint K e n x t ∈ convexHull ℝ (s : Set E) := by
  classical
  have hxK := K.convexHull_subset_space hs hx
  have hz : ∀ i ∈ Finset.univ, i ∉ Finset.univ.filter (fun i ↦ e i ∈ s) →
      roundedWeight K e n x t i = 0 := fun i _ hi ↦
    roundedWeight_eq_zero hs hx fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
  rw [roundedPoint, ← Finset.sum_subset (Finset.filter_subset (fun i ↦ e i ∈ s) _) fun i hi hi' ↦ by
    rw [hz i hi hi', zero_smul]]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ roundedWeight_nonneg hxK i) ?_
    fun i hi ↦ subset_convexHull ℝ _ (Finset.mem_filter.1 hi).2
  rw [Finset.sum_subset (Finset.filter_subset _ _) hz, sum_roundedWeight he hn hxK ht]

include he in
/-- The rounded point is close to the point. -/
theorem norm_roundedPoint_sub_le (hn : 0 < n) (hx : x ∈ K.space) :
    ‖roundedPoint K e n x t - x‖ ≤ (∑ i, 2 * ‖e i‖) / n := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  have hx' : x = ∑ i, bary K (e i) x • e i :=
    ((sum_bary_smul_eq he hs hxs id).trans (bary_spec hs hxs).2.2.2).symm
  conv_lhs => rw [roundedPoint]; arg 1; arg 2; rw [hx']
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [roundedWeight, cumulativeBary_eq_add i]
  set a := (n : ℝ) * (bary K (e i) x + cumulativeBary K e (i + 1) x) + t with ha
  set b := (n : ℝ) * cumulativeBary K e (i + 1) x + t with hb
  have h : bary K (e i) x = (a - b) / n := by rw [ha, hb]; field_simp; ring
  rw [h, ← sub_div, abs_div, abs_of_pos hn']
  refine div_le_div_of_nonneg_right (abs_le.2 ?_) hn'.le
  have := Int.floor_le a
  have := Int.lt_floor_add_one a
  have := Int.floor_le b
  have := Int.lt_floor_add_one b
  constructor <;> linarith

/-- The weights of rounded points are integrable in the shift. -/
theorem intervalIntegrable_roundedWeight (i : Fin N) :
    IntervalIntegrable (fun t ↦ roundedWeight K e n x t i) volume 0 1 := by
  have hint := fun c : ℝ ↦ intervalIntegrable_floor_add c 0 1
  exact ((hint _).sub (hint _)).div_const _

/-- The mean of a rounded weight is the coordinate. -/
theorem integral_roundedWeight (hn : 0 < n) (i : Fin N) :
    ∫ t in (0 : ℝ)..1, roundedWeight K e n x t i = bary K (e i) x := by
  have hint := fun c : ℝ ↦ intervalIntegrable_floor_add c 0 1
  simp only [roundedWeight, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hint _) (hint _), integral_floor_add, ← mul_sub,
    cumulativeBary_eq_add i, add_sub_cancel_right]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn.ne')

include he in
/-- A cumulative coordinate is piecewise affine on the space. -/
theorem isPiecewiseAffineOn_cumulativeBary [FiniteDimensional ℝ E] (hK : K.faces.Finite) (k : ℕ) :
    IsPiecewiseAffineOn (cumulativeBary K e k) K.space := by
  classical
  let P : E → ℝ := fun v ↦ ∑ i : Fin N, if k ≤ (i : ℕ) ∧ e i = v then 1 else 0
  refine (isPiecewiseAffineOn_vertexMap hK P).congr fun x hx ↦ ?_
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  rw [vertexMap_eq_sum hs hxs, ← sum_bary_smul_eq he hs hxs P]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hP : P (e i) = if k ≤ (i : ℕ) then 1 else 0 := by
    simp only [P, he.injective.eq_iff]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ if_neg fun h ↦ hj h.2)
      fun h ↦ absurd (Finset.mem_univ i) h]
    simp
  rw [hP]
  split_ifs <;> simp

/-- On each face the cumulative coordinates are Lipschitz, with one constant for all faces. -/
theorem exists_lipschitz_cumulativeBary [FiniteDimensional ℝ E] (hK : K.faces.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      ∀ y ∈ convexHull ℝ (s : Set E), ∀ k,
        |cumulativeBary K e k x - cumulativeBary K e k y| ≤ C * ‖x - y‖ := by
  classical
  choose g hg using fun (p : E × K.faces) ↦
    exists_affine_interpolation (K.indep p.2.2) fun v ↦ if v = p.1 then (1 : ℝ) else 0
  have := hK.fintype
  refine ⟨∑ i, ∑ t : K.faces, ‖(g (e i, t)).contLinear‖,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun t _ ↦ norm_nonneg _,
    fun s hs x hx y hy k ↦ ?_⟩
  simp only [cumulativeBary, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine le_trans ?_ (Finset.single_le_sum (fun t _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Finset.mem_univ (⟨s, hs⟩ : K.faces)))
  split_ifs with hk
  · rw [bary_eq_vertexMap _ (K.convexHull_subset_space hs hx),
      bary_eq_vertexMap _ (K.convexHull_subset_space hs hy),
      vertexMap_eq_affine hs hx (g := g (e i, ⟨s, hs⟩)) fun v hv ↦ hg (e i, ⟨s, hs⟩) v hv,
      vertexMap_eq_affine hs hy (g := g (e i, ⟨s, hs⟩)) fun v hv ↦ hg (e i, ⟨s, hs⟩) v hv]
    have h := (g (e i, ⟨s, hs⟩)).contLinear_map_vsub x y
    simp only [vsub_eq_sub] at h
    rw [← h, ← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_opNorm _ _
  · simp only [sub_self, abs_zero]
    positivity

/-- Two points of a face have rounded points whose mean distance is a bounded multiple of theirs. -/
theorem exists_integral_norm_roundedPoint_sub_le [FiniteDimensional ℝ E] (e : Fin N → E)
    (hK : K.faces.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      ∀ y ∈ convexHull ℝ (s : Set E), ∀ n : ℕ, 0 < n →
        ∫ t in (0 : ℝ)..1, ‖roundedPoint K e n x t - roundedPoint K e n y t‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C, hC, hlip⟩ := exists_lipschitz_cumulativeBary (e := e) hK
  refine ⟨∑ i, 2 * C * ‖e i‖, Finset.sum_nonneg fun i _ ↦ by positivity,
    fun s hs x hx y hy n hn ↦ ?_⟩
  let c : E → ℕ → ℝ := fun z k ↦ n * cumulativeBary K e k z
  let d : ℕ → ℝ → ℝ := fun k t ↦ |((⌊c x k + t⌋ : ℤ) : ℝ) - (⌊c y k + t⌋ : ℤ)|
  have hint := fun c : ℝ ↦ intervalIntegrable_floor_add c 0 1
  have hd : ∀ k, IntervalIntegrable (d k) volume 0 1 := fun k ↦ ((hint _).sub (hint _)).norm
  have hbound : ∀ t, ‖roundedPoint K e n x t - roundedPoint K e n y t‖ ≤
      ∑ i : Fin N, (d i t + d (i + 1) t) * (‖e i‖ / n) := fun t ↦ by
    simp only [roundedPoint, ← Finset.sum_sub_distrib, ← sub_smul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, roundedWeight, roundedWeight, ← sub_div, abs_div,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), div_mul_eq_mul_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (Nat.cast_nonneg n)
    rw [sub_sub_sub_comm]
    exact abs_sub _ _
  have hsum : IntervalIntegrable
      (fun t ↦ ∑ i : Fin N, (d i t + d (i + 1) t) * (‖e i‖ / n)) volume 0 1 := by
    simpa [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
      (fun (i : Fin N) _ ↦ ((hd i).add (hd (i + 1))).mul_const (‖e i‖ / n))
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one ?_ hsum fun t _ ↦ hbound t) ?_
  · simp only [roundedPoint, ← Finset.sum_sub_distrib, ← sub_smul]
    refine (IntervalIntegrable.norm ?_)
    have h : ∀ i : Fin N, IntervalIntegrable
        (fun t ↦ (roundedWeight K e n x t i - roundedWeight K e n y t i) • e i) volume 0 1 :=
      fun i ↦ IntervalIntegrable.smul_continuousOn
        ((intervalIntegrable_roundedWeight i).sub (intervalIntegrable_roundedWeight i))
        continuousOn_const
    simpa [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ ↦ h i
  rw [intervalIntegral.integral_finsetSum
    fun (i : Fin N) _ ↦ ((hd i).add (hd (i + 1))).mul_const (‖e i‖ / n), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add (hd i) (hd (i + 1))]
  simp only [d, integral_abs_floor_add_sub, c, ← mul_sub, abs_mul, Nat.abs_cast]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  field_simp
  nlinarith [hlip s hs x hx y hy i, hlip s hs x hx y hy (i + 1), norm_nonneg (e i), hn'.le]

end Canon
