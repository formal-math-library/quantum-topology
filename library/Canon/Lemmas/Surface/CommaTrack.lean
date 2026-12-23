import Canon.Lemmas.Links3.Analysis.MulAbs
import Canon.Lemmas.Surface.CircleTrack

/-!
# A circle with an S-shaped chord

The unit circle and an S-shaped curve inside it, made of two half circles through the origin, meet
tangentially at the two ends of the S.  They bound two regions of the shape of a comma, each with
one cusp, and the outside of the circle.

The comma-shaped regions are straightened by a homeomorphism of the plane that turns each circle
about the origin, by a right angle at the unit circle and less inside.

## Main results

* `CommaTrack.carrier_eq`: the two curves in coordinates.
* `CommaTrack.exists_arcs_plane`: the arcs that leave a point of the curves.
-/

open Filter Set Topology Real
open scoped InnerProductSpace NNReal

noncomputable section

namespace CommaTrack

open AxisTrack Surface.TrackDouble
open CircleTrack (turnLeft decomp combination inner_turnLeft inner_eq norm_sq_eq)

/-! ### The twist of the plane -/

/-- The distance from the origin, cut off at one. -/
def rad (q : Plane) : ℝ := min ‖q‖ 1

/-- The cut-off distance is not negative. -/
theorem rad_nonneg (q : Plane) : 0 ≤ rad q := le_min (norm_nonneg q) zero_le_one

/-- The cut-off distance is at most one. -/
theorem rad_le_one (q : Plane) : rad q ≤ 1 := min_le_right _ _

/-- For `|δ| ≤ 1` each point is turned about the origin by an angle whose sine is `δ` times its
distance from the origin, cut off at one. -/
def twist (δ : ℝ) (q : Plane) : Plane := √(1 - (δ * rad q) ^ 2) • q + (δ * rad q) • turnLeft q

/-- The first coordinate of a turned point. -/
theorem twist_zero_apply (δ : ℝ) (q : Plane) :
    (twist δ q) 0 = √(1 - (δ * rad q) ^ 2) * q 0 - δ * rad q * q 1 := by
  simp [twist, turnLeft]; ring

/-- The second coordinate of a turned point. -/
theorem twist_one_apply (δ : ℝ) (q : Plane) :
    (twist δ q) 1 = √(1 - (δ * rad q) ^ 2) * q 1 + δ * rad q * q 0 := by
  simp [twist, turnLeft]

/-- The two coefficients of the twist are the cosine and the sine of an angle. -/
theorem sq_add_sq_rad {δ : ℝ} (hδ : |δ| ≤ 1) (q : Plane) :
    √(1 - (δ * rad q) ^ 2) ^ 2 + (δ * rad q) ^ 2 = 1 := by
  rw [sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 ?_)), sub_add_cancel]
  rw [abs_mul, abs_of_nonneg (rad_nonneg q)]
  exact mul_le_one₀ hδ (rad_nonneg q) (rad_le_one q)

/-- The twist is continuous. -/
theorem continuous_twist (δ : ℝ) : Continuous (twist δ) := by
  have hr : Continuous rad := continuous_norm.min continuous_const
  have ht : Continuous turnLeft := continuous_vec₂ (EuclideanSpace.proj (1 : Fin 2)).continuous.neg
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  exact ((continuous_const.sub ((continuous_const.mul hr).pow 2)).sqrt.smul continuous_id).add
    ((continuous_const.mul hr).smul ht)

/-- The twist keeps the distance from the origin. -/
theorem norm_twist {δ : ℝ} (hδ : |δ| ≤ 1) (q : Plane) : ‖twist δ q‖ = ‖q‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq, norm_sq_eq, twist_zero_apply, twist_one_apply]
  linear_combination (q 0 ^ 2 + q 1 ^ 2) * sq_add_sq_rad hδ q

/-- The twists with opposite signs are inverse to each other. -/
theorem twist_twist {δ : ℝ} (hδ : |δ| ≤ 1) (q : Plane) : twist (-δ) (twist δ q) = q := by
  have hr : rad (twist δ q) = rad q := by rw [rad, norm_twist hδ, rad]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, twist_zero_apply, twist_one_apply, hr, neg_mul, neg_sq]
    linear_combination q 0 * sq_add_sq_rad hδ q
  · simp only [Fin.mk_one, twist_zero_apply, twist_one_apply, hr, neg_mul, neg_sq]
    linear_combination q 1 * sq_add_sq_rad hδ q

/-- The twist of a point of the axis. -/
theorem twist_pt (δ : ℝ) {a : ℝ} (ha : |a| ≤ 1) :
    twist δ (pt a) = !₂[√(1 - (δ * a) ^ 2) * a, δ * |a| * a] := by
  have h : rad (pt a) = |a| := by rw [rad, norm_pt, min_eq_left ha]
  ext i
  fin_cases i
  · rw [Fin.zero_eta, twist_zero_apply, h]; simp [pt, mul_pow]
  · rw [Fin.mk_one, twist_one_apply, h]; simp [pt]

/-! ### The track -/

/-- The removed points of the axis: one in each comma and one outside the circle. -/
abbrev removed : Finset ℝ := {-(3 / 5), 3 / 5, 2}

/-- The punctured plane. -/
abbrev space : TopologicalSpace.Opens Plane := punctured removed

/-- The S-shaped chord of the unit circle. -/
def chord : Set Plane := {q | ‖q‖ ≤ 1 ∧ (twist (-1) q) 1 = 0}

/-- The unit circle with its chord, in the plane. -/
def curve : Set Plane := {q | ‖q‖ = 1} ∪ chord

/-- The unit circle with its chord. -/
def carrier : Set space := {x | (x : Plane) ∈ curve}

/-- The chord is closed. -/
theorem isClosed_chord : IsClosed chord :=
  (isClosed_le continuous_norm continuous_const).inter (isClosed_eq
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp (continuous_twist _)) continuous_const)

/-- The circle with its chord is closed. -/
theorem isClosed_curve : IsClosed curve :=
  (isClosed_eq continuous_norm continuous_const).union isClosed_chord

/-- The circle and its chord avoid the removed points. -/
theorem curve_subset_space : curve ⊆ (space : Set Plane) := by
  rintro q hq ⟨a, ha, rfl⟩
  have hn : |a| = 3 / 5 ∨ |a| = 2 := by
    simp only [removed, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> norm_num [abs_of_pos, abs_of_neg]
  rcases hq with hq | ⟨hq, hq'⟩
  · have hq : ‖pt a‖ = 1 := hq
    rw [norm_pt] at hq
    rcases hn with hn | hn <;> norm_num [hn] at hq
  · rw [norm_pt] at hq
    rw [twist_pt _ hq] at hq'
    have ha0 : a = 0 := by simpa using hq'
    norm_num [ha0] at hn

/-- The curve that runs along the chord, at distance `|sin φ|` from the origin. -/
def path (φ : ℝ) : Plane := !₂[cos φ * sin φ, sin φ * |sin φ|]

/-- The path along the chord is the twisted diameter. -/
theorem path_eq_twist {φ : ℝ} (h : φ ∈ Icc (-(π / 2)) (π / 2)) :
    path φ = twist 1 (pt (sin φ)) := by
  rw [twist_pt _ (abs_sin_le_one φ), one_mul, ← cos_sq', sqrt_sq (cos_nonneg_of_mem_Icc h), path]
  ext i; fin_cases i <;> simp [mul_comm]

/-- The opposite twist straightens the path along the chord. -/
theorem twist_path {φ : ℝ} (h : φ ∈ Icc (-(π / 2)) (π / 2)) : twist (-1) (path φ) = pt (sin φ) := by
  rw [path_eq_twist h, twist_twist (by norm_num)]

/-- The distance of a point of the path from the origin. -/
theorem norm_path {φ : ℝ} (h : φ ∈ Icc (-(π / 2)) (π / 2)) : ‖path φ‖ = |sin φ| := by
  rw [path_eq_twist h, norm_twist (by norm_num), norm_pt]

/-- The derivative of the path along the chord. -/
theorem hasDerivAt_path (φ : ℝ) :
    HasDerivAt path (!₂[cos φ ^ 2 - sin φ ^ 2, 2 * |sin φ| * cos φ] : Plane) φ := by
  have h : HasDerivAt (fun φ => ![cos φ * sin φ, sin φ * |sin φ|])
      ![cos φ ^ 2 - sin φ ^ 2, 2 * |sin φ| * cos φ] φ := hasDerivAt_pi.2 fun i => by
    fin_cases i
    · exact ((hasDerivAt_cos φ).mul (hasDerivAt_sin φ)).congr_deriv (by simp; ring)
    · exact (Published3.hasDerivAt_mul_abs (sin φ)).comp φ (hasDerivAt_sin φ)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt φ h

/-- The path along the chord is continuously differentiable. -/
theorem contDiff_path : ContDiff ℝ 1 path := contDiff_euclidean.2 fun i => by
  fin_cases i
  · simpa [path] using contDiff_cos.mul contDiff_sin
  · simpa [path, Function.comp_def] using Published3.contDiff_one_mul_abs.comp contDiff_sin

/-- The path along the chord never stops. -/
theorem deriv_path_ne_zero (φ : ℝ) :
    (!₂[cos φ ^ 2 - sin φ ^ 2, 2 * |sin φ| * cos φ] : Plane) ≠ 0 := by
  intro h
  have h0 : cos φ ^ 2 - sin φ ^ 2 = 0 := by simpa using congrArg (fun q : Plane => q 0) h
  have h1 : |sin φ| * cos φ = 0 := by simpa using congrArg (fun q : Plane => q 1) h
  have h2 := cos_sq_add_sin_sq φ
  rcases mul_eq_zero.1 h1 with h | h
  · rw [abs_eq_zero] at h; rw [h] at h0 h2; nlinarith
  · rw [h] at h0 h2; nlinarith

/-! ### Local shape -/

/-- Two arcs of an immersed curve leave each of its points, in opposite directions. -/
theorem exists_arcs_of_curve {γ γ' : ℝ → Plane} (hγ : ContDiff ℝ 1 γ)
    (hd : ∀ t, HasDerivAt γ (γ' t) t) (hne : ∀ t, γ' t ≠ 0) {a δ : ℝ} (hδ : 0 < δ)
    (hinj : InjOn γ (Icc (a - δ) (a + δ))) : ∃ c : Fin 2 → ℝ → Plane,
      insert (γ a) (⋃ i, c i '' Ioo 0 1) = γ '' Ioo (a - δ) (a + δ) ∧
      (∀ i, c i 0 = γ a ∧ ContDiff ℝ 1 (c i) ∧ (∀ t, deriv (c i) t ≠ 0) ∧ InjOn (c i) (Icc 0 1) ∧
        ∃ b : ℝ, deriv (c i) 0 = b • γ' a) ∧
      Pairwise (fun i j => Disjoint (c i '' Ioo 0 1) (c j '' Ioo 0 1)) ∧
      ∃ i j, SameRay ℝ (deriv (c i) 0) (-deriv (c j) 0) := by
  let s : Fin 2 → ℝ := ![δ, -δ]
  have hs (i : Fin 2) : s i ≠ 0 := by fin_cases i <;> simp [s, hδ.ne']
  have hs' (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : a + t * s i ∈ Icc (a - δ) (a + δ) := by
    fin_cases i <;> constructor <;> simp [s] <;> nlinarith [ht.1, ht.2]
  let c : Fin 2 → ℝ → Plane := fun i t => γ (a + t * s i)
  have hc (i : Fin 2) (t : ℝ) : deriv (c i) t = s i • γ' (a + t * s i) :=
    ((hd _).scomp t (((hasDerivAt_id' t).mul_const (s i)).const_add a |>.congr_deriv
      (one_mul _))).deriv
  refine ⟨c, ?_, fun i => ⟨by simp [c], ?_, fun t h => ?_, fun t ht t' ht' h => ?_, s i, ?_⟩,
    fun i j hij => Set.disjoint_left.2 ?_, 0, 1, ?_⟩
  · ext q
    constructor
    · rintro (rfl | hq)
      · exact ⟨a, ⟨by linarith, by linarith⟩, rfl⟩
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
        refine ⟨a + t * s i, ?_, rfl⟩
        fin_cases i <;> constructor <;> simp [s] <;> nlinarith [ht.1, ht.2]
    · rintro ⟨u, hu, rfl⟩
      rcases lt_trichotomy u a with h | rfl | h
      · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨1, (a - u) / δ,
          ⟨div_pos (by linarith) hδ, by rw [div_lt_one hδ]; linarith [hu.1]⟩, congrArg γ ?_⟩)
        simp [s]; field_simp; ring
      · exact mem_insert _ _
      · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨0, (u - a) / δ,
          ⟨div_pos (by linarith) hδ, by rw [div_lt_one hδ]; linarith [hu.2]⟩, congrArg γ ?_⟩)
        simp [s]; field_simp; ring
  · exact hγ.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  · rw [hc] at h; exact (smul_ne_zero (hs i) (hne _)) h
  · simpa [hs i] using hinj (hs' i ht) (hs' i ht') h
  · rw [hc, zero_mul, add_zero]
  · rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
    have h' := hinj (hs' j (Ioo_subset_Icc_self ht')) (hs' i (Ioo_subset_Icc_self ht)) h
    have h'' : t' * s j = t * s i := by linarith
    fin_cases i <;> fin_cases j <;> simp [s] at h'' hij <;>
      nlinarith [mul_pos ht.1 hδ, mul_pos ht'.1 hδ]
  · rw [hc, hc]
    simpa [s] using SameRay.refl (δ • γ' a)

/-- The unit circle, run through from the unit vector `q` on. -/
def round (q : Plane) (t : ℝ) : Plane := cos t • q + sin t • turnLeft q

section Round

variable {q : Plane} (hq : ‖q‖ = 1)

/-- The derivative of the path along the circle. -/
theorem hasDerivAt_round (q : Plane) (t : ℝ) :
    HasDerivAt (round q) (-sin t • q + cos t • turnLeft q) t :=
  ((hasDerivAt_cos t).smul_const q).add ((hasDerivAt_sin t).smul_const (turnLeft q))

/-- The path along the circle is smooth. -/
theorem contDiff_round (q : Plane) : ContDiff ℝ 1 (round q) :=
  (contDiff_cos.smul contDiff_const).add (contDiff_sin.smul contDiff_const)

include hq

/-- The path along the circle never stops. -/
theorem deriv_round_ne_zero (t : ℝ) : -sin t • q + cos t • turnLeft q ≠ 0 := fun h => by
  have := (combination hq (-sin t) (cos t)).2.2
  rw [h] at this
  simp at this

/-- The path along the circle stays on the circle. -/
theorem norm_round (t : ℝ) : ‖round q t‖ = 1 := by
  have := (combination hq (cos t) (sin t)).2.2
  rw [cos_sq_add_sin_sq] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

/-- The path along the circle turns by its parameter. -/
theorem inner_round (t : ℝ) : ⟪q, round q t⟫_ℝ = cos t := (combination hq _ _).1

/-- The path along the circle is injective up to a quarter turn. -/
theorem injOn_round {δ : ℝ} (hδ : δ ≤ π / 2) : InjOn (round q) (Icc (0 - δ) (0 + δ)) :=
  fun s hs t ht h => by
    have h' := congrArg (fun p => ⟪turnLeft q, p⟫_ℝ) h
    simp only [round, (combination hq _ _).2.1] at h'
    exact injOn_sin ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ h'

/-- A short arc of the unit circle is cut out by a half-plane. -/
theorem image_round {δ : ℝ} (h0 : 0 < δ) (hδ : δ ≤ π / 2) :
    round q '' Ioo (0 - δ) (0 + δ) = {p | ‖p‖ = 1 ∧ cos δ < ⟪q, p⟫_ℝ} := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨norm_round hq t, ?_⟩
    rw [inner_round hq, ← cos_abs t]
    exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [pi_pos])
      (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · rintro ⟨hp, hqp⟩
    obtain ⟨hdec, hsq⟩ := decomp hq p
    rw [hp, one_pow] at hsq
    set a := ⟪q, p⟫_ℝ
    set b := ⟪turnLeft q, p⟫_ℝ
    have ha : 0 ≤ a := (cos_nonneg_of_mem_Icc ⟨by linarith, hδ⟩).trans hqp.le
    have hb : sin (arcsin b) = b := sin_arcsin (by nlinarith) (by nlinarith)
    have hc : cos (arcsin b) = a := by
      rw [cos_arcsin, show 1 - b ^ 2 = a ^ 2 by linarith, sqrt_sq ha]
    refine ⟨arcsin b, ?_, by rw [round, hb, hc, hdec]⟩
    rw [zero_sub, zero_add]
    refine abs_lt.1 ?_
    by_contra hle
    have := cos_le_cos_of_nonneg_of_le_pi h0.le ((abs_le.2 ⟨by
      linarith [neg_pi_div_two_le_arcsin b, pi_pos], by linarith [arcsin_le_pi_div_two b, pi_pos]⟩))
      (not_lt.1 hle)
    rw [cos_abs, hc] at this
    linarith

end Round

/-- The chord meets the circle in its two ends. -/
theorem mem_chord_of_norm_eq {q : Plane} (hq : ‖q‖ = 1) : q ∈ chord ↔ q 0 = 0 := by
  have hr : rad q = 1 := by rw [rad, hq, min_self]
  simp [chord, hq, twist_one_apply, hr]

/-- The points of the chord are those of its path. -/
theorem exists_path_eq {q : Plane} (hq : q ∈ chord) :
    ∃ φ ∈ Icc (-(π / 2)) (π / 2), path φ = q ∧ sin φ = (twist (-1) q) 0 := by
  have hpt : twist (-1) q = pt ((twist (-1) q) 0) := by
    ext i; fin_cases i <;> simp [pt, hq.2]
  have hle : |(twist (-1) q) 0| ≤ 1 := by
    rw [← norm_pt, ← hpt, norm_twist (by norm_num)]; exact hq.1
  have hs := sin_arcsin (abs_le.1 hle).1 (abs_le.1 hle).2
  refine ⟨_, arcsin_mem_Icc _, ?_, hs⟩
  rw [path_eq_twist (arcsin_mem_Icc _), hs, ← hpt]
  simpa using twist_twist (δ := -1) (by norm_num) q

/-- The chord is made of two half circles through the origin. -/
theorem mem_chord_iff {q : Plane} : q ∈ chord ↔ ‖q‖ ^ 2 = |q 1| ∧ 0 ≤ q 0 * q 1 := by
  constructor
  · intro hq
    obtain ⟨φ, hφ, rfl, -⟩ := exists_path_eq hq
    refine ⟨by rw [norm_path hφ]; simp [path, abs_mul, sq], ?_⟩
    have : (path φ) 0 * (path φ) 1 = cos φ * (sin φ ^ 2 * |sin φ|) := by simp [path]; ring
    rw [this]
    exact mul_nonneg (cos_nonneg_of_mem_Icc hφ) (by positivity)
  · rintro ⟨h1, h2⟩
    have hle : ‖q‖ ≤ 1 := by
      have := PiLp.norm_apply_le q 1
      rw [Real.norm_eq_abs, ← h1] at this
      nlinarith [norm_nonneg q]
    have hr : rad q = ‖q‖ := min_eq_left hle
    have hs := sq_sqrt (show 0 ≤ 1 - ‖q‖ ^ 2 by nlinarith [norm_nonneg q])
    have hs0 := sqrt_nonneg (1 - ‖q‖ ^ 2)
    refine ⟨hle, ?_⟩
    rw [twist_one_apply, hr, neg_one_mul, neg_sq]
    set s := √(1 - ‖q‖ ^ 2)
    have hq1 : q 1 ^ 2 = (‖q‖ ^ 2) ^ 2 := by rw [h1, sq_abs]
    have hsq : (s * q 1) ^ 2 = (‖q‖ * q 0) ^ 2 := by
      have := norm_sq_eq q
      linear_combination q 1 ^ 2 * hs + ‖q‖ ^ 2 * this + hq1
    have hnn : 0 ≤ s * q 1 * (‖q‖ * q 0) := by
      have := mul_nonneg (mul_nonneg hs0 (norm_nonneg q)) h2
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · linarith
    · have : ‖q‖ * q 0 = 0 := by rw [h] at hnn; nlinarith
      rw [h, this]; linarith

/-- The track in coordinates: the unit circle and two half circles inside it. -/
theorem carrier_eq : carrier = {x : space | ‖(x : Plane)‖ = 1 ∨
    ‖(x : Plane)‖ ^ 2 = |(x : Plane) 1| ∧ 0 ≤ (x : Plane) 0 * (x : Plane) 1} :=
  Set.ext fun _ => or_congr Iff.rfl mem_chord_iff

/-- The path along the chord is injective. -/
theorem injOn_path : InjOn path (Icc (-(π / 2)) (π / 2)) := fun s hs t ht h =>
  injOn_sin hs ht (by
    have h' := congrArg (fun p => (twist (-1) p) 0) h
    simpa [twist_path hs, twist_path ht, pt] using h')

/-- The arc along which the chord leaves its end `(0, σ)`. -/
def tail (σ t : ℝ) : Plane := path (σ * (π / 2 - t))

section Tail

variable {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)

/-- The derivative of the path that leaves an end of the chord. -/
theorem hasDerivAt_tail (σ t : ℝ) : HasDerivAt (tail σ) (-σ • (!₂[cos (σ * (π / 2 - t)) ^ 2 -
    sin (σ * (π / 2 - t)) ^ 2, 2 * |sin (σ * (π / 2 - t))| * cos (σ * (π / 2 - t))] : Plane)) t :=
  (hasDerivAt_path _).scomp t ((((hasDerivAt_id' t).const_sub (π / 2)).const_mul σ).congr_deriv
    (by ring))

include hσ

/-- The parameters of the path that leaves an end of the chord. -/
theorem mem_Icc_tail {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    σ * (π / 2 - t) ∈ Icc (-(π / 2)) (π / 2) := by
  rcases hσ with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2, pi_gt_three]

/-- The sine along the path that leaves an end of the chord. -/
theorem sin_tail (t : ℝ) : sin (σ * (π / 2 - t)) = σ * cos t := by
  rcases hσ with rfl | rfl
  · rw [one_mul, one_mul, sin_pi_div_two_sub]
  · rw [neg_one_mul, neg_one_mul, sin_neg, sin_pi_div_two_sub]

/-- The distance from the origin along the path that leaves an end of the chord. -/
theorem norm_tail {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖tail σ t‖ = cos t := by
  have hc : 0 ≤ cos t :=
    cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, pi_gt_three]⟩
  rw [tail, norm_path (mem_Icc_tail hσ ht), sin_tail hσ, abs_mul, abs_of_nonneg hc]
  rcases hσ with rfl | rfl <;> simp

end Tail

/-- Off the two ends of the chord two arcs of the curve leave each of its points, and at those ends
there are three. -/
theorem exists_arcs_plane {q : Plane} (hq : q ∈ curve) : ∃ (O : Set Plane) (n : ℕ)
    (c : Fin n → ℝ → Plane) (v : Plane), IsOpen O ∧ q ∈ O ∧
      (∀ p ∈ O, ‖p‖ = 1 → p 0 = 0 → p = q) ∧
      curve ∩ O = insert q (⋃ i, c i '' Ioo 0 1) ∧
      (∀ i, c i 0 = q ∧ ContDiff ℝ 1 (c i) ∧ (∀ t, deriv (c i) t ≠ 0) ∧
        InjOn (c i) (Icc 0 1) ∧ ∃ a : ℝ, deriv (c i) 0 = a • v) ∧
      Pairwise (fun i j => Disjoint (c i '' Ioo 0 1) (c j '' Ioo 0 1)) ∧
      (∃ i j, SameRay ℝ (deriv (c i) 0) (-deriv (c j) 0)) ∧
      (¬(‖q‖ = 1 ∧ q 0 = 0) → n = 2) := by
  have hi (a : ℝ) : IsOpen {p : Plane | a < ⟪q, p⟫_ℝ} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  by_cases h1 : ‖q‖ = 1
  · have h01 : q 0 ^ 2 + q 1 ^ 2 = 1 := by rw [← norm_sq_eq, h1, one_pow]
    have hr0 : round q 0 = q := by simp [round]
    have hr1 : -sin 0 • q + cos 0 • turnLeft q = turnLeft q := by simp
    by_cases h0 : q 0 = 0
    · -- an end of the chord
      have hσ : q 1 = 1 ∨ q 1 = -1 := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [h0] at h01; linarith)
      have hh : 0 < cos 1 ^ 2 ∧ cos 1 ^ 2 < 1 := by
        have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_gt_three]) one_pos
        rw [cos_zero] at h
        exact ⟨pow_pos cos_one_pos 2, by nlinarith [cos_one_pos]⟩
      have hδ := arccos_le_pi_div_two.2 hh.1.le
      obtain ⟨c, hc1, hc2, hc3, i₀, j₀, hc4⟩ := exists_arcs_of_curve (contDiff_round q)
        (hasDerivAt_round q) (deriv_round_ne_zero h1) (arccos_pos.2 hh.2) (injOn_round h1 hδ)
      rw [hr0, image_round h1 (arccos_pos.2 hh.2) hδ,
        cos_arccos (by linarith [hh.1]) hh.2.le] at hc1
      simp only [hr0, hr1] at hc2
      refine ⟨{p | cos 1 ^ 2 < ⟪q, p⟫_ℝ}, 3, Fin.cons (tail (q 1)) c, turnLeft q, hi _, ?_,
        fun p hp hp1 hp0 => ?_, ?_, ?_, ?_, ⟨i₀.succ, j₀.succ, hc4⟩, fun h => (h ⟨h1, h0⟩).elim⟩
      · show cos 1 ^ 2 < ⟪q, q⟫_ℝ
        rw [real_inner_self_eq_norm_sq, h1, one_pow]; exact hh.2
      · have hp' : cos 1 ^ 2 < q 1 * p 1 := by
          have : cos 1 ^ 2 < ⟪q, p⟫_ℝ := hp
          rwa [inner_eq, h0, zero_mul, zero_add] at this
        have hp2 : p 1 = 1 ∨ p 1 = -1 := sq_eq_sq_iff_eq_or_eq_neg.1 (by
          have := norm_sq_eq p
          rw [hp1, hp0] at this; linarith)
        ext i
        fin_cases i
        · simp [h0, hp0]
        · rcases hσ with h | h <;> rcases hp2 with h' | h' <;> simp [h, h'] at hp' ⊢ <;>
            linarith [hh.1]
      · have hin (φ : ℝ) : ⟪q, path φ⟫_ℝ = q 1 * sin φ * |sin φ| := by
          rw [inner_eq, h0]; simp [path, mul_assoc]
        have hun :
            insert q (⋃ i : Fin 3, (Fin.cons (tail (q 1)) c : Fin 3 → ℝ → Plane) i '' Ioo 0 1) =
            tail (q 1) '' Ioo 0 1 ∪ {p | ‖p‖ = 1 ∧ cos 1 ^ 2 < ⟪q, p⟫_ℝ} := by
          rw [← hc1]
          ext p
          simp only [mem_insert_iff, mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
            mem_union]
          tauto
        rw [hun]
        ext p
        constructor
        · rintro ⟨hp, hpO⟩
          by_cases hp1 : ‖p‖ = 1
          · exact Or.inr ⟨hp1, hpO⟩
          obtain ⟨φ, hφ, rfl, -⟩ := exists_path_eq (hp.resolve_left hp1)
          refine Or.inl ⟨π / 2 - q 1 * φ, ?_, ?_⟩
          · have hs : sin (q 1 * φ) = q 1 * sin φ := by rcases hσ with h | h <;> simp [h]
            have habs : |sin φ| = |sin (q 1 * φ)| := by
              rw [hs, abs_mul]; rcases hσ with h | h <;> simp [h]
            have hm : q 1 * φ ∈ Icc (-(π / 2)) (π / 2) := by
              rcases hσ with h | h <;> rw [h] <;> constructor <;> linarith [hφ.1, hφ.2]
            have hpO' : cos 1 ^ 2 < ⟪q, path φ⟫_ℝ := hpO
            rw [hin, ← hs, habs] at hpO'
            have hpos : 0 < sin (q 1 * φ) := by
              by_contra hle
              nlinarith [abs_nonneg (sin (q 1 * φ))]
            rw [abs_of_pos hpos, ← sq] at hpO'
            have hlt := lt_of_pow_lt_pow_left₀ 2 hpos.le hpO'
            rw [← sin_pi_div_two_sub] at hlt
            have := (strictMonoOn_sin.lt_iff_lt ⟨by linarith [pi_gt_three], by linarith⟩ hm).1 hlt
            refine ⟨sub_pos.2 (lt_of_le_of_ne hm.2 fun h => hp1 ?_), by linarith⟩
            rw [norm_path hφ, habs, h, sin_pi_div_two, abs_one]
          · rw [tail]
            congr 1
            rcases hσ with h | h <;> rw [h] <;> ring
        · rintro (⟨t, ht, rfl⟩ | ⟨hp, hpO⟩)
          · have ht' := Ioo_subset_Icc_self ht
            refine ⟨Or.inr ⟨(norm_tail hσ ht').trans_le (cos_le_one t), ?_⟩, ?_⟩
            · rw [tail, twist_path (mem_Icc_tail hσ ht')]; simp [pt]
            · show cos 1 ^ 2 < ⟪q, path _⟫_ℝ
              rw [hin, ← norm_path (mem_Icc_tail hσ ht'), ← tail, norm_tail hσ ht', sin_tail hσ]
              have := cos_lt_cos_of_nonneg_of_le_pi ht.1.le (by linarith [pi_gt_three]) ht.2
              rcases hσ with h | h <;> rw [h] <;> nlinarith [cos_one_pos]
          · exact ⟨Or.inl hp, hpO⟩
      · refine Fin.cases ⟨?_, ?_, fun t h => ?_, fun s hs t ht h => ?_, -1, ?_⟩ hc2
        · show tail (q 1) 0 = q
          ext i
          fin_cases i
          · rcases hσ with h | h <;> simp [tail, path, h, h0]
          · rcases hσ with h | h <;> simp [tail, path, h]
        · exact contDiff_path.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
        · rw [Fin.cons_zero, (hasDerivAt_tail _ t).deriv] at h
          exact smul_ne_zero (neg_ne_zero.2 (by rcases hσ with h | h <;> simp [h]))
            (deriv_path_ne_zero _) h
        · have h' := injOn_path (mem_Icc_tail hσ hs) (mem_Icc_tail hσ ht) h
          rcases hσ with h | h <;> rw [h] at h' <;> linarith
        · rw [Fin.cons_zero, (hasDerivAt_tail _ 0).deriv]
          ext i
          fin_cases i
          · rcases hσ with h | h <;> simp [turnLeft, h]
          · rcases hσ with h | h <;> simp [turnLeft, h, h0]
      · have hdis (i : Fin 2) : Disjoint (tail (q 1) '' Ioo 0 1) (c i '' Ioo 0 1) := by
          refine Set.disjoint_left.2 ?_
          rintro _ ⟨t, ht, rfl⟩ hp
          have := (hc1.subset (mem_insert_of_mem _ (mem_iUnion.2 ⟨i, hp⟩))).1
          rw [norm_tail hσ (Ioo_subset_Icc_self ht)] at this
          have h := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_gt_three, ht.2]) ht.1
          rw [cos_zero] at h
          exact h.ne this
        refine Fin.cases (Fin.cases (fun h => (h rfl).elim) fun j _ => hdis j) fun i =>
          Fin.cases (fun _ => (hdis i).symm) fun j hij => hc3 fun h => hij (congrArg _ h)
    · -- a point of the circle
      have hlt : |q 1| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one]; nlinarith [sq_pos_of_ne_zero h0]
      have hcos : cos (arccos |q 1|) = |q 1| :=
        cos_arccos (by linarith [abs_nonneg (q 1)]) hlt.le
      have hδ := arccos_le_pi_div_two.2 (abs_nonneg (q 1))
      obtain ⟨c, hc1, hc2, hc3, hc4⟩ := exists_arcs_of_curve (contDiff_round q) (hasDerivAt_round q)
        (deriv_round_ne_zero h1) (arccos_pos.2 hlt) (injOn_round h1 hδ)
      rw [hr0, image_round h1 (arccos_pos.2 hlt) hδ, hcos] at hc1
      simp only [hr0, hr1] at hc2
      have hout : ∀ p : Plane, ‖p‖ = 1 → |q 1| < ⟪q, p⟫_ℝ → p 0 ≠ 0 := by
        intro p hp hqp hp0
        have hp1 : p 1 ^ 2 = 1 := by
          have := norm_sq_eq p
          rw [hp, hp0] at this; linarith
        rw [inner_eq, hp0, mul_zero, zero_add] at hqp
        have := abs_mul (q 1) (p 1)
        rw [← sqrt_sq_eq_abs (p 1), hp1, sqrt_one, mul_one] at this
        linarith [le_abs_self (q 1 * p 1)]
      refine ⟨{p | |q 1| < ⟪q, p⟫_ℝ} ∩ chordᶜ, 2, c, turnLeft q,
        (hi _).inter isClosed_chord.isOpen_compl,
        ⟨?_, fun h => h0 ((mem_chord_of_norm_eq h1).1 h)⟩,
        fun p hp hp1 hp0 => (hout p hp1 hp.1 hp0).elim, ?_, hc2, hc3, hc4, fun _ => rfl⟩
      · show |q 1| < ⟪q, q⟫_ℝ
        rw [real_inner_self_eq_norm_sq, h1, one_pow]; exact hlt
      · rw [hc1]
        ext p
        refine ⟨fun ⟨hp, hp1, hp2⟩ => ⟨hp.resolve_right hp2, hp1⟩, fun ⟨hp, hp1⟩ =>
          ⟨Or.inl hp, hp1, fun h => hout p hp hp1 ((mem_chord_of_norm_eq hp).1 h)⟩⟩
  · -- a point of the chord
    have hq' : q ∈ chord := hq.resolve_left h1
    have hlt : ‖q‖ < 1 := lt_of_le_of_ne hq'.1 h1
    obtain ⟨φ, hφ, rfl, -⟩ := exists_path_eq hq'
    rw [norm_path hφ] at hlt
    have habs : |φ| < π / 2 := by
      refine lt_of_le_of_ne (abs_le.2 hφ) fun h => hlt.ne ?_
      rcases (abs_eq (by positivity)).1 h with h | h <;> simp [h]
    have hsub : Icc (φ - (π / 2 - |φ|)) (φ + (π / 2 - |φ|)) ⊆ Icc (-(π / 2)) (π / 2) :=
      Icc_subset_Icc (by linarith [neg_abs_le φ]) (by linarith [le_abs_self φ])
    obtain ⟨c, hc1, hc2, hc3, hc4⟩ := exists_arcs_of_curve contDiff_path hasDerivAt_path
      deriv_path_ne_zero (sub_pos.2 habs) (a := φ) (injOn_path.mono hsub)
    have htw : Continuous fun p : Plane => (twist (-1) p) 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp (continuous_twist _)
    have hmem : ∀ ψ ∈ Ioo (φ - (π / 2 - |φ|)) (φ + (π / 2 - |φ|)), ‖path ψ‖ < 1 ∧
        (twist (-1) (path ψ)) 0 ∈ Ioo (sin (φ - (π / 2 - |φ|))) (sin (φ + (π / 2 - |φ|))) := by
      intro ψ hψ
      have hψ' := hsub (Ioo_subset_Icc_self hψ)
      have h1 := strictMonoOn_sin (hsub ⟨le_rfl, by linarith⟩) hψ' hψ.1
      have h2 := strictMonoOn_sin hψ' (hsub ⟨by linarith, le_rfl⟩) hψ.2
      rw [norm_path hψ', twist_path hψ']
      exact ⟨abs_lt.2 ⟨(neg_one_le_sin _).trans_lt h1, h2.trans_le (sin_le_one _)⟩,
        by simpa [pt] using ⟨h1, h2⟩⟩
    refine ⟨{p | ‖p‖ < 1} ∩ (fun p => (twist (-1) p) 0) ⁻¹'
        Ioo (sin (φ - (π / 2 - |φ|))) (sin (φ + (π / 2 - |φ|))), 2, c, _,
      (isOpen_lt continuous_norm continuous_const).inter (isOpen_Ioo.preimage htw),
      hmem φ ⟨by linarith, by linarith⟩, fun p hp hp1 => absurd hp1 hp.1.ne, ?_, hc2, hc3, hc4,
      fun _ => rfl⟩
    rw [hc1]
    ext p
    constructor
    · rintro ⟨hp, hp1, hp2⟩
      obtain ⟨ψ, hψ, rfl, hs⟩ := exists_path_eq (hp.resolve_left (ne_of_lt hp1))
      rw [mem_preimage, ← hs] at hp2
      exact ⟨ψ, ⟨(strictMonoOn_sin.lt_iff_lt (hsub ⟨le_rfl, by linarith⟩) hψ).1 hp2.1,
        (strictMonoOn_sin.lt_iff_lt hψ (hsub ⟨by linarith, le_rfl⟩)).1 hp2.2⟩, rfl⟩
    · rintro ⟨ψ, hψ, rfl⟩
      exact ⟨Or.inr ⟨(hmem ψ hψ).1.le,
          by rw [twist_path (hsub (Ioo_subset_Icc_self hψ))]; simp [pt]⟩,
        hmem ψ hψ⟩

end CommaTrack
