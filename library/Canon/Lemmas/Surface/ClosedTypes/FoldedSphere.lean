/-
The sphere with crosscaps is the polygon with paired sides.
-/
import Canon.Lemmas.Surface.ClosedTypes.FoldedSphereMaps
import Canon.Lemmas.Surface.ClosedTypes.Uniqueness
import Canon.Lemmas.Surface.CrosscapPolygon
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Surface.Nonorientable

/-!
# A sphere with crosscaps is a non-orientable surface of that genus

The Riemann sphere without the `k` lifts, under `z ↦ z ^ k`, of the open disc of radius one about
`-3/2` has its holes folded antipodally.  The maps of
`Canon.Lemmas.Surface.ClosedTypes.FoldedSphereMaps` on the two halves of the polygon fit
together to a map onto the folded sphere whose fibres are the identifications of the sides along
`a₁ a₁ ⋯ a_k a_k`.

* `Surface.IsClosedGluing.isNonorientableOfGenus`: a sphere with `k ≥ 1` crosscaps is the closed
  non-orientable surface of genus `k`.
-/

open Set Function Metric Topology Real Filter

noncomputable section

namespace Surface

namespace FoldedSphere

open OnePoint

variable {k : ℕ}

/-! ### The holes -/

/-- The coordinate on a hole of a point of the plane. -/
def holeCoord (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((√2 / √(1 + ‖v‖ ^ 2) : ℝ) : ℂ) * ⟨v 0, v 1⟩

/-- The squared size of the coordinate on a hole. -/
theorem normSq_holeCoord (v : EuclideanSpace ℝ (Fin 2)) :
    ‖holeCoord v‖ ^ 2 = 2 * ‖v‖ ^ 2 / (1 + ‖v‖ ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, holeCoord, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_mk, div_mul_div_comm, Real.mul_self_sqrt zero_le_two,
    Real.mul_self_sqrt (by positivity), norm_sq_fin_two]
  ring

/-- The coordinate on a hole is below `3/2` in real part. -/
theorem re_three_halves_sub_holeCoord (v : EuclideanSpace ℝ (Fin 2)) :
    0 < ((3 / 2 : ℂ) - holeCoord v).re := by
  have h : ‖holeCoord v‖ ^ 2 < 2 := by
    rw [normSq_holeCoord, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ zero_lt_one) zero_lt_two
  have h1 : (holeCoord v).re ≤ ‖holeCoord v‖ := Complex.re_le_norm _
  rw [Complex.sub_re]
  norm_num
  nlinarith [norm_nonneg (holeCoord v)]

/-- The coordinate on a hole has size below one exactly on the open unit disc. -/
theorem norm_holeCoord_lt_one_iff (v : EuclideanSpace ℝ (Fin 2)) :
    ‖holeCoord v‖ < 1 ↔ ‖v‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), normSq_holeCoord, div_lt_one (by positivity),
    ← sq_lt_one_iff₀ (norm_nonneg v)]
  constructor <;> intro h <;> linarith

/-- Every coordinate of size less than `√2` occurs. -/
theorem exists_holeCoord_eq {c : ℂ} (hc : ‖c‖ ^ 2 < 2) : ∃ v, holeCoord v = c := by
  have hs : 0 < √(2 - ‖c‖ ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hc)
  refine ⟨!₂[c.re / √(2 - ‖c‖ ^ 2), c.im / √(2 - ‖c‖ ^ 2)], ?_⟩
  set v : EuclideanSpace ℝ (Fin 2) := !₂[c.re / √(2 - ‖c‖ ^ 2), c.im / √(2 - ‖c‖ ^ 2)]
  have hv : 1 + ‖v‖ ^ 2 = 2 / (2 - ‖c‖ ^ 2) := by
    have hn : c.re * c.re + c.im * c.im = ‖c‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [norm_sq_fin_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow,
      Real.sq_sqrt (sub_nonneg.2 hc.le : (0 : ℝ) ≤ 2 - ‖c‖ ^ 2)]
    have : (2 : ℝ) - ‖c‖ ^ 2 ≠ 0 := (sub_pos.2 hc).ne'
    field_simp
    linarith
  have hl : √2 / √(1 + ‖v‖ ^ 2) = √(2 - ‖c‖ ^ 2) := by
    rw [hv, Real.sqrt_div zero_le_two, div_div_cancel₀ (Real.sqrt_ne_zero'.2 two_pos)]
  rw [holeCoord, hl]
  refine Complex.ext ?_ ?_ <;> simp [v] <;> field_simp

/-- The coordinate on a hole is injective. -/
theorem holeCoord_injective : Injective holeCoord := by
  intro v w h
  have h1 : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    have h2 := congrArg (fun c => ‖c‖ ^ 2) h
    simp only [normSq_holeCoord] at h2
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    linarith
  rw [holeCoord, holeCoord, h1] at h
  have h3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) h
  refine PiLp.ext fun i => ?_
  fin_cases i
  exacts [congrArg Complex.re h3, congrArg Complex.im h3]

/-- The coordinate on a hole is continuous. -/
theorem continuous_holeCoord : Continuous holeCoord := by
  have h : ∀ v : EuclideanSpace ℝ (Fin 2),
      (⟨v 0, v 1⟩ : ℂ) = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I :=
    fun v => Complex.mk_eq_add_mul_I _ _
  show Continuous fun v : EuclideanSpace ℝ (Fin 2) =>
    ((√2 / √(1 + ‖v‖ ^ 2) : ℝ) : ℂ) * ⟨v 0, v 1⟩
  simp only [h]
  fun_prop (disch := intros; positivity)

/-- The Riemann sphere is the standard surface of genus zero. -/
theorem nonempty_homeomorph_onePoint : Nonempty (OnePoint ℂ ≃ₜ standard 0) :=
  ⟨(onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])).trans
    (Homeomorph.setCongr standard_zero_eq_sphere.symm)⟩

/-- The Riemann sphere is planar everywhere. -/
theorem isPlanarAt_onePoint (x : OnePoint ℂ) : IsPlanarAt x := by
  obtain ⟨Φ⟩ := nonempty_homeomorph_onePoint
  exact (isPlanarAt_homeomorph_iff Φ).1 (StandardModel.exists_chart 0 _)

/-- The hole number `j`. -/
def holeDisc (k : ℕ) (j : Fin k) (v : EuclideanSpace ℝ (Fin 2)) : OnePoint ℂ :=
  ((rho k j * root k (3 / 2 - holeCoord v) : ℂ) : OnePoint ℂ)

/-- The root is continuous on the right half plane. -/
theorem continuousAt_root (k : ℕ) {a : ℂ} (ha : a ∈ Complex.slitPlane) :
    ContinuousAt (root k) a :=
  continuousAt_cpow_const ha

/-- The power of a point of a hole. -/
theorem rho_mul_root_pow (j : Fin k) (a : ℂ) : (rho k j * root k a) ^ k = -a := by
  rw [mul_pow, rho_pow, root_pow j.pos, neg_one_mul]

/-- A value on a hole determines the hole and the coordinate. -/
theorem rho_mul_root_inj {i j : Fin k} {a b : ℂ} (ha : a ≠ 0)
    (h : rho k i * root k a = rho k j * root k b) : i = j ∧ a = b := by
  have hab : a = b := neg_injective (by rw [← rho_mul_root_pow i, h, rho_mul_root_pow])
  subst hab
  exact ⟨rho_injective k (mul_right_cancel₀ (root_ne_zero i.pos ha) h), rfl⟩

/-- The holes are open embeddings of the plane. -/
theorem isOpenEmbedding_holeDisc (j : Fin k) : IsOpenEmbedding (holeDisc k j) := by
  have hc : Continuous fun v => rho k j * root k (3 / 2 - holeCoord v) :=
    continuous_const.mul (continuous_iff_continuousAt.2 fun v =>
      ContinuousAt.comp (g := root k) (f := fun w => 3 / 2 - holeCoord w)
        (continuousAt_root k (Or.inl (re_three_halves_sub_holeCoord v)))
        (continuous_const.sub continuous_holeCoord).continuousAt)
  have hi : Injective fun v => rho k j * root k (3 / 2 - holeCoord v) := fun v w h =>
    holeCoord_injective (sub_right_injective (rho_mul_root_inj
      (fun h0 => by simpa [h0] using re_three_halves_sub_holeCoord v) h).2)
  exact OnePoint.isOpenEmbedding_coe.comp (.of_continuous_injective_isOpenMap hc hi fun U hU =>
    isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two finrank_euclideanSpace_fin
      Complex.finrank_real_complex hU hc.continuousOn hi.injOn)

/-- The sphere without the holes. -/
abbrev Domain (k : ℕ) : Type := ↥(⋃ j, holeDisc k j '' ball 0 1)ᶜ

/-- Infinity is outside the holes. -/
theorem infty_mem : (∞ : OnePoint ℂ) ∈ (⋃ j, holeDisc k j '' ball 0 1)ᶜ := by
  simp [holeDisc]

/-- A finite point is outside the holes when its power is outside the disc about `-3/2`. -/
theorem coe_mem_iff (z : ℂ) :
    (z : OnePoint ℂ) ∈ (⋃ j, holeDisc k j '' ball 0 1)ᶜ ↔ 0 < k → 1 ≤ ‖z ^ k + 3 / 2‖ := by
  simp only [mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and, mem_ball_zero_iff]
  constructor
  · intro h hk
    by_contra hlt
    obtain ⟨v, hv⟩ := exists_holeCoord_eq (c := z ^ k + 3 / 2)
      (by nlinarith [norm_nonneg (z ^ k + 3 / 2)])
    have ha : (3 / 2 : ℂ) - holeCoord v = -z ^ k := by rw [hv]; ring
    have ha0 : -z ^ k ≠ 0 := ha ▸ fun h0 => by simpa [h0] using re_three_halves_sub_holeCoord v
    obtain ⟨j, hj⟩ := exists_rho_eq hk (w := z / root k (-z ^ k))
      (by rw [div_pow, root_pow hk, div_neg, div_self (neg_ne_zero.1 ha0)])
    refine h j v ((norm_holeCoord_lt_one_iff v).1 (hv ▸ not_le.1 hlt)) ?_
    rw [holeDisc, ha, ← hj, div_mul_cancel₀ _ (root_ne_zero hk ha0)]
  · intro h j v hv he
    have := h j.pos
    rw [← OnePoint.coe_eq_coe.1 he, rho_mul_root_pow, neg_sub, sub_add_cancel] at this
    exact ((norm_holeCoord_lt_one_iff v).2 hv).not_ge this

/-- The circle of the hole `j`. -/
def holeCircle (k : ℕ) (j : Fin k) (ξ : Circle) : Domain k :=
  ⟨((rho k j * root k (3 / 2 - (ξ : ℂ)) : ℂ) : OnePoint ℂ), (coe_mem_iff _).2 fun _ => by
    rw [rho_mul_root_pow, neg_sub, sub_add_cancel, Circle.norm_coe]⟩

/-- The real part of `3/2 - ξ` is positive on the circle. -/
theorem re_three_halves_sub_circle (ξ : Circle) : 0 < ((3 / 2 : ℂ) - (ξ : ℂ)).re := by
  have := (Complex.re_le_norm (ξ : ℂ)).trans_eq (Circle.norm_coe ξ)
  rw [Complex.sub_re]
  norm_num
  linarith

/-- The circles of the holes are continuous. -/
theorem continuous_holeCircle (j : Fin k) : Continuous (holeCircle k j) :=
  (OnePoint.continuous_coe.comp (continuous_const.mul (continuous_iff_continuousAt.2 fun ξ =>
    ContinuousAt.comp (g := root k) (f := fun w : Circle => 3 / 2 - (w : ℂ))
      (continuousAt_root k (Or.inl (re_three_halves_sub_circle ξ)))
      (continuous_const.sub continuous_subtype_val).continuousAt))).subtype_mk _

/-- The circles of the holes are disjoint and embedded. -/
theorem holeCircle_inj {i j : Fin k} {ξ ξ' : Circle}
    (h : holeCircle k i ξ = holeCircle k j ξ') : i = j ∧ ξ = ξ' := by
  obtain ⟨h1, h2⟩ := rho_mul_root_inj
    (fun h0 => by simpa [h0] using re_three_halves_sub_circle ξ)
    (OnePoint.coe_eq_coe.1 (congrArg Subtype.val h))
  exact ⟨h1, Circle.ext (sub_right_injective h2)⟩

/-- The circle of a hole consists of points that are not planar in the domain. -/
theorem not_isPlanarAt_holeCircle (j : Fin k) (ξ : Circle) :
    ¬ IsPlanarAt (holeCircle k j ξ) := by
  refine (not_isPlanarAt_compl_iUnion_iff isPlanarAt_onePoint
    (fun j => (isOpenEmbedding_holeDisc j).continuous) _).2 (mem_iUnion.2 ⟨j, circlePlane ξ,
      by rw [mem_sphere_zero_iff_norm, norm_circlePlane], ?_⟩)
  have h2 : √2 / √(1 + ‖circlePlane ξ‖ ^ 2) = 1 := by
    rw [norm_circlePlane]
    norm_num
  have h3 : holeCoord (circlePlane ξ) = ξ := by
    rw [holeCoord, h2, Complex.ofReal_one, one_mul]
    exact Complex.ext (by simp [circlePlane]) (by simp [circlePlane])
  rw [holeDisc, h3]
  rfl

/-- The domain is a sphere with `k` discs removed. -/
theorem isOfType_domain (k : ℕ) : IsOfType (Domain k) 0 k 0 := by
  obtain ⟨Φ⟩ := nonempty_homeomorph_onePoint
  have hballs : ∀ i j, i ≠ j →
      Disjoint (holeDisc k i '' closedBall 0 1) (holeDisc k j '' closedBall 0 1) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨v, -, rfl⟩ ⟨w, -, hw⟩
    exact hij (rho_mul_root_inj (fun h0 => by simpa [h0] using re_three_halves_sub_holeCoord v)
      (OnePoint.coe_eq_coe.1 hw.symm)).1
  refine ⟨fun j => Φ ∘ holeDisc k j, ∅,
    fun j => Φ.isOpenEmbedding.comp (isOpenEmbedding_holeDisc j), fun i j hij => ?_,
    fun j => by simp, rfl, ⟨(Φ.image _).trans (Homeomorph.setCongr ?_)⟩⟩
  · simp only [image_comp]
    exact disjoint_image_of_injective Φ.injective (hballs i j hij)
  · rw [image_compl_eq Φ.bijective, image_iUnion]
    simp only [compl_iUnion, image_comp, Finset.coe_empty, union_empty]

/-! ### The map of a half -/

/-- The part of the polygon over the half of sign `σ`. -/
def half (k : ℕ) (σ : ℝ) : Set (closedBall (0 : ℂ) 1) := {ζ | 0 ≤ σ * (shift ((ζ : ℂ) ^ k)).re}

/-- A point of a half of the polygon. -/
theorem isHalfPoint_of_mem {σ : ℝ} (hσ : σ ^ 2 = 1) {ζ : closedBall (0 : ℂ) 1}
    (h : ζ ∈ half k σ) : IsHalfPoint σ (shift ((ζ : ℂ) ^ k)) :=
  ⟨hσ, norm_shift_le (by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 ζ.2)), h⟩

/-- A point of a half which is not a vertex. -/
theorem isLiftPoint_of_mem {σ : ℝ} (hσ : σ ^ 2 = 1) {ζ : closedBall (0 : ℂ) 1}
    (h : ζ ∈ half k σ) (hne : σ * (shift ((ζ : ℂ) ^ k)).re ≠ 1) :
    IsLiftPoint k σ (ζ : ℂ) :=
  ⟨isHalfPoint_of_mem hσ h, mem_closedBall_zero_iff.1 ζ.2, hne⟩

open Classical in
/-- The value of the map on the half of sign `σ`. -/
def value (k : ℕ) (σ : ℝ) (ζ : closedBall (0 : ℂ) 1) : OnePoint ℂ :=
  if σ * (shift ((ζ : ℂ) ^ k)).re = 1 then ∞ else (planePart k σ (ζ : ℂ) : ℂ)

/-- The value at a vertex. -/
theorem value_of_eq {σ : ℝ} {ζ : closedBall (0 : ℂ) 1}
    (h : σ * (shift ((ζ : ℂ) ^ k)).re = 1) : value k σ ζ = ∞ := if_pos h

/-- The value off the vertices. -/
theorem value_of_ne {σ : ℝ} {ζ : closedBall (0 : ℂ) 1}
    (h : σ * (shift ((ζ : ℂ) ^ k)).re ≠ 1) :
    value k σ ζ = (planePart k σ (ζ : ℂ) : ℂ) := if_neg h

/-- The values stay outside the holes. -/
theorem value_mem (hk : 0 < k) {σ : ℝ} (hσ : σ ^ 2 = 1) {ζ : closedBall (0 : ℂ) 1}
    (h : ζ ∈ half k σ) : value k σ ζ ∈ (⋃ j, holeDisc k j '' ball 0 1)ᶜ := by
  by_cases hne : σ * (shift ((ζ : ℂ) ^ k)).re = 1
  · rw [value_of_eq hne]
    exact infty_mem
  · rw [value_of_ne hne, coe_mem_iff, (isLiftPoint_of_mem hσ h hne).planePart_pow hk]
    exact fun _ => (isHalfPoint_of_mem hσ h).one_le_norm hne

/-- The map of a half is continuous. -/
theorem continuousOn_value (hk : 0 < k) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ContinuousOn (value k σ) (half k σ) := by
  intro ζ hζ
  have hxc : Continuous fun ω : closedBall (0 : ℂ) 1 => σ * (shift ((ω : ℂ) ^ k)).re :=
    continuous_const.mul (Complex.continuous_re.comp
      (continuous_shift.comp (continuous_subtype_val.pow k)))
  by_cases hne : σ * (shift ((ζ : ℂ) ^ k)).re = 1
  · -- near a vertex the values tend to infinity
    rw [ContinuousWithinAt, value_of_eq hne, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
    set T : ℝ := ((max R 0) ^ k + 3 / 2) ^ 2 + 1
    have hT : 1 ≤ T := le_add_of_nonneg_left (sq_nonneg _)
    have hev : ∀ᶠ ω : closedBall (0 : ℂ) 1 in 𝓝[half k σ] ζ,
        (T - 1) / (T + 1) < σ * (shift ((ω : ℂ) ^ k)).re := by
      refine nhdsWithin_le_nhds ((hxc.tendsto ζ).eventually (lt_mem_nhds ?_))
      rw [hne, div_lt_one (by linarith)]
      exact lt_add_of_lt_of_nonneg (sub_lt_self _ zero_lt_one) zero_le_one
    filter_upwards [hev, self_mem_nhdsWithin] with ω hω hω'
    by_cases h1 : σ * (shift ((ω : ℂ) ^ k)).re = 1
    · exact Or.inr (value_of_eq h1)
    · refine Or.inl ⟨planePart k σ (ω : ℂ), fun hin => ?_, (value_of_ne h1).symm⟩
      have hb : ‖planePart k σ (ω : ℂ)‖ ≤ max R 0 :=
        (mem_closedBall_zero_iff.1 (hR hin)).trans (le_max_left _ _)
      have hL := isLiftPoint_of_mem hσ hω' h1
      have hN := hL.isHalfPoint.normSq_add h1
      rw [Complex.normSq_eq_norm_sq, ← hL.planePart_pow hk] at hN
      have hle : ‖planePart k σ (ω : ℂ) ^ k + 3 / 2‖ ≤ (max R 0) ^ k + 3 / 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow]
        norm_num
        exact pow_le_pow_left₀ (norm_nonneg _) hb k
      have hden : 0 < 1 - σ * (shift ((ω : ℂ) ^ k)).re := by
        linarith [lt_of_le_of_ne hL.isHalfPoint.mul_re_le h1]
      rw [div_lt_iff₀ (add_pos (zero_lt_one.trans_le hT) zero_lt_one)] at hω
      rw [eq_div_iff hden.ne'] at hN
      have hsq : ‖planePart k σ (ω : ℂ) ^ k + 3 / 2‖ ^ 2 ≤ T - 1 := by
        have h0 : (0 : ℝ) ≤ ‖planePart k σ (ω : ℂ) ^ k + 3 / 2‖ := norm_nonneg _
        simp only [T]
        nlinarith [hle]
      nlinarith [mul_le_mul_of_nonneg_right hsq hden.le]
  · -- elsewhere the values are finite
    have hopen : ∀ᶠ ω : closedBall (0 : ℂ) 1 in 𝓝[half k σ] ζ, σ * (shift ((ω : ℂ) ^ k)).re ≠ 1 :=
      nhdsWithin_le_nhds (hxc.continuousAt.eventually_ne hne)
    refine ((OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt ?_).congr_of_eventuallyEq
      (hopen.mono fun ω hω => value_of_ne hω) (value_of_ne hne) :)
    have hQc : ContinuousAt (fun ω : closedBall (0 : ℂ) 1 =>
        halfCoord σ (shift ((ω : ℂ) ^ k))) ζ := by
      have hu : ContinuousAt (fun u : ℂ => halfCoord σ u) (shift ((ζ : ℂ) ^ k)) := by
        have hd : (1 : ℝ) - σ * (shift ((ζ : ℂ) ^ k)).re ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
        have hmk : (fun u : ℂ => halfCoord σ u) = fun u : ℂ =>
            ((σ / (1 - σ * u.re) : ℝ) : ℂ) *
              ((√(1 - u.re ^ 2 - u.im ^ 2) : ℝ) + (u.im : ℂ) * Complex.I) - 3 / 2 :=
          funext fun u => by rw [halfCoord, Complex.mk_eq_add_mul_I]
        rw [hmk]
        have hr : ContinuousAt (fun v : ℂ => σ / (1 - σ * v.re)) (shift ((ζ : ℂ) ^ k)) :=
          continuousAt_const.div (by fun_prop) hd
        refine ((Complex.continuous_ofReal.continuousAt.comp' hr).mul (by fun_prop)).sub
          continuousAt_const
      exact hu.comp (f := fun ω : closedBall (0 : ℂ) 1 => shift ((ω : ℂ) ^ k))
        (continuous_shift.comp (continuous_subtype_val.pow k)).continuousAt
    by_cases h0 : (ζ : ℂ) = 0
    · -- at the centre
      have hL := isLiftPoint_of_mem hσ hζ hne
      have hQ0 : halfCoord σ (shift ((ζ : ℂ) ^ k)) = 0 :=
        hL.halfCoord_eq_zero_iff.2 (by rw [h0, zero_pow hk.ne'])
      have hz : planePart k σ (ζ : ℂ) = 0 := by rw [planePart, h0, zero_mul]
      rw [ContinuousWithinAt, hz, tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun ω : closedBall (0 : ℂ) 1 =>
          ‖halfCoord σ (shift ((ω : ℂ) ^ k))‖ ^ ((k : ℝ)⁻¹)) (𝓝[half k σ] ζ) (𝓝 0) := by
        have h2 := (hQc.norm.rpow_const (p := (k : ℝ)⁻¹) (Or.inr (by positivity))).tendsto
        rw [hQ0, norm_zero, Real.zero_rpow (by positivity)] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [hopen, self_mem_nhdsWithin] with ω hω hω'
      rw [← (isLiftPoint_of_mem hσ hω' hω).planePart_pow hk, norm_pow,
        Real.pow_rpow_inv_natCast (norm_nonneg _) hk.ne']
    · have hζk : (ζ : ℂ) ^ k ≠ 0 := pow_ne_zero k h0
      exact (continuous_subtype_val.continuousAt.mul (ContinuousAt.comp
        (continuousAt_root k ((isLiftPoint_of_mem hσ hζ hne).div_mem_slitPlane hζk))
        (f := fun ω : closedBall (0 : ℂ) 1 =>
          halfCoord σ (shift ((ω : ℂ) ^ k)) / (ω : ℂ) ^ k)
        (hQc.div (continuous_subtype_val.pow k).continuousAt hζk))).continuousWithinAt

/-- The value on a half as a point of the domain. -/
def point (hk : 0 < k) {σ : ℝ} (hσ : σ ^ 2 = 1) (ζ : half k σ) : Domain k :=
  ⟨value k σ ζ, value_mem hk hσ ζ.2⟩

/-- The map of a half as a map into the domain is continuous. -/
theorem continuous_point (hk : 0 < k) {σ : ℝ} (hσ : σ ^ 2 = 1) : Continuous (point hk hσ) :=
  (continuousOn_value hk hσ).domRestrict.subtype_mk _

/-! ### The polygon -/

/-- The point in proportion `s` along the side `n`. -/
theorem edgePoint_pow (hk : 0 < k) (n : ℕ) (s : ℝ) :
    (CrosscapPolygon.edgePoint k (n + s) : ℂ) ^ k =
      (-1) ^ n * Complex.exp (π * s * Complex.I) := by
  have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  rw [CrosscapPolygon.edgePoint, Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

/-- The next side of a letter is turned by `π / k`. -/
theorem edgePoint_succ (j : Fin k) (s : ℝ) :
    (CrosscapPolygon.edgePoint k (2 * (j : ℕ) + 1 + s) : ℂ) =
      (CrosscapPolygon.edgePoint k (2 * (j : ℕ) + s) : ℂ) * Complex.exp (π / k * Complex.I) := by
  have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  rw [CrosscapPolygon.edgePoint, CrosscapPolygon.edgePoint, Circle.coe_exp, Circle.coe_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- A boundary point of the polygon. -/
theorem exists_edgePoint_eq (hk : 0 < k) {ζ : closedBall (0 : ℂ) 1} (h : ‖(ζ : ℂ)‖ = 1) :
    ∃ n : ℕ, n < 2 * k ∧ ∃ s ∈ Ico (0 : ℝ) 1, ζ = CrosscapPolygon.edgePoint k (n + s) := by
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective ⟨(ζ : ℂ), mem_sphere_zero_iff_norm.2 h⟩
  obtain ⟨θ, hθ, hθe⟩ := Circle.periodic_exp.exists_mem_Ico₀ two_pi_pos θ₀
  have hθζ : (ζ : ℂ) = Circle.exp θ := by rw [← hθe, hθ₀]
  have ht0 : 0 ≤ (k : ℝ) * θ / π := by have := hθ.1; positivity
  have ht1 : (k : ℝ) * θ / π < ((2 * k : ℕ) : ℝ) := by
    rw [div_lt_iff₀ pi_pos]
    push_cast
    nlinarith [hθ.2, (Nat.cast_pos.2 hk : (0 : ℝ) < k)]
  refine ⟨⌊(k : ℝ) * θ / π⌋₊, (Nat.floor_lt ht0).2 ht1, (k : ℝ) * θ / π - ⌊(k : ℝ) * θ / π⌋₊,
    ⟨sub_nonneg.2 (Nat.floor_le ht0), by linarith [Nat.lt_floor_add_one ((k : ℝ) * θ / π)]⟩,
    Subtype.ext ?_⟩
  show _ = ((Circle.exp _ : Circle) : ℂ)
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  rw [add_sub_cancel, show π * ((k : ℝ) * θ / π) / k = θ by field_simp, hθζ]

/-- A boundary point whose power lies in the upper half plane is in the first side of a letter. -/
theorem exists_first_side (hk : 0 < k) {ζ : closedBall (0 : ℂ) 1} (h : ‖(ζ : ℂ)‖ = 1)
    (him : 0 < ((ζ : ℂ) ^ k).im) :
    ∃ (j : Fin k) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧
      ζ = CrosscapPolygon.edgePoint k (2 * (j : ℕ) + s) := by
  obtain ⟨n, hn, s, hs, rfl⟩ := exists_edgePoint_eq hk h
  rw [edgePoint_pow hk] at him
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · exact ⟨⟨m, by omega⟩, s, Ico_subset_Icc_self hs, by push_cast; rfl⟩
  · exfalso
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, Complex.neg_im,
      show (π : ℂ) * s * Complex.I = ((π * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im] at him
    have : 0 ≤ Real.sin (π * s) := Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg pi_pos.le hs.1) (by nlinarith [pi_pos, hs.2])
    exact him.not_ge (neg_nonpos.2 this)

/-- A vertex is related to the first vertex. -/
theorem eqvGen_vertex (hk : 0 < k) {ζ : closedBall (0 : ℂ) 1} (h : ((ζ : ℂ) ^ k).im = 0)
    (hn : ‖(ζ : ℂ)‖ = 1) :
    Relation.EqvGen (CrosscapRel k) ζ (CrosscapPolygon.edgePoint k 0) := by
  obtain ⟨n, hn', s, hs, rfl⟩ := exists_edgePoint_eq hk hn
  rw [edgePoint_pow hk] at h
  have hs0 : s = 0 := by
    rw [show (π : ℂ) * s * Complex.I = ((π * s : ℝ) : ℂ) * Complex.I by push_cast; exact rfl] at h
    have hsin : Real.sin (π * s) = 0 := by
      rcases neg_one_pow_eq_or ℂ n with hp | hp <;>
        simpa [hp, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im] using h
    by_contra hne
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (lt_of_le_of_ne hs.1 (Ne.symm hne)))
      (by nlinarith [pi_pos, hs.2])).ne' hsin
  subst hs0
  rw [add_zero]
  exact Quotient.exact (CrosscapPolygon.rim_natCast
    (f := Quotient.mk (Relation.EqvGen.setoid (CrosscapRel k))) (fun _ _ => Quotient.eq) hn'.le)

/-- The shift takes only boundary points to boundary points. -/
theorem norm_eq_one_of_norm_shift (hk : 0 < k) {ζ : closedBall (0 : ℂ) 1}
    (h : ‖shift ((ζ : ℂ) ^ k)‖ = 1) : ‖(ζ : ℂ)‖ = 1 ∧ shift ((ζ : ℂ) ^ k) = (ζ : ℂ) ^ k := by
  have hle : ‖(ζ : ℂ) ^ k‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 ζ.2)
  have h1 : ‖(ζ : ℂ) ^ k‖ = 1 := by
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have := norm_add_le ((ζ : ℂ) ^ k) ((5 / 13 * (1 - ‖(ζ : ℂ) ^ k‖) : ℝ) : ℂ)
    rw [← shift, h, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (by norm_num) (sub_nonneg.2 hlt.le))] at this
    linarith
  refine ⟨?_, shift_of_norm_eq_one h1⟩
  rw [norm_pow] at h1
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne' |>.1 h1

/-- Only boundary points of real power, the vertices, go to infinity. -/
theorem vertex_facts (hk : 0 < k) {σ : ℝ} (hσ : σ ^ 2 = 1) {ζ : closedBall (0 : ℂ) 1}
    (h : σ * (shift ((ζ : ℂ) ^ k)).re = 1) : ((ζ : ℂ) ^ k).im = 0 ∧ ‖(ζ : ℂ)‖ = 1 := by
  have hu := isHalfPoint_of_mem hσ (show ζ ∈ half k σ from (h.symm ▸ zero_le_one :))
  have hx : (shift ((ζ : ℂ) ^ k)).re ^ 2 = 1 := by
    have h2 : (σ * (shift ((ζ : ℂ) ^ k)).re) ^ 2 = 1 := by rw [h, one_pow]
    rwa [mul_pow, hσ, one_mul] at h2
  have hy : (shift ((ζ : ℂ) ^ k)).im = 0 := by nlinarith [hu.sq_add_sq_le]
  refine ⟨shift_im _ ▸ hy, (norm_eq_one_of_norm_shift hk ?_).1⟩
  rw [Complex.norm_def, Complex.normSq_apply, hy, ← sq, hx]
  simp

/-- The two halves meet the circle of one hole at opposite parameters. -/
theorem exists_fold (hk : 0 < k) {ζ : closedBall (0 : ℂ) 1}
    (h : (shift ((ζ : ℂ) ^ k)).re = 0) :
    ∃ (j : Fin k) (ξ : Circle),
      value k 1 ζ = (holeCircle k j ξ : OnePoint ℂ) ∧
      value k (-1) ζ = (holeCircle k j (-ξ) : OnePoint ℂ) ∧
      (ζ : ℂ) = rho k j * root k (-((ζ : ℂ) ^ k)) ∧ (ξ : ℂ).im = ((ζ : ℂ) ^ k).im := by
  set u := shift ((ζ : ℂ) ^ k) with hu
  have h1 : (1 : ℝ) * u.re ≠ 1 := by rw [h]; norm_num
  have h2 : (-1 : ℝ) * u.re ≠ 1 := by rw [h]; norm_num
  have hm1 : ζ ∈ half k 1 := show (0 : ℝ) ≤ 1 * u.re by rw [h, mul_zero]
  have hm2 : ζ ∈ half k (-1) := show (0 : ℝ) ≤ -1 * u.re by rw [h, mul_zero]
  have hle := (isHalfPoint_of_mem (one_pow 2) hm1).sq_add_sq_le
  rw [← hu, h] at hle
  have hne : (ζ : ℂ) ^ k ≠ 0 := fun h0 => by
    rw [hu, h0] at h
    norm_num [shift] at h
  have hre : ((ζ : ℂ) ^ k).re ≤ 0 := by
    have hp : ‖(ζ : ℂ) ^ k‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 ζ.2)
    rw [hu, shift_re] at h
    linarith
  obtain ⟨j, hj⟩ := exists_rho_eq hk (w := (ζ : ℂ) / root k (-((ζ : ℂ) ^ k)))
    (by rw [div_pow, root_pow hk, div_neg, div_self hne])
  have hζ : (ζ : ℂ) = rho k j * root k (-((ζ : ℂ) ^ k)) := by
    rw [← hj, div_mul_cancel₀ _ (root_ne_zero hk (neg_ne_zero.2 hne))]
  let ξ : Circle := ⟨⟨√(1 - u.im ^ 2), u.im⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt (by nlinarith)]
    ring_nf
    simp)⟩
  have hQ1 : halfCoord 1 u = (ξ : ℂ) - 3 / 2 := by
    simp only [halfCoord, h, mul_zero, sub_zero, div_one, Complex.ofReal_one, one_mul,
      zero_pow two_ne_zero]
    rfl
  have hQ2 : halfCoord (-1) u = -(ξ : ℂ) - 3 / 2 := by
    simp only [halfCoord, h, mul_zero, sub_zero, div_one, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_mul, zero_pow two_ne_zero]
    rfl
  have hξ : |(ξ : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe ξ).le
  rw [abs_le] at hξ
  refine ⟨j, ξ, ?_, ?_, hζ, shift_im _⟩
  · rw [value_of_ne h1, planePart_eq_rho hre hne (by rw [← hu, hQ1]; simp; linarith [hξ.2]) hζ,
      ← hu, hQ1, neg_sub]
    rfl
  · rw [value_of_ne h2, planePart_eq_rho hre hne (by rw [← hu, hQ2]; simp; linarith [hξ.1]) hζ,
      ← hu, hQ2, neg_sub, sub_neg_eq_add]
    show _ = ((rho k j * root k (3 / 2 - ((-ξ : Circle) : ℂ)) : ℂ) : OnePoint ℂ)
    rw [Circle.coe_neg, sub_neg_eq_add]
/-- The lifts over the two halves give one point on the two sides of a letter. -/
theorem exists_point_next (hk : 0 < k) {σ σ' : ℝ} (hσ : σ ^ 2 = 1) (hσ' : σ' ^ 2 = 1)
    (he' : σ' = -σ) (j : Fin k) (s : ℝ)
    (him : 0 < ((CrosscapPolygon.edgePoint k (2 * (j : ℕ) + s) : ℂ) ^ k).im)
    (ha : CrosscapPolygon.edgePoint k (2 * (j : ℕ) + s) ∈ half k σ) :
    ∃ hb : CrosscapPolygon.edgePoint k (2 * (j : ℕ) + 1 + s) ∈ half k σ',
      point hk hσ ⟨_, ha⟩ = point hk hσ' ⟨_, hb⟩ := by
  subst he'
  have hn : ‖(CrosscapPolygon.edgePoint k (2 * (j : ℕ) + s) : ℂ)‖ = 1 := Circle.norm_coe _
  have hL : σ * (shift ((CrosscapPolygon.edgePoint k (2 * (j : ℕ) + s) : ℂ) ^ k)).re ≠ 1 :=
    fun h => him.ne' (vertex_facts hk hσ h).1
  obtain ⟨hL', he⟩ := planePart_next hk (isLiftPoint_of_mem hσ ha hL) hn him
  rw [← edgePoint_succ] at hL' he
  exact ⟨hL'.isHalfPoint.nonneg, Subtype.ext ((value_of_ne hL).trans
    ((congrArg OnePoint.some he).symm.trans (value_of_ne hL'.ne_one).symm))⟩

/-- The two sides of a letter are related. -/
theorem eqvGen_side (j : Fin k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Relation.EqvGen (CrosscapRel k) (CrosscapPolygon.edgePoint k (2 * (j : ℕ) + s))
      (CrosscapPolygon.edgePoint k (2 * (j : ℕ) + 1 + s)) :=
  .rel _ _ ⟨j, s, hs, rfl, rfl⟩

/-- Over one half, only vertices have a value in common with another point. -/
theorem eqvGen_of_point_eq (hk : 0 < k) {σ : ℝ} (hσ : σ ^ 2 = 1) (a b : half k σ)
    (h : point hk hσ a = point hk hσ b) :
    Relation.EqvGen (CrosscapRel k) (a : closedBall (0 : ℂ) 1) b := by
  have h' : value k σ a = value k σ b := congrArg Subtype.val h
  by_cases ha : σ * (shift (((a : closedBall (0 : ℂ) 1) : ℂ) ^ k)).re = 1 <;>
    by_cases hb : σ * (shift (((b : closedBall (0 : ℂ) 1) : ℂ) ^ k)).re = 1
  · obtain ⟨ha1, ha2⟩ := vertex_facts hk hσ ha
    obtain ⟨hb1, hb2⟩ := vertex_facts hk hσ hb
    exact .trans _ _ _ (eqvGen_vertex hk ha1 ha2) (.symm _ _ (eqvGen_vertex hk hb1 hb2))
  · rw [value_of_eq ha, value_of_ne hb] at h'
    exact absurd h' (OnePoint.infty_ne_coe _)
  · rw [value_of_ne ha, value_of_eq hb] at h'
    exact absurd h' (OnePoint.coe_ne_infty _)
  · rw [value_of_ne ha, value_of_ne hb, OnePoint.coe_eq_coe] at h'
    rw [show (a : closedBall (0 : ℂ) 1) = b from Subtype.ext
      ((isLiftPoint_of_mem hσ a.2 ha).planePart_inj hk (isLiftPoint_of_mem hσ b.2 hb) h')]
    exact .refl _

/-- A common value of the two halves comes from the two sides of a letter. -/
theorem eqvGen_of_point_eq_point (hk : 0 < k) (a : half k 1) (b : half k (-1))
    (h : point hk (one_pow 2) a = point hk neg_one_sq b) :
    Relation.EqvGen (CrosscapRel k) (a : closedBall (0 : ℂ) 1) b := by
  have h' : value k 1 a = value k (-1) b := congrArg Subtype.val h
  by_cases ha : (1 : ℝ) * (shift (((a : closedBall (0 : ℂ) 1) : ℂ) ^ k)).re = 1 <;>
    by_cases hb : (-1 : ℝ) * (shift (((b : closedBall (0 : ℂ) 1) : ℂ) ^ k)).re = 1
  · obtain ⟨ha1, ha2⟩ := vertex_facts hk (one_pow 2) ha
    obtain ⟨hb1, hb2⟩ := vertex_facts hk neg_one_sq hb
    exact .trans _ _ _ (eqvGen_vertex hk ha1 ha2) (.symm _ _ (eqvGen_vertex hk hb1 hb2))
  · rw [value_of_eq ha, value_of_ne hb] at h'
    exact absurd h' (OnePoint.infty_ne_coe _)
  · rw [value_of_ne ha, value_of_eq hb] at h'
    exact absurd h' (OnePoint.coe_ne_infty _)
  rw [value_of_ne ha, value_of_ne hb, OnePoint.coe_eq_coe] at h'
  have hLa := isLiftPoint_of_mem (one_pow 2) a.2 ha
  have hLb := isLiftPoint_of_mem neg_one_sq b.2 hb
  set ua := shift (((a : closedBall (0 : ℂ) 1) : ℂ) ^ k) with hua
  set ub := shift (((b : closedBall (0 : ℂ) 1) : ℂ) ^ k) with hub
  have hQ : halfCoord 1 ua = halfCoord (-1) ub := by
    rw [← hLa.planePart_pow hk, h', hLb.planePart_pow hk]
  have hda : 0 < 1 - ua.re := by
    have := lt_of_le_of_ne hLa.isHalfPoint.mul_re_le ha
    linarith
  have hdb : 0 < 1 + ub.re := by
    have := lt_of_le_of_ne hLb.isHalfPoint.mul_re_le hb
    linarith
  -- both points are on the boundary
  have hre := congrArg Complex.re hQ
  rw [halfCoord_re, halfCoord_re, one_mul, sub_left_inj, neg_one_mul, sub_neg_eq_add] at hre
  have hpa : 0 ≤ 1 / (1 - ua.re) * √(1 - ua.re ^ 2 - ua.im ^ 2) := by positivity
  have hpb : 0 ≤ 1 / (1 + ub.re) * √(1 - ub.re ^ 2 - ub.im ^ 2) := by positivity
  rw [neg_div, neg_mul] at hre
  have sa : √(1 - ua.re ^ 2 - ua.im ^ 2) = 0 := by
    rcases mul_eq_zero.1 (le_antisymm (hre.trans_le (neg_nonpos.2 hpb)) hpa) with h0 | h0
    · exact absurd h0 (by positivity)
    · exact h0
  have sb : √(1 - ub.re ^ 2 - ub.im ^ 2) = 0 := by
    rcases mul_eq_zero.1 (le_antisymm (by linarith) hpb) with h0 | h0
    · exact absurd h0 (by positivity)
    · exact h0
  have hna : ‖ua‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, Real.sqrt_eq_one]
    nlinarith [Real.sqrt_eq_zero'.1 sa, hLa.isHalfPoint.sq_add_sq_le]
  have hnb : ‖ub‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, Real.sqrt_eq_one]
    nlinarith [Real.sqrt_eq_zero'.1 sb, hLb.isHalfPoint.sq_add_sq_le]
  obtain ⟨hna1, hsa⟩ := norm_eq_one_of_norm_shift hk hna
  obtain ⟨hnb1, hsb⟩ := norm_eq_one_of_norm_shift hk hnb
  have him := congrArg Complex.im hQ
  rw [halfCoord_im, halfCoord_im, one_mul, neg_one_mul, sub_neg_eq_add] at him
  have hxy : ua.im ≠ 0 := by
    intro h0
    have hx2 : ua.re ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq ua
      rw [hna, Complex.normSq_apply, h0] at this
      linarith
    have hnn : (0 : ℝ) ≤ 1 * ua.re := hLa.isHalfPoint.nonneg
    nlinarith
  rcases lt_or_gt_of_ne hxy with hneg | hpos
  · -- the left point is the first
    have hbpos : 0 < (((b : closedBall (0 : ℂ) 1) : ℂ) ^ k).im := by
      rw [← hsb, ← hub]
      have h1 : 1 / (1 - ua.re) * ua.im < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
      rw [him, neg_div, neg_mul, neg_lt_zero] at h1
      exact pos_of_mul_pos_right h1 (by positivity)
    obtain ⟨j, s, hs, hbe⟩ := exists_first_side hk hnb1 hbpos
    obtain ⟨b, hbm⟩ := b
    subst hbe
    obtain ⟨hc, he⟩ :=
      exists_point_next hk neg_one_sq (one_pow 2) (neg_neg 1).symm j s hbpos hbm
    rw [he] at h
    exact .trans _ _ _ (eqvGen_of_point_eq hk (one_pow 2) a ⟨_, hc⟩ h)
      (.symm _ _ (eqvGen_side j hs))
  · have hapos : 0 < (((a : closedBall (0 : ℂ) 1) : ℂ) ^ k).im := by rw [← hsa]; exact hpos
    obtain ⟨j, s, hs, hae⟩ := exists_first_side hk hna1 hapos
    obtain ⟨a, ham⟩ := a
    subst hae
    obtain ⟨hc, he⟩ := exists_point_next hk (one_pow 2) neg_one_sq rfl j s hapos ham
    rw [he] at h
    exact .trans _ _ _ (eqvGen_side j hs) (eqvGen_of_point_eq hk neg_one_sq ⟨_, hc⟩ b h)

/-- Only the cut goes to the circles of the holes. -/
theorem re_shift_eq_zero (hk : 0 < k) {σ : ℝ} (hσ : σ ^ 2 = 1) (c : half k σ) {i : Fin k}
    {η : Circle} (h : point hk hσ c = holeCircle k i η) :
    (shift (((c : closedBall (0 : ℂ) 1) : ℂ) ^ k)).re = 0 := by
  have h' : value k σ c = _ := congrArg Subtype.val h
  by_cases hv : σ * (shift (((c : closedBall (0 : ℂ) 1) : ℂ) ^ k)).re = 1
  · rw [value_of_eq hv] at h'
    exact absurd h' (OnePoint.infty_ne_coe _)
  rw [value_of_ne hv] at h'
  have hL := isLiftPoint_of_mem hσ c.2 hv
  have hN := hL.isHalfPoint.normSq_add hv
  rw [← hL.planePart_pow hk, OnePoint.coe_eq_coe.1 h', rho_mul_root_pow, neg_sub,
    sub_add_cancel, Circle.normSq_coe, eq_div_iff (sub_ne_zero.2 (Ne.symm hv))] at hN
  have hσ0 : σ ≠ 0 := fun h0 => by rw [h0] at hσ; norm_num at hσ
  exact (mul_eq_zero.1 (by linarith : σ * _ = 0)).resolve_left hσ0

/-- A point of the cut on the circle of a hole, seen from the right half. -/
theorem exists_value_one_eq (hk : 0 < k) {c : closedBall (0 : ℂ) 1} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hc : c ∈ half k σ) {i : Fin k} {η : Circle} (h0 : (shift ((c : ℂ) ^ k)).re = 0)
    (h : point hk hσ ⟨c, hc⟩ = holeCircle k i η) :
    ∃ η' : Circle, (η' = η ∨ η' = -η) ∧ 0 ≤ (η' : ℂ).re ∧
      value k 1 c = (holeCircle k i η' : OnePoint ℂ) := by
  obtain ⟨j, η₀, e1, e2, -, -⟩ := exists_fold hk h0
  have hv : (1 : ℝ) * (shift ((c : ℂ) ^ k)).re ≠ 1 := by rw [h0]; norm_num
  have hre : 0 ≤ (η₀ : ℂ).re := by
    have hL := isLiftPoint_of_mem (one_pow 2) (show c ∈ half k 1 from
      show (0 : ℝ) ≤ 1 * _ by rw [h0, mul_zero]) hv
    have hs := hL.isHalfPoint.sign_re
    rw [value_of_ne hv] at e1
    rw [← hL.planePart_pow hk, OnePoint.coe_eq_coe.1 e1, rho_mul_root_pow] at hs
    norm_num at hs
    exact hs
  obtain rfl | rfl := sq_eq_one_iff.1 hσ
  · obtain ⟨rfl, rfl⟩ := holeCircle_inj
      ((show point hk hσ ⟨c, hc⟩ = holeCircle k j η₀ from Subtype.ext e1).symm.trans h)
    exact ⟨η₀, Or.inl rfl, hre, e1⟩
  · obtain ⟨rfl, hη⟩ := holeCircle_inj
      ((show point hk hσ ⟨c, hc⟩ = holeCircle k j (-η₀) from Subtype.ext e2).symm.trans h)
    exact ⟨η₀, Or.inr (by rw [← hη, neg_neg]), hre, e1⟩

/-- The two ends of the cut at one hole are related: they are the middles of two sides. -/
theorem eqvGen_of_value_eq_opposite (hk : 0 < k) {i : Fin k} {c d : closedBall (0 : ℂ) 1}
    (hc : c ∈ half k 1) (hd : d ∈ half k 1) {θ : Circle} (hθre : (θ : ℂ).re = 0)
    (hθim : 0 < (θ : ℂ).im) (hc0 : (shift ((c : ℂ) ^ k)).re = 0)
    (hcv : value k 1 c = (holeCircle k i θ : OnePoint ℂ))
    (hdv : value k 1 d = (holeCircle k i (-θ) : OnePoint ℂ)) :
    Relation.EqvGen (CrosscapRel k) c d := by
  obtain ⟨j, η₁, e1, e2, -, hηim⟩ := exists_fold hk hc0
  obtain ⟨rfl, rfl⟩ := holeCircle_inj (Subtype.ext (e1.symm.trans hcv) :
    holeCircle k j η₁ = holeCircle k i θ)
  have hθ1 : (η₁ : ℂ).im = 1 := by
    have := Circle.normSq_coe η₁
    rw [Complex.normSq_apply, hθre] at this
    nlinarith
  rw [hθ1] at hηim
  have hnorm : ‖shift ((c : ℂ) ^ k)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, hc0, shift_im, ← hηim]
    simp
  obtain ⟨hc1, -⟩ := norm_eq_one_of_norm_shift hk hnorm
  obtain ⟨l, s, hs, rfl⟩ := exists_first_side hk hc1 (hηim ▸ one_pos)
  obtain ⟨hb, he⟩ := exists_point_next hk (one_pow 2) neg_one_sq rfl l s (hηim ▸ one_pos) hc
  refine .trans _ _ _ (eqvGen_side l hs) ?_
  have hcm : CrosscapPolygon.edgePoint k (2 * (l : ℕ) + 1 + s) ∈ half k 1 := by
    have hm : (0 : ℝ) ≤ -1 * _ := hb
    show (0 : ℝ) ≤ 1 * _
    have hbre : ((CrosscapPolygon.edgePoint k (2 * (l : ℕ) + 1 + s) : ℂ) ^ k) =
        -((CrosscapPolygon.edgePoint k (2 * (l : ℕ) + s) : ℂ) ^ k) := by
      rw [edgePoint_succ, mul_pow, ← Complex.exp_nat_mul,
        show (k : ℂ) * (π / k * Complex.I) = π * Complex.I by
          rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hk.ne')],
        Complex.exp_pi_mul_I, mul_neg, mul_one]
    obtain ⟨-, hsc⟩ := norm_eq_one_of_norm_shift hk hnorm
    rw [hbre, shift_of_norm_eq_one (by rw [norm_neg, norm_pow, hc1, one_pow]),
      Complex.neg_re, ← hsc, hc0]
    norm_num
  have h0 : (shift ((CrosscapPolygon.edgePoint k (2 * (l : ℕ) + 1 + s) : ℂ) ^ k)).re = 0 := by
    have h1 : (0 : ℝ) ≤ 1 * _ := hcm
    have h2 : (0 : ℝ) ≤ -1 * _ := hb
    linarith
  obtain ⟨j', η₂, f1, f2, -, -⟩ := exists_fold hk h0
  have h3 : holeCircle k j η₁ = holeCircle k j' (-η₂) :=
    Subtype.ext (e1.symm.trans ((congrArg Subtype.val he).trans f2))
  obtain ⟨rfl, rfl⟩ := holeCircle_inj h3
  refine eqvGen_of_point_eq hk (one_pow 2) ⟨_, hcm⟩ ⟨d, hd⟩ (Subtype.ext (f1.trans ?_))
  rw [neg_neg] at hdv
  exact hdv.symm

/-- **The folded sphere is the polygon.** -/
theorem exists_model (hk : 0 < k) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y),
      IsClosedGluing Y 0 k 0 ∧ IsNonorientableOfGenus Y k := by
  classical
  have : CompactSpace (Domain k) := (isOfType_domain k).compactSpace
  have hgc : ∀ i, Continuous (gluingCircles (holeCircle k) (fun i : Fin 0 => i.elim0)
      (fun i : Fin 0 => i.elim0) i) := by
    rintro (i | ⟨i, s⟩ | i)
    exacts [continuous_holeCircle i, i.elim0, i.elim0]
  have hgi : ∀ i, Injective (gluingCircles (holeCircle k) (fun i : Fin 0 => i.elim0)
      (fun i : Fin 0 => i.elim0) i) := by
    rintro (i | ⟨i, s⟩ | i)
    exacts [fun a b h => (holeCircle_inj h).2, i.elim0, i.elim0]
  have hgd : Pairwise fun i j => Disjoint
      (range (gluingCircles (holeCircle k) (fun i : Fin 0 => i.elim0)
        (fun i : Fin 0 => i.elim0) i))
      (range (gluingCircles (holeCircle k) (fun i : Fin 0 => i.elim0)
        (fun i : Fin 0 => i.elim0) j)) := by
    rintro (i | ⟨i, s⟩ | i) (j | ⟨j, t⟩ | j) hij
    all_goals first | exact i.elim0 | exact j.elim0 | skip
    refine disjoint_left.2 ?_
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    exact hij (congrArg Sum.inl (holeCircle_inj hb).1).symm
  obtain ⟨Y, _, _, _, q, hqc, hqs, hq⟩ :=
    exists_circle_gluing (holeCircle k) (fun i => i.elim0) hgc hgi hgd
  have hcl : IsClosedGluing Y 0 k 0 := by
    refine ⟨Domain k, inferInstance, inferInstance, inferInstance, holeCircle k,
      fun i => i.elim0, q, isOfType_domain k,
      { continuous_circle := hgc
        injective_circle := hgi
        not_isPlanarAt := ?_
        pairwise_disjoint := hgd
        continuous := hqc
        eq_iff := hq }, hqs⟩
    rintro (i | ⟨i, s⟩ | i) z
    exacts [not_isPlanarAt_holeCircle i z, i.elim0, i.elim0]
  let f : closedBall (0 : ℂ) 1 → Y := fun ζ =>
    if h : ζ ∈ half k 1 then q (point hk (one_pow 2) ⟨ζ, h⟩)
    else q (point hk (σ := -1) (by norm_num) ⟨ζ, by
      have h' : ¬ (0 : ℝ) ≤ 1 * (shift ((ζ : ℂ) ^ k)).re := h
      show (0 : ℝ) ≤ -1 * _
      linarith⟩)
  have hfold : ∀ (i : Fin k) (ξ : Circle), q (holeCircle k i ξ) = q (holeCircle k i (-ξ)) :=
    fun i ξ => (hq _ _).2 (Or.inr (Or.inl ⟨i, ξ, rfl, rfl⟩))
  -- the value in either half
  have hf : ∀ {σ : ℝ} (hσ : σ ^ 2 = 1) (ζ : half k σ), f ζ = q (point hk hσ ζ) := by
    intro σ hσ ζ
    obtain ⟨ζ, hζ⟩ := ζ
    obtain rfl | rfl := sq_eq_one_iff.1 hσ
    · simp only [f, dif_pos hζ]
    · by_cases h : ζ ∈ half k 1
      · have h0 : (shift ((ζ : ℂ) ^ k)).re = 0 := by
          have h1 : (0 : ℝ) ≤ 1 * (shift ((ζ : ℂ) ^ k)).re := h
          have h2 : (0 : ℝ) ≤ -1 * (shift ((ζ : ℂ) ^ k)).re := hζ
          linarith
        obtain ⟨j, ξ, e1, e2, -, -⟩ := exists_fold hk h0
        simp only [f, dif_pos h]
        rw [show point hk (one_pow 2) ⟨ζ, h⟩ = holeCircle k j ξ from Subtype.ext e1,
          show point hk hσ ⟨ζ, hζ⟩ = holeCircle k j (-ξ) from Subtype.ext e2]
        exact hfold j ξ
      · simp only [f, dif_neg h]
  have hm1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hm2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hcover : ∀ ζ, ζ ∈ half k 1 ∨ ζ ∈ half k (-1) := fun ζ => by
    show (0 : ℝ) ≤ 1 * _ ∨ (0 : ℝ) ≤ -1 * _
    rcases le_total 0 (shift ((ζ : ℂ) ^ k)).re with h | h
    · exact Or.inl (mul_nonneg zero_le_one h)
    · exact Or.inr (mul_nonneg_of_nonpos_of_nonpos (by norm_num) h)
  have hfc : Continuous f := by
    have hcl' : ∀ σ : ℝ, IsClosed (half k σ) := fun σ => isClosed_le continuous_const
      (continuous_const.mul (Complex.continuous_re.comp
        (continuous_shift.comp (continuous_subtype_val.pow k))))
    refine continuousOn_univ.1 ((ContinuousOn.union_of_isClosed ?_ ?_ (hcl' 1) (hcl' (-1))).mono
      fun ζ _ => hcover ζ) <;> rw [continuousOn_iff_continuous_domRestrict]
    · exact (hqc.comp (continuous_point hk hm1)).congr fun ζ => (hf hm1 ζ).symm
    · exact (hqc.comp (continuous_point hk hm2)).congr fun ζ => (hf hm2 ζ).symm
  have hfs : Surjective f := by
    intro y
    obtain ⟨⟨z, hz⟩, rfl⟩ := hqs y
    induction z using OnePoint.rec with
    | infty =>
      have h1 : (1 : ℝ) * (shift ((1 : ℂ) ^ k)).re = 1 := by
        rw [one_pow, shift_of_norm_eq_one norm_one]
        simp
      refine ⟨⟨1, by simp⟩, ?_⟩
      rw [hf hm1 ⟨⟨1, by simp⟩, show (0 : ℝ) ≤ 1 * _ by rw [h1]; exact zero_le_one⟩]
      exact congrArg q (Subtype.ext (value_of_eq h1))
    | coe z =>
      obtain ⟨σ, hσ, hre⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 ≤ σ * ((z ^ k).re + 3 / 2) := by
        rcases le_total 0 ((z ^ k).re + 3 / 2) with h | h
        · exact ⟨1, hm1, mul_nonneg zero_le_one h⟩
        · exact ⟨-1, hm2, mul_nonneg_of_nonpos_of_nonpos (by norm_num) h⟩
      obtain ⟨ζ, hL, rfl⟩ := exists_planePart_eq hk hσ ((coe_mem_iff z).1 hz hk) hre
      refine ⟨⟨ζ, mem_closedBall_zero_iff.2 hL.norm_le⟩, ?_⟩
      rw [hf hσ ⟨⟨ζ, mem_closedBall_zero_iff.2 hL.norm_le⟩, hL.isHalfPoint.nonneg⟩]
      exact congrArg q (Subtype.ext (value_of_ne hL.ne_one))
  -- the two sides of a letter, off the cut
  have hside : ∀ (j : Fin k) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      f (CrosscapPolygon.edgePoint k (2 * (j : ℕ) + s)) =
        f (CrosscapPolygon.edgePoint k (2 * (j : ℕ) + 1 + s)) := by
    intro j s hs
    have hpow : (CrosscapPolygon.edgePoint k (2 * (j : ℕ) + s) : ℂ) ^ k =
        Complex.exp (π * s * Complex.I) := by
      have := edgePoint_pow hk (2 * (j : ℕ)) s
      rw [pow_mul, neg_one_sq, one_pow, one_mul] at this
      exact_mod_cast this
    by_cases hv : s = 0 ∨ s = 1
    · -- both are vertices
      have hvert : ∀ m : ℕ, f (CrosscapPolygon.edgePoint k m) = q ⟨∞, infty_mem⟩ := by
        intro m
        have hp : (CrosscapPolygon.edgePoint k m : ℂ) ^ k = (-1) ^ m := by
          simpa using edgePoint_pow hk m 0
        have hval : ∀ {σ : ℝ}, σ ^ 2 = 1 → σ = ((-1) ^ m : ℝ) →
            σ * (shift ((CrosscapPolygon.edgePoint k m : ℂ) ^ k)).re = 1 := fun {σ} hσ he => by
          rw [hp, shift_of_norm_eq_one (by simp), show ((-1 : ℂ) ^ m).re = σ by
            rw [he, show ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) by push_cast; exact rfl,
              Complex.ofReal_re],
            ← sq, hσ]
        have hsq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h1 := hval hsq rfl
        rw [hf hsq ⟨_, show (0 : ℝ) ≤ _ by rw [h1]; exact zero_le_one⟩]
        exact congrArg q (Subtype.ext (value_of_eq h1))
      have e0 := hvert (2 * (j : ℕ))
      have e1 := hvert (2 * (j : ℕ) + 1)
      have e2 := hvert (2 * (j : ℕ) + 2)
      push_cast at e0 e1 e2
      rcases hv with rfl | rfl
      · rw [add_zero, add_zero, e0, e1]
      · rw [e1, show (2 : ℝ) * (j : ℕ) + 1 + 1 = 2 * (j : ℕ) + 2 by ring, e2]
    · rw [not_or] at hv
      have him : 0 < ((CrosscapPolygon.edgePoint k (2 * (j : ℕ) + s) : ℂ) ^ k).im := by
        rw [hpow, show (π : ℂ) * s * Complex.I = ((π * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_im]
        exact Real.sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (lt_of_le_of_ne hs.1 (Ne.symm hv.1)))
          (mul_lt_of_lt_one_right pi_pos (lt_of_le_of_ne hs.2 hv.2))
      rcases hcover (CrosscapPolygon.edgePoint k (2 * (j : ℕ) + s)) with ha | ha
      · obtain ⟨hb, he⟩ := exists_point_next hk hm1 hm2 rfl j s him ha
        exact (hf hm1 ⟨_, ha⟩).trans ((congrArg q he).trans (hf _ ⟨_, hb⟩).symm)
      · obtain ⟨hb, he⟩ := exists_point_next hk hm2 hm1 (neg_neg 1).symm j s him ha
        exact (hf hm2 ⟨_, ha⟩).trans ((congrArg q he).trans (hf _ ⟨_, hb⟩).symm)
  -- equal values come from the identifications
  have hgood : ∀ a b, f a = f b → Relation.EqvGen (CrosscapRel k) a b := by
    intro a b hab
    obtain ⟨σa, hσa, ha⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ a ∈ half k σ :=
      (hcover a).elim (fun h => ⟨1, hm1, h⟩) fun h => ⟨-1, hm2, h⟩
    obtain ⟨σb, hσb, hb⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ b ∈ half k σ :=
      (hcover b).elim (fun h => ⟨1, hm1, h⟩) fun h => ⟨-1, hm2, h⟩
    rw [hf hσa ⟨a, ha⟩, hf hσb ⟨b, hb⟩, hq] at hab
    rcases hab with h | ⟨i, ξ, h₁, h₂⟩ | ⟨i, -⟩
    · obtain rfl | rfl := sq_eq_one_iff.1 hσa <;> obtain rfl | rfl := sq_eq_one_iff.1 hσb
      · exact eqvGen_of_point_eq hk hm1 ⟨a, ha⟩ ⟨b, hb⟩ h
      · exact eqvGen_of_point_eq_point hk ⟨a, ha⟩ ⟨b, hb⟩ h
      · exact .symm _ _ (eqvGen_of_point_eq_point hk ⟨b, hb⟩ ⟨a, ha⟩ h.symm)
      · exact eqvGen_of_point_eq hk hm2 ⟨a, ha⟩ ⟨b, hb⟩ h
    · -- points on the circle of a hole, one on each side of the cut
      have ha0 := re_shift_eq_zero hk hσa _ h₁
      have hb0 := re_shift_eq_zero hk hσb _ h₂
      obtain ⟨η, hη, hηre, hηa⟩ := exists_value_one_eq hk hσa ha ha0 h₁
      obtain ⟨η', hη', hη're, hη'b⟩ := exists_value_one_eq hk hσb hb hb0 h₂
      have ha1 : a ∈ half k 1 := show (0 : ℝ) ≤ 1 * _ by rw [ha0, mul_zero]
      have hb1 : b ∈ half k 1 := show (0 : ℝ) ≤ 1 * _ by rw [hb0, mul_zero]
      have hcases : η' = η ∨ η' = -η := by
        rcases hη with rfl | rfl <;> rcases hη' with rfl | rfl <;> simp
      rcases hcases with rfl | rfl
      · exact eqvGen_of_point_eq hk hm1 ⟨a, ha1⟩ ⟨b, hb1⟩ (Subtype.ext (hηa.trans hη'b.symm))
      · rw [Circle.coe_neg, Complex.neg_re] at hη're
        have hre0 : (η : ℂ).re = 0 := by linarith
        have hη1 : (η : ℂ).im ^ 2 = 1 := by
          have := Circle.normSq_coe η
          rw [Complex.normSq_apply, hre0] at this
          linarith
        rcases lt_or_gt_of_ne (show (η : ℂ).im ≠ 0 from fun h0 => by simp [h0] at hη1) with h | h
        · refine .symm _ _ (eqvGen_of_value_eq_opposite hk hb1 ha1
            (θ := -η) (by simp [hre0]) (by simpa using h) hb0 hη'b ?_)
          rw [neg_neg]
          exact hηa
        · exact eqvGen_of_value_eq_opposite hk ha1 hb1 hre0 h ha0 hηa hη'b
    · exact i.elim0
  refine ⟨Y, inferInstance, inferInstance, hcl, hk, f,
    hfc.isClosedMap.isQuotientMap hfc hfs, fun a b => ⟨hgood a b, fun h => ?_⟩⟩
  induction h with
  | rel a b hab =>
    obtain ⟨j, s, hs, ha, hb⟩ := hab
    rw [show a = CrosscapPolygon.edgePoint k (2 * (j : ℕ) + s) from Subtype.ext ha,
      show b = CrosscapPolygon.edgePoint k (2 * (j : ℕ) + 1 + s) from Subtype.ext hb]
    exact hside j s hs
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end FoldedSphere

/-- **A sphere with `k ≥ 1` crosscaps** is the closed non-orientable surface of genus `k`. -/
theorem IsClosedGluing.isNonorientableOfGenus {X : Type*} [TopologicalSpace X] [T2Space X]
    {k : ℕ} (hk : 0 < k) (h : IsClosedGluing X 0 k 0) : IsNonorientableOfGenus X k := by
  obtain ⟨Y, _, _, hY, hN⟩ := FoldedSphere.exists_model hk
  obtain ⟨e⟩ := hY.nonempty_homeomorph h
  obtain ⟨-, f, hq, hf⟩ := hN
  exact ⟨hk, e ∘ f, e.isQuotientMap.comp hq,
    fun z w => e.injective.eq_iff.trans (hf z w)⟩

end Surface
