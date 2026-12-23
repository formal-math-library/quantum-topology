/-
Every closed surface is a polygon with paired sides.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.PolygonGluing
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapPolar
import Canon.Lemmas.StableMappingClass.Moduli.PolygonModel.Basic
import Canon.Lemmas.Surface.ClosedTypes.Classification

/-!
# The polygons of the closed surfaces

The sphere is the two-gon `a a⁻¹`, the orientable surfaces are the `4 g`-gons with commutator
words and the non-orientable ones the `2 g`-gons `a₁ a₁ ⋯ a_g a_g`.

## Main results

* `Manifold3.SeifertIsotopy.exists_polygonGluing`: every closed surface has such a presentation.
-/

open Set Function Topology Metric Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B'] {n : ℕ}

/-- A presentation carried by a homeomorphism. -/
def PolygonGluing.map {F : ℂ → B} (P : PolygonGluing n F) (h : B ≃ₜ B') :
    PolygonGluing n (h ∘ F) where
  pos := P.pos
  continuous := h.continuous.comp P.continuous
  exists_apply_eq x := (P.exists_apply_eq (h.symm x)).imp fun v hv =>
    ⟨hv.1, by rw [Function.comp_apply, hv.2, h.apply_symm_apply]⟩
  apply_eq_of_norm_lt v w hv hw e := P.apply_eq_of_norm_lt v w hv hw (h.injective e)
  partner := P.partner
  rev := P.rev
  partner_lt := P.partner_lt
  partner_ne := P.partner_ne
  partner_partner := P.partner_partner
  rev_partner := P.rev_partner
  side_eq_iff k hk l hl s hs u hu :=
    (h.injective.eq_iff).trans (P.side_eq_iff k hk l hl s hs u hu)
  side_ne_vertex k hk l hl s hs e := P.side_ne_vertex k hk l hl s hs (h.injective e)
  cls := P.cls
  deg := P.deg
  place := P.place
  mirror := P.mirror
  vertex_eq_iff k hk l hl := (h.injective.eq_iff).trans (P.vertex_eq_iff k hk l hl)
  place_lt := P.place_lt
  place_injective := P.place_injective
  exists_place := P.exists_place
  ray_eq := P.ray_eq

/-- The nearest point of the closed unit disc on the ray. -/
def discClamp (v : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨((max 1 ‖v‖)⁻¹ : ℝ) * v, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_max_right _ _⟩

/-- The clamp is continuous. -/
theorem continuous_discClamp : Continuous discClamp := by
  refine Continuous.subtype_mk ((Complex.continuous_ofReal.comp ?_).mul continuous_id) _
  exact Continuous.inv₀ (by fun_prop) fun v => by positivity

/-- The clamp fixes the disc. -/
theorem discClamp_of_le {v : ℂ} (hv : ‖v‖ ≤ 1) :
    discClamp v = ⟨v, mem_closedBall_zero_iff.2 hv⟩ := Subtype.ext (by simp [discClamp, hv])

/-! ### The sphere -/

/-- The point of a spindle over a point of the disc, before the radial projection. -/
def spindle (v : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v.re, 2 * v.im ^ 2 - (1 - v.re ^ 2), 2 * v.im * √(1 - v.re ^ 2 - v.im ^ 2)]

/-- The spindle is a surface of revolution with the radius `1 - x ^ 2`. -/
theorem sq_spindle {v : ℂ} (hv : ‖v‖ ≤ 1) :
    0 ≤ 1 - v.re ^ 2 - v.im ^ 2 ∧
      (spindle v 1) ^ 2 + (spindle v 2) ^ 2 = (1 - v.re ^ 2) ^ 2 := by
  have h : v.re ^ 2 + v.im ^ 2 ≤ 1 := by
    have := pow_le_one₀ (n := 2) (norm_nonneg v) hv
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    linarith [sq v.re, sq v.im]
  refine ⟨by linarith, ?_⟩
  have hs : √(1 - v.re ^ 2 - v.im ^ 2) ^ 2 = 1 - v.re ^ 2 - v.im ^ 2 :=
    Real.sq_sqrt (by linarith)
  simp [spindle, mul_pow, hs]
  ring

/-- The spindle avoids the origin. -/
theorem spindle_ne_zero {v : ℂ} (hv : ‖v‖ ≤ 1) : spindle v ≠ 0 := fun h => by
  obtain ⟨-, h2⟩ := sq_spindle hv
  have h0 : v.re = 0 := by simpa [spindle] using congrArg (· 0) h
  rw [h] at h2
  simp [h0] at h2

/-- The map of the disc onto the sphere that folds the rim. -/
def foldSphere (v : closedBall (0 : ℂ) 1) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨‖spindle v‖⁻¹ • spindle v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (spindle_ne_zero (mem_closedBall_zero_iff.1 v.2)))]⟩

/-- The fold is continuous. -/
theorem continuous_foldSphere : Continuous foldSphere := by
  have h : Continuous spindle := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hv : Continuous fun v : closedBall (0 : ℂ) 1 => spindle v := h.comp continuous_subtype_val
  exact ((hv.norm.inv₀ fun v => norm_ne_zero_iff.2
    (spindle_ne_zero (mem_closedBall_zero_iff.1 v.2))).smul hv).subtype_mk _

/-- The fold is onto. -/
theorem surjective_foldSphere : Surjective foldSphere := by
  rintro ⟨q, hq⟩
  rw [mem_sphere_zero_iff_norm] at hq
  have hq2 : q 0 ^ 2 + (q 1 ^ 2 + q 2 ^ 2) = 1 := by
    have := EuclideanSpace.norm_sq_eq q
    rw [hq, Fin.sum_univ_three] at this
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at this
    linarith
  set ρ := √(q 1 ^ 2 + q 2 ^ 2) with hρ
  have hρ2 : ρ ^ 2 = q 1 ^ 2 + q 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set D := √(ρ ^ 2 + 4 * q 0 ^ 2) with hD
  have hD2 : D ^ 2 = ρ ^ 2 + 4 * q 0 ^ 2 := Real.sq_sqrt (by positivity)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hden : 0 < ρ + D := by
    rcases hρ0.lt_or_eq with h | h
    · linarith
    · rw [← h] at hρ2 hD2
      have : 0 < D := lt_of_le_of_ne hD0 fun h' => by rw [← h'] at hD2; nlinarith
      linarith
  set L := 2 / (ρ + D) with hL
  have hL0 : 0 < L := div_pos two_pos hden
  have hr : 1 - (L * q 0) ^ 2 = L * ρ := by
    rw [hL]
    field_simp
    linear_combination -hρ2 + hD2 + hq2 - hq2 + hρ2
  have habs : |L * q 1| ≤ L * ρ := by
    rw [abs_mul, abs_of_pos hL0]
    refine mul_le_mul_of_nonneg_left ?_ hL0.le
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (q 2)])
  rw [abs_le] at habs
  set a := √((L * q 1 + L * ρ) / 2) with ha
  have ha2 : a ^ 2 = (L * q 1 + L * ρ) / 2 := Real.sq_sqrt (by linarith)
  set y := (if 0 ≤ q 2 then a else -a) with hy
  have hy2 : y ^ 2 = (L * q 1 + L * ρ) / 2 := by
    rw [hy]; split_ifs <;> simp [ha2]
  let v : ℂ := ⟨L * q 0, y⟩
  have hvn : ‖v‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg v), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [v]
    linarith [sq y, sq (L * q 0)]
  have hs : √(1 - (L * q 0) ^ 2 - y ^ 2) = √((L * ρ - L * q 1) / 2) := by
    congr 1
    linarith
  have hprod : 2 * a * √((L * ρ - L * q 1) / 2) = |L * q 2| := by
    rw [ha, mul_assoc, ← Real.sqrt_mul (by linarith), ← Real.sqrt_sq_eq_abs,
      show (2 : ℝ) = √(2 ^ 2) from (Real.sqrt_sq zero_le_two).symm, ← Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
    congr 1
    linear_combination (L ^ 2) * hρ2
  have h3 : 2 * y * √(1 - (L * q 0) ^ 2 - y ^ 2) = L * q 2 := by
    rw [hs, hy]
    split_ifs with h
    · rw [hprod, abs_of_nonneg (mul_nonneg hL0.le h)]
    · rw [mul_neg, neg_mul, hprod, abs_of_neg (mul_neg_of_pos_of_neg hL0 (not_le.1 h)), neg_neg]
  have hsp : spindle v = L • q := by
    ext i
    fin_cases i
    · simp [spindle, v]
    · simp [spindle, v]
      linarith
    · simpa [spindle, v] using h3
  refine ⟨⟨v, mem_closedBall_zero_iff.2 hvn⟩, Subtype.ext ?_⟩
  show ‖spindle v‖⁻¹ • spindle v = q
  rw [hsp, norm_smul, hq, mul_one, Real.norm_of_nonneg hL0.le, smul_smul, inv_mul_cancel₀ hL0.ne',
    one_smul]

/-- The fold glues conjugate points of the rim alone. -/
theorem foldSphere_eq_iff (v w : closedBall (0 : ℂ) 1) :
    foldSphere v = foldSphere w ↔
      v = w ∨ (‖(v : ℂ)‖ = 1 ∧ (w : ℂ) = starRingEnd ℂ v) := by
  obtain ⟨hv, hv2⟩ := sq_spindle (mem_closedBall_zero_iff.1 v.2)
  obtain ⟨hw, hw2⟩ := sq_spindle (mem_closedBall_zero_iff.1 w.2)
  constructor
  · intro h
    have hn := spindle_ne_zero (mem_closedBall_zero_iff.1 v.2)
    have hn' := spindle_ne_zero (mem_closedBall_zero_iff.1 w.2)
    set L := ‖spindle (w : ℂ)‖ / ‖spindle (v : ℂ)‖ with hL
    have hL0 : 0 < L := div_pos (norm_pos_iff.2 hn') (norm_pos_iff.2 hn)
    have he : spindle (w : ℂ) = L • spindle (v : ℂ) := by
      have h' : ‖spindle (v : ℂ)‖⁻¹ • spindle (v : ℂ) = ‖spindle (w : ℂ)‖⁻¹ • spindle (w : ℂ) :=
        congrArg Subtype.val h
      rw [hL, div_eq_mul_inv, mul_smul, h', smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hn'), one_smul]
    have hc : ∀ i, spindle (w : ℂ) i = L * spindle (v : ℂ) i := fun i => by rw [he]; simp
    have hx : (w : ℂ).re = L * (v : ℂ).re := by simpa [spindle] using hc 0
    have hsq : (1 - (w : ℂ).re ^ 2) ^ 2 = (L * (1 - (v : ℂ).re ^ 2)) ^ 2 := by
      rw [← hw2, hc 1, hc 2, mul_pow, mul_pow, mul_pow, ← hv2]
      ring
    have heq := (pow_left_inj₀ (by linarith [sq_nonneg (w : ℂ).im])
      (mul_nonneg hL0.le (by linarith [sq_nonneg (v : ℂ).im])) two_ne_zero).1 hsq
    rw [hx] at heq
    have hL1 : L = 1 := by
      have h0 : (1 - L) * (1 + L * (v : ℂ).re ^ 2) = 0 := by linear_combination heq
      rcases mul_eq_zero.1 h0 with h0 | h0
      · linarith
      · nlinarith [sq_nonneg (v : ℂ).re]
    rw [hL1, one_mul] at hx
    have h1 := hc 1
    have h2 := hc 2
    simp [spindle, hL1, hx] at h1 h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1
      (show (w : ℂ).im ^ 2 = (v : ℂ).im ^ 2 by linarith) with hy | hy
    · exact Or.inl (Subtype.ext (Complex.ext hx.symm hy.symm))
    rw [hy, neg_sq] at h2
    rcases eq_or_ne (v : ℂ).im 0 with h0 | h0
    · exact Or.inl (Subtype.ext (Complex.ext hx.symm (by rw [hy, h0, neg_zero])))
    have hs : √(1 - (v : ℂ).re ^ 2 - (v : ℂ).im ^ 2) = 0 := by
      by_contra hs
      have := mul_right_cancel₀ hs h2
      exact h0 (by linarith)
    rw [Real.sqrt_eq_zero hv] at hs
    refine Or.inr ⟨?_, Complex.ext (by simp [hx]) (by simp [hy])⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    linarith [sq (v : ℂ).re, sq (v : ℂ).im]
  · rintro (rfl | ⟨h1, h2⟩)
    · rfl
    · have hr : 1 - (v : ℂ).re ^ 2 - (v : ℂ).im ^ 2 = 0 := by
        have := congrArg (· ^ 2) h1
        simp only [one_pow] at this
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
        linarith [sq (v : ℂ).re, sq (v : ℂ).im]
      have : spindle (w : ℂ) = spindle (v : ℂ) := by
        ext i
        fin_cases i <;> simp [spindle, h2, hr]
      exact Subtype.ext (by simp only [foldSphere, this])

/-- A point of the rim under the clamp. -/
theorem discClamp_rim (m : ℕ) (t : ℝ) :
    discClamp (rim m t) = ⟨rim m t, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ :=
  discClamp_of_le (Circle.norm_coe _).le

/-- The sphere as a two-gon. -/
def spherePolygon : PolygonGluing 2 (foldSphere ∘ discClamp) :=
  have key : ∀ {t t' : ℝ}, foldSphere (discClamp (rim 2 t)) = foldSphere (discClamp (rim 2 t')) ↔
      rim 2 t = rim 2 t' ∨ rim 2 t' = rim 2 (-t) := fun {t t'} => by
    rw [discClamp_rim, discClamp_rim, foldSphere_eq_iff, Subtype.mk.injEq, Circle.coe_inj,
      ← Circle.coe_inv_eq_conj, Circle.coe_inj]
    rw [Circle.norm_coe]
    simp [rim, neg_div, mul_neg, Circle.exp_neg]
  have conj : ∀ {k : ℕ}, k < 2 → ∀ s : ℝ,
      rim 2 (-((k : ℝ) + s)) = rim 2 ((1 - k : ℕ) + flipParam true s) := fun {k} hk s => by
    rw [rim_eq_rim_iff two_pos]
    refine ⟨-1, ?_⟩
    interval_cases k <;> simp [flipParam] <;> ring
  { pos := two_pos
    continuous := continuous_foldSphere.comp continuous_discClamp
    exists_apply_eq := fun x => by
      obtain ⟨v, hv⟩ := surjective_foldSphere x
      exact ⟨v, mem_closedBall_zero_iff.1 v.2,
        by rw [Function.comp_apply, discClamp_of_le (mem_closedBall_zero_iff.1 v.2), hv]⟩
    apply_eq_of_norm_lt := fun v w hv hw h => by
      rw [Function.comp_apply, Function.comp_apply, discClamp_of_le hv.le, discClamp_of_le hw,
        foldSphere_eq_iff] at h
      rcases h with h | ⟨h, -⟩
      · exact congrArg Subtype.val h
      · exact absurd h hv.ne
    partner := fun k => 1 - k
    rev := fun _ => true
    partner_lt := fun k _ => by omega
    partner_ne := fun k _ => by omega
    partner_partner := fun k _ => by omega
    rev_partner := fun _ _ => rfl
    side_eq_iff := fun k hk l hl s hs u hu => by
      rw [Function.comp_apply, Function.comp_apply, key, conj hk]
      constructor
      · rintro (h | h)
        · obtain ⟨rfl, rfl⟩ := eq_of_rim_eq hk hl (Ioo_subset_Ico_self hs)
            (Ioo_subset_Ico_self hu) h
          exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (eq_of_rim_eq hl (by omega) (Ioo_subset_Ico_self hu)
            (Ioo_subset_Ico_self (flipParam_mem hs true)) h)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [Or.inl rfl, Or.inr rfl]
    side_ne_vertex := fun k hk l hl s hs h => by
      rw [Function.comp_apply, Function.comp_apply, key, conj hk] at h
      rcases h with h | h
      · exact hs.1.ne' (eq_of_rim_eq hk hl (Ioo_subset_Ico_self hs) ⟨le_rfl, one_pos⟩
          (by rwa [add_zero])).2
      · exact (flipParam_mem hs true).1.ne (eq_of_rim_eq hl (by omega : 1 - k < 2)
          ⟨le_rfl, one_pos⟩ (Ioo_subset_Ico_self (flipParam_mem hs true)) (by rwa [add_zero])).2
    cls := fun k => k
    deg := fun _ => 1
    place := fun _ => 0
    mirror := fun _ => false
    vertex_eq_iff := fun k hk l hl => by
      rw [Function.comp_apply, Function.comp_apply, key]
      refine ⟨fun h => ?_, fun h => Or.inl (by rw [h])⟩
      have hneg : rim 2 (-(k : ℝ)) = rim 2 k := by
        rw [rim_eq_rim_iff two_pos]
        exact ⟨-(k : ℤ), by push_cast; ring⟩
      rw [hneg] at h
      rcases h with h | h
      · exact (eq_of_rim_eq hk hl (s := 0) (u := 0) ⟨le_rfl, one_pos⟩ ⟨le_rfl, one_pos⟩
          (by simpa using h)).1
      · exact (eq_of_rim_eq hl hk (s := 0) (u := 0) ⟨le_rfl, one_pos⟩ ⟨le_rfl, one_pos⟩
          (by simpa using h)).1.symm
    place_lt := fun _ _ => one_pos
    place_injective := fun _ _ _ _ h _ => h
    exists_place := fun k hk j hj => ⟨k, hk, rfl, by omega⟩
    ray_eq := fun k hk e => by
      refine ⟨?_, by simp [Nat.mod_one]⟩
      interval_cases k <;> cases e <;> simp [sideCorner] }

/-! ### The orientable surfaces -/

/-- The code of a point of the rim of the orientable polygon. -/
theorem polygonCode_rim {g : ℕ} (hg : 0 < g) {k : ℕ} (hk : k < 4 * g) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) :
    Canon.Skein.polygonCode g (discClamp (rim (4 * g) (k + s))) =
      .inr (if s = 0 then none
        else some (k / 4, k % 2 == 1, if k % 4 < 2 then s else 1 - s)) := by
  rw [discClamp_rim, Canon.Skein.polygonCode, if_neg (by simp [Circle.norm_coe])]
  have hz : rim (4 * g) ((k : ℝ) + s) = Circle.exp (2 * π * (((k : ℝ) + s) / (4 * g))) := by
    rw [rim]
    push_cast
    congr 1
    ring
  have hu := Surface.polygonParam_circleExp hg (u := (k : ℝ) + s)
    (by linarith [hs.1, k.cast_nonneg (α := ℝ)])
    (by have : (k : ℝ) + 1 ≤ 4 * g := by exact_mod_cast hk
        linarith [hs.2])
  have hfloor : ⌊(k : ℝ) + s⌋₊ = k := by
    rw [Nat.floor_eq_iff (by linarith [hs.1, k.cast_nonneg (α := ℝ)])]
    constructor <;> linarith [hs.1, hs.2]
  simp only [Canon.Skein.polygonEdgeCode, hz, hu, hfloor, Int.fract_natCast_add,
    Int.fract_eq_self.2 hs]

/-- The commutator polygon. -/
def orientablePolygon {g : ℕ} (hg : 0 < g) :
    PolygonGluing (4 * g) fun v => (Quotient.mk (Setoid.ker (Canon.Skein.polygonCode g))
      (discClamp v) : Canon.Skein.ClosedSurface g) :=
  have eqv : ∀ {v w : ℂ},
      (Quotient.mk (Setoid.ker (Canon.Skein.polygonCode g)) (discClamp v) :
          Canon.Skein.ClosedSurface g) =
        Quotient.mk (Setoid.ker (Canon.Skein.polygonCode g)) (discClamp w) ↔
      Canon.Skein.polygonCode g (discClamp v) = Canon.Skein.polygonCode g (discClamp w) :=
    Quotient.eq
  { pos := by omega
    continuous := continuous_quot_mk.comp continuous_discClamp
    exists_apply_eq := fun x => by
      obtain ⟨d, hd⟩ := Quotient.exists_rep (s := Setoid.ker (Canon.Skein.polygonCode g)) x
      exact ⟨d, mem_closedBall_zero_iff.1 d.2,
        by rw [discClamp_of_le (mem_closedBall_zero_iff.1 d.2), Subtype.coe_eta]; exact hd⟩
    apply_eq_of_norm_lt := fun v w hv hw h => by
      rw [eqv, discClamp_of_le hv.le, discClamp_of_le hw, Canon.Skein.polygonCode,
        Canon.Skein.polygonCode, if_pos hv] at h
      split_ifs at h
      exact Sum.inl_injective h
    partner := fun k => 4 * (k / 4) + (k % 4 + 2) % 4
    rev := fun _ => true
    partner_lt := fun k hk => by omega
    partner_ne := fun k _ => by omega
    partner_partner := fun k _ => by omega
    rev_partner := fun _ _ => rfl
    side_eq_iff := fun k hk l hl s hs u hu => by
      rw [eqv, polygonCode_rim hg hk (Ioo_subset_Ico_self hs),
        polygonCode_rim hg hl (Ioo_subset_Ico_self hu), if_neg hs.1.ne', if_neg hu.1.ne']
      simp only [Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq, flipParam, if_true]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h2' : k % 2 = l % 2 := by
          rcases Nat.mod_two_eq_zero_or_one k with a | a <;>
            rcases Nat.mod_two_eq_zero_or_one l with b | b <;> simp [a, b] at h2 ⊢
        by_cases hkk : k % 4 < 2 <;> by_cases hll : l % 4 < 2 <;> simp [hkk, hll] at h3
        · exact Or.inl ⟨by omega, h3.symm⟩
        · exact Or.inr ⟨by omega, by linarith⟩
        · exact Or.inr ⟨by omega, by linarith⟩
        · exact Or.inl ⟨by omega, by linarith⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨rfl, rfl, rfl⟩
        · refine ⟨by omega, by
            rw [show (4 * (k / 4) + (k % 4 + 2) % 4) % 2 = k % 2 by omega], ?_⟩
          split_ifs with a b <;> first | (exfalso; omega) | ring
    side_ne_vertex := fun k hk l hl s hs h => by
      rw [eqv, polygonCode_rim hg hk (Ioo_subset_Ico_self hs),
        show (l : ℝ) = (l : ℝ) + 0 from (add_zero _).symm,
        polygonCode_rim hg hl ⟨le_rfl, one_pos⟩, if_neg hs.1.ne', if_pos rfl] at h
      simp at h
    cls := fun _ => 0
    deg := fun _ => 4 * g
    place := fun k => 4 * (k / 4) + (4 - k % 4) % 4
    mirror := fun _ => false
    vertex_eq_iff := fun k hk l hl => by
      rw [eqv, show (k : ℝ) = (k : ℝ) + 0 from (add_zero _).symm,
        show (l : ℝ) = (l : ℝ) + 0 from (add_zero _).symm,
        polygonCode_rim hg hk ⟨le_rfl, one_pos⟩, polygonCode_rim hg hl ⟨le_rfl, one_pos⟩]
      simp
    place_lt := fun k hk => by omega
    place_injective := fun k _ l _ _ h => by omega
    exists_place := fun _ _ j hj =>
      ⟨4 * (j / 4) + (4 - j % 4) % 4, by omega, rfl, by omega⟩
    ray_eq := fun k hk e => by
      refine ⟨rfl, ?_⟩
      have hc : ∀ m ≤ 4 * g,
          (4 * ((m % (4 * g)) / 4) + (4 - m % (4 * g) % 4) % 4) % (4 * g) =
            (4 * (m / 4) + (4 - m % 4) % 4) % (4 * g) := fun m hm => by
        rcases hm.lt_or_eq with h | rfl
        · rw [Nat.mod_eq_of_lt h]
        · simp [Nat.mul_mod_right]
      cases e <;>
        simp only [sideCorner, Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true,
          Bool.xor_false, Bool.xor_true, add_zero]
      · rw [Nat.mod_eq_of_lt hk, hc _ (by omega)]
        congr 1
        omega
      · rw [Nat.mod_eq_of_lt (show 4 * (k / 4) + (k % 4 + 2) % 4 < 4 * g by omega),
          hc _ (by omega)]
        congr 1
        omega }

/-! ### The non-orientable surfaces -/

open NormalSurfaces.SeifertClass.Crosscap in
/-- The crosscap polygon. -/
def crosscapPolygon {g : ℕ} (hg : 0 < g) {f : closedBall (0 : ℂ) 1 → B} (hf : Continuous f)
    (hs : Surjective f) (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (Surface.CrosscapRel g) z w) :
    PolygonGluing (2 * g) (f ∘ discClamp) :=
  have hrim : ∀ t : ℝ, discClamp (rim (2 * g) t) = Surface.CrosscapPolygon.edgePoint g t :=
    fun t => by
      rw [discClamp_rim]
      refine Subtype.ext ?_
      show ((rim (2 * g) t : Circle) : ℂ) = (Circle.exp (π * t / g) : ℂ)
      rw [rim]
      congr 2
      push_cast
      field_simp
  have hvert : ∀ (k : ℕ), k < 2 * g → ∀ s ∈ Ioo (0 : ℝ) 1,
      ¬IsVertex g (Surface.CrosscapPolygon.edgePoint g (k + s)) := fun k hk s hs ⟨m, hm⟩ => by
    obtain ⟨i, hi⟩ := (edgePoint_eq_iff hg).1 hm
    have h1 : (0 : ℝ) < ((m + 2 * g * i - k : ℤ) : ℝ) := by push_cast; linarith [hs.1]
    have h2 : ((m + 2 * g * i - k : ℤ) : ℝ) < (1 : ℤ) := by push_cast; linarith [hs.2]
    have h1' : (0 : ℤ) < m + 2 * g * i - k := by exact_mod_cast h1
    have h2' : m + 2 * g * i - k < 1 := by exact_mod_cast h2
    omega
  have hrel : ∀ {k l : ℕ}, k < 2 * g → l < 2 * g → ∀ {s u : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
      u ∈ Ioo (0 : ℝ) 1 →
      (Surface.CrosscapRel g (Surface.CrosscapPolygon.edgePoint g (k + s))
        (Surface.CrosscapPolygon.edgePoint g (l + u)) ↔ k % 2 = 0 ∧ l = k + 1 ∧ u = s) :=
    fun {k l} hk hl {s u} hs hu => by
    constructor
    · intro h
      obtain ⟨j, a, ha, e1, e2⟩ := exists_of_crosscapRel h
      have ha' : a ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ha.1 fun h0 => hvert k hk s hs ⟨2 * (j : ℕ), ?_⟩,
          lt_of_le_of_ne ha.2 fun h1 => hvert k hk s hs ⟨2 * (j : ℕ) + 1, ?_⟩⟩
        · rw [e1, ← h0]; push_cast; simp
        · rw [e1, h1]; push_cast; rfl
      have r : ∀ {t t' : ℝ}, Surface.CrosscapPolygon.edgePoint g t =
          Surface.CrosscapPolygon.edgePoint g t' → rim (2 * g) t = rim (2 * g) t' := fun e => by
        rw [← hrim, ← hrim, discClamp_rim, discClamp_rim, Subtype.mk.injEq] at e
        exact Subtype.coe_injective e
      have j2 : 2 * (j : ℕ) + 1 < 2 * g := by omega
      obtain ⟨q1, q2⟩ := eq_of_rim_eq hk (l := 2 * (j : ℕ)) (by omega) (Ioo_subset_Ico_self hs)
        (Ioo_subset_Ico_self ha') (by push_cast; exact r e1)
      obtain ⟨q3, q4⟩ := eq_of_rim_eq hl j2 (Ioo_subset_Ico_self hu) (Ioo_subset_Ico_self ha')
        (by push_cast; exact r e2)
      exact ⟨by omega, by omega, q4.trans q2.symm⟩
    · rintro ⟨h1, rfl, rfl⟩
      refine ⟨⟨k / 2, by omega⟩, u, Ioo_subset_Icc_self hu, ?_, ?_⟩
      · rw [show (2 * ((⟨k / 2, by omega⟩ : Fin g) : ℕ) : ℝ) = (k : ℝ) by
          exact_mod_cast (show 2 * (k / 2) = k by omega)]
        rfl
      · rw [show (2 * ((⟨k / 2, by omega⟩ : Fin g) : ℕ) : ℝ) = (k : ℝ) by
          exact_mod_cast (show 2 * (k / 2) = k by omega), Nat.cast_add, Nat.cast_one]
        rfl
  { pos := by omega
    continuous := hf.comp continuous_discClamp
    exists_apply_eq := fun x => by
      obtain ⟨d, hd⟩ := hs x
      exact ⟨d, mem_closedBall_zero_iff.1 d.2,
        by rw [Function.comp_apply, discClamp_of_le (mem_closedBall_zero_iff.1 d.2),
          Subtype.coe_eta, hd]⟩
    apply_eq_of_norm_lt := fun v w hv hw h => by
      rw [Function.comp_apply, Function.comp_apply, discClamp_of_le hv.le, discClamp_of_le hw,
        hfib, eqvGen_crosscapRel_iff hg] at h
      rcases h with h | ⟨⟨m, hm⟩, -⟩ | h | h
      · exact congrArg Subtype.val h
      · rw [show v = (Surface.CrosscapPolygon.edgePoint g m : ℂ) from congrArg Subtype.val hm] at hv
        exact absurd (Circle.norm_coe _) hv.ne
      · obtain ⟨j, a, -, h1, -⟩ := h
        simp only at h1
        exact absurd (by rw [h1]; exact Circle.norm_coe _) hv.ne
      · obtain ⟨j, a, -, -, h2⟩ := h
        simp only at h2
        exact absurd (by rw [h2]; exact Circle.norm_coe _) hv.ne
    partner := fun k => if k % 2 = 0 then k + 1 else k - 1
    rev := fun _ => false
    partner_lt := fun k hk => by split_ifs <;> omega
    partner_ne := fun k _ => by split_ifs <;> omega
    partner_partner := fun k _ => by split_ifs <;> omega
    rev_partner := fun _ _ => rfl
    side_eq_iff := fun k hk l hl s hs' u hu => by
      rw [Function.comp_apply, Function.comp_apply, hrim, hrim, hfib, eqvGen_crosscapRel_iff hg,
        hrel hk hl hs' hu, hrel hl hk hu hs']
      constructor
      · rintro (h | ⟨h, -⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩)
        · obtain ⟨rfl, rfl⟩ := eq_of_rim_eq hk hl (Ioo_subset_Ico_self hs') (Ioo_subset_Ico_self hu)
            (Subtype.coe_injective (by
              rw [← hrim, ← hrim, discClamp_rim, discClamp_rim, Subtype.mk.injEq] at h
              exact h))
          exact Or.inl ⟨rfl, rfl⟩
        · exact absurd h (hvert k hk s hs')
        · exact Or.inr ⟨by rw [if_pos h1], rfl⟩
        · exact Or.inr ⟨by rw [if_neg (by omega)]; omega, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨h1, rfl⟩)
        · exact Or.inl rfl
        · split_ifs at h1 with h2
          · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩))
    side_ne_vertex := fun k hk l hl s hs' h => by
      rw [Function.comp_apply, Function.comp_apply, hrim, hrim, hfib,
        eqvGen_crosscapRel_iff hg] at h
      have hl' : IsVertex g (Surface.CrosscapPolygon.edgePoint g (l : ℝ)) := ⟨l, by push_cast; rfl⟩
      rcases h with h | ⟨h, -⟩ | h | h
      · exact hvert k hk s hs' (h ▸ hl')
      · exact hvert k hk s hs' h
      · exact hvert k hk s hs' ((isVertex_iff_of_crosscapRel hg h).2 hl')
      · exact hvert k hk s hs' ((isVertex_iff_of_crosscapRel hg h).1 hl')
    cls := fun _ => 0
    deg := fun _ => 2 * g
    place := fun k => k
    mirror := fun k => k % 2 == 1
    vertex_eq_iff := fun k hk l hl => by
      rw [Function.comp_apply, Function.comp_apply, hrim, hrim, hfib, eqvGen_crosscapRel_iff hg]
      exact iff_of_true (Or.inr (Or.inl ⟨⟨k, by push_cast; rfl⟩, ⟨l, by push_cast; rfl⟩⟩)) rfl
    place_lt := fun k hk => hk
    place_injective := fun k _ l _ _ h => h
    exists_place := fun _ _ j hj => ⟨j, hj, rfl, rfl⟩
    ray_eq := fun k hk e => by
      refine ⟨rfl, ?_⟩
      have hp : ∀ m, m % (2 * g) % 2 = m % 2 := fun m =>
        Nat.mod_mod_of_dvd m (Dvd.intro g rfl)
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · cases e <;> simp [sideCorner, hp, Nat.add_mod, h, Nat.mod_eq_of_lt hk,
          Nat.mod_eq_of_lt (show k + 1 < 2 * g by omega)]
      · have hk1 : k - 1 < 2 * g := by omega
        cases e <;> simp [sideCorner, hp, h, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk1,
          show k - 1 + 1 = k by omega, show (k - 1) % 2 = 0 by omega,
          show (k + 1) % 2 = 0 by omega] }

/-- **Every closed surface is a polygon with paired sides.** -/
theorem exists_polygonGluing (B : Type*) [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [ConnectedSpace B] [ChartedSpace ℂ B] :
    ∃ (n : ℕ) (F : ℂ → B), Nonempty (PolygonGluing n F) := by
  obtain ⟨b, g, h⟩ := Surface.exists_closedType B
  cases b
  · simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨hg, f, hf, hfib⟩ := h
    exact ⟨_, _, ⟨crosscapPolygon hg hf.continuous hf.surjective hfib⟩⟩
  simp only [if_true] at h
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨e⟩ := Surface.nonempty_homeomorph_of_isOfType
      (Surface.isOfType_of_homeomorph_standard
        (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)) h
    exact ⟨_, _, ⟨spherePolygon.map e⟩⟩
  · obtain ⟨e⟩ := Surface.nonempty_homeomorph_of_isOfType
      (StableMappingClass.Moduli.PolygonModel.isOfType_closedSurface g) h
    exact ⟨_, _, ⟨(orientablePolygon hg).map e⟩⟩

end Manifold3.SeifertIsotopy

end
