/-
A tube around a square of a surface whose height grows along the second coordinate, for the
existence of tails of the coupons of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Column
import Canon.Lemmas.Knot.SumConcordance.Tube
import Canon.RibbonGraph.Boundary

/-!
# A tube around an upward square

Points of space are triples `(x, y, t)` with the height `t` last. For a map `κ` of the plane into
space, the tube `RibbonGraphB.TailExists.sheetTube κ` sends `(q, σ)` to the point
`κ q + σ • ν q`, where `ν q` is the horizontal tangent vector of the surface at `q` turned by a
quarter of a turn in the horizontal plane. The tube keeps heights, and at a point where `κ` is
immersed and its height is not stationary along the second coordinate its differential is
invertible.

`RibbonGraphB.TailExists.exists_tubeBox`: if `κ` is injective on the unit square, immersed at its
points, and its height grows along the second coordinate there, the tube is injective on a box
`[-a, 1 + a]² × [-a, a]`, with values in a given open set that contains the square.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RibbonGraphB.TailExists

/-! ### The tube around a surface -/

/-- The horizontal normal vector of the surface `κ` at the point `q`: the horizontal tangent
vector `∂₂h • ∂₁κ - ∂₁h • ∂₂κ`, where `h` is the height of `κ`, turned by a quarter of a turn
in the horizontal plane. -/
def horNormal (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(horRuling κ q.1 q.2).2.1, (horRuling κ q.1 q.2).1, 0)

/-- The tube around the surface `κ`: the map `(q, σ) ↦ κ q + σ • horNormal κ q`. It moves the
points of the surface horizontally, across the surface. -/
def sheetTube (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (x : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  κ x.1 + x.2 • horNormal κ x.1

variable {κ : ℝ × ℝ → ℝ × ℝ × ℝ}

@[simp]
theorem sheetTube_zero (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (q : ℝ × ℝ) : sheetTube κ (q, 0) = κ q := by
  simp [sheetTube]

/-- The tube keeps the heights of the points of the surface. -/
@[simp]
theorem sheetTube_height (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (x : (ℝ × ℝ) × ℝ) :
    (sheetTube κ x).2.2 = (κ x.1).2.2 := by
  simp [sheetTube, horNormal]

theorem contDiff_horNormal (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (horNormal κ) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => fderiv ℝ κ q := hκ.fderiv_right (m := ∞) (by simp)
  have h2 : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => (fderiv ℝ κ q v).2.2 := fun v =>
    contDiff_snd.comp (contDiff_snd.comp (h1.clm_apply contDiff_const))
  have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => horRuling κ q.1 q.2 :=
    h1.clm_apply ((h2 (0, 1)).prodMk (h2 (1, 0)).neg)
  exact (contDiff_fst.comp (contDiff_snd.comp h3)).neg.prodMk
    ((contDiff_fst.comp h3).prodMk contDiff_const)

theorem contDiff_sheetTube (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (sheetTube κ) :=
  (hκ.comp contDiff_fst).add (contDiff_snd.smul ((contDiff_horNormal hκ).comp contDiff_fst))

/-- The differential of the tube at a point of the surface. -/
theorem hasFDerivAt_sheetTube_zero (hκ : ContDiff ℝ ∞ κ) (q : ℝ × ℝ) :
    HasFDerivAt (sheetTube κ)
      ((fderiv ℝ κ q).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight (horNormal κ q)) (q, 0) := by
  have h1 : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => κ x.1)
      ((fderiv ℝ κ q).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) (q, 0) :=
    HasFDerivAt.comp (q, 0) (hκ.differentiable (by simp) q).hasFDerivAt hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => horNormal κ x.1)
      (fderiv ℝ (fun x : (ℝ × ℝ) × ℝ => horNormal κ x.1) (q, 0)) (q, 0) :=
    (((contDiff_horNormal hκ).comp contDiff_fst).differentiable (by simp) _).hasFDerivAt
  have h3 : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => x.2 • horNormal κ x.1)
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight (horNormal κ q)) (q, 0) := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((q, 0) : (ℝ × ℝ) × ℝ))).smul h2
    simp only [zero_smul, zero_add] at this
    exact this
  exact h1.add h3

/-- The differential of the tube at a point of the surface is injective, if the surface is
immersed there and its height is not stationary along the second coordinate. -/
theorem injective_fderiv_sheetTube_zero (hκ : ContDiff ℝ ∞ κ) {q : ℝ × ℝ}
    (himm : Function.Injective (fderiv ℝ κ q)) (hup : (fderiv ℝ κ q (0, 1)).2.2 ≠ 0) :
    Function.Injective (fderiv ℝ (sheetTube κ) (q, 0)) := by
  rw [(hasFDerivAt_sheetTube_zero hκ q).fderiv, injective_iff_map_eq_zero]
  rintro ⟨⟨u₁, u₂⟩, s⟩ h
  have hw0 : horRuling κ q.1 q.2 ≠ 0 := horRuling_ne_zero himm hup
  have hwz : (horRuling κ q.1 q.2).2.2 = 0 := horRuling_height q.2
  have hw := horRuling_eq (κ := κ) (x₀ := q.1) q.2
  have hu := clm_apply_eq (fderiv ℝ κ q) u₁ u₂
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', hu, horNormal] at h
  set A := fderiv ℝ κ q (1, 0) with hA
  set B := fderiv ℝ κ q (0, 1) with hB
  set w := horRuling κ q.1 q.2 with hw'
  have hw1 : w.1 = B.2.2 * A.1 - A.2.2 * B.1 := by
    have := congrArg Prod.fst hw
    simpa using this
  have hw2 : w.2.1 = B.2.2 * A.2.1 - A.2.2 * B.2.1 := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hw
    simpa using this
  have e1 : u₁ * A.1 + u₂ * B.1 + s * -w.2.1 = 0 := by
    have := congrArg Prod.fst h
    simpa using this
  have e2 : u₁ * A.2.1 + u₂ * B.2.1 + s * w.1 = 0 := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    simpa using this
  have e3 : u₁ * A.2.2 + u₂ * B.2.2 = 0 := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    simpa using this
  have hpos : 0 < w.1 ^ 2 + w.2.1 ^ 2 := by
    have hne : w.1 ≠ 0 ∨ w.2.1 ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact hw0 (Prod.ext hcon.1 (Prod.ext hcon.2 hwz))
    rcases hne with h' | h'
    · have := sq_nonneg w.2.1
      have := pow_pos (abs_pos.2 h') 2
      rw [sq_abs] at this
      linarith
    · have := sq_nonneg w.1
      have := pow_pos (abs_pos.2 h') 2
      rw [sq_abs] at this
      linarith
  have k1 : u₁ * (w.1 ^ 2 + w.2.1 ^ 2) = 0 := by
    rw [hw2] at e1
    rw [hw1] at e2
    rw [hw1, hw2]
    linear_combination ((B.2.2 * A.1 - A.2.2 * B.1) * B.2.2) * e1 +
      ((B.2.2 * A.2.1 - A.2.2 * B.2.1) * B.2.2) * e2 -
      ((B.2.2 * A.1 - A.2.2 * B.1) * B.1 + (B.2.2 * A.2.1 - A.2.2 * B.2.1) * B.2.1) * e3
  have k2 : s * B.2.2 * (w.1 ^ 2 + w.2.1 ^ 2) = 0 := by
    rw [hw2] at e1
    rw [hw1] at e2
    rw [hw1, hw2]
    linear_combination ((B.2.2 * A.1 - A.2.2 * B.1) * B.2.2) * e2 -
      ((B.2.2 * A.2.1 - A.2.2 * B.2.1) * B.2.2) * e1 -
      ((B.2.2 * A.1 - A.2.2 * B.1) * B.2.1 - (B.2.2 * A.2.1 - A.2.2 * B.2.1) * B.1) * e3
  have hu₁ : u₁ = 0 := (mul_eq_zero.1 k1).resolve_right hpos.ne'
  have hs : s = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 k2).resolve_right hpos.ne')).resolve_right hup
  have hu₂ : u₂ = 0 := by
    rw [hu₁, zero_mul, zero_add] at e3
    exact (mul_eq_zero.1 e3).resolve_right hup
  rw [hu₁, hu₂, hs]
  rfl

/-! ### A box around the unit square -/

/-- The box `[-a, 1 + a]² × [-a, a]` around the unit square in the domain of the tube. -/
def tubeBox (a : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  (Icc (-a) (1 + a) ×ˢ Icc (-a) (1 + a)) ×ˢ Icc (-a) a

theorem tubeBox_mono {a b : ℝ} (h : a ≤ b) : tubeBox a ⊆ tubeBox b :=
  prod_mono (prod_mono (Icc_subset_Icc (by linarith) (by linarith))
    (Icc_subset_Icc (by linarith) (by linarith))) (Icc_subset_Icc (by linarith) h)

theorem tubeBox_mem_nhds {a : ℝ} (ha : 0 < a) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    tubeBox a ∈ 𝓝 ((q, 0) : (ℝ × ℝ) × ℝ) :=
  prod_mem_nhds (prod_mem_nhds (Icc_mem_nhds (by linarith [hq.1.1]) (by linarith [hq.1.2]))
    (Icc_mem_nhds (by linarith [hq.2.1]) (by linarith [hq.2.2])))
    (Icc_mem_nhds (by linarith) ha)

/-- A point of `[-a, 1 + a]` is within `a` of the unit interval. -/
theorem exists_mem_Icc_abs_sub_le {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (-a) (1 + a)) :
    ∃ c ∈ Icc (0 : ℝ) 1, |t - c| ≤ a := by
  rcases le_total t 0 with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [sub_zero, abs_of_nonpos h]; linarith [ht.1]⟩
  rcases le_total t 1 with h' | h'
  · exact ⟨t, ⟨h, h'⟩, by rw [sub_self, abs_zero]; exact ha⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [abs_of_nonneg (by linarith)]; linarith [ht.2]⟩

/-- The box is within any distance greater than its size of the unit square. -/
theorem tubeBox_subset_thickening {a ρ : ℝ} (haρ : a < ρ) :
    tubeBox a ⊆ Metric.thickening ρ (unitSquare ×ˢ ({0} : Set ℝ)) := by
  rintro ⟨⟨u, v⟩, σ⟩ ⟨⟨hu, hv⟩, hσ⟩
  have ha : 0 ≤ a := by linarith [hσ.1, hσ.2]
  obtain ⟨cu, hcu, hu'⟩ := exists_mem_Icc_abs_sub_le ha hu
  obtain ⟨cv, hcv, hv'⟩ := exists_mem_Icc_abs_sub_le ha hv
  rw [Metric.mem_thickening_iff]
  refine ⟨((cu, cv), 0), ⟨⟨hcu, hcv⟩, rfl⟩, ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq,
    Real.dist_eq, sub_zero]
  exact ⟨⟨by linarith, by linarith⟩, lt_of_le_of_lt (abs_le.2 ⟨hσ.1, hσ.2⟩) haρ⟩

/-- The image of a box by the tube is a neighbourhood of every point of the square. -/
theorem sheetTube_image_mem_nhds (hκ : ContDiff ℝ ∞ κ) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (himm : Function.Injective (fderiv ℝ κ q)) (hup : (fderiv ℝ κ q (0, 1)).2.2 ≠ 0) {a : ℝ}
    (ha : 0 < a) : sheetTube κ '' tubeBox a ∈ 𝓝 (κ q) := by
  have hstrict : HasStrictFDerivAt (sheetTube κ) (fderiv ℝ (sheetTube κ) (q, 0)) (q, 0) :=
    (contDiff_sheetTube hκ).hasStrictFDerivAt (by simp)
  have hsurj : (fderiv ℝ (sheetTube κ) (q, 0)).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    have hfin : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ (ℝ × ℝ × ℝ) := by simp
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1
      (injective_fderiv_sheetTube_zero hκ himm hup)
  have := hstrict.map_nhds_eq_of_surj hsurj
  rw [sheetTube_zero] at this
  rw [← this]
  exact image_mem_map (tubeBox_mem_nhds ha hq)

/-- **A tube around an upward square.** Let the surface `κ` be injective on the unit square,
immersed at its points, with a height that grows along the second coordinate there, and let it
send the unit square into an open set `U`. On a small box around the unit square the tube is
injective, it stays in `U`, and the height of the surface grows along the second coordinate. -/
theorem exists_tubeBox (hκ : ContDiff ℝ ∞ κ)
    (himm : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ κ q))
    (hup : ∀ q ∈ unitSquare, 0 < (fderiv ℝ κ q (0, 1)).2.2) (hinj : InjOn κ unitSquare)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hκU : ∀ q ∈ unitSquare, κ q ∈ U) :
    ∃ a > 0, InjOn (sheetTube κ) (tubeBox a) ∧ (∀ x ∈ tubeBox a, sheetTube κ x ∈ U) ∧
      ∀ x ∈ tubeBox a, 0 < (fderiv ℝ κ x.1 (0, 1)).2.2 := by
  have hC : IsCompact (unitSquare ×ˢ ({0} : Set ℝ)) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton
  obtain ⟨r, hr, hrinj, -⟩ := NormalBand.exists_pos_injOn_thickening
    ((contDiff_sheetTube hκ).of_le (by simp)) hC
    (by
      rintro ⟨q, σ⟩ ⟨hq, hσ⟩ ⟨q', σ'⟩ ⟨hq', hσ'⟩ h
      obtain rfl : σ = 0 := hσ
      obtain rfl : σ' = 0 := hσ'
      rw [sheetTube_zero, sheetTube_zero] at h
      exact Prod.ext (hinj hq hq' h) rfl)
    (by
      rintro ⟨q, σ⟩ ⟨hq, hσ⟩
      obtain rfl : σ = 0 := hσ
      exact injective_fderiv_sheetTube_zero hκ (himm q hq) (hup q hq).ne')
  have hopen : IsOpen {x : (ℝ × ℝ) × ℝ | sheetTube κ x ∈ U ∧ 0 < (fderiv ℝ κ x.1 (0, 1)).2.2} := by
    refine (hU.preimage (contDiff_sheetTube hκ).continuous).and (isOpen_lt continuous_const ?_)
    have h1 : Continuous fun q : ℝ × ℝ => fderiv ℝ κ q := hκ.continuous_fderiv (by simp)
    exact continuous_snd.comp (continuous_snd.comp
      ((h1.comp continuous_fst).clm_apply continuous_const))
  obtain ⟨r', hr', hsub⟩ := hC.exists_thickening_subset_open hopen (by
    rintro ⟨q, σ⟩ ⟨hq, hσ⟩
    obtain rfl : σ = 0 := hσ
    exact ⟨by rw [sheetTube_zero]; exact hκU q hq, hup q hq⟩)
  refine ⟨min r r' / 2, by positivity, ?_, ?_, ?_⟩
  · exact hrinj.mono ((tubeBox_subset_thickening (half_lt_self (lt_min hr hr'))).trans
      (Metric.thickening_mono (min_le_left _ _) _))
  · intro x hx
    exact (hsub (Metric.thickening_mono (min_le_right _ _) _
      (tubeBox_subset_thickening (half_lt_self (lt_min hr hr')) hx))).1
  · intro x hx
    exact (hsub (Metric.thickening_mono (min_le_right _ _) _
      (tubeBox_subset_thickening (half_lt_self (lt_min hr hr')) hx))).2

end RibbonGraphB.TailExists

end
