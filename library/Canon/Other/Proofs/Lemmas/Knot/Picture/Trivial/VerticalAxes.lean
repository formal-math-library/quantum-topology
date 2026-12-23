import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Bent
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Branch
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.MorseData

/-!
# Morse axes at a vertical critical point

A vertical non-degenerate critical point of a nice surface has Morse axes of which the second is
vertical and points upwards, with a cross-cap of the projection: the mixed second derivative
leaves the line on which the tangent plane is seen. Then nearby no other tangent vector of a
slice is vertical, and two nearby points over one place stand in height as in their second
coordinates, on different sides of the first axis if they are on one circle about the point.

## Main results

* `LinkCobordism.exists_verticalAxes`;
* `LinkCobordism.MorseData.exists_verticalEstimates`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

open SurfaceDegeneration (fderiv_fderiv_clm)

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {p : SpaceTime}

/-- The part across the direction `a` of the projection of space to the plane. -/
private def across (a : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  a.1 • EuclideanSpace.proj (1 : Fin 3) - a.2 • EuclideanSpace.proj (0 : Fin 3)

private lemma across_apply (a : ℝ × ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    across a v = a.1 * v 1 - a.2 * v 0 := by simp [across]

/-- Morse coordinates seen as a parametrisation, with the differential and mixed second
derivative at zero of their place and time. -/
private lemma MorseData.placeTime_spec (D : T.MorseData p) :
    T.IsParamAt p D.point ∧ (∀ u, fderiv ℝ D.point 0 u = (fderiv ℝ D.map 0 u, 0)) ∧
      (∀ u, fderiv ℝ (placeTime D.point) 0 u =
        ((fderiv ℝ D.map 0 u 0, fderiv ℝ D.map 0 u 1), 0)) ∧
      fderiv ℝ (fderiv ℝ (placeTime D.point)) 0 (0, 1) (1, 0) =
        ((fderiv ℝ (fderiv ℝ D.map) 0 (1, 0) (0, 1) 0,
          fderiv ℝ (fderiv ℝ D.map) 0 (1, 0) (0, 1) 1), 0) := by
  have hq : ∀ y : ℝ × ℝ, HasFDerivAt (fun y : ℝ × ℝ => p.2 + D.σ * y.1 ^ 2 + D.ρ * y.2 ^ 2)
      ((2 * D.σ * y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * D.ρ * y.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := fun y => by
    have hx : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
      hasFDerivAt_fst
    have hz : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
      hasFDerivAt_snd
    refine ((((hx.pow 2).const_mul D.σ).const_add p.2).fun_add
      ((hz.pow 2).const_mul D.ρ)).congr_fderiv ?_
    ext <;> simp <;> ring
  have hcd : ContDiffAt ℝ ∞ D.point 0 := D.smooth.self_of_nhds.prodMk (by fun_prop)
  have hd : ∀ u, fderiv ℝ D.point 0 u = (fderiv ℝ D.map 0 u, 0) := fun u => by
    have h : fderiv ℝ D.point 0 = _ :=
      ((D.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk (hq 0)).fderiv
    rw [h]
    simp
  set Φ : SpaceTime →L[ℝ] (ℝ × ℝ) × ℝ :=
    (((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).prod
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)
  refine ⟨⟨hcd, D.point_zero, fun a b h => D.injective (by
    rw [hd, hd] at h
    exact congrArg Prod.fst h),
    D.local_spec.mono fun y hy => hy.1⟩, hd, fun u => ?_, ?_⟩
  · have h : fderiv ℝ (fun y => Φ (D.point y)) 0 = _ :=
      (Φ.hasFDerivAt.comp 0 (hcd.differentiableAt (by simp)).hasFDerivAt).fderiv
    show fderiv ℝ (fun y => Φ (D.point y)) 0 u = _
    rw [h, ContinuousLinearMap.comp_apply, hd]
    simp [Φ]
  · show fderiv ℝ (fderiv ℝ fun y => Φ (D.point y)) 0 (0, 1) (1, 0) = _
    rw [fderiv_fderiv_clm Φ hcd]
    have h₁ := (fderiv_fderiv_clm (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) hcd
      ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))).symm
    have h₂ := (fderiv_fderiv_clm (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) hcd
      ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))).symm
    change _ = fderiv ℝ (fderiv ℝ D.map) 0 (0, 1) (1, 0) at h₁
    change _ = fderiv ℝ (fderiv ℝ fun y : ℝ × ℝ => p.2 + D.σ * y.1 ^ 2 + D.ρ * y.2 ^ 2) 0
      (0, 1) (1, 0) at h₂
    rw [((D.smooth.self_of_nhds.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt
      (by simp)) (0, 1) (1, 0)] at h₁
    have hzero : fderiv ℝ (fderiv ℝ fun y : ℝ × ℝ => p.2 + D.σ * y.1 ^ 2 + D.ρ * y.2 ^ 2) 0
        (0, 1) (1, 0) = 0 := by
      set A : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((2 * D.σ) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            ((2 * D.ρ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have e : (fderiv ℝ fun y : ℝ × ℝ => p.2 + D.σ * y.1 ^ 2 + D.ρ * y.2 ^ 2) = A :=
        funext fun y => by rw [(hq y).fderiv]; ext <;> simp [A] <;> ring
      rw [e, A.fderiv]
      simp [A]
    rw [hzero] at h₂
    set Y := fderiv ℝ (fderiv ℝ D.point) 0 (0, 1) (1, 0)
    change Y.1 = _ at h₁
    change Y.2 = _ at h₂
    simp [Φ, h₁, h₂]

/-- A vertical non-degenerate critical point of a nice surface has Morse axes of which the second
is vertical and points upwards, the first is seen, and the mixed second derivative leaves the
line on which that is seen. -/
theorem exists_verticalAxes (hT : T.IsNice) (hp : T.IsNondegenerateCriticalPoint p)
    (hv : ¬ T.HasNoVerticalTangent p) :
    ∃ D : T.MorseData p, fderiv ℝ D.map 0 (0, 1) 0 = 0 ∧ fderiv ℝ D.map 0 (0, 1) 1 = 0 ∧
      0 < fderiv ℝ D.map 0 (0, 1) 2 ∧
      (fderiv ℝ D.map 0 (1, 0) 0, fderiv ℝ D.map 0 (1, 0) 1) ≠ (0 : ℝ × ℝ) ∧
      fderiv ℝ D.map 0 (1, 0) 0 * fderiv ℝ (fderiv ℝ D.map) 0 (1, 0) (0, 1) 1 -
        fderiv ℝ D.map 0 (1, 0) 1 * fderiv ℝ (fderiv ℝ D.map) 0 (1, 0) (0, 1) 0 ≠ 0 := by
  obtain ⟨-, hline, hcurve, -⟩ := hT.vertical_critical p hp.1 hv
  have hsp : ∀ (D : T.MorseData p) (v), v ∈ tangentSpan T.carrier p ↔
      ∃ u, (fderiv ℝ D.map 0 u, (0 : ℝ)) = v := fun D v => by
    have h := D.local_spec.self_of_nhds.2 v
    simpa [D.map_apply_zero] using h
  -- a vertical vector in coordinates whose square has the sign of the second
  obtain ⟨D, u, hu0, hu, hQ⟩ : ∃ (D : T.MorseData p) (u : ℝ × ℝ),
      fderiv ℝ D.map 0 u 0 = 0 ∧ fderiv ℝ D.map 0 u 1 = 0 ∧
        0 < D.ρ * (D.σ * u.1 ^ 2 + D.ρ * u.2 ^ 2) := by
    obtain ⟨D⟩ := T.nonempty_morseData hp
    obtain ⟨v, hvT, hv2, hsh, hv0⟩ : ∃ v ∈ tangentSpan T.carrier p, v.2 = 0 ∧
        shadowPoint v = 0 ∧ v ≠ 0 := by
      simpa [HasNoVerticalTangent] using hv
    obtain ⟨u, rfl⟩ := (hsp D v).1 hvT
    obtain ⟨h0, h1⟩ := Prod.mk_eq_zero.1 hsh
    have hl : ∀ s : ℝ, HasDerivAt (fun r : ℝ => r • u) u s := fun s => by
      simpa using (hasDerivAt_id s).smul_const u
    obtain ⟨hparam, hd, -⟩ := D.placeTime_spec
    set c : ℝ → SpaceTime := fun s => D.point (s • u)
    have hlim : Tendsto (fun s : ℝ => s • u) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (zero_smul ℝ u)
    have hc : ContDiffAt ℝ ∞ c 0 := by
      have hline : ContDiff ℝ ∞ (fun s : ℝ => ((s * u.1, s * u.2) : ℝ × ℝ)) := by fun_prop
      refine ContDiffAt.comp (g := D.point) (f := fun s : ℝ => s • u) 0 ?_ hline.contDiffAt
      rw [zero_smul]
      exact hparam.contDiffAt
    have hd0 : deriv c 0 = (fderiv ℝ D.map 0 u, 0) := by
      rw [← hd]
      exact ((hparam.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        (f := fun r : ℝ => r • u) (0 : ℝ) (hl 0) (zero_smul ℝ u).symm).deriv
    set Q := D.σ * u.1 ^ 2 + D.ρ * u.2 ^ 2
    have htime : ∀ j, (iteratedDeriv j c 0).2 = iteratedDeriv j (fun s => p.2 + Q * s ^ 2) 0 := by
      intro j
      show ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (iteratedDeriv j c 0) = _
      rw [← map_iteratedDeriv _ hc]
      congr 1
      funext s
      simp [c, MorseData.point, Q]
      ring
    have hq1 : ∀ s, HasDerivAt (fun s => p.2 + Q * s ^ 2) (2 * Q * s) s := fun s =>
      (((hasDerivAt_pow 2 s).const_mul Q).const_add p.2).congr_deriv (by norm_num; ring)
    have hlev : T.IsLevelCurveAt p 1 c := ⟨hc, by simp [c], by rw [hd0]; exact hv0,
      (hlim.eventually hparam.eventually_mem), fun j hj hj1 => by
        obtain rfl : j = 1 := le_antisymm hj1 hj
        rw [htime, iteratedDeriv_one, (hq1 0).deriv, mul_zero]⟩
    have hQ : Q ≠ 0 := fun hQ => by
      refine hcurve c hlev (by rw [hd0]; exact hsh) ?_
      rw [htime, hQ]
      simp [iteratedDeriv_const]
    rcases lt_trichotomy (D.ρ * Q) 0 with h | h | h
    · refine ⟨D.swap, (u.2, u.1), ?_, ?_, ?_⟩
      iterate 2
        rw [MorseData.fderiv_swap]; assumption
      simp only [MorseData.swap_σ, MorseData.swap_ρ]
      rcases D.sign_σ with a | a <;> rcases D.sign_ρ with b | b <;> simp only [Q, a, b] at h ⊢ <;>
        nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    · rcases D.sign_ρ with b | b <;> simp [b, hQ] at h
    · exact ⟨D, u, h0, h1, h⟩
  -- the axes with that vector second, upwards
  set N := √(D.ρ * (D.σ * u.1 ^ 2 + D.ρ * u.2 ^ 2))
  have hN : 0 < N := Real.sqrt_pos.2 hQ
  have hN2 : N ^ 2 = D.ρ * (D.σ * u.1 ^ 2 + D.ρ * u.2 ^ 2) := Real.sq_sqrt hQ.le
  have hz : fderiv ℝ D.map 0 u 2 ≠ 0 := fun hz => by
    have hu' : u = 0 := D.injective (by
      rw [map_zero]; ext i; fin_cases i <;> assumption)
    simp [hu'] at hQ
  set e : ℝ := if 0 < fderiv ℝ D.map 0 u 2 then 1 else -1
  have he : e ^ 2 = 1 := by simp only [e]; split <;> norm_num
  set k := -(D.σ * D.ρ)
  set s := e * u.1 / N
  set c := e * u.2 / N
  have hσσ : D.σ * D.σ = 1 := by rcases D.sign_σ with a | a <;> simp [a]
  have hρρ : D.ρ * D.ρ = 1 := by rcases D.sign_ρ with a | a <;> simp [a]
  have hcs : c * c - k * (s * s) = 1 := by
    simp only [c, s, k]
    field_simp
    linear_combination (u.2 ^ 2 + D.σ * D.ρ * u.1 ^ 2) * he - hN2 - u.2 ^ 2 * hρρ
  let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.equivOfInverse
    ((c • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((k * s) • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((c • ContinuousLinearMap.fst ℝ ℝ ℝ - s • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (-(k * s) • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun y => by
      refine Prod.ext ?_ ?_ <;> simp
      · linear_combination y.1 * hcs
      · linear_combination y.2 * hcs)
    (fun y => by
      refine Prod.ext ?_ ?_ <;> simp
      · linear_combination y.1 * hcs
      · linear_combination y.2 * hcs)
  have hL : ∀ y, L y = (c * y.1 + s * y.2, k * s * y.1 + c * y.2) := fun y => rfl
  set E := D.changeAxes L D.sign_σ D.sign_ρ fun y v => by
    have hk : D.ρ * k = -D.σ := by simp only [k]; linear_combination -D.σ * hρρ
    rw [hL, hL]
    simp only
    linear_combination (D.σ * y.1 * v.1 + D.ρ * y.2 * v.2) * hcs +
      (y.1 * v.1 * k * s ^ 2 + s * c * (y.1 * v.2 + y.2 * v.1) + y.2 * v.2 * s ^ 2) * hk
  have hd : ∀ w, fderiv ℝ E.map 0 w = fderiv ℝ D.map 0 (L w) :=
    fun w => D.fderiv_changeAxes _ _ _ _ w
  have h01 : fderiv ℝ E.map 0 (0, 1) = (e / N) • fderiv ℝ D.map 0 u := by
    rw [hd, ← map_smul, hL]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [s, c] <;> ring
  have hker0 : fderiv ℝ E.map 0 (0, 1) 0 = 0 := by simp [h01, hu0]
  have hker1 : fderiv ℝ E.map 0 (0, 1) 1 = 0 := by simp [h01, hu]
  have hup : 0 < fderiv ℝ E.map 0 (0, 1) 2 := by
    rw [h01]
    simp only [PiLp.smul_apply, smul_eq_mul, e]
    split
    · rename_i h; positivity
    · rename_i h
      exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) hN)
        (lt_of_le_of_ne (not_lt.1 h) hz)
  have hseen : (fderiv ℝ E.map 0 (1, 0) 0, fderiv ℝ E.map 0 (1, 0) 1) ≠ (0 : ℝ × ℝ) := by
    intro h
    obtain ⟨h0, h1⟩ := Prod.mk_eq_zero.1 h
    obtain ⟨w, hw, hwne⟩ := hline
    obtain ⟨v, rfl⟩ := (hsp E w).1 hw
    refine hwne ?_
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    show (fderiv ℝ E.map 0 v 0, fderiv ℝ E.map 0 v 1) = 0
    rw [hv, map_add, map_smul, map_smul]
    simp [h0, h1, hker0, hker1]
  refine ⟨E, hker0, hker1, hup, hseen, fun hzero => ?_⟩
  obtain ⟨hparam, hpd, hpt1, hpt2⟩ := E.placeTime_spec
  have hcap := hT.cross_cap p hp.1 E.point hparam (0, 1) (1, 0) (by simp)
    (by rw [hpd]; exact Prod.mk_eq_zero.2 ⟨hker0, hker1⟩)
    (by rw [hpd]; exact hseen)
  rw [Fintype.linearIndependent_iff] at hcap
  set a₀ := fderiv ℝ E.map 0 (1, 0) 0
  set a₁ := fderiv ℝ E.map 0 (1, 0) 1
  set b₀ := fderiv ℝ (fderiv ℝ E.map) 0 (1, 0) (0, 1) 0
  set b₁ := fderiv ℝ (fderiv ℝ E.map) 0 (1, 0) (0, 1) 1
  have ha : a₀ ^ 2 + a₁ ^ 2 ≠ 0 := fun h => hseen (Prod.mk_eq_zero.2
    ⟨by nlinarith [sq_nonneg a₁], by nlinarith [sq_nonneg a₀]⟩)
  have h := hcap ![-((a₀ * b₀ + a₁ * b₁) / (a₀ ^ 2 + a₁ ^ 2)), 0, 1] (by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hpt1, hpt2, zero_smul,
      add_zero, one_smul]
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp <;> field_simp
    · linear_combination -a₁ * hzero
    · linear_combination a₀ * hzero) 2
  simp at h

namespace MorseData

variable (D : T.MorseData p)

/-- Near a cross-cap: the differential across the line of the tangent plane does not vanish on
nearly vertical vectors at points near the first axis. -/
private lemma exists_bend
    (hker0 : fderiv ℝ D.map 0 (0, 1) 0 = 0) (hker1 : fderiv ℝ D.map 0 (0, 1) 1 = 0) {a : ℝ × ℝ}
    (ha : a = (fderiv ℝ D.map 0 (1, 0) 0, fderiv ℝ D.map 0 (1, 0) 1))
    (hcap : across a (fderiv ℝ (fderiv ℝ D.map) 0 (1, 0) (0, 1)) ≠ 0) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ᶠ y in 𝓝 0, ∀ d : ℝ × ℝ, |y.2| ≤ l * |y.1| → |d.1| ≤ l * |d.2| →
      y.1 ≠ 0 → d.2 ≠ 0 → across a (fderiv ℝ D.map y d) ≠ 0 := by
  set H := fderiv ℝ (fderiv ℝ D.map) 0
  set K := across a (H (1, 0) (0, 1))
  set M := |across a (H (1, 0) (1, 0))| + |across a (H (0, 1) (1, 0))| +
    |across a (H (0, 1) (0, 1))|
  have hK : 0 < |K| := abs_pos.2 hcap
  have hM : 0 ≤ M := by positivity
  set l := min 1 (|K| / (4 * (M + 1)))
  have hl : 0 < l := lt_min one_pos (by positivity)
  have hlK : l * M ≤ |K| / 4 := by
    have h1 : l * (4 * (M + 1)) ≤ |K| := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  have hη : 0 < |K| / (4 * (‖across a‖ + 1)) := by positivity
  have hd2 : HasFDerivAt (fderiv ℝ D.map) H 0 :=
    ((D.smooth.self_of_nhds.fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨l, hl, min_le_left _ _, ?_⟩
  filter_upwards [hd2.isLittleO.def hη] with y hy d hy2 hd1 hy0 hd0 hzero
  rw [sub_zero] at hy
  have h0 : across a (fderiv ℝ D.map 0 d) = 0 := by
    rw [show d = d.1 • ((1 : ℝ), (0 : ℝ)) + d.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
      map_smul, map_add, map_smul, map_smul, across_apply, across_apply, hker0, hker1, ha]
    simp [mul_comm]
  have he : across a (H y d) = y.1 * d.2 * K + (y.1 * d.1 * across a (H (1, 0) (1, 0)) +
      y.2 * d.1 * across a (H (0, 1) (1, 0)) + y.2 * d.2 * across a (H (0, 1) (0, 1))) := by
    conv_lhs => rw [show y = y.1 • ((1 : ℝ), (0 : ℝ)) + y.2 • ((0 : ℝ), (1 : ℝ)) by simp,
      show d = d.1 • ((1 : ℝ), (0 : ℝ)) + d.2 • ((0 : ℝ), (1 : ℝ)) by simp]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, K]
    ring
  have herr : |across a (H y d)| ≤ |K| / 4 * (|y.1| * |d.2|) := by
    have h1 : ‖(fderiv ℝ D.map y - fderiv ℝ D.map 0 - H y) d‖ ≤
        |K| / (4 * (‖across a‖ + 1)) * ‖y‖ * ‖d‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    have h2 := (across a).le_opNorm ((fderiv ℝ D.map y - fderiv ℝ D.map 0 - H y) d)
    simp only [sub_apply, map_sub, hzero, h0, zero_sub, sub_zero, norm_neg, Real.norm_eq_abs]
      at h2 h1
    have hyn : ‖y‖ = |y.1| := by
      rw [Prod.norm_def]
      exact max_eq_left (hy2.trans (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)))
    have hdn : ‖d‖ = |d.2| := by
      rw [Prod.norm_def]
      exact max_eq_right (hd1.trans (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)))
    rw [hyn, hdn, mul_assoc] at h1
    refine h2.trans ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans ?_)
    rw [← mul_assoc, ← mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg (across a)]
  have hb : ∀ A B C : ℝ, |A| ≤ l * (|y.1| * |d.2|) → |A * C| ≤ l * (|y.1| * |d.2|) * |C| :=
    fun A _ C h => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have h11 : |y.1 * d.1| ≤ l * (|y.1| * |d.2|) := by
    rw [abs_mul]; nlinarith [abs_nonneg y.1]
  have h22 : |y.2 * d.2| ≤ l * (|y.1| * |d.2|) := by
    rw [abs_mul]; nlinarith [abs_nonneg d.2]
  have h21 : |y.2 * d.1| ≤ l * (|y.1| * |d.2|) := by
    rw [abs_mul]
    calc |y.2| * |d.1| ≤ (l * |y.1|) * (l * |d.2|) :=
          mul_le_mul hy2 hd1 (abs_nonneg _) (by positivity)
      _ = l * (l * (|y.1| * |d.2|)) := by ring
      _ ≤ l * (|y.1| * |d.2|) := mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  have hmain : |y.1 * d.2 * K| ≤ |K| / 2 * (|y.1| * |d.2|) := by
    have h := abs_sub (across a (H y d)) (y.1 * d.1 * across a (H (1, 0) (1, 0)) +
      y.2 * d.1 * across a (H (0, 1) (1, 0)) + y.2 * d.2 * across a (H (0, 1) (0, 1)))
    rw [he, add_sub_cancel_right] at h
    rw [he] at herr
    refine h.trans ?_
    refine (add_le_add herr ((abs_add_three _ _ _).trans
      (add_le_add_three (hb _ 0 _ h11) (hb _ 0 _ h21) (hb _ 0 _ h22)))).trans ?_
    have := mul_le_mul_of_nonneg_right hlK
      (mul_nonneg (abs_nonneg y.1) (abs_nonneg d.2))
    simp only [M] at this
    nlinarith
  rw [abs_mul, abs_mul] at hmain
  have : 0 < |y.1| * |d.2| := mul_pos (abs_pos.2 hy0) (abs_pos.2 hd0)
  nlinarith

/-- Two-variable first-order estimate: a nearly linear image with vanishing shadow comes from a
nearly vertical vector and rises with it. -/
private lemma exists_first_order
    (hker0 : fderiv ℝ D.map 0 (0, 1) 0 = 0) (hker1 : fderiv ℝ D.map 0 (0, 1) 1 = 0)
    (hup : 0 < fderiv ℝ D.map 0 (0, 1) 2)
    (ha : (fderiv ℝ D.map 0 (1, 0) 0, fderiv ℝ D.map 0 (1, 0) 1) ≠ (0 : ℝ × ℝ))
    {l : ℝ} (hl : 0 < l) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : EuclideanSpace ℝ (Fin 3)) (d : ℝ × ℝ),
      ‖v - fderiv ℝ D.map 0 d‖ ≤ c * ‖d‖ → v 0 = 0 → v 1 = 0 →
        |d.1| ≤ l * |d.2| ∧ (0 < d.2 → 0 < v 2) := by
  set L := fderiv ℝ D.map 0
  set μ := |L (1, 0) 0| + |L (1, 0) 1| with hμdef
  have hμ : 0 < μ := by
    rcases not_and_or.1 fun h : _ ∧ _ => ha (Prod.mk_eq_zero.2 h) with h | h
    · exact add_pos_of_pos_of_nonneg (abs_pos.2 h) (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.2 h)
  set z := L (0, 1) 2
  set k := min (min l 1) (z / (4 * (|L (1, 0) 2| + 1)))
  have hk : 0 < k := lt_min (lt_min hl one_pos) (by positivity)
  set c := min (k * μ / 4) (z / 4)
  refine ⟨c, lt_min (by positivity) (by positivity), fun v d h h0 h1 => ?_⟩
  have hi : ∀ i, |v i - (d.1 * L (1, 0) i + d.2 * L (0, 1) i)| ≤ c * ‖d‖ := fun i => by
    have e : L d i = d.1 * L (1, 0) i + d.2 * L (0, 1) i := by
      conv_lhs => rw [show d = d.1 • ((1 : ℝ), (0 : ℝ)) + d.2 • ((0 : ℝ), (1 : ℝ)) by simp,
        map_add, map_smul, map_smul]
      rfl
    rw [← e]
    exact (PiLp.norm_apply_le (v - L d) i).trans h
  have e0 := hi 0
  have e1 := hi 1
  have e2 := hi 2
  simp only [h0, h1, hker0, hker1, mul_zero, add_zero, zero_sub, abs_neg, abs_mul] at e0 e1
  have hd1 : |d.1| ≤ k / 2 * ‖d‖ := by
    have hc : c ≤ k * μ / 4 := min_le_left _ _
    have : |d.1| * μ ≤ k * μ / 2 * ‖d‖ := by
      rw [hμdef, mul_add]
      nlinarith [norm_nonneg d]
    rw [show k * μ / 2 * ‖d‖ = k / 2 * ‖d‖ * μ by ring] at this
    exact le_of_mul_le_mul_right this hμ
  have hk1 : k ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hdn : ‖d‖ = |d.2| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hd1 ⊢
    refine max_eq_right (not_lt.1 fun hlt => ?_)
    rw [max_eq_left hlt.le] at hd1
    nlinarith [abs_nonneg d.2]
  rw [hdn] at hd1 e2
  refine ⟨?_, fun hpos => ?_⟩
  · have hkl : k ≤ l := (min_le_left _ _).trans (min_le_left _ _)
    refine hd1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    linarith
  · rw [abs_of_pos hpos] at hd1 e2
    have hkz : k * (4 * (|L (1, 0) 2| + 1)) ≤ z :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have hcz : c ≤ z / 4 := min_le_right _ _
    have hx : |d.1 * L (1, 0) 2| ≤ k / 2 * d.2 * |L (1, 0) 2| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd1 (abs_nonneg _)
    have := (abs_le.1 e2).1
    have := (abs_le.1 hx).1
    nlinarith [mul_pos hup hpos]

/-- Near a vertical critical point with cross-cap: the other points have no vertical tangent
vector in their slice; points over one place stand in height as in their second coordinates; two
of them on one circle in the coordinates are on different sides of the first axis. -/
theorem exists_verticalEstimates
    (hker0 : fderiv ℝ D.map 0 (0, 1) 0 = 0) (hker1 : fderiv ℝ D.map 0 (0, 1) 1 = 0)
    (hup : 0 < fderiv ℝ D.map 0 (0, 1) 2)
    (ha : (fderiv ℝ D.map 0 (1, 0) 0, fderiv ℝ D.map 0 (1, 0) 1) ≠ (0 : ℝ × ℝ))
    (hcap : fderiv ℝ D.map 0 (1, 0) 0 * fderiv ℝ (fderiv ℝ D.map) 0 (1, 0) (0, 1) 1 -
      fderiv ℝ D.map 0 (1, 0) 1 * fderiv ℝ (fderiv ℝ D.map) 0 (1, 0) (0, 1) 0 ≠ 0) :
    ∃ N ∈ 𝓝 (0 : ℝ × ℝ),
      (∀ w ∈ N, ContDiffAt ℝ ∞ D.map w ∧ D.point w ∈ T.carrier ∧
        (w ≠ 0 → ¬ T.IsCriticalPoint (D.point w) ∧ T.HasNoVerticalTangent (D.point w))) ∧
      (∀ a ∈ N, ∀ b ∈ N, (D.map a 0, D.map a 1) = (D.map b 0, D.map b 1) →
        |a.1 - b.1| ≤ |a.2 - b.2| / 2 ∧ (a.2 < b.2 → D.map a 2 < D.map b 2)) ∧
      ∀ a ∈ N, ∀ b ∈ N, a ≠ b → (D.map a 0, D.map a 1) = (D.map b 0, D.map b 1) →
        a.1 ^ 2 + a.2 ^ 2 = b.1 ^ 2 + b.2 ^ 2 → a.2 * b.2 < 0 := by
  set x : ℝ × ℝ := (fderiv ℝ D.map 0 (1, 0) 0, fderiv ℝ D.map 0 (1, 0) 1)
  obtain ⟨l, hl, hl1, hbend⟩ := D.exists_bend hker0 hker1 (a := x) rfl
    (by rw [across_apply]; exact hcap)
  obtain ⟨c, hc, hfirst⟩ := D.exists_first_order hker0 hker1 hup ha
    (show 0 < l / 8 by positivity)
  have hcont : ContinuousAt (fderiv ℝ D.map) 0 :=
    ((D.smooth.self_of_nhds.of_le (m := 1) (by simp)).fderiv_right (m := 0) le_rfl).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((((D.smooth.and D.local_spec).and D.eventually_not_isCriticalPoint).and
      ((hcont.eventually (Metric.closedBall_mem_nhds _ hc)).and hbend)))
  obtain ⟨ε', hε', hpair⟩ := Metric.eventually_nhds_iff_ball.1
    ((D.smooth.self_of_nhds.hasStrictFDerivAt (by simp)).isLittleO.def hc)
  have hball' : ∀ w ∈ Metric.ball (0 : ℝ × ℝ) (min ε ε'), _ := fun w hw =>
    hball w (Metric.ball_subset_ball (min_le_left _ _) hw)
  have hd : ∀ a ∈ Metric.ball (0 : ℝ × ℝ) (min ε ε'), ∀ b ∈ Metric.ball (0 : ℝ × ℝ) (min ε ε'),
      (D.map a 0, D.map a 1) = (D.map b 0, D.map b 1) →
        |b.1 - a.1| ≤ l / 8 * |b.2 - a.2| ∧ (0 < b.2 - a.2 → 0 < D.map b 2 - D.map a 2) := by
    intro a ha b hb hab
    have hp := hpair (b, a) (by
      rw [show ((0 : ℝ × ℝ), (0 : ℝ × ℝ)) = 0 from rfl, mem_ball_zero_iff, Prod.norm_def]
      exact max_lt ((mem_ball_zero_iff.1 hb).trans_le (min_le_right _ _))
        ((mem_ball_zero_iff.1 ha).trans_le (min_le_right _ _)))
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 hab
    simp only at e0 e1
    simpa using hfirst (D.map b - D.map a) (b - a) hp (by simp [e0]) (by simp [e1])
  refine ⟨_, Metric.ball_mem_nhds _ (lt_min hε hε'), fun w hw => ?_, fun a ha b hb hab => ?_,
    fun a ha b hb hne hab hcirc => ?_⟩
  · obtain ⟨⟨⟨hsm, hmem, hspan⟩, hnc⟩, hder, hw2⟩ := hball' w hw
    refine ⟨hsm, hmem, fun hw0 => ⟨hnc hw0, fun v hv hv2 hsh => ?_⟩⟩
    obtain ⟨u, rfl⟩ := (hspan v).1 hv
    by_contra hne
    have hu : u ≠ 0 := fun h => hne (by simp [h])
    obtain ⟨h0, h1⟩ := Prod.mk_eq_zero.1 hsh
    obtain ⟨hu1, -⟩ := hfirst (fderiv ℝ D.map w u) u (by
      rw [← sub_apply]
      exact ((fderiv ℝ D.map w - fderiv ℝ D.map 0).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact hder) (norm_nonneg _))) h0 h1
    have hu2 : u.2 ≠ 0 := fun h => hu (Prod.ext (by simpa [h] using hu1) h)
    have hv2' : |w.1| * |u.1| = |w.2| * |u.2| := by
      simp only at hv2
      have := congrArg abs (show D.σ * (w.1 * u.1) = -(D.ρ * (w.2 * u.2)) by linarith)
      rcases D.sign_σ with e | e <;> rcases D.sign_ρ with e' | e' <;>
        simpa [e, e', abs_mul] using this
    have hw12 : |w.2| ≤ l / 8 * |w.1| := by
      refine le_of_mul_le_mul_right ?_ (abs_pos.2 hu2)
      rw [← hv2']
      nlinarith [abs_nonneg w.1]
    have hw1 : w.1 ≠ 0 := fun h => hw0 (Prod.ext h (by simpa [h] using hw12))
    exact hw2 u (hw12.trans (by nlinarith [abs_nonneg w.1]))
      (hu1.trans (by nlinarith [abs_nonneg u.2])) hw1 hu2 (by rw [across_apply, h0, h1]; ring)
  · obtain ⟨h1, h2⟩ := hd a ha b hb hab
    refine ⟨?_, fun h => sub_pos.1 (h2 (sub_pos.2 h))⟩
    rw [abs_sub_comm a.1, abs_sub_comm a.2]
    nlinarith [abs_nonneg (b.2 - a.2)]
  · obtain ⟨h1, -⟩ := hd a ha b hb hab
    by_contra! hside
    set d := b - a
    have hd2 : d.2 ≠ 0 := fun h => hne (Prod.ext
      (by have : |b.1 - a.1| ≤ 0 := h1.trans_eq (by rw [show b.2 - a.2 = 0 from h]; simp)
          linarith [abs_le.1 this])
      (by linarith [show b.2 - a.2 = 0 from h]))
    have hsum : |a.2 + b.2| ≤ l / 8 * (|a.1| + |b.1|) := by
      refine le_of_mul_le_mul_right ?_ (abs_pos.2 hd2)
      have e : |a.2 + b.2| * |d.2| = |a.1 + b.1| * |b.1 - a.1| := by
        rw [← abs_mul, ← abs_mul, ← abs_neg ((a.1 + b.1) * _)]
        congr 1
        simp [d]
        linear_combination -hcirc
      rw [e]
      calc |a.1 + b.1| * |b.1 - a.1| ≤ (|a.1| + |b.1|) * (l / 8 * |b.2 - a.2|) :=
            mul_le_mul (abs_add_le _ _) h1 (abs_nonneg _) (by positivity)
        _ = _ := by simp [d]; ring
    have hsame : |a.2| + |b.2| ≤ l / 8 * (|a.1| + |b.1|) := by
      refine le_trans (le_of_eq ?_) hsum
      rcases le_total 0 a.2 with ha2 | ha2 <;> rcases le_total 0 b.2 with hb2 | hb2
      · rw [abs_of_nonneg ha2, abs_of_nonneg hb2, abs_of_nonneg (by linarith)]
      · rcases mul_eq_zero.1 (le_antisymm (mul_nonpos_of_nonneg_of_nonpos ha2 hb2) hside)
          with e | e <;> simp [e]
      · rcases mul_eq_zero.1 (le_antisymm (mul_nonpos_of_nonpos_of_nonneg ha2 hb2) hside)
          with e | e <;> simp [e]
      · rw [abs_of_nonpos ha2, abs_of_nonpos hb2, abs_of_nonpos (by linarith)]; ring
    set M := |a.1| + |b.1| with hMdef
    have hM : 0 < M := by
      by_contra! hM
      have : |a.1| = 0 ∧ |b.1| = 0 := by constructor <;> linarith [abs_nonneg a.1, abs_nonneg b.1]
      have h' : |a.2| + |b.2| ≤ 0 := hsame.trans_eq (by simp [hMdef, this.1, this.2])
      exact hne (Prod.ext (by simp [abs_eq_zero.1 this.1, abs_eq_zero.1 this.2])
        (by linarith [abs_le.1 (show |a.2| ≤ 0 by linarith [abs_nonneg b.2]),
          abs_le.1 (show |b.2| ≤ 0 by linarith [abs_nonneg a.2])]))
    have hdd : |b.2 - a.2| ≤ l / 8 * M := (abs_sub _ _).trans (by linarith)
    have hd1 : |b.1 - a.1| ≤ M / 8 := by nlinarith [abs_nonneg (b.2 - a.2)]
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => across x (D.map (a + u • d)))
        (across x (fderiv ℝ D.map (a + s • d) d)) s := fun s hs => by
      have hl' : HasDerivAt (fun u : ℝ => a + u • d) d s := by
        simpa using ((hasDerivAt_id s).smul_const d).const_add a
      exact (across x).hasFDerivAt.comp_hasDerivAt s
        (((hball' _ ((convex_ball _ _).add_smul_sub_mem ha hb hs)).1.1.1
          |>.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hl')
    have hends : across x (D.map (a + (0 : ℝ) • d)) = across x (D.map (a + (1 : ℝ) • d)) := by
      obtain ⟨e0, e1⟩ := Prod.ext_iff.1 hab
      simp only at e0 e1
      simp [d, across_apply, e0, e1]
    obtain ⟨θ, hθ, hz⟩ := exists_hasDerivAt_eq_zero zero_lt_one
      (fun s hs => (hseg s hs).continuousAt.continuousWithinAt) hends
      fun s hs => hseg s (Ioo_subset_Icc_self hs)
    have hin : a + θ • d ∈ Metric.ball (0 : ℝ × ℝ) (min ε ε') :=
      (convex_ball _ _).add_smul_sub_mem ha hb (Ioo_subset_Icc_self hθ)
    obtain ⟨-, -, hbend'⟩ := hball' _ hin
    have hx1 : M / 4 ≤ |(a + θ • d).1| := by
      have e₁ : |θ * (b.1 - a.1)| ≤ |b.1 - a.1| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
          (abs_le.2 ⟨by linarith [hθ.1], hθ.2.le⟩)
      have := abs_sub_abs_le_abs_sub a.1 (-(θ * (b.1 - a.1)))
      have := abs_sub_abs_le_abs_sub b.1 a.1
      simp [d] at *
      linarith
    have hx2 : |(a + θ • d).2| ≤ l / 4 * M := by
      have e₁ : |θ * (b.2 - a.2)| ≤ |b.2 - a.2| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
          (abs_le.2 ⟨by linarith [hθ.1], hθ.2.le⟩)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul] at e₁
      simp [d]
      linarith [abs_nonneg b.2]
    refine hbend' d (hx2.trans (by nlinarith)) (h1.trans (by
      show _ ≤ l * |b.2 - a.2|
      nlinarith [abs_nonneg (b.2 - a.2)])) (fun e => ?_) hd2 hz
    rw [e, abs_zero] at hx1
    linarith

end MorseData

end Canon.LinkCobordism
