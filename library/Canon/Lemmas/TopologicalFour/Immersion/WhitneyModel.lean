/-
The local models of the finger move and of the Whitney move in four dimensions.
-/
import Canon.Lemmas.TopologicalFour.Immersion.VerticalPush
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

/-!
# The models of the finger move and of the Whitney move

In the four-space with coordinates `((x, u, v), r)` let the sheet be the plane `v = 0`, `r = 0`
and the bowl at level `c` the surface `u = 0`, `r = x² + c`.  For `c = -1` they meet at
`x = ±1` and bound there the bigon `x² - 1 ≤ r ≤ 0` in the plane `u = v = 0`; for `c = 1` they
are disjoint and the segment `x = u = v = 0`, `0 ≤ r ≤ 1` joins them.

A family of diffeomorphisms supported in any given neighbourhood of the bigon pushes the sheet off
the bowl at level `-1`: the Whitney move.  A family supported in any given neighbourhood of the
segment pushes the sheet through the bowl at level `1` so that they meet in exactly two points,
transversally and with opposite signs: the finger move.

## Main results

* `TopologicalFour.Whitney.exists_whitneyPush`: the Whitney move.
* `TopologicalFour.Whitney.exists_fingerPush`: the finger move.
* `TopologicalFour.Whitney.surjective_sheet_bowl`,
  `TopologicalFour.Whitney.det_sheet_bowl_mul_neg`: the meetings at the corners of the bigon are
  transverse, of opposite signs.
-/

open Set Function Filter Manifold
open scoped ContDiff Topology

noncomputable section

namespace TopologicalFour.Whitney

/-- The four-space of the models, with coordinates `((x, u, v), r)`. -/
abbrev Space : Type := (ℝ × ℝ × ℝ) × ℝ

/-- The sheet: the plane `v = 0`, `r = 0`, parametrised by `(x, u)`. -/
def sheet (a : ℝ × ℝ) : Space := ((a.1, a.2, 0), 0)

/-- The bowl at level `c`: the surface `u = 0`, `r = x² + c`, parametrised by `(x, v)`. -/
def bowl (c : ℝ) (b : ℝ × ℝ) : Space := ((b.1, 0, b.2), b.1 ^ 2 + c)

/-- The bigon between the sheet and the bowl at level `-1`, in the plane `u = v = 0`. -/
def bigon : Set Space := {z | z.1.2 = 0 ∧ z.1.1 ^ 2 - 1 ≤ z.2 ∧ z.2 ≤ 0}

/-- The segment from the sheet to the bowl at level `1`. -/
def segment : Set Space := {z | z.1 = 0 ∧ z.2 ∈ Icc (0 : ℝ) 1}

/-- The sheet moved up to the graph of `g`. -/
def movedSheet (g : ℝ × ℝ × ℝ → ℝ) (a : ℝ × ℝ) : Space := ((a.1, a.2, 0), g (a.1, a.2, 0))

/-- The sheet is the sheet moved to the graph of the zero function. -/
theorem movedSheet_zero : movedSheet (fun _ => 0) = sheet := rfl

/-- A moved sheet meets the bowl only over the `x`-axis, where the height is `x² + c`. -/
theorem movedSheet_eq_bowl_iff {g : ℝ × ℝ × ℝ → ℝ} {c : ℝ} {a b : ℝ × ℝ} :
    movedSheet g a = bowl c b ↔
      a.2 = 0 ∧ g (a.1, 0, 0) = a.1 ^ 2 + c ∧ b.1 = a.1 ∧ b.2 = 0 := by
  constructor
  · intro h
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ : (a.1 = b.1 ∧ a.2 = 0 ∧ 0 = b.2) ∧
        g (a.1, a.2, 0) = b.1 ^ 2 + c := by
      simpa [movedSheet, bowl] using h
    rw [h2, ← h1] at h4
    exact ⟨h2, h4, h1.symm, h3.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [movedSheet, bowl, h1, h2, h3, h4]

/-- The differential of a moved sheet. -/
theorem fderiv_movedSheet_apply {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a w : ℝ × ℝ) :
    fderiv ℝ (movedSheet g) a w =
      ((w.1, w.2, 0), fderiv ℝ g (a.1, a.2, 0) (w.1, w.2, 0)) := by
  have hj : HasFDerivAt (fun a : ℝ × ℝ => ((a.1, a.2, 0) : ℝ × ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) a :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const (0 : ℝ) a))
  have h := hj.prodMk (((hg.differentiable (by simp)) _).hasFDerivAt.comp a hj)
  rw [show movedSheet g = fun a => ((fun a : ℝ × ℝ => ((a.1, a.2, 0) : ℝ × ℝ × ℝ)) a,
    (g ∘ fun a : ℝ × ℝ => ((a.1, a.2, 0) : ℝ × ℝ × ℝ)) a) from rfl, h.fderiv]
  rfl

/-- The differential of the bowl. -/
theorem fderiv_bowl_apply (c : ℝ) (b w : ℝ × ℝ) :
    fderiv ℝ (bowl c) b w = ((w.1, 0, w.2), 2 * b.1 * w.1) := by
  have hj : HasFDerivAt (fun b : ℝ × ℝ => ((b.1, 0, b.2) : ℝ × ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) b :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_const (0 : ℝ) b).prodMk hasFDerivAt_snd)
  have h := hj.prodMk (((hasFDerivAt_fst (𝕜 := ℝ) (p := b)).pow 2).add_const c)
  rw [show bowl c = fun b : ℝ × ℝ => (((b.1, 0, b.2) : ℝ × ℝ × ℝ), b.1 ^ 2 + c) from rfl, h.fderiv]
  simp [mul_comm]

/-- The sum of the differentials of a moved sheet and of the bowl, read through
`((x, u, v), r) ↦ ((x, u), (r, v))`. -/
def meetMap (g : ℝ × ℝ × ℝ → ℝ) (c : ℝ) (a b : ℝ × ℝ) : Space →ₗ[ℝ] Space where
  toFun w := fderiv ℝ (movedSheet g) a (w.1.1, w.1.2.1) + fderiv ℝ (bowl c) b (w.2, w.1.2.2)
  map_add' w w' := by
    rw [add_add_add_comm, ← map_add, ← map_add]
    rfl
  map_smul' k w := by
    rw [RingHom.id_apply, smul_add, ← map_smul, ← map_smul]
    rfl

/-- The determinant at a meeting is the difference of the two slopes. -/
theorem det_meetMap {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) (a b : ℝ × ℝ) :
    LinearMap.det (meetMap g c a b) = 2 * b.1 - fderiv ℝ g (a.1, a.2, 0) (1, 0, 0) := by
  set ℓ := fderiv ℝ g (a.1, a.2, 0) with hℓ
  let e : Module.Basis (Fin 4) ℝ Space := Module.Basis.ofEquivFun
    { toFun := fun w => ![w.1.1, w.1.2.1, w.1.2.2, w.2]
      invFun := fun p => ((p 0, p 1, p 2), p 3)
      left_inv := fun w => rfl
      right_inv := fun p => by funext i; fin_cases i <;> rfl
      map_add' := fun w w' => by funext i; fin_cases i <;> rfl
      map_smul' := fun k w => by funext i; fin_cases i <;> rfl }
  have he : ∀ w i, e.repr w i = ![w.1.1, w.1.2.1, w.1.2.2, w.2] i := fun w i => rfl
  have he' : e 0 = ((1, 0, 0), 0) ∧ e 1 = ((0, 1, 0), 0) ∧ e 2 = ((0, 0, 1), 0) ∧
      e 3 = ((0, 0, 0), 1) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine e.repr.injective (Finsupp.ext fun i => ?_) <;>
      rw [e.repr_self, he, Finsupp.single_apply] <;> fin_cases i <;> simp
  rw [← LinearMap.det_toMatrix e]
  have hM : LinearMap.toMatrix e e (meetMap g c a b) =
      !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; ℓ (1, 0, 0), ℓ (0, 1, 0), 0, 2 * b.1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, he, he'.1, he'.2.1, he'.2.2.1, he'.2.2.2, meetMap, fderiv_movedSheet_apply hg, fderiv_bowl_apply,
        ← hℓ, Prod.mk_zero_zero]
  rw [hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- Where the slopes differ, a moved sheet and the bowl meet transversally. -/
theorem surjective_meet {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ} {a b : ℝ × ℝ}
    (h : fderiv ℝ g (a.1, a.2, 0) (1, 0, 0) ≠ 2 * b.1) :
    Surjective ((fderiv ℝ (movedSheet g) a).coprod (fderiv ℝ (bowl c) b)) := by
  have hd : LinearMap.det (meetMap g c a b) ≠ 0 := by
    rw [det_meetMap hg]
    exact sub_ne_zero.2 (Ne.symm h)
  intro y
  obtain ⟨w, hw⟩ := (LinearMap.equivOfDetNeZero (meetMap g c a b) hd).surjective y
  exact ⟨((w.1.1, w.1.2.1), (w.2, w.1.2.2)), hw⟩

/-- Two meetings with slopes differing in opposite senses have opposite signs: read through any
linear identification of the sources with the four-space, the determinants of the sums of the
differentials have opposite signs. -/
theorem det_meet_mul_neg {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ}
    {a b a' b' : ℝ × ℝ}
    (h : (2 * b.1 - fderiv ℝ g (a.1, a.2, 0) (1, 0, 0)) *
      (2 * b'.1 - fderiv ℝ g (a'.1, a'.2, 0) (1, 0, 0)) < 0)
    (e : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ)) :
    LinearMap.det
        (((fderiv ℝ (movedSheet g) a).coprod (fderiv ℝ (bowl c) b)).toLinearMap ∘ₗ e.toLinearMap) *
      LinearMap.det
        (((fderiv ℝ (movedSheet g) a').coprod (fderiv ℝ (bowl c) b')).toLinearMap ∘ₗ
          e.toLinearMap) < 0 := by
  let e₀ : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    { toFun := fun w => ((w.1.1, w.1.2.1), (w.2, w.1.2.2))
      invFun := fun p => ((p.1.1, p.1.2, p.2.2), p.2.1)
      left_inv := fun w => rfl
      right_inv := fun p => rfl
      map_add' := fun w w' => rfl
      map_smul' := fun k w => rfl }
  have key : ∀ a b : ℝ × ℝ, ((fderiv ℝ (movedSheet g) a).coprod
      (fderiv ℝ (bowl c) b)).toLinearMap ∘ₗ e.toLinearMap =
        meetMap g c a b ∘ₗ (e.trans e₀.symm).toLinearMap := fun a b => by
    refine LinearMap.ext fun w => ?_
    change _ = fderiv ℝ (movedSheet g) a (e₀ (e₀.symm (e w))).1 +
      fderiv ℝ (bowl c) b (e₀ (e₀.symm (e w))).2
    rw [e₀.apply_symm_apply]
    simp
  rw [key, key, LinearMap.det_comp, LinearMap.det_comp, det_meetMap hg, det_meetMap hg,
    mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos h (mul_self_pos.2 (e.trans e₀.symm).isUnit_det'.ne_zero)

/-- The sheet meets the bowl at level `-1` exactly at the corners `x = ±1` of the bigon. -/
theorem sheet_eq_bowl_iff {a b : ℝ × ℝ} :
    sheet a = bowl (-1) b ↔ (a = (1, 0) ∧ b = (1, 0)) ∨ (a = (-1, 0) ∧ b = (-1, 0)) := by
  rw [← movedSheet_zero, movedSheet_eq_bowl_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases sq_eq_one_iff.1 (show a.1 ^ 2 = 1 by linarith) with h | h
    · exact Or.inl ⟨Prod.ext h h1, Prod.ext (h3.trans h) h4⟩
    · exact Or.inr ⟨Prod.ext h h1, Prod.ext (h3.trans h) h4⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- The meetings at the corners of the bigon are transverse. -/
theorem surjective_sheet_bowl {a b : ℝ × ℝ} (h : sheet a = bowl (-1) b) :
    Surjective ((fderiv ℝ sheet a).coprod (fderiv ℝ (bowl (-1)) b)) := by
  rw [← movedSheet_zero]
  refine surjective_meet contDiff_const ?_
  rcases sheet_eq_bowl_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- The two corners of the bigon have opposite signs. -/
theorem det_sheet_bowl_mul_neg (e : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ)) :
    LinearMap.det (((fderiv ℝ sheet (1, 0)).coprod
        (fderiv ℝ (bowl (-1)) (1, 0))).toLinearMap ∘ₗ e.toLinearMap) *
      LinearMap.det (((fderiv ℝ sheet (-1, 0)).coprod
        (fderiv ℝ (bowl (-1)) (-1, 0))).toLinearMap ∘ₗ e.toLinearMap) < 0 := by
  rw [← movedSheet_zero]
  exact det_meet_mul_neg contDiff_const (by norm_num) e

/-- **The Whitney move.**  A family supported in a neighbourhood of the bigon pushes the sheet
off the bowl at level `-1`. -/
theorem exists_whitneyPush {O : Set Space} (hO : IsOpen O) (hbigon : bigon ⊆ O) :
    ∃ Θ : ℝ → Space → Space, IsSupportedFamily O Θ ∧
      ∀ a b, Θ 1 (sheet a) ≠ bowl (-1) b := by
  have hcont : Continuous fun p : ℝ × ℝ => (((p.1, 0, 0), p.2) : Space) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hX : IsOpen ((fun p : ℝ × ℝ => (((p.1, 0, 0), p.2) : Space)) ⁻¹' O) := hO.preimage hcont
  obtain ⟨η, hη, hηO⟩ : ∃ η > 0, ∀ x r : ℝ, x ^ 2 - 1 - η ≤ r → r ≤ 0 →
      (((x, 0, 0), r) : Space) ∈ O := by
    let S : Set (ℝ × ℝ) := (Icc (-2) 2 ×ˢ Icc (-2) 0) \
      (fun p : ℝ × ℝ => (((p.1, 0, 0), p.2) : Space)) ⁻¹' O
    have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).diff hX
    have hpos : ∀ p ∈ S, 0 < p.1 ^ 2 - 1 - p.2 := fun p hp => by
      by_contra hle
      refine hp.2 (hbigon ⟨rfl, ?_, hp.1.2.2⟩)
      simp only
      linarith [not_lt.1 hle]
    obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ p ∈ S, η < p.1 ^ 2 - 1 - p.2 := by
      rcases S.eq_empty_or_nonempty with hS0 | hS0
      · exact ⟨1, one_pos, by simp [hS0]⟩
      · obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hS0
          (f := fun p : ℝ × ℝ => p.1 ^ 2 - 1 - p.2) (by fun_prop)
        exact ⟨_, half_pos (hpos p hp), fun q hq => (half_lt_self (hpos p hp)).trans_le (hmin hq)⟩
    refine ⟨min η 1, lt_min hη one_pos, fun x r h1 h2 => by_contra fun hr => ?_⟩
    have hb : x ^ 2 ≤ 2 := by linarith [min_le_right η (1 : ℝ)]
    have hlo : -2 ≤ r := by linarith [sq_nonneg x, min_le_right η (1 : ℝ)]
    have := hη' (x, r) ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨hlo, h2⟩⟩, hr⟩
    linarith [min_le_left η (1 : ℝ)]
  let χ : ContDiffBump (0 : ℝ) :=
    ⟨1, Real.sqrt (1 + η), one_pos, by
      simpa using Real.sqrt_lt_sqrt zero_le_one (show (1 : ℝ) < 1 + η by linarith)⟩
  let h : ℝ → ℝ := fun x => χ x * (x ^ 2 - 1 - η)
  have hh : ContDiff ℝ ∞ h := χ.contDiff.mul (((contDiff_id.pow 2).sub contDiff_const).sub contDiff_const)
  have hsupp : ∀ x ∈ tsupport h, x ^ 2 ≤ 1 + η := fun x hx => by
    have hx' : x ∈ Metric.closedBall (0 : ℝ) (Real.sqrt (1 + η)) :=
      χ.tsupport_eq ▸ tsupport_mul_subset_left hx
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx'
    exact (sq_abs x).symm.trans_le ((Real.le_sqrt (abs_nonneg x) (by linarith)).1 hx')
  obtain ⟨Θ, g, hΘ, -, hgh, -, hΘg⟩ := exists_supportedFamily_linePush hO hh
    (χ.hasCompactSupport.mul_right (f' := fun x => x ^ 2 - 1 - η)) (fun x hx s hs => by
      have h1 : χ x ≤ 1 := χ.le_one
      have h2 : 0 ≤ χ x := χ.nonneg
      have h3 := hsupp x hx
      refine hηO x (s * h x) ?_ ?_
      · nlinarith [mul_le_one₀ hs.2 h2 h1, mul_nonneg hs.1 h2]
      · nlinarith [mul_nonneg hs.1 h2])
  refine ⟨Θ, hΘ, fun a b hab => ?_⟩
  rw [sheet, (hΘg (a.1, a.2, 0)).self_of_nhds] at hab
  simp only [zero_add] at hab
  obtain ⟨-, h2, -, -⟩ := movedSheet_eq_bowl_iff.1 hab
  rw [show ((a.1, 0, 0) : ℝ × ℝ × ℝ) = (a.1, (0 : ℝ × ℝ)) from rfl, hgh] at h2
  rcases le_or_gt |a.1| 1 with hx | hx
  · have : χ a.1 = 1 := χ.one_of_mem_closedBall (by simpa [χ] using hx)
    simp only [h, this] at h2
    linarith
  · have hsq : 1 < a.1 ^ 2 := (one_lt_sq_iff_one_lt_abs a.1).2 hx
    by_cases hx' : a.1 ∈ tsupport h
    · have := hsupp _ hx'
      simp only [h] at h2
      nlinarith [χ.nonneg' a.1]
    · rw [image_eq_zero_of_notMem_tsupport hx'] at h2
      linarith

/-- **The finger move.**  A family supported in a neighbourhood of the segment pushes the sheet
through the bowl at level `1`: it ends near the sheet as the translation onto the graph of some
`g`, which meets the bowl in exactly two points, transversally and with opposite signs. -/
theorem exists_fingerPush {O : Set Space} (hO : IsOpen O) (hseg : segment ⊆ O) :
    ∃ (Θ : ℝ → Space → Space) (g : ℝ × ℝ × ℝ → ℝ) (ξ : ℝ), IsSupportedFamily O Θ ∧
      ContDiff ℝ ∞ g ∧ 0 < ξ ∧
      (∀ a, ∀ᶠ a' in 𝓝 a, Θ 1 (sheet a') = movedSheet g a') ∧
      (∀ a b, movedSheet g a = bowl 1 b ↔
        (a = (ξ, 0) ∧ b = (ξ, 0)) ∨ (a = (-ξ, 0) ∧ b = (-ξ, 0))) ∧
      (∀ a b, movedSheet g a = bowl 1 b →
        Surjective ((fderiv ℝ (movedSheet g) a).coprod (fderiv ℝ (bowl 1) b))) ∧
      ∀ e : Space ≃ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ),
        LinearMap.det (((fderiv ℝ (movedSheet g) (ξ, 0)).coprod
            (fderiv ℝ (bowl 1) (ξ, 0))).toLinearMap ∘ₗ e.toLinearMap) *
          LinearMap.det (((fderiv ℝ (movedSheet g) (-ξ, 0)).coprod
            (fderiv ℝ (bowl 1) (-ξ, 0))).toLinearMap ∘ₗ e.toLinearMap) < 0 := by
  have hcont : Continuous fun p : ℝ × ℝ => (((p.1, 0, 0), p.2) : Space) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  obtain ⟨S, T, hSo, hTo, hS, hT, hST⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (hO.preimage hcont) (by
      rintro ⟨x, r⟩ ⟨rfl, hr⟩
      exact hseg ⟨rfl, hr⟩)
  obtain ⟨ρ, hρ, hρS⟩ := Metric.mem_nhds_iff.1 (hSo.mem_nhds (hS rfl))
  obtain ⟨ρ', hρ', hρT⟩ := Metric.mem_nhds_iff.1 (hTo.mem_nhds (hT (right_mem_Icc.2 zero_le_one)))
  let δ : ℝ := min (ρ' / 2) (1 / 8)
  have hδ : 0 < δ := lt_min (half_pos hρ') (by norm_num)
  let r₀ : ℝ := ρ / 4
  have hr₀ : 0 < r₀ := by positivity
  let k : ℝ := δ / r₀ ^ 2
  have hk : 0 < k := by positivity
  have hkr : k * r₀ ^ 2 = δ := div_mul_cancel₀ δ (by positivity)
  let χ : ContDiffBump (0 : ℝ) := ⟨r₀, 2 * r₀, hr₀, by linarith⟩
  let h : ℝ → ℝ := fun x => χ x * (1 + δ - k * x ^ 2)
  have hh : ContDiff ℝ ∞ h :=
    χ.contDiff.mul (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  obtain ⟨Θ, g, hΘ, hg, hgh, -, hΘg⟩ := exists_supportedFamily_linePush hO hh
    (χ.hasCompactSupport.mul_right (f' := fun x => 1 + δ - k * x ^ 2)) (fun x hx s hs => by
      have hx' : x ∈ Metric.closedBall (0 : ℝ) (2 * r₀) :=
        χ.tsupport_eq ▸ tsupport_mul_subset_left hx
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx'
      have hb : k * x ^ 2 ≤ 4 * δ := by
        have : x ^ 2 ≤ (2 * r₀) ^ 2 := sq_le_sq' (abs_le.1 hx').1 (abs_le.1 hx').2
        nlinarith [mul_le_mul_of_nonneg_left this hk.le]
      have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
      have hkx : 0 ≤ k * x ^ 2 := by positivity
      have hnn : 0 ≤ s * h x :=
        mul_nonneg hs.1 (mul_nonneg χ.nonneg (by linarith))
      have hle : s * h x ≤ 1 + δ := by
        have h1 : s * χ x ≤ 1 := mul_le_one₀ hs.2 χ.nonneg χ.le_one
        calc s * h x = s * χ x * (1 + δ - k * x ^ 2) := (mul_assoc _ _ _).symm
          _ ≤ 1 * (1 + δ - k * x ^ 2) := mul_le_mul_of_nonneg_right h1 (by linarith)
          _ ≤ 1 + δ := by linarith
      refine hST (a := (x, s * h x)) ⟨hρS ?_, ?_⟩
      · rw [mem_ball_zero_iff, Real.norm_eq_abs]
        simp only [r₀] at hx'
        linarith
      · rcases le_or_gt (s * h x) 1 with h1 | h1
        · exact hT ⟨hnn, h1⟩
        · refine hρT ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
          linarith [min_le_left (ρ' / 2) (1 / 8 : ℝ)])
  let ξ : ℝ := Real.sqrt (δ / (k + 1))
  have hξ : 0 < ξ := Real.sqrt_pos.2 (by positivity)
  have hξsq : (k + 1) * ξ ^ 2 = δ := by
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀]
    positivity
  have hin : |ξ| < r₀ := abs_lt_of_sq_lt_sq (by
    nlinarith [mul_pos hk hξ, sq_nonneg ξ, pow_pos hξ 2]) hr₀.le
  have hnear : ∀ x, |x| ≤ r₀ → h x = 1 + δ - k * x ^ 2 := fun x hx => by
    simp [h, χ.one_of_mem_closedBall (show x ∈ Metric.closedBall (0 : ℝ) χ.rIn by simpa [χ] using hx)]
  have hslope : ∀ x, |x| < r₀ → fderiv ℝ g (x, 0, 0) (1, 0, 0) = -(2 * k * x) := fun x hx => by
    have h1 : HasDerivAt (fun y : ℝ => g (y, (0, 0))) (fderiv ℝ g (x, 0, 0) (1, 0, 0)) x :=
      (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x ((0 : ℝ), (0 : ℝ))))
    have h2 : HasDerivAt (fun y : ℝ => 1 + δ - k * y ^ 2) (-(k * (↑(2 : ℕ) * x ^ (2 - 1)))) x :=
      ((hasDerivAt_pow 2 x).const_mul k).const_sub (1 + δ)
    have h3 : (fun y : ℝ => g (y, (0, 0))) =ᶠ[𝓝 x] fun y => 1 + δ - k * y ^ 2 := by
      filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hx)] with y hy
      rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, hgh, hnear y (le_of_lt hy)]
    rw [(h1.congr_of_eventuallyEq h3.symm).unique h2]
    push_cast
    ring
  refine ⟨Θ, g, ξ, hΘ, hg, hξ, fun a => ?_, fun a b => ?_, fun a b hab => ?_, fun e => ?_⟩
  · have hc : ContinuousAt sheet a := by
      unfold sheet
      fun_prop
    filter_upwards [hc.tendsto.eventually (hΘg (a.1, a.2, 0))] with a' ha'
    rw [ha']
    exact Prod.ext rfl (zero_add _)
  · rw [movedSheet_eq_bowl_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rw [show ((a.1, 0, 0) : ℝ × ℝ × ℝ) = (a.1, (0 : ℝ × ℝ)) from rfl, hgh] at h2
      have hx : |a.1| ≤ r₀ := by
        by_contra hne
        have hsq : r₀ ^ 2 < a.1 ^ 2 := by
          rw [← sq_abs a.1]
          exact pow_lt_pow_left₀ (not_le.1 hne) hr₀.le two_ne_zero
        simp only [h] at h2
        nlinarith [χ.nonneg' a.1, χ.le_one (x := a.1), mul_lt_mul_of_pos_left hsq hk]
      rw [hnear _ hx] at h2
      have hsq : a.1 ^ 2 = ξ ^ 2 := by
        refine mul_left_cancel₀ (show k + 1 ≠ 0 by positivity) ?_
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h5 | h5
      · exact Or.inl ⟨Prod.ext h5 h1, Prod.ext (h3.trans h5) h4⟩
      · exact Or.inr ⟨Prod.ext h5 h1, Prod.ext (h3.trans h5) h4⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        refine ⟨rfl, ?_, rfl, rfl⟩ <;>
        rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, hgh, hnear _ (by simpa using hin.le)] <;>
        linarith [hξsq, neg_sq ξ]
  · refine surjective_meet hg ?_
    obtain ⟨h1, h2, h3, h4⟩ := movedSheet_eq_bowl_iff.1 hab
    rw [show ((a.1, 0, 0) : ℝ × ℝ × ℝ) = (a.1, (0 : ℝ × ℝ)) from rfl, hgh] at h2
    have hx : |a.1| < r₀ ∧ a.1 ≠ 0 := by
      refine ⟨?_, fun h0 => ?_⟩
      · by_contra hne
        have hsq : r₀ ^ 2 ≤ a.1 ^ 2 := by
          rw [← sq_abs a.1]
          exact pow_le_pow_left₀ hr₀.le (not_lt.1 hne) 2
        simp only [h] at h2
        nlinarith [χ.nonneg' a.1, χ.le_one (x := a.1), mul_le_mul_of_nonneg_left hsq hk.le,
          pow_pos hr₀ 2]
      · rw [h0, hnear 0 (by simpa using hr₀.le)] at h2
        linarith
    rw [h1, h3, hslope _ hx.1]
    intro h0
    exact hx.2 (mul_left_cancel₀ (show 2 * (k + 1) ≠ 0 by positivity) (by linarith))
  · refine det_meet_mul_neg hg ?_ e
    rw [show (((ξ, 0) : ℝ × ℝ).1, ((ξ, 0) : ℝ × ℝ).2, (0 : ℝ)) = (ξ, 0, 0) from rfl,
      show (((-ξ, 0) : ℝ × ℝ).1, ((-ξ, 0) : ℝ × ℝ).2, (0 : ℝ)) = (-ξ, 0, 0) from rfl,
      hslope _ hin, hslope _ (by simpa using hin)]
    simp only
    nlinarith [mul_pos (pow_pos hξ 2) (pow_pos (show 0 < 2 * (k + 1) by positivity) 2)]

end TopologicalFour.Whitney
