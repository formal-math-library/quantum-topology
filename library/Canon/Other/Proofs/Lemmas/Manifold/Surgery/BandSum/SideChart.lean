import Canon.Other.Proofs.Lemmas.Analysis.CoordinateShear
import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSquare
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A chart with two longer straight sides

Two curves that a chart carries along the lines `x = ∓1`, `z = 0` for `|y| ≤ 2`, each with a field
that is a positive multiple of the vertical there, are such lines with vertical fields on a longer
stretch in another chart, which agrees with the first on the flat strip `|y| ≤ 2`, `z = 0`.

## Main results

* `Canon.exists_sideChart`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace IsBandChart

variable {φ : E3 → E3} (hφ : IsBandChart φ)

include hφ

/-- The image of a band chart is open. -/
lemma isOpen_range : IsOpen (range φ) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, rfl⟩
  obtain ⟨A, hA, -, -⟩ := hφ.exists_strictFDeriv q
  rw [← hA.map_nhds_eq_of_equiv]
  exact range_mem_map

/-- The inverse of a band chart is smooth on its image. -/
lemma contDiffAt_invFun (q : E3) : ContDiffAt ℝ ∞ (Function.invFun φ) (φ q) := by
  obtain ⟨A, hA, -, -⟩ := hφ.exists_strictFDeriv q
  have hs : ContDiffAt ℝ ∞ φ q := hφ.smooth.contDiffAt
  set e := hs.toOpenPartialHomeomorph φ hA.hasFDerivAt (by simp)
  have hsrc : q ∈ e.source := hs.mem_toOpenPartialHomeomorph_source hA.hasFDerivAt (by simp)
  refine (hs.to_localInverse hA.hasFDerivAt (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds (e.map_source hsrc)] with y hy
  show Function.invFun φ y = e.symm y
  conv_lhs => rw [← e.right_inv hy]
  exact Function.leftInverse_invFun hφ.injective (e.symm y)

/-- The differential of the chart undoes that of its inverse. -/
lemma fderiv_fderiv_invFun (q v : E3) :
    fderiv ℝ φ q (fderiv ℝ (Function.invFun φ) (φ q) v) = v := by
  obtain ⟨A, -, hA, hA'⟩ := hφ.exists_strictFDeriv q
  rw [← hA, hA'.hasFDerivAt.fderiv]
  exact A.apply_symm_apply v

/-- The differential of the inverse undoes that of the chart. -/
lemma fderiv_invFun_fderiv (q v : E3) :
    fderiv ℝ (Function.invFun φ) (φ q) (fderiv ℝ φ q v) = v := by
  obtain ⟨A, -, hA, hA'⟩ := hφ.exists_strictFDeriv q
  rw [← hA, hA'.hasFDerivAt.fderiv]
  exact A.symm_apply_apply v

end IsBandChart

/-- The sign of a side: the line `x = -1` or the line `x = 1`. -/
def bandSideSign (s : Bool) : ℝ := if s then 1 else -1

/-- One near the side `s` and zero near the other. -/
def sideWeight (s : Bool) (x : ℝ) : ℝ := Real.smoothTransition (bandSideSign s * (4 * x) - 1)

lemma contDiff_sideWeight (s : Bool) : ContDiff ℝ ∞ (sideWeight s) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_const.mul contDiff_id)).sub contDiff_const)

lemma sideWeight_mem (s : Bool) (x : ℝ) : sideWeight s x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- At most one weight is not zero. -/
lemma sideWeight_eq_zero_or (x : ℝ) : sideWeight false x = 0 ∨ sideWeight true x = 0 := by
  rcases le_total x 0 with h | h
  · exact .inr (Real.smoothTransition.zero_of_nonpos (by simp [bandSideSign]; linarith))
  · exact .inl (Real.smoothTransition.zero_of_nonpos (by simp [bandSideSign]; linarith))

lemma sideWeight_self {s : Bool} {x : ℝ} (h : |x - bandSideSign s| ≤ 1 / 2) :
    sideWeight s x = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine Real.smoothTransition.one_of_one_le ?_
  cases s <;> simp only [bandSideSign, if_true, Bool.false_eq_true, if_false] at * <;> linarith

lemma sideWeight_other {s : Bool} {x : ℝ} (h : |x - bandSideSign s| ≤ 1 / 2) :
    sideWeight (!s) x = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine Real.smoothTransition.zero_of_nonpos ?_
  cases s <;> simp only [bandSideSign, if_true, Bool.false_eq_true, if_false, Bool.not_true,
    Bool.not_false] at * <;> linarith

/-- A function given by `a s` of `y` near the line `x = ±1` of the sign `s`, times a function of
`z`. -/
def sideField (a : Bool → ℝ → ℝ) (c : ℝ → ℝ) (q : E3) : ℝ :=
  (sideWeight false (q 0) * a false (q 1) + sideWeight true (q 0) * a true (q 1)) * c (q 2)

variable {a : Bool → ℝ → ℝ} {c : ℝ → ℝ}

lemma contDiff_sideField (ha : ∀ s, ContDiff ℝ ∞ (a s)) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (sideField a c) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((((contDiff_sideWeight _).comp (hp 0)).mul ((ha _).comp (hp 1))).add
    (((contDiff_sideWeight _).comp (hp 0)).mul ((ha _).comp (hp 1)))).mul (hc.comp (hp 2))

lemma fderiv_sideField (ha : ∀ s, ContDiff ℝ ∞ (a s)) (hc : ContDiff ℝ ∞ c) (q v : E3) :
    fderiv ℝ (sideField a c) q v =
      (deriv (sideWeight false) (q 0) * a false (q 1) +
        deriv (sideWeight true) (q 0) * a true (q 1)) * c (q 2) * v 0 +
      (sideWeight false (q 0) * deriv (a false) (q 1) +
        sideWeight true (q 0) * deriv (a true) (q 1)) * c (q 2) * v 1 +
      (sideWeight false (q 0) * a false (q 1) + sideWeight true (q 0) * a true (q 1)) *
        deriv c (q 2) * v 2 := by
  have hl : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have hi : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (q + t • v) i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (q i)
  have hcomp : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ i : Fin 3,
      HasDerivAt (fun t : ℝ => g ((q + t • v) i)) (deriv g (q i) * v i) 0 := fun hg i =>
    HasDerivAt.comp (0 : ℝ) (by simpa using (hg.differentiable (by simp) (q i)).hasDerivAt) (hi i)
  have h := (((hcomp (contDiff_sideWeight false) 0).fun_mul (hcomp (ha false) 1)).fun_add
    ((hcomp (contDiff_sideWeight true) 0).fun_mul (hcomp (ha true) 1))).fun_mul (hcomp hc 2)
  simp only [zero_smul, add_zero] at h
  rw [(((contDiff_sideField ha hc).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)).unique h]
  ring

lemma sideField_near {s : Bool} {q : E3} (h : |q 0 - bandSideSign s| ≤ 1 / 2) :
    sideField a c q = a s (q 1) * c (q 2) := by
  have h1 := sideWeight_self h
  have h2 := sideWeight_other h
  cases s <;> simp only [Bool.not_true, Bool.not_false] at h2 <;> simp [sideField, h1, h2]

lemma fderiv_sideField_near (ha : ∀ s, ContDiff ℝ ∞ (a s)) (hc : ContDiff ℝ ∞ c) {s : Bool}
    {q : E3} (h : |q 0 - bandSideSign s| < 1 / 2) (v : E3) :
    fderiv ℝ (sideField a c) q v =
      deriv (a s) (q 1) * c (q 2) * v 1 + a s (q 1) * deriv c (q 2) * v 2 := by
  have hev : ∀ᶠ x in 𝓝 (q 0), |x - bandSideSign s| ≤ 1 / 2 := by
    filter_upwards
      [(isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds h]
      with x hx
    exact le_of_lt hx
  have d : ∀ b, deriv (sideWeight b) (q 0) = 0 := fun b => by
    rcases eq_or_ne b s with rfl | hb
    · rw [EventuallyEq.deriv_eq (f₁ := sideWeight b) (f := fun _ => (1 : ℝ))
        (hev.mono fun x hx => sideWeight_self hx)]
      simp
    · rw [show b = !s by cases b <;> cases s <;> simp at hb ⊢,
        EventuallyEq.deriv_eq (f₁ := sideWeight (!s)) (f := fun _ => (0 : ℝ))
        (hev.mono fun x hx => sideWeight_other hx)]
      simp
  have h1 := sideWeight_self h.le
  have h2 := sideWeight_other h.le
  rw [fderiv_sideField ha hc, d, d]
  cases s <;> simp only [Bool.not_true, Bool.not_false] at h2 <;> simp [h1, h2]

/-- The slope of a weight is bounded. -/
lemma exists_abs_deriv_sideWeight_le : ∃ M : ℝ, 0 < M ∧ ∀ s x, |deriv (sideWeight s) x| ≤ M := by
  have hb : ∀ s, ∃ M, ∀ x, ‖deriv (sideWeight s) x‖ ≤ M := fun s => by
    refine ((contDiff_sideWeight s).continuous_deriv (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.intro (K := Icc (-1) 1) isCompact_Icc fun x hx => ?_)
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    have hev : ∀ (u : Set ℝ), IsOpen u → x ∈ u → ∀ v : ℝ, EqOn (sideWeight s) (fun _ => v) u →
        deriv (sideWeight s) x = 0 := fun u hu hxu v he => by
      rw [(he.eventuallyEq_of_mem (hu.mem_nhds hxu)).deriv_eq]
      simp
    rcases hx with hx | hx
    · refine hev (Iio (-1)) isOpen_Iio hx (if s then 0 else 1) fun y (hy : y < -1) => ?_
      cases s
      · exact Real.smoothTransition.one_of_one_le (by simp [bandSideSign]; linarith)
      · exact Real.smoothTransition.zero_of_nonpos (by simp [bandSideSign]; linarith)
    · refine hev (Ioi 1) isOpen_Ioi hx (if s then 1 else 0) fun y (hy : 1 < y) => ?_
      cases s
      · exact Real.smoothTransition.zero_of_nonpos (by simp [bandSideSign]; linarith)
      · exact Real.smoothTransition.one_of_one_le (by simp [bandSideSign]; linarith)
  obtain ⟨M, hM⟩ := hb false
  obtain ⟨M', hM'⟩ := hb true
  refine ⟨|M| + |M'| + 1, by positivity, fun s x => ?_⟩
  cases s
  · have := hM x; rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M, abs_nonneg M']
  · have := hM' x; rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M', abs_nonneg M]

/-- Bounded values make the slope in `x` small. -/
lemma slope_zero (ha : ∀ s, ContDiff ℝ ∞ (a s)) (hc : ContDiff ℝ ∞ c) {M A C : ℝ}
    (hM : ∀ s x, |deriv (sideWeight s) x| ≤ M) (hA : ∀ s y, |a s y| ≤ A) (hC : ∀ z, |c z| ≤ C)
    (hsmall : 2 * M * A * C < 1) (q : E3) :
    -1 < fderiv ℝ (sideField a c) q (EuclideanSpace.single 0 1) := by
  rw [fderiv_sideField ha hc]
  simp only [PiLp.single_apply, Fin.isValue, if_true, mul_one,
    show (1 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 0 from by decide, if_false, mul_zero,
    add_zero]
  have h0 : 0 ≤ M := (abs_nonneg _).trans (hM false 0)
  have h1 : 0 ≤ A := (abs_nonneg _).trans (hA false 0)
  have hb : |(deriv (sideWeight false) (q 0) * a false (q 1) +
      deriv (sideWeight true) (q 0) * a true (q 1)) * c (q 2)| ≤ (M * A + M * A) * C := by
    rw [abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (hC _) (abs_nonneg _)
      (by positivity) <;> rw [abs_mul] <;>
      exact mul_le_mul (hM _ _) (hA _ _) (abs_nonneg _) h0
  linarith [(abs_le.1 hb).1]

/-- A share of a number above `-1` is above `-1`. -/
lemma neg_one_lt_share {w x : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (hx : -1 < x) : -1 < w * x := by
  rcases hw.eq_or_lt with rfl | h
  · simp
  · nlinarith [mul_lt_mul_of_pos_left hx h]

/-- Slopes above `-1` in `y` give one above `-1`. -/
lemma slope_one (ha : ∀ s, ContDiff ℝ ∞ (a s)) (hc : ContDiff ℝ ∞ c)
    (hd : ∀ s y z, -1 < deriv (a s) y * c z) (q : E3) :
    -1 < fderiv ℝ (sideField a c) q (EuclideanSpace.single 1 1) := by
  rw [fderiv_sideField ha hc]
  simp only [PiLp.single_apply, Fin.isValue, if_true, mul_one,
    show (0 : Fin 3) ≠ 1 from by decide, show (2 : Fin 3) ≠ 1 from by decide, if_false, mul_zero,
    add_zero, zero_add, add_mul, mul_assoc]
  obtain ⟨p, p'⟩ := sideWeight_mem false (q 0)
  obtain ⟨r, r'⟩ := sideWeight_mem true (q 0)
  rcases sideWeight_eq_zero_or (q 0) with h | h <;> rw [h, zero_mul]
  · simpa using neg_one_lt_share r r' (hd true (q 1) (q 2))
  · simpa using neg_one_lt_share p p' (hd false (q 1) (q 2))

/-- Values above `-1` give a slope above `-1` in `z` for the height itself. -/
lemma slope_two (ha : ∀ s, ContDiff ℝ ∞ (a s)) (hd : ∀ s y, -1 < a s y) (q : E3) :
    -1 < fderiv ℝ (sideField a id) q (EuclideanSpace.single 2 1) := by
  rw [fderiv_sideField ha contDiff_id]
  simp only [PiLp.single_apply, Fin.isValue, if_true, mul_one,
    show (0 : Fin 3) ≠ 2 from by decide, show (1 : Fin 3) ≠ 2 from by decide, if_false, mul_zero,
    add_zero, zero_add, deriv_id]
  obtain ⟨p, p'⟩ := sideWeight_mem false (q 0)
  obtain ⟨r, r'⟩ := sideWeight_mem true (q 0)
  rcases sideWeight_eq_zero_or (q 0) with h | h <;> rw [h, zero_mul]
  · simpa using neg_one_lt_share r r' (hd true (q 1))
  · simpa using neg_one_lt_share p p' (hd false (q 1))

/-- A field without dependence on the height has no slope in it. -/
lemma slope_two_const (ha : ∀ s, ContDiff ℝ ∞ (a s)) (q : E3) :
    -1 < fderiv ℝ (sideField a fun _ => (1 : ℝ)) q (EuclideanSpace.single 2 1) := by
  rw [fderiv_sideField ha contDiff_const]
  simp

/-- The chain rule for a displacement after another map, at a vector. -/
lemma fderiv_coordShear_comp_apply {k : Fin 3} {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) {F : E3 → E3}
    (hF : ContDiff ℝ ∞ F) {q p v w : E3} (hp : F q = p) (hw : fderiv ℝ F q v = w) :
    fderiv ℝ (coordShear k f ∘ F) q v = w + fderiv ℝ f p w • EuclideanSpace.single k 1 := by
  rw [fderiv_comp q ((contDiff_coordShear hf).differentiable (by simp) _)
    (hF.differentiable (by simp) _), ContinuousLinearMap.comp_apply, hp, hw,
    fderiv_coordShear_apply hf]

/-- A band chart is bent, away from the flat strip `|y| ≤ 2`, into one in which two curves that
follow its sides there are straight sides on a longer stretch, with their fields the vertical
vectors. -/
theorem exists_sideChart {φ : E3 → E3} (hφ : IsBandChart φ) (γ v : Bool → ℝ → E3)
    (hγ : ∀ s, ContDiff ℝ ∞ (γ s)) (hv : ∀ s, ContDiff ℝ ∞ (v s))
    (hside : ∀ s, ∀ y ∈ Icc (-2 : ℝ) 2, γ s y = φ !₂[bandSideSign s, y, 0])
    (hvert : ∀ s, ∀ y ∈ Icc (-2 : ℝ) 2, ∃ c : ℝ, 0 < c ∧
      v s y = c • fderiv ℝ φ !₂[bandSideSign s, y, 0] (EuclideanSpace.single 2 1)) :
    ∃ (G : E3 → E3) (κ : ℝ), 0 < κ ∧ ContDiff ℝ ∞ G ∧ Injective G ∧
      (∀ q, 0 < (coordMatrix (fderiv ℝ G q)).det) ∧
      (∀ q, |q 1| ≤ 2 → q 2 = 0 → G q = q ∧ ∃ r : ℝ, 0 < r ∧
        fderiv ℝ G q (EuclideanSpace.single 2 1) = r • EuclideanSpace.single 2 1) ∧
      ∀ s y, |y| ≤ 2 + κ → φ (G !₂[bandSideSign s, y, 0]) = γ s y ∧
        fderiv ℝ φ (G !₂[bandSideSign s, y, 0])
          (fderiv ℝ G !₂[bandSideSign s, y, 0] (EuclideanSpace.single 2 1)) = v s y := by
  -- the curves and fields in the coordinates of the chart
  set P : Set ℝ := γ false ⁻¹' range φ ∩ γ true ⁻¹' range φ
  have hP : IsOpen P := (hφ.isOpen_range.preimage (hγ _).continuous).inter
    (hφ.isOpen_range.preimage (hγ _).continuous)
  have hPm : ∀ s, ∀ y ∈ P, γ s y ∈ range φ := fun s y hy => by cases s; exacts [hy.1, hy.2]
  set p : Bool → ℝ → E3 := fun s y => Function.invFun φ (γ s y)
  set d : Bool → ℝ → E3 := fun s y => fderiv ℝ (Function.invFun φ) (γ s y) (v s y)
  have hp0 : ∀ s, ContDiffOn ℝ ∞ (p s) P := fun s y hy => by
    obtain ⟨q, hq⟩ := hPm s y hy
    exact ((hq ▸ hφ.contDiffAt_invFun q).comp y (hγ s).contDiffAt).contDiffWithinAt
  have hd0 : ∀ s, ContDiffOn ℝ ∞ (d s) P := fun s y hy => by
    obtain ⟨q, hq⟩ := hPm s y hy
    exact ((((hq ▸ hφ.contDiffAt_invFun q).fderiv_right (m := ∞) (by simp)).comp y
      (hγ s).contDiffAt).clm_apply (hv s).contDiffAt).contDiffWithinAt
  have hp : ∀ s (i : Fin 3), ContDiffOn ℝ ∞ (fun y => p s y i) P := fun s i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hp0 s)
  have hd : ∀ s (i : Fin 3), ContDiffOn ℝ ∞ (fun y => d s y i) P := fun s i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hd0 s)
  have hp' : ∀ s (i : Fin 3), ContDiffOn ℝ ∞ (deriv fun y => p s y i) P := fun s i =>
    (hp s i).deriv_of_isOpen hP (by simp)
  -- on the given stretch
  have hPI : Icc (-2 : ℝ) 2 ⊆ P := fun y hy =>
    ⟨⟨_, (hside false y hy).symm⟩, ⟨_, (hside true y hy).symm⟩⟩
  have hpI : ∀ s, ∀ y ∈ Icc (-2 : ℝ) 2, p s y = !₂[bandSideSign s, y, 0] := fun s y hy => by
    simp only [p, hside s y hy]
    exact Function.leftInverse_invFun hφ.injective _
  have hdI : ∀ s, ∀ y ∈ Icc (-2 : ℝ) 2, ∃ c : ℝ, 0 < c ∧
      d s y = c • EuclideanSpace.single 2 1 := fun s y hy => by
    obtain ⟨c, hc, e⟩ := hvert s y hy
    refine ⟨c, hc, ?_⟩
    simp only [d, e, hside s y hy, map_smul, hφ.fderiv_invFun_fderiv]
  have hp1I : ∀ s, ∀ y ∈ Icc (-2 : ℝ) 2, deriv (fun y => p s y 1) y = 1 := fun s y hy => by
    have h := (((hp s 1).differentiableOn (by simp)).differentiableAt
      (hP.mem_nhds (hPI hy))).hasDerivAt.hasDerivWithinAt (s := Icc (-2 : ℝ) 2)
    have h' : HasDerivWithinAt (fun y => y) (deriv (fun y => p s y 1) y) (Icc (-2 : ℝ) 2) y :=
      h.congr (fun z hz => by simp [hpI s z hz]) (by simp [hpI s y hy])
    exact (uniqueDiffOn_Icc (by norm_num) y hy).eq_deriv _ h' (hasDerivWithinAt_id y _)
  -- the coefficients of the vertical vector
  set k₂ : Bool → ℝ → ℝ := fun s y => d s y 1 / deriv (fun y => p s y 1) y
  set g : Bool → ℝ → ℝ := fun s y => d s y 2 - deriv (fun y => p s y 2) y * k₂ s y
  obtain ⟨M, hM0, hM⟩ := exists_abs_deriv_sideWeight_le
  set δ : ℝ := 1 / (4 * (M + 1))
  have hδ : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδM : M * δ ≤ 1 / 4 := by
    simp only [δ]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set O : Set ℝ := {y | y ∈ P ∧ ∀ s, |p s y 0 - bandSideSign s| < δ ∧
    0 < deriv (fun y => p s y 1) y ∧ 0 < g s y}
  have hO : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    have hone : ∀ s, ∀ᶠ z in 𝓝 y, |p s z 0 - bandSideSign s| < δ ∧
        0 < deriv (fun y => p s y 1) z ∧ 0 < g s z := fun s => by
      obtain ⟨hyP, h⟩ := hy
      obtain ⟨h1, h2, h3⟩ := h s
      have hat : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f P → ContinuousAt f y := fun hf =>
        hf.continuousOn.continuousAt (hP.mem_nhds hyP)
      exact (((hat (hp s 0)).sub continuousAt_const).abs.eventually_lt continuousAt_const h1).and
        (((continuousAt_const.eventually_lt (hat (hp' s 1)) h2)).and
          (continuousAt_const.eventually_lt ((hat (hd s 2)).sub ((hat (hp' s 2)).mul
            ((hat (hd s 1)).div (hat (hp' s 1)) h2.ne'))) h3))
    filter_upwards [hP.mem_nhds hy.1, eventually_all.2 hone] with z hz h
    exact ⟨hz, h⟩
  have hOI : Icc (-2 : ℝ) 2 ⊆ O := fun y hy => ⟨hPI hy, fun s => by
    obtain ⟨c, hc, e⟩ := hdI s y hy
    refine ⟨by simp [hpI s y hy, hδ], by simp [hp1I s y hy], ?_⟩
    simp [g, k₂, e, hc]⟩
  obtain ⟨ε, hε, hεO⟩ :=
    (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_cthickening_subset_open hO hOI
  set κ := ε / 4
  have hκ : 0 < κ := by positivity
  have hmem : ∀ y, |y| ≤ 2 + 3 * κ → y ∈ O := fun y hy => by
    obtain ⟨y0, y1⟩ := abs_le.1 hy
    refine hεO (Metric.mem_cthickening_of_dist_le y (max (-2) (min y 2)) ε _
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩ ?_)
    rw [Real.dist_eq, abs_le]
    have hε' : 3 * κ ≤ ε := by simp only [κ]; linarith
    rcases le_total y 2 with h | h
    · rw [min_eq_left h]
      rcases le_total (-2 : ℝ) y with h' | h'
      · rw [max_eq_right h']; constructor <;> linarith
      · rw [max_eq_left h']; constructor <;> linarith
    · rw [min_eq_right h, max_eq_right (by norm_num : (-2 : ℝ) ≤ 2)]; constructor <;> linarith
  -- functions cut off outside the longer stretch
  set χ : ℝ → ℝ := fun y => Real.smoothTransition ((2 + 2 * κ - y) / κ) *
    Real.smoothTransition ((2 + 2 * κ + y) / κ)
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _))
  have hχ01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hχ1 : ∀ y, |y| ≤ 2 + κ → χ y = 1 := fun y hy => by
    obtain ⟨y0, y1⟩ := abs_le.1 hy
    simp only [χ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hκ).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div hκ).2 (by linarith)), one_mul]
  have hχ0 : ∀ y, 2 + 2 * κ ≤ |y| → χ y = 0 := fun y hy => by
    simp only [χ]
    rcases le_abs.1 hy with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        hκ.le), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (2 + 2 * κ + y) / κ)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le), mul_zero]
  set cut : (ℝ → ℝ) → ℝ → ℝ := fun f y => χ y * f y
  have hcut : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f O → ContDiff ℝ ∞ (cut f) := fun {f} hf =>
    contDiff_iff_contDiffAt.2 fun y => by
      by_cases hy : |y| ≤ 2 + 2 * κ
      · exact hχ.contDiffAt.mul (hf.contDiffAt (hO.mem_nhds (hmem y (by linarith))))
      · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_id.abs).mem_nhds (not_le.1 hy)]
          with z hz
        simp [cut, hχ0 z (le_of_lt hz)]
  have hcut1 : ∀ {f : ℝ → ℝ} {y : ℝ}, |y| < 2 + κ → cut f y = f y ∧ deriv (cut f) y = deriv f y :=
    fun {f y} hy => ⟨by simp [cut, hχ1 y hy.le], EventuallyEq.deriv_eq (by
      filter_upwards [(isOpen_lt continuous_id.abs continuous_const).mem_nhds hy] with z hz
      simp [cut, hχ1 z (le_of_lt hz)])⟩
  have hcutb : ∀ {f : ℝ → ℝ} {B : ℝ}, 0 ≤ B → (∀ y ∈ O, |f y| ≤ B) → ∀ y, |cut f y| ≤ B :=
    fun {f B} hB hf y => by
      by_cases hy : |y| ≤ 2 + 2 * κ
      · rw [abs_mul, abs_of_nonneg (hχ01 y).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hχ01 y).2).trans (hf y (hmem y (by linarith)))
      · simp [cut, hχ0 y (not_le.1 hy).le, hB]
  have onO : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f P → ContDiffOn ℝ ∞ f O := fun hf =>
    hf.mono fun y hy => hy.1
  have hk₂ : ∀ s, ContDiffOn ℝ ∞ (k₂ s) O := fun s =>
    (onO (hd s 1)).div (onO (hp' s 1)) fun y hy => (hy.2 s).2.1.ne'
  have hg : ∀ s, ContDiffOn ℝ ∞ (g s) O := fun s =>
    (onO (hd s 2)).sub ((onO (hp' s 2)).mul (hk₂ s))
  choose H hHs hHd _ hHe using fun s => exists_extension_deriv_pos (v := fun y => p s y 1)
    (a := -(2 + 2 * κ)) (b := 2 + 2 * κ) hP (by linarith)
    (fun y hy => (hmem y (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)).1) (hp s 1)
    (fun y hy => ((hmem y (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)).2 s).2.1)
  set aα : Bool → ℝ → ℝ := fun s => cut fun y => p s y 0 - bandSideSign s
  set aY : Bool → ℝ → ℝ := fun s y => H s y - y
  set aζ : Bool → ℝ → ℝ := fun s => cut fun y => p s y 2
  set aG : Bool → ℝ → ℝ := fun s => cut fun y => g s y - 1
  set aK₁ : Bool → ℝ → ℝ := fun s =>
    cut fun y => (d s y 0 - deriv (fun y => p s y 0) y * k₂ s y) / g s y
  set aK₂ : Bool → ℝ → ℝ := fun s => cut fun y => k₂ s y / g s y
  have sα : ∀ s, ContDiff ℝ ∞ (aα s) := fun s => hcut ((onO (hp s 0)).sub contDiffOn_const)
  have sY : ∀ s, ContDiff ℝ ∞ (aY s) := fun s => (hHs s).sub contDiff_id
  have sζ : ∀ s, ContDiff ℝ ∞ (aζ s) := fun s => hcut (onO (hp s 2))
  have sG : ∀ s, ContDiff ℝ ∞ (aG s) := fun s => hcut ((hg s).sub contDiffOn_const)
  have sK₁ : ∀ s, ContDiff ℝ ∞ (aK₁ s) := fun s => hcut (((onO (hd s 0)).sub
    ((onO (hp' s 0)).mul (hk₂ s))).div (hg s) fun y hy => (hy.2 s).2.2.ne')
  have sK₂ : ∀ s, ContDiff ℝ ∞ (aK₂ s) := fun s =>
    hcut ((hk₂ s).div (hg s) fun y hy => (hy.2 s).2.2.ne')
  have hsupp : ∀ {f : ℝ → ℝ}, ∀ y ∉ Icc (-(2 + 3 * κ)) (2 + 3 * κ),
      cut f y = 0 ∧ deriv (cut f) y = 0 := fun {f} y hy => by
    have h : 2 + 2 * κ < |y| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with h | h
      · linarith [neg_le_abs y]
      · linarith [le_abs_self y]
    have he : cut f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_id.abs).mem_nhds h] with z hz
      simp [cut, hχ0 z (le_of_lt hz)]
    exact ⟨he.eq_of_nhds, by rw [he.deriv_eq]; simp⟩
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ s y, |aK₁ s y| ≤ B ∧ |deriv (aK₂ s) y| ≤ B := by
    have h1 : ∀ s, ∃ C, ∀ y, ‖aK₁ s y‖ ≤ C := fun s =>
      (sK₁ s).continuous.bounded_above_of_compact_support
        (HasCompactSupport.intro isCompact_Icc fun y hy => by
          exact (hsupp
            (f := fun y => (d s y 0 - deriv (fun y => p s y 0) y * k₂ s y) / g s y) y hy).1)
    have h2 : ∀ s, ∃ C, ∀ y, ‖deriv (aK₂ s) y‖ ≤ C := fun s =>
      ((sK₂ s).continuous_deriv (by simp)).bounded_above_of_compact_support
        (HasCompactSupport.intro isCompact_Icc fun y hy => by
          exact (hsupp (f := fun y => k₂ s y / g s y) y hy).2)
    choose C hC using h1
    choose C' hC' using h2
    refine ⟨|C false| + |C true| + (|C' false| + |C' true|), by positivity, fun s y => ?_⟩
    have e1 := hC s y
    have e2 := hC' s y
    rw [Real.norm_eq_abs] at e1 e2
    constructor <;> cases s <;> linarith [le_abs_self (C false), le_abs_self (C true),
      le_abs_self (C' false), le_abs_self (C' true), abs_nonneg (C false), abs_nonneg (C true),
      abs_nonneg (C' false), abs_nonneg (C' true)]
  set η : ℝ := 1 / (8 * (M + 1) * (B + 1))
  have hη : 0 < η := by positivity
  have hηB : 2 * (M + 1) * B * (2 * η) < 1 := by
    have e : η * (8 * (M + 1) * (B + 1)) = 1 := by
      simp only [η]
      field_simp
    nlinarith [mul_pos hη (show (0 : ℝ) < M + 1 by linarith)]
  set ψ : ℝ → ℝ := fun z => η * Real.arctan (z / η)
  have sψ : ContDiff ℝ ∞ ψ :=
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const _))
  have hψb : ∀ z, |ψ z| ≤ 2 * η := fun z => by
    simp only [ψ]
    rw [abs_mul, abs_of_pos hη, mul_comm 2 η]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hη.le
    · linarith [Real.neg_pi_div_two_lt_arctan (z / η), Real.pi_le_four]
    · linarith [Real.arctan_lt_pi_div_two (z / η), Real.pi_le_four]
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψd : deriv ψ 0 = 1 := by
    have h : HasDerivAt ψ (η * (1 / (1 + (0 / η) ^ 2) * (1 / η))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).div_const η).arctan).const_mul η
    rw [h.deriv]
    field_simp
    ring
  -- the displacements
  set c1 : ℝ → ℝ := fun _ => 1
  have sc : ContDiff ℝ ∞ c1 := contDiff_const
  set f₁ := sideField aG id
  set f₂ := sideField aK₂ ψ
  set f₃ := sideField aK₁ ψ
  set f₄ := sideField aζ c1
  set f₅ := sideField aα c1
  set f₆ := sideField aY c1
  have cf₁ : ContDiff ℝ ∞ f₁ := contDiff_sideField sG contDiff_id
  have cf₂ : ContDiff ℝ ∞ f₂ := contDiff_sideField sK₂ sψ
  have cf₃ : ContDiff ℝ ∞ f₃ := contDiff_sideField sK₁ sψ
  have cf₄ : ContDiff ℝ ∞ f₄ := contDiff_sideField sζ sc
  have cf₅ : ContDiff ℝ ∞ f₅ := contDiff_sideField sα sc
  have cf₆ : ContDiff ℝ ∞ f₆ := contDiff_sideField sY sc
  have l₁ := slope_two sG fun s y => by
    simp only [aG, cut]
    by_cases hy : |y| ≤ 2 + 2 * κ
    · exact neg_one_lt_share (hχ01 y).1 (hχ01 y).2
        (by linarith [((hmem y (by linarith)).2 s).2.2])
    · simp [hχ0 y (not_le.1 hy).le]
  have l₂ := slope_one sK₂ sψ fun s y z => by
    have h : |deriv (aK₂ s) y * ψ z| ≤ B * (2 * η) := by
      rw [abs_mul]
      exact mul_le_mul (hB s y).2 (hψb z) (abs_nonneg _) hB0
    have h' : B * (2 * η) < 1 := by nlinarith [mul_nonneg hB0 hη.le]
    linarith [(abs_le.1 h).1]
  have l₃ := slope_zero sK₁ sψ hM (fun s y => (hB s y).1) hψb
    (by nlinarith [mul_nonneg hB0 hη.le])
  have l₄ := slope_two_const sζ
  have l₅ := slope_zero sα sc hM
    (fun s y => hcutb hδ.le (fun z hz => (hz.2 s).1.le) y) (fun _ => by simp [c1] : ∀ z, |c1 z| ≤ 1)
    (by linarith)
  have l₆ := slope_one sY sc fun s y _ => by
    simp only [aY, c1, mul_one]
    rw [(((hHs s).differentiable (by simp) y).hasDerivAt.fun_sub (hasDerivAt_id' y)).deriv]
    linarith [hHd s y]
  set F₁ := coordShear 2 f₁
  set F₂ := coordShear 1 f₂ ∘ F₁
  set F₃ := coordShear 0 f₃ ∘ F₂
  set F₄ := coordShear 2 f₄ ∘ F₃
  set F₅ := coordShear 0 f₅ ∘ F₄
  set G := coordShear 1 f₆ ∘ F₅
  have cF₁ : ContDiff ℝ ∞ F₁ := contDiff_coordShear cf₁
  have cF₂ : ContDiff ℝ ∞ F₂ := (contDiff_coordShear cf₂).comp cF₁
  have cF₃ : ContDiff ℝ ∞ F₃ := (contDiff_coordShear cf₃).comp cF₂
  have cF₄ : ContDiff ℝ ∞ F₄ := (contDiff_coordShear cf₄).comp cF₃
  have cF₅ : ContDiff ℝ ∞ F₅ := (contDiff_coordShear cf₅).comp cF₄
  have cG : ContDiff ℝ ∞ G := (contDiff_coordShear cf₆).comp cF₅
  have hdet : ∀ {k : Fin 3} {f : E3 → ℝ} {F : E3 → E3}, ContDiff ℝ ∞ f →
      (∀ q, -1 < fderiv ℝ f q (EuclideanSpace.single k 1)) → ContDiff ℝ ∞ F →
      (∀ q, 0 < (coordMatrix (fderiv ℝ F q)).det) →
      ∀ q, 0 < (coordMatrix (fderiv ℝ (coordShear k f ∘ F) q)).det := fun hf hl hF h q => by
    rw [fderiv_comp q ((contDiff_coordShear hf).differentiable (by simp) _)
      (hF.differentiable (by simp) _), det_coordMatrix_comp]
    exact mul_pos (det_coordMatrix_coordShear_pos hf hl _) (h q)
  refine ⟨G, κ / 2, half_pos hκ, cG,
    (injective_coordShear cf₆ l₆).comp <| (injective_coordShear cf₅ l₅).comp <|
      (injective_coordShear cf₄ l₄).comp <| (injective_coordShear cf₃ l₃).comp <|
      (injective_coordShear cf₂ l₂).comp (injective_coordShear cf₁ l₁),
    hdet cf₆ l₆ cF₅ <| hdet cf₅ l₅ cF₄ <| hdet cf₄ l₄ cF₃ <| hdet cf₃ l₃ cF₂ <|
      hdet cf₂ l₂ cF₁ (det_coordMatrix_coordShear_pos cf₁ l₁), fun q h1 h2 => ?_,
    fun s y hy => ?_⟩
  · have hy : q 1 ∈ Icc (-2 : ℝ) 2 := abs_le.1 h1
    have zH : ∀ s, aY s (q 1) = 0 := fun s => by
      simp only [aY]
      rw [hHe s ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      simp [hpI s _ hy]
    have e₁ : F₁ q = q := coordShear_of_eq_zero (by simp [f₁, sideField, h2])
    have e₂ : F₂ q = q := by
      simp only [F₂, comp_apply, e₁]
      exact coordShear_of_eq_zero (by simp [f₂, sideField, h2, hψ0])
    have e₃ : F₃ q = q := by
      simp only [F₃, comp_apply, e₂]
      exact coordShear_of_eq_zero (by simp [f₃, sideField, h2, hψ0])
    have e₄ : F₄ q = q := by
      simp only [F₄, comp_apply, e₃]
      exact coordShear_of_eq_zero (by simp [f₄, sideField, aζ, cut, hpI _ _ hy])
    have e₅ : F₅ q = q := by
      simp only [F₅, comp_apply, e₄]
      exact coordShear_of_eq_zero (by simp [f₅, sideField, aα, cut, hpI _ _ hy])
    have e₆ : G q = q := by
      simp only [G, comp_apply, e₅]
      exact coordShear_of_eq_zero (by simp [f₆, sideField, zH])
    refine ⟨e₆, 1 + fderiv ℝ f₁ q (EuclideanSpace.single 2 1),
      by linarith [l₁ q], ?_⟩
    -- only the first displacement stretches the vertical
    have hk : ∀ s, k₂ s (q 1) = 0 ∧ d s (q 1) 0 = 0 := fun s => by
      obtain ⟨c, -, e⟩ := hdI s _ hy
      simp [k₂, e]
    have z₂ : fderiv ℝ f₂ q (EuclideanSpace.single 2 1) = 0 := by
      simp [f₂, fderiv_sideField sK₂ sψ, aK₂, cut, hk]
    have z₃ : fderiv ℝ f₃ q (EuclideanSpace.single 2 1) = 0 := by
      simp [f₃, fderiv_sideField sK₁ sψ, aK₁, cut, hk]
    have z₄ : fderiv ℝ f₄ q (EuclideanSpace.single 2 1) = 0 := by
      simp [f₄, fderiv_sideField sζ sc, c1]
    have z₅ : fderiv ℝ f₅ q (EuclideanSpace.single 2 1) = 0 := by
      simp [f₅, fderiv_sideField sα sc, c1]
    have z₆ : fderiv ℝ f₆ q (EuclideanSpace.single 2 1) = 0 := by
      simp [f₆, fderiv_sideField sY sc, c1]
    set r := 1 + fderiv ℝ f₁ q (EuclideanSpace.single 2 1)
    have step : ∀ {k : Fin 3} {f : E3 → ℝ} {F : E3 → E3}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ F →
        F q = q → fderiv ℝ f q (EuclideanSpace.single 2 1) = 0 →
        fderiv ℝ F q (EuclideanSpace.single 2 1) = r • EuclideanSpace.single 2 1 →
        fderiv ℝ (coordShear k f ∘ F) q (EuclideanSpace.single 2 1) =
          r • EuclideanSpace.single 2 1 := fun hf hF hq h0 hw => by
      rw [fderiv_coordShear_comp_apply hf hF hq hw, map_smul, h0, smul_zero, zero_smul, add_zero]
    refine step cf₆ cF₅ e₅ z₆ (step cf₅ cF₄ e₄ z₅ (step cf₄ cF₃ e₃ z₄ (step cf₃ cF₂ e₂ z₃
      (step cf₂ cF₁ e₁ z₂ ?_))))
    rw [show F₁ = coordShear 2 f₁ from rfl, fderiv_coordShear_apply cf₁]
    simp [r, add_smul]
  · have hy' : |y| < 2 + κ := by linarith
    obtain ⟨hyP, hyO⟩ := hmem y (by linarith)
    obtain ⟨hα, hp1, hgp⟩ := hyO s
    have hyI : y ∈ Icc (-(2 + 2 * κ)) (2 + 2 * κ) :=
      ⟨by linarith [(abs_le.1 hy).1], by linarith [(abs_le.1 hy).2]⟩
    have hH : H s y = p s y 1 ∧ deriv (H s) y = deriv (fun y => p s y 1) y :=
      ⟨hHe s hyI, ((hHe s).eventuallyEq_of_mem (Icc_mem_nhds (by linarith [(abs_lt.1 hy').1])
        (by linarith [(abs_lt.1 hy').2]))).deriv_eq⟩
    set q : E3 := !₂[bandSideSign s, y, 0]
    set z : E3 := EuclideanSpace.single 2 1
    have hq : |q 0 - bandSideSign s| < 1 / 2 := by simp [q]
    set r : E3 := !₂[bandSideSign s, y, p s y 2]
    set r' : E3 := !₂[p s y 0, y, p s y 2]
    have hr : |r 0 - bandSideSign s| < 1 / 2 := by simp [r]
    have hr' : |r' 0 - bandSideSign s| < 1 / 2 := by
      simp only [r', Matrix.cons_val_zero]
      linarith
    -- the point
    have e₁ : F₁ q = q := coordShear_of_eq_zero (by simp [f₁, sideField_near hq.le, q])
    have e₂ : F₂ q = q := by
      simp only [F₂, comp_apply, e₁]
      exact coordShear_of_eq_zero (by simp [f₂, sideField_near hq.le, q, hψ0])
    have e₃ : F₃ q = q := by
      simp only [F₃, comp_apply, e₂]
      exact coordShear_of_eq_zero (by simp [f₃, sideField_near hq.le, q, hψ0])
    have e₄ : F₄ q = r := by
      simp only [F₄, comp_apply, e₃]
      ext l
      fin_cases l <;>
        simp [coordShear, f₄, sideField_near hq.le, q, r, c1, aζ, (hcut1 hy').1]
    have e₅ : F₅ q = r' := by
      simp only [F₅, comp_apply, e₄]
      ext l
      fin_cases l <;>
        simp [coordShear, f₅, sideField_near hr.le, r, r', c1, aα, (hcut1 hy').1]
    have e₆ : G q = p s y := by
      simp only [G, comp_apply, e₅]
      ext l
      fin_cases l <;>
        simp [coordShear, f₆, sideField_near hr'.le, r', c1, aY, hH.1]
    -- the vertical vector
    have hY : deriv (aY s) y = deriv (fun y => p s y 1) y - 1 := by
      rw [← hH.2]
      exact (((hHs s).differentiable (by simp) y).hasDerivAt.fun_sub (hasDerivAt_id' y)).deriv
    have v₁ : fderiv ℝ F₁ q z = (!₂[0, 0, g s y] : E3) := by
      rw [show F₁ = coordShear 2 f₁ from rfl, fderiv_coordShear_apply cf₁,
        fderiv_sideField_near sG contDiff_id hq]
      ext l
      fin_cases l <;> simp [q, z, aG, (hcut1 hy').1]
    have v₂ : fderiv ℝ F₂ q z = (!₂[0, k₂ s y, g s y] : E3) := by
      rw [fderiv_coordShear_comp_apply cf₂ cF₁ e₁ v₁, fderiv_sideField_near sK₂ sψ hq]
      ext l
      fin_cases l <;>
        simp [q, hψ0, hψd, aK₂, (hcut1 hy').1, div_mul_cancel₀ _ hgp.ne']
    have v₃ : fderiv ℝ F₃ q z =
        (!₂[d s y 0 - deriv (fun y => p s y 0) y * k₂ s y, k₂ s y, g s y] : E3) := by
      rw [fderiv_coordShear_comp_apply cf₃ cF₂ e₂ v₂, fderiv_sideField_near sK₁ sψ hq]
      ext l
      fin_cases l <;>
        simp [q, hψ0, hψd, aK₁, (hcut1 hy').1, div_mul_cancel₀ _ hgp.ne']
    have v₄ : fderiv ℝ F₄ q z =
        (!₂[d s y 0 - deriv (fun y => p s y 0) y * k₂ s y, k₂ s y, d s y 2] : E3) := by
      rw [fderiv_coordShear_comp_apply cf₄ cF₃ e₃ v₃, fderiv_sideField_near sζ sc hq]
      ext l
      fin_cases l <;> simp [q, c1, aζ, (hcut1 hy').2, g]
    have v₅ : fderiv ℝ F₅ q z = (!₂[d s y 0, k₂ s y, d s y 2] : E3) := by
      rw [fderiv_coordShear_comp_apply cf₅ cF₄ e₄ v₄, fderiv_sideField_near sα sc hr]
      ext l
      fin_cases l <;> simp [r, c1, aα, (hcut1 hy').2, deriv_sub_const]
    have v₆ : fderiv ℝ G q z = d s y := by
      rw [fderiv_coordShear_comp_apply cf₆ cF₅ e₅ v₅, fderiv_sideField_near sY sc hr']
      ext l
      fin_cases l <;> simp [r', c1, hY, k₂]
      field_simp
      ring
    obtain ⟨x, hx⟩ := hPm s y hyP
    have hxp : p s y = x := by simp only [p, ← hx, Function.leftInverse_invFun hφ.injective x]
    refine ⟨by rw [e₆, hxp, hx], ?_⟩
    rw [e₆, v₆, hxp]
    simp only [d, ← hx]
    exact hφ.fderiv_fderiv_invFun x _

end Canon

end
