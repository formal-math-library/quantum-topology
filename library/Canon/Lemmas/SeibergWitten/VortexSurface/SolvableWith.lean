/-
Curves whose linearised equation can be solved with given products.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.DualCover

/-!
# Solvable equations along curves, with given products

The linearised equation of a holomorphic curve may have a kernel of finite dimension. We say that it
can be solved with given products with some normal fields. For normal fields near the kernel this is
an equation in which the kernel is bordered by these products.

## Main definition

* `SeibergWitten.VortexSurface.IsSolvableWith`: the equation can be solved with given products.

## Main result

* `SeibergWitten.VortexSurface.IsSolvable.isSolvableWith`: this is so if it can be solved, and there
  are normal fields that are nearly dual to the given ones and nearly in the kernel.
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y]
  [BorelSpace Y]

/-- Conormal spinors `w` with support in `Ω` and numbers `c i` are values of the linearised equation
of the curve and of the products with the fields `q i`, up to an error with the factor `δ`, on
normal fields with support in `Ω'` that are bounded by `K` times the given values. -/
def IsSolvableWith (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × Y → ℝ × Y) {m : ℕ} (q : Fin m → ℝ → Y → ℍ[ℝ]) (Ω Ω' : Set (ℝ × Y)) (K δ : ℝ) :
    Prop :=
  ∀ (w : ℝ → Y → ℍ[ℝ]) (c : Fin m → ℝ), IsTestField univ w →
    IsTestField Ω (spread σ d foot w) → IsConormal he u v σ w →
      ∃ η w' : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧ IsTestField Ω' (spread σ d foot η) ∧
        (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧ IsTestField univ w' ∧
        (∀ t y, σ t y = 0 →
          w' t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) ∧
        curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤
          K ^ 2 * (curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) + ∑ i, c i ^ 2) ∧
        curveIntegral e σ foot (fun t y => ‖w' t y - w t y‖ ^ 2) +
          ∑ i, (curveIntegral e σ foot (fun t y => ⟪q i t y, η t y⟫) - c i) ^ 2 ≤
            δ ^ 2 * (curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) + ∑ i, c i ^ 2)

/-- An equation that can be solved with given products can be solved. -/
theorem IsSolvableWith.isSolvable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × Y → ℝ × Y} {m : ℕ} {q : Fin m → ℝ → Y → ℍ[ℝ]} {Ω Ω' : Set (ℝ × Y)} {K δ : ℝ}
    (h : IsSolvableWith he u v σ P B d foot q Ω Ω' K δ) :
    IsSolvable he u v σ P B d foot Ω Ω' K δ := fun w hw hws hwc => by
  obtain ⟨η, w', h1, h2, h3, h4, h5, h6, h7⟩ := h w 0 hw hws hwc
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Finset.sum_const_zero, add_zero] at h6 h7
  exact ⟨η, w', h1, h2, h3, h4, h5, h6,
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans h7⟩

variable [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

section

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  {Z : Set (ℝ × Y)} (hZ : IsClosed Z) (hZΩ : Z ⊆ Ω)

include hn hn1 hv hvl hv1 hσ hd hc hZ hZΩ

/-- **The product of two spinors on the curve** is bounded by their lengths. -/
theorem IsCompactPath.abs_curveIntegral_inner_le {x w : ℝ → Y → ℍ[ℝ]} (hx : IsCompactPath x)
    (hw : IsCompactPath w) (hxZ : ∀ t y, σ t y = 0 → x t y ≠ 0 → (t, y) ∈ Z)
    (hwZ : ∀ t y, σ t y = 0 → w t y ≠ 0 → (t, y) ∈ Z) :
    |curveIntegral e σ foot fun t y => ⟪x t y, w t y⟫| ≤
      √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) *
        √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
  have hA := hx.curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hZ hZΩ hxZ
  have hB := hw.curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hZ hZΩ hwZ
  have hf {a b : ℝ → Y → ℍ[ℝ]} (ha : IsCompactPath a) (hb : IsCompactPath b)
      (haZ : ∀ t y, σ t y = 0 → a t y ≠ 0 → (t, y) ∈ Z) :
      IsCurveFunction σ Ω fun t y => ⟪a t y, b t y⟫ :=
    isCurveFunction_inner hZ hZΩ ha.1 hb fun t y h0 h => .inl (not_imp_comm.1 (haZ t y h0) h)
  have key (c : ℝ) (hc' : |c| = 1) :
      c * (curveIntegral e σ foot fun t y => ⟪x t y, w t y⟫) ≤
        √(curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2) *
          √(curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2) := by
    have h1 : IsCompactPath fun t y => x t y + c • w t y :=
      ⟨hx.1.add (hw.1.const_smul c), hx.2.add (hw.2.mono fun p hp => right_ne_zero_of_smul hp)⟩
    have h2 (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : x t y + c • w t y ≠ 0) : (t, y) ∈ Z := by
      by_contra h
      exact hy (by rw [not_imp_comm.1 (hxZ t y h0) h, not_imp_comm.1 (hwZ t y h0) h, smul_zero,
        add_zero])
    have h3 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc (hf h1 h1 h2) (hf hx hx hxZ) 1 (-1)
      (h := fun t y => 2 * c * ⟪x t y, w t y⟫ + 1 * ⟪w t y, w t y⟫) fun t y _ => by
        have h4 : c ^ 2 = 1 := by rw [← sq_abs, hc', one_pow]
        rw [inner_add_add_self, inner_smul_left, inner_smul_right, inner_smul_right,
          inner_smul_left, real_inner_comm (x t y) (w t y)]
        simp only [conj_trivial]
        linear_combination -⟪w t y, w t y⟫ * h4
    have h4 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc (hf hx hw hxZ) (hf hw hw hwZ) (2 * c) 1
      (h := fun t y => 2 * c * ⟪x t y, w t y⟫ + 1 * ⟪w t y, w t y⟫) fun t y _ => rfl
    have h5 := sqrt_curveIntegral_le_add hn hn1 hv hvl hv1 hσ hd hc hZ hZΩ hx hw h1 hxZ hwZ
      fun t y _ => (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs, hc', one_mul])
    have h6 := (Real.sqrt_le_iff.1 h5).2
    simp only [real_inner_self_eq_norm_sq] at h3 h4
    rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB] at h6
    linarith
  exact abs_le'.2 ⟨by simpa using key 1 abs_one, by simpa using key (-1) (by simp)⟩

end

/-- The linearised equation of a curve can be solved **with given products** with the fields `q i`,
if there are normal fields `η i` that are nearly solutions and nearly dual to them. -/
theorem IsSolvable.isSolvableWith (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {Z Z' : Set (ℝ × Y)} (hZ : Z ⊆ Z') (hZ' : IsClosed Z' ∧ Z' ⊆ interior Ω) {m : ℕ}
    {q η w : Fin m → ℝ → Y → ℍ[ℝ]} (hq : ∀ i, IsTestField univ (q i) ∧
      ∀ t y, σ t y = 0 → q i t y ≠ 0 → (t, y) ∈ Z') {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (h : IsSolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z') K δ)
    (hη : ∀ i, IsTestField univ (η i) ∧
      (∀ t y, imQ (v t y) * η i t y = η i t y * imQ (direction he u y)) ∧
      ∀ t y, σ t y = 0 → η i t y ≠ 0 → (t, y) ∈ Z')
    (hw : ∀ i, IsTestField univ (w i) ∧ ∀ t y, σ t y = 0 →
      w i t y = curveOperator he u P B σ (normalField he u v σ d foot (η i)) t y) {N N' ε : ℝ}
    (hN : 0 ≤ N) (hN' : 0 ≤ N') (hε : 0 ≤ ε)
    (hηN : ∀ i, curveIntegral e σ foot (fun t y => ‖q i t y‖ ^ 2) ≤ N ^ 2 ∧
      curveIntegral e σ foot (fun t y => ‖η i t y‖ ^ 2) ≤ N' ^ 2 ∧
      curveIntegral e σ foot (fun t y => ‖w i t y‖ ^ 2) ≤ ε ^ 2)
    (hqη : ∀ i j, |curveIntegral e σ foot (fun t y => ⟪q i t y, η j t y⟫) -
      if i = j then 1 else 0| ≤ ε) {K' δ' : ℝ} (hK' : K + m * N' * (1 + N * K) ≤ K')
    (hδ' : δ + (m + 1) * m * (1 + N * K) * ε ≤ δ') :
    IsSolvableWith he u v σ P B d foot q (curveRegion σ d foot Z) (curveRegion σ d foot Z') K'
      δ' := by
  intro x c hx hxs hxc
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hv := hS.contMDiff
  have hvl := hS.exists_norm_pathDerivs_le
  have hv1 := hS.dotProduct_self
  have hσ := hS.isNormalSection
  have hd := hS.isRetraction
  have hc := hS.exists_norm_le
  have hΩ : Z' ⊆ Ω := hZ'.2.trans interior_subset
  obtain ⟨η₀, w₀, h1, h2, h3, h4, h5, h6, h7⟩ := h x hx hxs hxc
  have hxZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : x t y ≠ 0) : (t, y) ∈ Z' :=
    hZ (mem_of_isTestField_spread hd hxs h0 hy)
  have hη₀Z (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : η₀ t y ≠ 0) : (t, y) ∈ Z' :=
    mem_of_isTestField_spread hd h2 h0 hy
  have hX := hx.isCompactPath.curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hZ'.1 hΩ hxZ
  have hC : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨T, hT0, hT⟩ : ∃ T, 0 ≤ T ∧
      T ^ 2 = curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) + ∑ i, c i ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (add_nonneg hX hC)⟩
  have hcT (i : Fin m) : |c i| ≤ T := by
    refine abs_le_of_sq_le_sq ?_ hT0
    linarith [Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)]
  -- the coefficients
  have hK₀ : √(curveIntegral e σ foot fun t y => ‖η₀ t y‖ ^ 2) ≤ K * T := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h6.trans ?_⟩
    rw [mul_pow, hT]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg K)
  have hδ₀ : √(curveIntegral e σ foot fun t y => ‖w₀ t y - x t y‖ ^ 2) ≤ δ * T := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h7.trans ?_⟩
    rw [mul_pow, hT]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg δ)
  let a (i : Fin m) : ℝ := c i - curveIntegral e σ foot fun t y => ⟪q i t y, η₀ t y⟫
  have ha (i : Fin m) : |a i| ≤ (1 + N * K) * T := by
    have h8 := (hq i).1.isCompactPath.abs_curveIntegral_inner_le hn hn1 hv hvl hv1 hσ hd hc hZ'.1 hΩ
      h1.isCompactPath (hq i).2 hη₀Z
    calc |a i| ≤ |c i| + |curveIntegral e σ foot fun t y => ⟪q i t y, η₀ t y⟫| := abs_sub _ _
      _ ≤ T + N * (K * T) := add_le_add (hcT i) (h8.trans
        (mul_le_mul (Real.sqrt_le_iff.2 ⟨hN, (hηN i).1⟩) hK₀ (Real.sqrt_nonneg _) hN))
      _ = _ := by ring
  -- the solution is a sum
  let F (o : Option (Fin m)) : ℝ → Y → ℍ[ℝ] := o.elim η₀ fun i t y => a i • η i t y
  let G (o : Option (Fin m)) : ℝ → Y → ℍ[ℝ] := o.elim w₀ fun i t y => a i • w i t y
  have hηs (i : Fin m) : IsTestField (curveRegion σ d foot Z') (spread σ d foot (η i)) :=
    isTestField_spread_of_mem hn hn1 hv hv1 hσ hd hc hZ'.1 hΩ (hη i).1 (hη i).2.2
  have hsm (c : ℝ) (f : ℝ → Y → ℍ[ℝ]) : spread σ d foot (fun t y => c • f t y) =
      fun t y => c • spread σ d foot f t y := funext fun t => funext fun y => smul_comm _ _ _
  have hF : ∀ o, IsTestField univ (F o) ∧
      IsTestField (curveRegion σ d foot Z') (spread σ d foot (F o)) ∧
      (∀ t y, imQ (v t y) * F o t y = F o t y * imQ (direction he u y)) ∧ IsTestField univ (G o) ∧
      ∀ t y, σ t y = 0 →
        G o t y = curveOperator he u P B σ (normalField he u v σ d foot (F o)) t y
    | none => ⟨h1, h2, h3, h4, h5⟩
    | some i => by
      refine ⟨(hη i).1.smul (a i), hsm (a i) (η i) ▸ (hηs i).smul (a i), fun t y => ?_,
        (hw i).1.smul (a i), fun t y h0 => ?_⟩
      · show imQ (v t y) * a i • η i t y = a i • η i t y * imQ (direction he u y)
        rw [mul_smul_comm, (hη i).2.1, smul_mul_assoc]
      · show a i • w i t y = curveOperator he u P B σ (normalField he u v σ d foot
          fun t y => a i • η i t y) t y
        have h8 : normalField he u v σ d foot (fun t y => a i • η i t y) = fun t y =>
            a i • normalField he u v σ d foot (η i) t y :=
          funext fun t => funext fun y => normalField_smul (a i)
        rw [h8, curveOperator_smul (a i) ((isTestField_normalField hn hv (hηs i)).1.mdifferentiable
          (by simp) (t, y)), (hw i).2 t y h0]
  have hFZ (o : Option (Fin m)) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : F o t y ≠ 0) :
      (t, y) ∈ Z' := mem_of_isTestField_spread hd (hF o).2.1 h0 hy
  have hwZ {η w : ℝ → Y → ℍ[ℝ]} (hη : IsTestField (curveRegion σ d foot Z') (spread σ d foot η))
      (hw : ∀ t y, σ t y = 0 →
        w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) (t : ℝ) (y : Y)
      (h0 : σ t y = 0) (hy : w t y ≠ 0) : (t, y) ∈ Z' := by
    by_contra hZ
    refine hy ((hw t y h0).trans ((curveOperator_congr (η' := fun _ _ => 0) ?_).trans
      curveOperator_zero))
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h =>
      hZ (mem_of_tsupport_spread hd hη.2.2 h0 h)] with p hp
    rw [normalField, hp]
    simp [alphaPart]
  -- the bounds
  have hNK : 0 ≤ 1 + N * K := by positivity
  have hsum {f : Fin m → ℝ → Y → ℍ[ℝ]} (hf : ∀ i, IsCompactPath (f i))
      (hfZ : ∀ i t y, σ t y = 0 → f i t y ≠ 0 → (t, y) ∈ Z') {b : ℝ} (hb : 0 ≤ b)
      (hfb : ∀ i, curveIntegral e σ foot (fun t y => ‖f i t y‖ ^ 2) ≤ b ^ 2) :
      ∑ i, √(curveIntegral e σ foot fun t y => ‖a i • f i t y‖ ^ 2) ≤
        m * (1 + N * K) * b * T := by
    refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ (1 + N * K) * T * b)).trans_eq (by simp; ring)
    rw [curveIntegral_norm_smul_sq hn hn1 hv hvl hv1 hσ hd hc hZ'.1 hΩ (hf i) (hfZ i),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    exact mul_le_mul (ha i) (Real.sqrt_le_iff.2 ⟨hb, hfb i⟩) (Real.sqrt_nonneg _) (by positivity)
  have hq1 (i : Fin m) : |curveIntegral e σ foot (fun t y => ⟪q i t y, ∑ o, F o t y⟫) - c i| ≤
      m * (1 + N * K) * ε * T := by
    have h8 {f : ℝ → Y → ℍ[ℝ]} (hf : IsTestField univ f) :
        IsCurveFunction σ Ω fun t y => ⟪q i t y, f t y⟫ :=
      isCurveFunction_inner hZ'.1 hΩ (hq i).1.1.continuous hf.isCompactPath fun t y h0 h =>
        .inl (not_imp_comm.1 ((hq i).2 t y h0) h)
    have h9 (j : Fin m) : curveIntegral e σ foot (fun t y => ⟪q i t y, F (some j) t y⟫) =
        a j * curveIntegral e σ foot fun t y => ⟪q i t y, η j t y⟫ := by
      rw [curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc (h8 (hη j).1) (h8 (hη j).1) (a j) 0
        fun t y _ => by rw [zero_mul, add_zero, ← inner_smul_right]; rfl, zero_mul, add_zero]
    have h10 : c i = (curveIntegral e σ foot fun t y => ⟪q i t y, F none t y⟫) +
        ∑ j, a j * if i = j then 1 else 0 := by simp [a, F]
    rw [curveIntegral_sum hn hn1 hv hvl hv1 hσ hd hc (fun o => h8 (hF o).1)
      fun t y _ => inner_sum _ _ _, Fintype.sum_option, h10]
    simp only [h9]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
      (?_ : _ ≤ (1 + N * K) * T * ε)).trans_eq (by simp; ring))
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (ha j) (hqη i j) (abs_nonneg _) (by positivity)
  refine ⟨fun t y => ∑ o, F o t y, fun t y => ∑ o, G o t y, .sum fun o => (hF o).1, ?_,
    fun t y => ?_, .sum fun o => (hF o).2.2.2.1, fun t y h0 => ?_, ?_, ?_⟩
  · have h8 : spread σ d foot (fun t y => ∑ o, F o t y) =
        fun t y => ∑ o, spread σ d foot (F o) t y := by
      funext t y
      simp only [spread, Finset.smul_sum]
    rw [h8]
    exact .sum fun o => (hF o).2.1
  · simp only [Finset.mul_sum, Finset.sum_mul, (hF _).2.2.1]
  · refine (Finset.sum_congr rfl fun o _ => (hF o).2.2.2.2 t y h0).trans ?_
    rw [← curveOperator_sum fun o => (isTestField_normalField hn hv (hF o).2.1).1]
    exact congrArg (fun N => curveOperator he u P B σ N t y)
      (funext₂ fun _ _ => normalField_sum.symm)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK' 2)
      (add_nonneg hX hC))
    rw [← hT, ← mul_pow]
    refine (Real.sqrt_le_left (by positivity)).1 ((sqrt_curveIntegral_le_sum hn hn1 hv hvl hv1 hσ
      hd hc hZ'.1 hΩ (fun o => (hF o).1.isCompactPath)
      (IsTestField.sum fun o => (hF o).1).isCompactPath hFZ fun t y _ => norm_sum_le _ _).trans ?_)
    rw [Fintype.sum_option]
    refine (add_le_add hK₀ (hsum (fun i => (hη i).1.isCompactPath) (fun i => (hη i).2.2) hN'
      fun i => (hηN i).2.1)).trans_eq (by ring)
  · have h8 : √(curveIntegral e σ foot fun t y => ‖∑ o, G o t y - x t y‖ ^ 2) ≤
        δ * T + m * (1 + N * K) * ε * T := by
      refine (sqrt_curveIntegral_le_sum hn hn1 hv hvl hv1 hσ hd hc hZ'.1 hΩ
        (f := fun o : Option (Fin m) =>
          o.elim (fun t y => w₀ t y - x t y) fun i t y => a i • w i t y)
        (fun o => ?_) ((IsTestField.sum fun o => (hF o).2.2.2.1).isCompactPath.sub hx.isCompactPath)
        (fun o t y h0 hy => ?_) fun t y _ => ?_).trans ?_
      · cases o with
        | none => exact h4.isCompactPath.sub hx.isCompactPath
        | some i => exact ((hw i).1.smul (a i)).isCompactPath
      · cases o with
        | none =>
          by_contra hZ
          have h8 : w₀ t y = 0 := not_imp_comm.1 (hwZ h2 h5 t y h0) hZ
          exact hy (sub_eq_zero.2 (h8.trans (not_imp_comm.1 (hxZ t y h0) hZ).symm))
        | some i => exact hwZ (hηs i) (hw i).2 t y h0 (right_ne_zero_of_smul hy)
      · rw [Fintype.sum_option, Fintype.sum_option, add_sub_right_comm]
        exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      · rw [Fintype.sum_option]
        exact add_le_add hδ₀ (hsum (fun i => (hw i).1.isCompactPath)
          (fun i => hwZ (hηs i) (hw i).2) hε fun i => (hηN i).2.2)
    have h9 := (Real.sqrt_le_iff.1 h8).2
    have h10 : ∑ i, (curveIntegral e σ foot (fun t y => ⟪q i t y, ∑ o, F o t y⟫) - c i) ^ 2 ≤
        m * (m * (1 + N * K) * ε * T) ^ 2 :=
      (Finset.sum_le_sum fun i _ => sq_le_sq.2 ((hq1 i).trans (le_abs_self _))).trans_eq (by simp)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hδ' 2)
      (add_nonneg hX hC))
    rw [← hT, ← mul_pow]
    have h11 : 0 ≤ m * (1 + N * K) * ε * T := by positivity
    have h12 : 0 ≤ m * (m * (1 + N * K) * ε * T) *
        (2 * (δ * T) + (m + 1) * (m * (1 + N * K) * ε * T)) := by positivity
    linarith [add_le_add h9 h10]

end SeibergWitten.VortexSurface
