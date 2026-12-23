/-
Solutions of the linearised equation that no clock sees.
-/
import Canon.Lemmas.SeibergWitten.LargeField.InteriorMaximum
import Canon.Lemmas.SeibergWitten.MovingPath.SolutionMean
import Canon.Lemmas.SeibergWitten.VortexSurface.DualExtension

/-!
# Solutions that no clock sees

The adjoint of the linearised equation of a holomorphic curve can be solved on a part of the curve,
up to clocks. Then the part of a solution of the equation there is small, compared with the whole
solution, if no clock sees it.

## Main result

* `SeibergWitten.MovingPath.normalMean_le_of_isDualSolvable`
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v v' : ℝ → Y → Fin 3 → ℝ} {Ω Z G : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {O : Set Y}
  {V : ℝ × Y → ℍ[ℝ]} [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Solutions that no clock sees** are small where the adjoint equation can be solved. -/
theorem normalMean_le_of_isDualSolvable (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (hV : IsNormalSolutionOver he v' Z O V) (hG : IsSurfacePart v v' Ω σ Z O G)
    {Z₁ Z₂ : Set (ℝ × Y)} (h12 : Z₁ ⊆ Z₂) (hZ₂ : IsClosed Z₂ ∧ Z₂ ⊆ interior Ω) {m : ℕ}
    {q : Fin m → ℝ → Y → ℍ[ℝ]}
    (hq : ∀ i, IsTestField univ (q i) ∧ ∀ t y, σ t y = 0 → q i t y ≠ 0 → (t, y) ∈ Z₂) {K : ℝ}
    (hD : IsDualSolvable he u v σ P B d foot q (curveRegion σ d foot Z₂) (curveRegion σ d foot Z₁)
      (curveRegion σ d foot Z₂) K (1 / 4)) {C : Set (ℝ × Y)} (hC : IsCompact C) (hCG : C ⊆ G)
    (hqC : ∀ (i : Fin m) (x : ℝ → Y → ℍ[ℝ]), Continuous (fun p : ℝ × Y => x p.1 p.2) →
      (∀ p ∈ C, σ p.1 p.2 = 0 → x p.1 p.2 = derivMap e σ p (V p)) →
        curveIntegral e σ foot (fun t y => ⟪q i t y, x t y⟫) = 0)
    {β : ℝ → ℝ} {γ : ℝ} (hβ : ContDiff ℝ ∞ β) (hγ0 : 0 ≤ γ) (hβγ : ∀ t, |deriv β t| ≤ γ * β t)
    (hγ : 8 * γ * (|K| + 1) ≤ 1) (hβ1 : ∀ p ∈ C, β p.1 = 1) {ψ : ℝ → Y → ℝ} (hψ : IsTestField G ψ)
    (hψ1 : ∀ t y, ψ t y ∈ Icc 0 1)
    (hψZ : ∀ p ∈ tsupport fun p : ℝ × Y => ψ p.1 p.2, σ p.1 p.2 = 0 → p ∈ Z₁) :
    ∃ ψ' : ℝ → Y → ℝ, IsTestField G ψ' ∧ (∀ t y, ψ' t y ∈ Icc 0 1) ∧
      normalMean e σ foot V (fun t y => ψ t y * β t) ≤
        1 / 2 * normalMean e σ foot V (fun t y => ψ' t y * β t) := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hd := hS.isRetraction
  have hσ := hS.isNormalSection
  have h0c : IsClosed {p : ℝ × Y | σ p.1 p.2 = 0} :=
    isClosed_eq hσ.contMDiff.continuous continuous_const
  have hβt {χ : ℝ → Y → ℝ} (hχ : IsTestField G χ) : IsTestField G fun t y => χ t y * β t :=
    hχ.mul_of_contMDiff (hβ.contMDiff.comp contMDiff_fst)
  have hβs {χ : ℝ → Y → ℝ} : (tsupport fun p : ℝ × Y => χ p.1 p.2 * β p.1) ⊆
      tsupport fun p : ℝ × Y => χ p.1 p.2 := tsupport_mul_subset_left
  obtain ⟨g, _, hg, -, hgv, hgs, hgf, hgm⟩ := exists_testField hS hV hG (hβt hψ)
  obtain ⟨w, c, hw, hws, hwc, hwK, h1⟩ := hD.extend_of_mem hS h12 hZ₂ hq
    (Ω₀ := curveRegion σ d foot Ω) hσ (fun p hp h0 => by
      have h2 := hp (by rw [h0, norm_zero]; exact hd.pos)
      rwa [hd.eq_self p h0] at h2) g hg (hgs Z₁ fun p hp h0 => hψZ p (hβs hp) h0) hgv
  -- the part of the support of `w` near the surface
  set W := closure ({p : ℝ × Y | σ p.1 p.2 = 0} ∩ Function.support fun p : ℝ × Y => w p.1 p.2)
  have hWc : IsCompact W :=
    hw.2.1.isCompact.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right)
  have hW0 : W ⊆ {p : ℝ × Y | σ p.1 p.2 = 0} := closure_minimal inter_subset_left h0c
  have hWΩ : W ⊆ interior Ω :=
    (closure_minimal (fun p hp => mem_of_isTestField_spread hd hws hp.1 hp.2) hZ₂.1).trans hZ₂.2
  have hWG : IsClosed (W ∩ G) := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have h2 : p ∈ W := closure_minimal inter_subset_left isClosed_closure hp
    refine ⟨h2, by_contra fun h3 => ?_⟩
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff_nhds.1 hp _ (hG.eventually_notMem p (hWΩ h2) h3)
    exact hq1 (hW0 hq2.1) hq2.2
  -- the cut-off function
  obtain ⟨A', hA'c, hAA', hA'G⟩ := exists_compact_between
    (K := (tsupport fun p : ℝ × Y => ψ p.1 p.2) ∪ (W ∩ G) ∪ C)
    ((hψ.2.1.isCompact.union (hWc.of_isClosed_subset hWG inter_subset_left)).union hC) hG.isOpen
    (union_subset (union_subset hψ.2.2 inter_subset_right) hCG)
  obtain ⟨ψ', hψ's, h01, h1A, L, hL, hLG, hL0⟩ := exists_cutoff hG.isOpen hA'c hA'G
  have hψ't : (tsupport fun p : ℝ × Y => ψ' p.1 p.2) ⊆ L :=
    closure_minimal (fun p hp => by_contra fun h => hp (hL0 p h)) hL.isClosed
  have hψ' : IsTestField G ψ' :=
    ⟨hψ's, hL.of_isClosed_subset isClosed_closure hψ't, hψ't.trans hLG⟩
  obtain ⟨η, w', hη, hw', hηv, hηs, hηf, hηm⟩ := exists_testField hS hV hG (hβt hψ')
  refine ⟨ψ', hψ', h01, ?_⟩
  have h2 := h1 η w' hη (hηs Ω fun p hp h0 => interior_subset (hG.eventually p (hψ'.2.2
    (hβs hp)) h0).1) hηv hw' fun t y h0 => (hηf t y h0).2.1
  -- the linearised equation where `w` is not zero
  have h3 (t : ℝ) (y : Y) (h0 : σ t y = 0) (hwy : w t y ≠ 0) : ‖w' t y‖ ≤ γ * ‖η t y‖ := by
    have h4 : (t, y) ∈ W := subset_closure ⟨h0, hwy⟩
    obtain ⟨h5, -, h6⟩ := hηf t y h0
    refine h6.trans ?_
    by_cases h7 : (t, y) ∈ G
    · have h8 := hAA' (.inl (.inr ⟨h4, h7⟩))
      have h9 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), ψ' p.1 p.2 * β p.1 = β p.1 := by
        filter_upwards [mem_interior_iff_mem_nhds.1 h8] with p hp
        rw [h1A p hp, one_mul]
      have h10 : ∑ i, |pathDeriv e (fun t y => ψ' t y * β t) t y (unit i)| = |deriv β t| := by
        rw [VortexSurface.pathDeriv_congr (g := fun t _ => β t) h9]
        simp [Fin.sum_univ_four, VortexSurface.pathDeriv, frameDeriv_fun_const, VortexSurface.unit]
      rw [h10, h5, h9.self_of_nhds, norm_smul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((hβγ t).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hγ0
    · have h9 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), ψ' p.1 p.2 * β p.1 = 0 := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => h7 (hLG h)] with p hp
        rw [hL0 p hp, zero_mul]
      have h10 : ∑ i, |pathDeriv e (fun t y => ψ' t y * β t) t y (unit i)| = 0 := by
        rw [VortexSurface.pathDeriv_congr (g := fun _ _ => (0 : ℝ)) h9]
        simp [VortexSurface.pathDeriv, frameDeriv_fun_const]
      rw [h10, zero_mul]
      positivity
  have h4 (t : ℝ) (y : Y) (h0 : σ t y = 0) : ‖g t y‖ ^ 2 ≤ ⟪g t y, η t y⟫ := by
    rw [(hgf t y h0).1, (hηf t y h0).1]
    by_cases h5 : ψ t y = 0
    · simp [h5]
    · have h6 : ψ' t y = 1 :=
        h1A (t, y) (interior_subset (hAA' (.inl (.inl (subset_tsupport _ h5)))))
      rw [h6, one_mul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [mul_nonneg (mul_nonneg (hψ1 t y).1 (sub_nonneg.2 (hψ1 t y).2)) (sq_nonneg (β t))]
  -- everything is zero on the curve off a closed set
  obtain ⟨Z₃, hZ₃c, hZ₃Ω, hZ₃⟩ : ∃ Z₃ : Set (ℝ × Y), IsClosed Z₃ ∧ Z₃ ⊆ Ω ∧
      ∀ t y, σ t y = 0 → (t, y) ∉ Z₃ → g t y = 0 ∧ η t y = 0 ∧ w t y = 0 := by
    refine ⟨{p : ℝ × Y | σ p.1 p.2 = 0} ∩ (tsupport fun p : ℝ × Y => ψ' p.1 p.2) ∪ W,
      (h0c.inter (isClosed_tsupport _)).union isClosed_closure, union_subset (fun p hp =>
        interior_subset (hG.eventually p (hψ'.2.2 hp.2) hp.1).1) (hWΩ.trans interior_subset),
      fun t y h0 h5 => ?_⟩
    obtain ⟨h6, h7⟩ := not_or.1 h5
    have h8 : ψ' t y = 0 := not_not.1 fun h => h6 ⟨h0, subset_tsupport _ h⟩
    have h9 : ψ t y = 0 := not_not.1 fun h => by
      have := h1A (t, y) (interior_subset (hAA' (.inl (.inl (subset_tsupport _ h)))))
      exact zero_ne_one (h8.symm.trans this)
    exact ⟨by rw [(hgf t y h0).1, h9, zero_mul, zero_smul],
      by rw [(hηf t y h0).1, h8, zero_mul, zero_smul],
      not_not.1 fun h => h7 (subset_closure ⟨h0, h⟩)⟩
  have hI {x y : ℝ → Y → ℍ[ℝ]} (hx : Continuous fun p : ℝ × Y => x p.1 p.2)
      (hy : IsTestField univ y) (h : ∀ t z, σ t z = 0 → (t, z) ∉ Z₃ → x t z = 0 ∨ y t z = 0) :
      IsCurveFunction σ Ω fun t z => ⟪x t z, y t z⟫ :=
    isCurveFunction_inner hZ₃c hZ₃Ω hx hy.isCompactPath h
  have i1 := hI hg.1.continuous hg fun t y h0 h => .inl (hZ₃ t y h0 h).1
  have i2 := hI hη.1.continuous hη fun t y h0 h => .inl (hZ₃ t y h0 h).2.1
  have i3 := hI hw.1.continuous hw fun t y h0 h => .inl (hZ₃ t y h0 h).2.2
  simp only [real_inner_self_eq_norm_sq] at i1 i2 i3
  -- the products with the fields of the clocks
  have h5 (i : Fin m) : curveIntegral e σ foot (fun t y => ⟪q i t y, η t y⟫) = 0 :=
    hqC i η hη.1.continuous fun p hp h0 => by
      rw [(hηf _ _ h0).1, h1A p (interior_subset (hAA' (.inr hp))), hβ1 p hp, one_mul, one_smul]
  have i4 (s : Finset (Fin m)) : IsCurveFunction σ Ω fun t y => ⟪∑ i ∈ s, c i • q i t y, η t y⟫ :=
    hI (continuous_finsetSum _ fun i _ => (hq i).1.1.continuous.const_smul (c i)) hη
      fun t y h0 h => .inr (hZ₃ t y h0 h).2.1
  have hadd {f₁ f₂ f : ℝ → Y → ℝ} (k₁ : IsCurveFunction σ Ω f₁) (k₂ : IsCurveFunction σ Ω f₂) :=
    curveIntegral_add (h := f) hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self
      hσ hd hS.exists_norm_le k₁ k₂
  have h6 (s : Finset (Fin m)) :
      curveIntegral e σ foot (fun t y => ⟪∑ i ∈ s, c i • q i t y, η t y⟫) = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => exact hd.curveIntegral_eq_zero fun t y _ => by simp
    | insert i s hi ih =>
      rw [hadd (hI (hq i).1.1.continuous hη fun t y h0 h => .inr (hZ₃ t y h0 h).2.1) (i4 s) (c i) 1
        fun t y _ => ?_, h5, ih, mul_zero, mul_zero, add_zero]
      rw [Finset.sum_insert hi, inner_add_left, real_inner_smul_left, one_mul]
  obtain ⟨K₁, hK₁, hKK, hγK⟩ : ∃ K₁ : ℝ, 0 < K₁ ∧ K ^ 2 ≤ K₁ ^ 2 ∧ 8 * (γ * K₁) ≤ 1 :=
    ⟨|K| + 1, by positivity, sq_le_sq' (by linarith [neg_abs_le K]) (by linarith [le_abs_self K]),
      by linarith⟩
  have i5 : IsCurveFunction σ Ω fun t y => ‖g t y‖ ^ 2 - ⟪∑ i, c i • q i t y, η t y⟫ :=
    i1.of_eq_zero (i4 _) (i1.1.sub (i4 _).1) fun t y h h' => by rw [h, h', sub_zero]
  have i6 : IsCurveFunction σ Ω fun t y => (4 * K₁ ^ 2)⁻¹ * ‖w t y‖ ^ 2 + 1 / 64 * ‖η t y‖ ^ 2 :=
    i3.of_eq_zero i2 ((i3.1.const_mul _).add (i2.1.const_mul _)) fun t y h h' => by
      rw [h, h', mul_zero, mul_zero, add_zero]
  have i7 : IsCurveFunction σ Ω fun t y => ⟪g t y - ∑ i, c i • q i t y, η t y⟫ - ⟪w t y, w' t y⟫ :=
    isCurveFunction_inner_sub hZ₃c hZ₃Ω (hg.1.continuous.sub
      (continuous_finsetSum _ fun i _ => (hq i).1.1.continuous.const_smul (c i))) hη.isCompactPath
        hw.1.continuous hw'.isCompactPath fun t y h0 h =>
          ⟨.inr (hZ₃ t y h0 h).2.1, (hZ₃ t y h0 h).2.2⟩
  have i8 : IsCurveFunction σ Ω fun t y => ‖g t y‖ ^ 2 - ⟪∑ i, c i • q i t y, η t y⟫ -
      ((4 * K₁ ^ 2)⁻¹ * ‖w t y‖ ^ 2 + 1 / 64 * ‖η t y‖ ^ 2) :=
    i5.of_eq_zero i6 (i5.1.sub i6.1) fun t y h h' => by rw [h, h', sub_zero]
  have h7 := curveIntegral_le hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self
    hσ hd hS.exists_norm_le i8 i7 fun t y h0 => ?_
  · rw [hadd i5 i6 1 (-1) fun t y _ => by ring, hadd i1 (i4 _) 1 (-1) fun t y _ => by ring,
      hadd i3 i2 _ _ fun t y _ => rfl, h6] at h7
    have hpos {x : ℝ → Y → ℍ[ℝ]} (hx : IsTestField univ x)
        (h : ∀ t y, σ t y = 0 → (t, y) ∉ Z₃ → x t y = 0) :=
      hx.isCompactPath.curveIntegral_norm_sq_nonneg hn hn1 hS.contMDiff
        hS.exists_norm_pathDerivs_le hS.dotProduct_self hσ hd hS.exists_norm_le hZ₃c hZ₃Ω
          fun t y h0 => not_imp_comm.1 (h t y h0)
    have h8 : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h9 := hpos hg fun t y h0 h => (hZ₃ t y h0 h).1
    have h10 := hpos hη fun t y h0 h => (hZ₃ t y h0 h).2.1
    rw [hgm, hηm]
    generalize curveIntegral e σ foot (fun t y => ‖g t y‖ ^ 2) = a at *
    generalize curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) = b at *
    generalize curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) = b' at *
    generalize curveIntegral e σ foot (fun t y =>
      ⟪g t y - ∑ i, c i • q i t y, η t y⟫ - ⟪w t y, w' t y⟫) = J at *
    have h11 : (4 * K₁ ^ 2)⁻¹ * b' ≤ a / 4 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hKK h9]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt h10]
    by_contra! h12
    nlinarith
  · rw [inner_sub_left]
    have h8 : ⟪w t y, w' t y⟫ ≤ (4 * K₁ ^ 2)⁻¹ * ‖w t y‖ ^ 2 + 1 / 64 * ‖η t y‖ ^ 2 := by
      by_cases hwy : w t y = 0
      · rw [hwy, inner_zero_left]
        positivity
      refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (h3 t y h0 hwy)
        (norm_nonneg _)).trans ?_)
      have h9 : γ ≤ (8 * K₁)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        linarith
      have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h9 (norm_nonneg (η t y)))
        (norm_nonneg (w t y))
      have h11 : (4 * K₁ ^ 2)⁻¹ * ‖w t y‖ ^ 2 + 1 / 64 * ‖η t y‖ ^ 2 -
          ‖w t y‖ * ((8 * K₁)⁻¹ * ‖η t y‖) = ((2 * K₁)⁻¹ * ‖w t y‖ - 1 / 8 * ‖η t y‖) ^ 2 := by
        field_simp
        ring
      nlinarith [sq_nonneg ((2 * K₁)⁻¹ * ‖w t y‖ - 1 / 8 * ‖η t y‖)]
    linarith [h4 t y h0]

end SeibergWitten.MovingPath
