import Canon.Other.Proofs.Lemmas.Manifold.Torus.Cycle

/-!
# The fundamental cycle of the flat two-torus

The two straight triangles cutting the unit square along its diagonal, each with the sign of its
order of the coordinates, form a fundamental cycle of the flat two-torus.
-/

noncomputable section

open Module Set
open scoped Manifold

namespace Canon.FlatTorus

open FiniteGauge.TorusCover

/-- The corners `(0,0)`, `(1,0)`, `(1,1)` of the triangle below the diagonal of the unit square. -/
def lowerCorners : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![1, 1]]

/-- The corners `(0,0)`, `(0,1)`, `(1,1)` of the triangle above the diagonal of the unit square. -/
def upperCorners : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![0, 1], ![1, 1]]

/-- The two triangles of the square, on the torus, the lower one counted positively and the upper
one negatively. -/
def squareCycle : singularChains (Space 2) 2 :=
  (torusSimplex lowerCorners).toChain - (torusSimplex upperCorners).toChain

/-- The square cycle is a cycle. -/
theorem singularBoundary_squareCycle : singularBoundary (Space 2) 1 squareCycle = 0 := by
  have e : ∀ v : Fin 3 → Fin 2 → ℝ, singularBoundary (Space 2) 1 (torusSimplex v).toChain =
      (torusSimplex ![v 1, v 2]).toChain - (torusSimplex ![v 0, v 2]).toChain +
        (torusSimplex ![v 0, v 1]).toChain := fun v ↦ by
    rw [singularBoundary_toChain]
    have hf : ∀ j : Fin 3, (torusSimplex v).face j = torusSimplex (v ∘ j.succAbove) :=
      face_torusSimplex v
    have hv : v ∘ (0 : Fin 3).succAbove = ![v 1, v 2] ∧
        v ∘ (1 : Fin 3).succAbove = ![v 0, v 2] ∧ v ∘ (2 : Fin 3).succAbove = ![v 0, v 1] := by
      refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl
    have hs : ∀ f : Fin 3 → singularChains (Space 2) 1,
        ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • f i = f 0 - f 1 + f 2 := fun f ↦ by
      simp [Fin.sum_univ_three, sub_eq_add_neg]
    rw [hs, hf, hf, hf, hv.1, hv.2.1, hv.2.2]
  have h1 : torusSimplex ![![(1 : ℝ), 0], ![1, 1]] = torusSimplex ![![0, 0], ![0, 1]] :=
    torusSimplex_eq_of_sub_int ![1, 0] fun k i ↦ by fin_cases k <;> fin_cases i <;> simp
  have h2 : torusSimplex ![![(0 : ℝ), 1], ![1, 1]] = torusSimplex ![![0, 0], ![1, 0]] :=
    torusSimplex_eq_of_sub_int ![0, 1] fun k i ↦ by fin_cases k <;> fin_cases i <;> simp
  rw [squareCycle, map_sub, e, e]
  simp only [lowerCorners, upperCorners, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val]
  rw [h1, h2]
  abel

theorem exists_translate_squareCycle_boundary (b : Fin 2 → ℝ) :
    ∃ w, singularBoundary (Space 2) 2 w =
      pushChain (translate b) 2 squareCycle - squareCycle := by
  have hh : (translate b).Homotopic (ContinuousMap.id _) :=
    ⟨{ toFun := fun q i ↦ q.2 i + (((1 - (q.1 : ℝ)) * b i : ℝ) : UnitAddCircle)
       continuous_toFun := continuous_pi fun i ↦ ((continuous_apply i).comp continuous_snd).add
         ((AddCircle.continuous_mk' (1 : ℝ)).comp
           ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
           continuous_const))
       map_zero_left := fun x ↦ funext fun i ↦ by
         show x i + _ = x i + _
         simp
       map_one_left := fun x ↦ funext fun i ↦ by simp }⟩
  obtain ⟨w, hw⟩ := exists_boundary_eq_sub_of_homotopic hh singularBoundary_squareCycle
  exact ⟨w, by rw [hw, pushChain_id]⟩

/-- The square cycle is a fundamental cycle of the two-torus. -/
theorem isFundamentalCycle_squareCycle : IsFundamentalCycle (orientation 2) squareCycle := by
  refine ⟨?_, fun x _ ↦ ?_⟩
  · show singularBoundary (Space 2) 1 squareCycle ∈ _
    rw [singularBoundary_squareCycle]
    exact zero_mem _
  set q := lift x
  let p : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  let b : Fin 2 → ℝ := fun i ↦ q i - p i
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ WithLp.toLp 2 fun i ↦ lowerCorners k i + b i
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {y | ∀ i, |y i - q i| < 1}
  have hV : Convex ℝ V := convex_setOf_abs_sub_lt q 1
  have hqV : q ∈ V := fun i ↦ by simp
  have hv : ∀ k, v k ∈ V := fun k i ↦ by
    fin_cases i <;> fin_cases k <;> simp [v, b, p, lowerCorners] <;> ring_nf <;> norm_num
  let g : C(V, Space 2) := ⟨fun y ↦ quot y,
    isOpenQuotientMap_quot.continuous.comp continuous_subtype_val⟩
  have hg : MapsTo g ({⟨q, hqV⟩}ᶜ : Set V) ({x}ᶜ : Set (Space 2)) := by
    intro y hy h
    refine hy (Subtype.ext ?_)
    ext i
    obtain ⟨m, hm⟩ := quot_eq_iff.1 (h.trans (quot_lift x).symm) i
    have h1 := abs_lt.1 (y.2 i)
    have ha : -1 < m := by exact_mod_cast show ((-1 : ℤ) : ℝ) < m by push_cast; linarith
    have hb : m < 1 := by exact_mod_cast show (m : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith
    have : m = 0 := by omega
    simpa [this] using hm
  let t₀ : stdSimplex ℝ (Fin 3) := ⟨fun _ ↦ 1 / 3, fun _ ↦ by norm_num, by norm_num⟩
  have ht₀ : ∀ k, 0 < t₀ k := fun _ ↦ show (0 : ℝ) < 1 / 3 by norm_num
  have hp : straightSimplex v t₀ = q := by
    ext i
    simp only [straightSimplex_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, v, b, p]
    simp only [show ∀ k, t₀ k = (1 / 3 : ℝ) from fun _ ↦ rfl]
    fin_cases i <;> simp [lowerCorners, Fin.sum_univ_three] <;> ring
  have hedge : ∀ k i : Fin 2, simplexEdges v k i = if i ≤ k then 1 else 0 := fun k i ↦ by
    fin_cases k <;> fin_cases i <;> simp [simplexEdges, v, lowerCorners]
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet : ∀ c : ℝ, B.det (fun k ↦ c • simplexEdges v k) = c ^ 2 := fun c ↦ by
    rw [B.det_apply, Matrix.det_fin_two]
    simp [B, Basis.toMatrix_apply, hedge]
    ring
  have hind : LinearIndependent ℝ (simplexEdges v) :=
    linearIndependent_of_det_ne_zero B (by
      have := hdet 1
      simp only [one_smul] at this
      simp [this])
  have hw : ∀ k, q + (1 / 4 : ℝ) • (v k - q) ∈ V := fun k i ↦ by
    have := hv k i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, add_sub_cancel_left,
      abs_mul]
    norm_num
    linarith [abs_nonneg (v k i - q i)]
  have hhom := (isNullAway_homothety hV (p := ⟨q, hqV⟩) hv hind ht₀ hp (c := 1 / 4) (by norm_num)
    (by norm_num) hw).pushChain g hg
  rw [map_sub, pushChain_toChain, pushChain_toChain] at hhom
  set w := fun k ↦ q + (1 / 4 : ℝ) • (v k - q)
  refine ⟨g.comp (straightSimplexIn hV w hw), 1, ?_⟩
  obtain ⟨a, ha⟩ := exists_translate_squareCycle_boundary b
  have hrest : pushChain (translate b) 2 squareCycle -
      (torusSimplex fun k i ↦ lowerCorners k i + b i).toChain ∈
        chainsWithin ({x}ᶜ : Set (Space 2)) 2 := by
    rw [squareCycle, map_sub, pushChain_toChain, translate_torusSimplex, pushChain_toChain,
      translate_torusSimplex, sub_sub_cancel_left]
    refine neg_mem (toChain_mem_chainsOf ?_)
    rintro _ ⟨t, rfl⟩ h
    let s : Fin 2 → ℝ := fun i ↦ ∑ k, t k * upperCorners k i
    have hu : ∀ k i, 0 ≤ upperCorners k i ∧ upperCorners k i ≤ 1 := fun k i ↦ by
      fin_cases k <;> fin_cases i <;> simp [upperCorners]
    have hs01 : ∀ i, 0 ≤ s i ∧ s i ≤ 1 := fun i ↦
      ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (t.2.1 k) (hu k i).1,
        (Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (t.2.1 k) (hu k i).2).trans_eq
          (stdSimplex.sum_eq_one t)⟩
    have hs : ∀ i, s i = p i := fun i ↦ by
      have h' : quot (WithLp.toLp 2 fun i ↦ s i + b i) = quot q := by
        refine Eq.trans ?_ (h.trans (quot_lift x).symm)
        funext i
        show ((s i + b i : ℝ) : UnitAddCircle) =
          ((∑ k, t k * (upperCorners k i + b i) : ℝ) : UnitAddCircle)
        simp only [s, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, stdSimplex.sum_eq_one,
          one_mul]
      obtain ⟨n, hn⟩ := quot_eq_iff.1 h' i
      simp only [b] at hn
      have := hs01 i
      have hp01 : 0 < p i ∧ p i < 1 := by fin_cases i <;> simp [p] <;> norm_num
      have ha : -1 < n := by exact_mod_cast show ((-1 : ℤ) : ℝ) < n by push_cast; linarith
      have hb : n < 1 := by exact_mod_cast show (n : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith
      have : n = 0 := by omega
      rw [this] at hn
      push_cast at hn
      linarith
    have h0 := hs 0
    have h1 := hs 1
    simp [s, upperCorners, Fin.sum_univ_three, p] at h0 h1
    linarith [stdSimplex.zero_le t 1]
  have hlocal : IsLocalOrientationSimplex (orientation 2) x (g.comp (straightSimplexIn hV w hw))
      1 := by
    have hbox : ∀ k, w k ∈ box q := fun k i ↦ by
      have := hv k i
      simp only [w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        add_sub_cancel_left, abs_mul]
      norm_num
      linarith
    refine ⟨finrank_euclideanSpace_fin, w, ?_, ⟨t₀, ht₀, ?_⟩, fun t ↦ rfl, Or.inl ⟨rfl, ?_⟩⟩
    · have ht : (extChartAt (𝓡 2) x).target = box q := by
        ext y
        simp [extChartAt, chartAt, ChartedSpace.chartAt, chart_target, q]
      rw [ht]
      exact convexHull_min (range_subset_iff.2 hbox) (convex_setOf_abs_sub_lt q (1 / 2))
    · have e : extChartAt (𝓡 2) x x = q := by
        show chart (lift x) x = lift x
        nth_rw 2 [← quot_lift x]
        exact chart_quot fun i ↦ by simp
      rw [e]
      show straightSimplex (fun k ↦ q + (1 / 4 : ℝ) • (v k - q)) t₀ = q
      rw [straightSimplex_homothety, hp, sub_self, smul_zero, add_zero]
    · show IsPositiveFrame (stdBasis 2).orientation _
      rw [Basis.isPositiveFrame_orientation, stdBasis, Basis.det_reindex]
      show 0 < B.det _
      convert (show (0 : ℝ) < (1 / 4) ^ 2 by norm_num) using 1
      rw [← hdet]
      congr 1
      funext k
      simp [w, simplexEdges, smul_sub]
  obtain ⟨e, he⟩ := hhom
  refine ⟨e - a, hlocal, ?_⟩
  have hτ : g.comp (straightSimplexIn hV v hv) = torusSimplex fun k i ↦ lowerCorners k i + b i :=
    ContinuousMap.ext fun t ↦ funext fun i ↦ congrArg (fun r : ℝ ↦ (r : UnitAddCircle))
      (by simp [straightSimplex_apply, v]; rfl)
  rw [hτ] at he
  convert add_mem hrest he using 1
  simp only [map_sub, ha, one_smul]
  abel

end Canon.FlatTorus

end
