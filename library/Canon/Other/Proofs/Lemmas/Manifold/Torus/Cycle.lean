import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.StraightSimplex
import Canon.Other.Proofs.Manifold.FundamentalCycle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The fundamental cycle of the flat three-torus

The six straight tetrahedra cutting the unit cube along its diagonal, each with the sign of its
order of the coordinates, form a fundamental cycle of the flat three-torus.
-/

noncomputable section

open Module Set
open scoped Manifold

namespace Canon.FlatTorus

open FiniteGauge.TorusCover

/-- The vertices of the tetrahedron of the unit cube whose path along the edges takes the
coordinates in the order `π`. -/
def kuhnVertices (π : Equiv.Perm (Fin 3)) (k : Fin 4) (i : Fin 3) : ℝ :=
  if (π.symm i : ℕ) < (k : ℕ) then 1 else 0

/-- The signed sum of the six tetrahedra of the cube, on the torus. -/
def kuhnChain : singularChains (Space 3) 3 :=
  ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
    (torusSimplex (kuhnVertices π)).toChain

theorem torusSimplex_eq_of_sub_int {d n : ℕ} {v w : Fin (n + 1) → Fin d → ℝ} (m : Fin d → ℤ)
    (h : ∀ k i, v k i = w k i + m i) : torusSimplex v = torusSimplex w := by
  refine ContinuousMap.ext fun t ↦ funext fun i ↦ ?_
  show ((∑ k, t k * v k i : ℝ) : UnitAddCircle) = ((∑ k, t k * w k i : ℝ) : UnitAddCircle)
  simp only [h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
  simp

theorem singularBoundary_kuhnChain : singularBoundary (Space 3) 2 kuhnChain = 0 := by
  let F : Fin 4 → Equiv.Perm (Fin 3) → singularChains (Space 3) 2 := fun j π ↦
    ((Equiv.Perm.sign π : ℤˣ) : ℤ) • (torusSimplex (kuhnVertices π ∘ j.succAbove)).toChain
  have e : singularBoundary (Space 3) 2 kuhnChain =
      ∑ π, F 0 π - ∑ π, F 1 π + ∑ π, F 2 π - ∑ π, F 3 π := by
    rw [kuhnChain, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [map_zsmul, singularBoundary_toChain, Fin.sum_univ_four]
    simp only [face_torusSimplex, F, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, one_zsmul, neg_one_zsmul, neg_one_sq,
      show (-1 : ℤ) ^ 3 = -1 from rfl, ← sub_eq_add_neg]
    simp only [zsmul_add, zsmul_sub]
  -- the middle faces cancel in pairs, the outer ones after a translation
  have inner : ∀ (j : Fin 4) (a b : Fin 3), a ≠ b → (∀ π k, kuhnVertices (π * Equiv.swap a b)
      (j.succAbove k) = kuhnVertices π (j.succAbove k)) → ∑ π, F j π = 0 := by
    intro j a b hab h
    refine Finset.sum_involution (fun π _ ↦ π * Equiv.swap a b) (fun π _ ↦ ?_) (fun π _ _ hπ ↦
      hab (Equiv.swap_eq_one_iff.1 (mul_eq_left.1 hπ))) (fun π _ ↦ Finset.mem_univ _)
      fun π _ ↦ by rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    simp only [F, map_mul, Equiv.Perm.sign_swap hab, mul_neg, mul_one, Units.val_neg]
    rw [show kuhnVertices (π * Equiv.swap a b) ∘ j.succAbove = kuhnVertices π ∘ j.succAbove from
      funext (h π), neg_zsmul, add_neg_cancel]
  have h1 : ∑ π, F 1 π = 0 := by
    refine inner 1 0 1 (by decide) fun π k ↦ funext fun i ↦ ?_
    simp only [kuhnVertices, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
    exact if_congr ((show ∀ (a : Fin 3) (l : Fin 4), l ≠ 1 →
      (((Equiv.swap 0 1 a : Fin 3) : ℕ) < l ↔ (a : ℕ) < l) by decide) _ _ (Fin.succAbove_ne 1 k))
      rfl rfl
  have h2 : ∑ π, F 2 π = 0 := by
    refine inner 2 1 2 (by decide) fun π k ↦ funext fun i ↦ ?_
    simp only [kuhnVertices, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
    exact if_congr ((show ∀ (a : Fin 3) (l : Fin 4), l ≠ 2 →
      (((Equiv.swap 1 2 a : Fin 3) : ℕ) < l ↔ (a : ℕ) < l) by decide) _ _ (Fin.succAbove_ne 2 k))
      rfl rfl
  have h03 : ∑ π, F 3 π = ∑ π, F 0 π := by
    refine (Fintype.sum_equiv (Equiv.mulRight (finRotate 3)) _ _ fun π ↦ ?_).symm
    show F 0 π = F 3 (π * finRotate 3)
    simp only [F, map_mul, sign_finRotate]
    norm_num
    refine congrArg _ (congrArg SingularSimplex.toChain (torusSimplex_eq_of_sub_int
      (fun i ↦ if π.symm i = 0 then 1 else 0) fun k i ↦ ?_))
    have hs : π.symm i = finRotate 3 ((π * finRotate 3).symm i) := by simp [Equiv.Perm.mul_def]
    have hf : ∀ a k : Fin 3, (if (finRotate 3 a : ℕ) < (Fin.succAbove 0 k : Fin 4) then (1 : ℤ)
        else 0) = (if (a : ℕ) < (Fin.succAbove 3 k : Fin 4) then 1 else 0) +
          if finRotate 3 a = 0 then 1 else 0 := by decide
    simp only [kuhnVertices, Function.comp_apply]
    rw [hs]
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (hf _ k)
  rw [e, h1, h2, h03]
  abel

theorem kuhnVertices_one (k : Fin 4) (i : Fin 3) :
    kuhnVertices 1 k i = if (i : ℕ) < (k : ℕ) then 1 else 0 :=
  rfl

theorem convex_setOf_abs_sub_lt {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Convex ℝ {y : EuclideanSpace ℝ (Fin d) | ∀ i, |y i - a i| < r} :=
  fun y hy z hz s t hs ht hst i ↦ by
    have := convex_ball (a i) r (show y i ∈ Metric.ball (a i) r from hy i)
      (show z i ∈ Metric.ball (a i) r from hz i) hs ht hst
    simpa [Metric.mem_ball, Real.dist_eq] using this

/-- The `i`-th coordinate of a flat torus as a nowhere zero complex function. -/
def coordinate {d : ℕ} (i : Fin d) : C(Space d, {z : ℂ // z ≠ 0}) :=
  ⟨fun x ↦ ⟨AddCircle.toCircle (x i), Circle.coe_ne_zero _⟩,
    ((continuous_subtype_val.comp AddCircle.continuous_toCircle).comp
      (continuous_apply i)).subtype_mk _⟩

/-- The translation by `b`. -/
def translate {d : ℕ} (b : Fin d → ℝ) : C(Space d, Space d) where
  toFun x i := x i + (b i : UnitAddCircle)
  continuous_toFun := continuous_pi fun i ↦ (continuous_apply i).add continuous_const

theorem exists_translate_boundary (b : Fin 3 → ℝ) :
    ∃ w, singularBoundary (Space 3) 3 w = pushChain (translate b) 3 kuhnChain - kuhnChain := by
  have hc : kuhnChain ∈ reducedCycles (Space 3) 3 := singularBoundary_kuhnChain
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
  have h : reducedClass (reducedCyclesMap (translate b) 3 ⟨_, hc⟩) = reducedClass ⟨_, hc⟩ := by
    rw [← reducedMap_reducedClass, reducedMap_eq_of_homotopic hh, reducedMap_id]
  rw [← sub_eq_zero, ← map_sub, reducedClass_eq_zero] at h
  exact h

theorem translate_torusSimplex {d n : ℕ} (b : Fin d → ℝ) (v : Fin (n + 1) → Fin d → ℝ) :
    (translate b).comp (torusSimplex v) = torusSimplex fun k i ↦ v k i + b i := by
  refine ContinuousMap.ext fun t ↦ funext fun i ↦ ?_
  show ((∑ k, t k * v k i : ℝ) : UnitAddCircle) + (b i : UnitAddCircle) =
    ((∑ k, t k * (v k i + b i) : ℝ) : UnitAddCircle)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul,
    AddCircle.coe_add]

theorem perm_eq_one_of_increasing : ∀ π : Equiv.Perm (Fin 3), π 0 < π 1 → π 1 < π 2 → π = 1 := by
  decide

/-- The signed tetrahedra of the cube form a fundamental cycle of the three-torus. -/
theorem isFundamentalCycle_kuhnChain : IsFundamentalCycle (orientation 3) kuhnChain := by
  refine ⟨?_, fun x _ ↦ ?_⟩
  · show singularBoundary (Space 3) 2 kuhnChain ∈ _
    rw [singularBoundary_kuhnChain]
    exact zero_mem _
  set q := lift x
  let p : Fin 3 → ℝ := ![3 / 4, 1 / 2, 1 / 4]
  let b : Fin 3 → ℝ := fun i ↦ q i - p i
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
    fun k ↦ WithLp.toLp 2 fun i ↦ kuhnVertices 1 k i + b i
  let V : Set (EuclideanSpace ℝ (Fin 3)) := {y | ∀ i, |y i - q i| < 1}
  have hV : Convex ℝ V := convex_setOf_abs_sub_lt q 1
  have hqV : q ∈ V := fun i ↦ by simp
  have hv : ∀ k, v k ∈ V := fun k i ↦ by
    fin_cases i <;> fin_cases k <;> simp [v, b, p, kuhnVertices_one] <;> ring_nf <;> norm_num
  let g : C(V, Space 3) := ⟨fun y ↦ quot y,
    isOpenQuotientMap_quot.continuous.comp continuous_subtype_val⟩
  have hg : MapsTo g ({⟨q, hqV⟩}ᶜ : Set V) ({x}ᶜ : Set (Space 3)) := by
    intro y hy h
    refine hy (Subtype.ext ?_)
    ext i
    obtain ⟨m, hm⟩ := quot_eq_iff.1 (h.trans (quot_lift x).symm) i
    have h1 := abs_lt.1 (y.2 i)
    have ha : -1 < m := by exact_mod_cast show ((-1 : ℤ) : ℝ) < m by push_cast; linarith
    have hb : m < 1 := by exact_mod_cast show (m : ℝ) < ((1 : ℤ) : ℝ) by push_cast; linarith
    have : m = 0 := by omega
    simpa [this] using hm
  let t₀ : stdSimplex ℝ (Fin 4) := ⟨fun _ ↦ 1 / 4, fun _ ↦ by norm_num, by norm_num⟩
  have ht₀ : ∀ k, 0 < t₀ k := fun _ ↦ show (0 : ℝ) < 1 / 4 by norm_num
  have hp : straightSimplex v t₀ = q := by
    ext i
    simp only [straightSimplex_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, v, b, p]
    simp only [show ∀ k, t₀ k = (1 / 4 : ℝ) from fun _ ↦ rfl]
    fin_cases i <;> simp [kuhnVertices_one, Fin.sum_univ_four] <;> ring
  have hedge : ∀ k i : Fin 3, simplexEdges v k i = if i ≤ k then 1 else 0 := fun k i ↦ by
    fin_cases k <;> fin_cases i <;> simp [simplexEdges, v, kuhnVertices_one]
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet : ∀ c : ℝ, B.det (fun k ↦ c • simplexEdges v k) = c ^ 3 := fun c ↦ by
    rw [B.det_apply, Matrix.det_fin_three]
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
  obtain ⟨a, ha⟩ := exists_translate_boundary b
  have hrest : pushChain (translate b) 3 kuhnChain -
      (torusSimplex fun k i ↦ kuhnVertices 1 k i + b i).toChain ∈
        chainsWithin ({x}ᶜ : Set (Space 3)) 3 := by
    rw [kuhnChain, map_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin 3))),
      map_zsmul, map_one, Units.val_one, one_smul, pushChain_toChain, translate_torusSimplex,
      add_sub_cancel_right]
    refine sum_mem fun π hπ ↦ ?_
    rw [map_zsmul, pushChain_toChain, translate_torusSimplex]
    refine zsmul_mem (toChain_mem_chainsOf ?_) _
    rintro _ ⟨t, rfl⟩ h
    refine (Finset.mem_erase.1 hπ).1 ?_
    let s : Fin 3 → ℝ := fun i ↦ ∑ k, t k * kuhnVertices π k i
    have hs01 : ∀ i, 0 ≤ s i ∧ s i ≤ 1 := fun i ↦
      ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (t.2.1 k)
        (by rw [kuhnVertices]; split_ifs <;> norm_num),
        (Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (t.2.1 k)
          (by rw [kuhnVertices]; split_ifs <;> norm_num)).trans_eq (stdSimplex.sum_eq_one t)⟩
    have hs : ∀ i, s i = p i := fun i ↦ by
      have h' : quot (WithLp.toLp 2 fun i ↦ s i + b i) = quot q := by
        refine Eq.trans ?_ (h.trans (quot_lift x).symm)
        funext i
        show ((s i + b i : ℝ) : UnitAddCircle) =
          ((∑ k, t k * (kuhnVertices π k i + b i) : ℝ) : UnitAddCircle)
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
    have key : ∀ i j, p j < p i → π.symm i < π.symm j := fun i j hij ↦ by
      by_contra hc
      have hsij : s j < s i := by rwa [hs i, hs j]
      refine hsij.not_ge (Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left ?_ (t.2.1 k))
      simp only [kuhnVertices]
      split_ifs with h1 h2
      · rfl
      · exact absurd (show (π.symm j : ℕ) < k from lt_of_le_of_lt (not_lt.1 hc) h1) h2
      · norm_num
      · rfl
    have := perm_eq_one_of_increasing π.symm (key 0 1 (show (1 / 2 : ℝ) < 3 / 4 by norm_num))
      (key 1 2 (show (1 / 4 : ℝ) < 1 / 2 by norm_num))
    rw [← π.symm_symm, this]
    rfl
  have hlocal : IsLocalOrientationSimplex (orientation 3) x (g.comp (straightSimplexIn hV w hw))
      1 := by
    have hbox : ∀ k, w k ∈ box q := fun k i ↦ by
      have := hv k i
      simp only [w, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        add_sub_cancel_left, abs_mul]
      norm_num
      linarith
    refine ⟨finrank_euclideanSpace_fin, w, ?_, ⟨t₀, ht₀, ?_⟩, fun t ↦ rfl, Or.inl ⟨rfl, ?_⟩⟩
    · have ht : (extChartAt (𝓡 3) x).target = box q := by
        ext y
        simp [extChartAt, chartAt, ChartedSpace.chartAt, chart_target, q]
      rw [ht]
      exact convexHull_min (range_subset_iff.2 hbox) (convex_setOf_abs_sub_lt q (1 / 2))
    · have e : extChartAt (𝓡 3) x x = q := by
        show chart (lift x) x = lift x
        nth_rw 2 [← quot_lift x]
        exact chart_quot fun i ↦ by simp
      rw [e]
      show straightSimplex (fun k ↦ q + (1 / 4 : ℝ) • (v k - q)) t₀ = q
      rw [straightSimplex_homothety, hp, sub_self, smul_zero, add_zero]
    · show IsPositiveFrame (stdBasis 3).orientation _
      rw [Basis.isPositiveFrame_orientation, stdBasis, Basis.det_reindex]
      show 0 < B.det _
      convert (show (0 : ℝ) < (1 / 4) ^ 3 by norm_num) using 1
      rw [← hdet]
      congr 1
      funext k
      simp [w, simplexEdges, smul_sub]
  obtain ⟨e, he⟩ := hhom
  refine ⟨e - a, hlocal, ?_⟩
  have hτ : g.comp (straightSimplexIn hV v hv) = torusSimplex fun k i ↦ kuhnVertices 1 k i + b i :=
    ContinuousMap.ext fun t ↦ funext fun i ↦ congrArg (fun r : ℝ ↦ (r : UnitAddCircle))
      (by simp [straightSimplex_apply, v]; rfl)
  rw [hτ] at he
  convert add_mem hrest he using 1
  simp only [map_sub, ha, one_smul]
  abel

end Canon.FlatTorus

end
