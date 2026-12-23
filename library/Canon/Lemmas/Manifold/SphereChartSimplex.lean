/-
Small affine simplices in the charts of the sphere, with chains that stay away from the
antipode.
-/
import Canon.Lemmas.Manifold.SphereFundamentalCycle

/-!
# Small simplices in the charts of the sphere

Let `x` be a point of the sphere `Sⁿ` in the open cone over `n + 1` linearly independent vectors
`q`.  The radial projection of the affine simplex on `q` differs from a singular simplex which is
affine in Mathlib's chart at `x`, by a boundary and a chain; this file proves that the affine
simplex may be taken inside any given neighbourhood of the centre of the chart, and that the
chain may be taken to miss both `x` and its antipode `-x`.  This is the form needed to push the
relation forward to a quotient of the sphere in which `x` and `-x` are identified.

## Main results

* `AlgebraicTopology.exists_boundary_eq_sub_of_chart_ray_source`: the homotopy along the rays of
  a chart stays in the domain of the chart.
* `Manifold.exists_chart_simplex_of_linearMap`: the face through a point, in the chart at the
  point, with the vertices of the affine simplex given by the linear part of the chart.
* `Manifold.exists_small_chart_simplex_of_mem_openCone`: the affine simplex lies in a given
  neighbourhood of the origin and the chain misses the point and its antipode.
-/

open CategoryTheory Simplicial Opposite Module
open scoped Manifold Topology RealInnerProductSpace

universe u

namespace AlgebraicTopology

/-- **A homotopy along rays in a chart stays in the chart.**  Let `φ` be a chart of `M` whose
target is the whole normed space and which sends `x` to `0`.  Let `ρ` be a singular `n`-simplex
in the domain of the chart which reads, in the chart, as a positive continuous multiple `κ t` of
the affine simplex with the vertices `a`, and suppose that the affine simplex misses `0` on the
boundary of the standard simplex.  Then the affine simplex read through the inverse of the chart
differs from `ρ` by a boundary and a chain that misses `x` and lies in the domain of the
chart. -/
theorem exists_boundary_eq_sub_of_chart_ray_source {M : Type u} [TopologicalSpace M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : PartialEquiv M F)
    (hφ : ContinuousOn φ.symm φ.target) (htgt : φ.target = Set.univ) {x : M}
    (hx0 : φ x = 0) {n : ℕ} (ρ : C(stdSimplex ℝ (Fin (n + 1)), M))
    (hρ : ∀ t, ρ t ∈ φ.source) (κ : stdSimplex ℝ (Fin (n + 1)) → ℝ) (hκ : Continuous κ)
    (hκpos : ∀ t, 0 < κ t) (a : Fin (n + 1) → F)
    (hρa : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      φ (ρ t) = κ t • ∑ k, (t : Fin (n + 1) → ℝ) k • a k)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, (t : Fin (n + 1) → ℝ) i = 0) →
      ∑ k, (t : Fin (n + 1) → ℝ) k • a k ≠ 0) :
    ∃ (τ : C(stdSimplex ℝ (Fin (n + 1)), M)) (w : singularChain M (n + 1))
      (u : singularChain M n),
      (∀ t : stdSimplex ℝ (Fin (n + 1)), τ t = φ.symm (∑ k, (t : Fin (n + 1) → ℝ) k • a k)) ∧
      u ∈ singularChainsIn M ({x}ᶜ ∩ φ.source) n ∧
      singularChainBoundary M (n + 1) w =
        Finsupp.single (SingularSimplex.ofMap τ) 1 -
          Finsupp.single (SingularSimplex.ofMap ρ) 1 - u := by
  have hsymm : Continuous φ.symm := by
    rw [← continuousOn_univ, ← htgt]
    exact hφ
  have haff : Continuous fun t : stdSimplex ℝ (Fin (n + 1)) =>
      ∑ k, (t : Fin (n + 1) → ℝ) k • a k :=
    continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_subtype_val).smul continuous_const
  let H : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, M) :=
    ⟨fun p => φ.symm (((1 - (p.2 : ℝ)) * κ p.1 + (p.2 : ℝ)) •
      ∑ k, (p.1 : Fin (n + 1) → ℝ) k • a k), hsymm.comp
      ((((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        (hκ.comp continuous_fst)).add (continuous_subtype_val.comp continuous_snd)).smul
        (haff.comp continuous_fst))⟩
  have hH : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, (t : Fin (n + 1) → ℝ) i = 0) →
      ∀ s, H (t, s) ∈ ({x}ᶜ ∩ φ.source : Set M) := by
    intro t ht s
    refine ⟨fun hxs => ?_, φ.map_target (by rw [htgt]; exact Set.mem_univ _)⟩
    have hc : 0 < (1 - (s : ℝ)) * κ t + (s : ℝ) := by
      rcases s.2.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hκpos t
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 s.2.2) (hκpos t).le) h0
    have h1 : φ (H (t, s)) = ((1 - (s : ℝ)) * κ t + (s : ℝ)) •
        ∑ k, (t : Fin (n + 1) → ℝ) k • a k :=
      φ.right_inv (by rw [htgt]; exact Set.mem_univ _)
    rw [Set.mem_singleton_iff.1 hxs, hx0] at h1
    exact smul_ne_zero hc.ne' (ha t ht) h1.symm
  obtain ⟨w, u, hu, hw⟩ := exists_boundary_eq_sub_of_homotopy ({x}ᶜ ∩ φ.source : Set M) H hH
  refine ⟨⟨fun t => φ.symm (∑ k, (t : Fin (n + 1) → ℝ) k • a k), hsymm.comp haff⟩, w, u,
    fun _ => rfl, hu, ?_⟩
  rw [hw]
  congr 2
  · refine congrArg (fun σ => Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ))
      (ContinuousMap.ext fun t => ?_)
    change φ.symm (((1 - ((1 : unitInterval) : ℝ)) * κ t + ((1 : unitInterval) : ℝ)) • _) = _
    simp
  · refine congrArg (fun σ => Finsupp.single (SingularSimplex.ofMap σ) (1 : ℤ))
      (ContinuousMap.ext fun t => ?_)
    change φ.symm (((1 - ((0 : unitInterval) : ℝ)) * κ t + ((0 : unitInterval) : ℝ)) • _) = _
    rw [Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
    exact (congrArg φ.symm (hρa t).symm).trans (φ.left_inv (hρ t))

end AlgebraicTopology

namespace Manifold

open AlgebraicTopology

/-- **The face through a point, in the chart at the point, in linear terms.**  Let `x` be a point
of the sphere `Sⁿ` and let `A`, `B` be the linear maps that describe Mathlib's chart at `x`
(`Manifold.exists_linearMap_extChartAt_sphere`).  Let `x` be a combination with positive
coefficients of `n + 1` linearly independent vectors `q`.  Then the radial projection of the
affine simplex on `q` differs, by a boundary and a chain that misses `x` and `-x`, from the
singular simplex which is affine in the chart at `x` with the vertices `A (q k)`; the edge
vectors of this simplex form a basis of the tangent space at `x` which is positive for the
standard orientation exactly when `q` has positive determinant. -/
theorem exists_chart_simplex_of_linearMap (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (A : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hBA : ∀ y, B (A y) = y - ⟪(x : EuclideanSpace ℝ (Fin (n + 1))), y⟫ •
      (x : EuclideanSpace ℝ (Fin (n + 1))))
    (hAB : ∀ w, A (B w) = w)
    (hsrc : (extChartAt (𝓡 n) x).source = {-x}ᶜ)
    (htgt : (extChartAt (𝓡 n) x).target = Set.univ)
    (hchart : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, y ≠ -x →
      extChartAt (𝓡 n) x y =
        (2 / (1 + ⟪(x : EuclideanSpace ℝ (Fin (n + 1))),
          (y : EuclideanSpace ℝ (Fin (n + 1)))⟫)) • A y)
    (hderiv : ∀ w : TangentSpace (𝓡 n) x,
      mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x w = B w)
    (q : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) (hq : LinearIndependent ℝ q)
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ k, 0 < lam k)
    (hx : (x : EuclideanSpace ℝ (Fin (n + 1))) = ∑ k, lam k • q k)
    (h0 : ∀ t, SingularSimplex.toMap (affSimplex q) t ≠ 0) :
    ∃ (a : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
      (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x))
      (t₀ : stdSimplex ℝ (Fin (n + 1)))
      (τ : (TopCat.toSSet.obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) _⦋n⦌)
      (w : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (n + 1))
      (u : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n),
      (∀ k, a k = A (q k)) ∧
      (∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (k : Fin (n + 1)),
        (k : ℕ) = i + 1 → b i = a k - a 0) ∧
      (b.orientation = (sphereOrientation n).toFun x ↔
        0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det q) ∧
      (∀ k, 0 < t₀.1 k) ∧ ∑ k, t₀.1 k • a k = extChartAt (𝓡 n) x x ∧
      (∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t.1 k • a k ∈ (extChartAt (𝓡 n) x).target ∧
        TopCat.toSSetObjEquiv (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
            (op ⦋n⦌) τ t =
          (extChartAt (𝓡 n) x).symm (∑ k, t.1 k • a k)) ∧
      u ∈ singularChainsIn (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        ({x}ᶜ ∩ {-x}ᶜ) n ∧
      singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (n + 1) w =
        Finsupp.single τ 1 - Finsupp.single (radialSimplex (affSimplex q) h0) 1 - u := by
  classical
  have hxx : ⟪x.1, x.1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  have hAx : A x = 0 := by
    have h := hBA x
    rw [hxx, one_smul, sub_self] at h
    have h2 := hAB (A x)
    rw [h, map_zero] at h2
    exact h2.symm
  have hAker : ∀ y, A y = 0 → y = ⟪x.1, y⟫ • x.1 := by
    intro y hy
    have h := hBA y
    rw [hy, map_zero] at h
    exact sub_eq_zero.1 h.symm
  set a : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun k => A (q k) with ha
  have hAsum : ∀ c : Fin (n + 1) → ℝ, A (∑ k, c k • q k) = ∑ k, c k • a k := by
    intro c
    rw [map_sum]
    simp only [map_smul, ha]
  have hlamsum : 0 < ∑ k, lam k := Finset.sum_pos (fun k _ => hlam k) Finset.univ_nonempty
  -- the linear relations among the `a k`
  have key : ∀ c : Fin (n + 1) → ℝ, ∑ k, c k • a k = 0 → ∃ ν : ℝ, ∀ k, c k = ν * lam k := by
    intro c hc
    rw [← hAsum] at hc
    have h1 := hAker _ hc
    refine ⟨⟪x.1, ∑ k, c k • q k⟫, fun k => ?_⟩
    have h2 : ∑ k, (c k - ⟪x.1, ∑ k, c k • q k⟫ * lam k) • q k = 0 := by
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [← hx, sub_eq_zero]
      exact h1
    have h3 := Fintype.linearIndependent_iff.1 hq _ h2 k
    linarith
  -- the face as a map into the sphere
  have hy : ∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, (t : Fin (n + 1) → ℝ) k • q k ≠ 0 := by
    intro t
    have := h0 t
    rwa [toMap_affSimplex] at this
  set ρ : C(stdSimplex ℝ (Fin (n + 1)), Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    SingularSimplex.toMap (radialSimplex (affSimplex q) h0) with hρdef
  have hρval : ∀ t : stdSimplex ℝ (Fin (n + 1)), (ρ t).1 =
      ‖∑ k, (t : Fin (n + 1) → ℝ) k • q k‖⁻¹ • ∑ k, (t : Fin (n + 1) → ℝ) k • q k := by
    intro t
    rw [hρdef, toMap_radialSimplex, toMap_affSimplex]
  have hρne : ∀ t, ρ t ≠ -x := by
    intro t h
    have h1 : (ρ t).1 = -x.1 := by rw [h, coe_neg_sphere]
    rw [hρval] at h1
    have hnorm : 0 < ‖∑ k, (t : Fin (n + 1) → ℝ) k • q k‖ := norm_pos_iff.2 (hy t)
    have hY : ∑ k, (t : Fin (n + 1) → ℝ) k • q k =
        -(‖∑ k, (t : Fin (n + 1) → ℝ) k • q k‖ • x.1) := by
      rw [← smul_neg, ← h1, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    have h2 : ∑ k, ((t : Fin (n + 1) → ℝ) k +
        ‖∑ k, (t : Fin (n + 1) → ℝ) k • q k‖ * lam k) • q k = 0 := by
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [← hx]
      nth_rewrite 1 [hY]
      exact neg_add_cancel _
    have h4 := Fintype.linearIndependent_iff.1 hq _ h2 0
    have h5 : 0 ≤ (t : Fin (n + 1) → ℝ) 0 := t.2.1 0
    have h6 := mul_pos hnorm (hlam 0)
    linarith
  have hden : ∀ t, 0 < 1 + ⟪x.1, (ρ t).1⟫ := by
    intro t
    have h1 : -1 ≤ ⟪x.1, (ρ t).1⟫ := by
      have := abs_real_inner_le_norm x.1 (ρ t).1
      rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one] at this
      exact (abs_le.1 this).1
    have h2 : ⟪x.1, (ρ t).1⟫ ≠ -1 := by
      intro h
      have h3 := (inner_eq_neg_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere x)
        (norm_eq_of_mem_sphere (ρ t))).1 h
      apply hρne t
      apply Subtype.ext
      rw [coe_neg_sphere, h3, neg_neg]
    have h3 := lt_of_le_of_ne h1 (Ne.symm h2)
    linarith
  set κ : stdSimplex ℝ (Fin (n + 1)) → ℝ := fun t =>
    2 / (1 + ⟪x.1, (ρ t).1⟫) *
      ‖∑ k, (t : Fin (n + 1) → ℝ) k • q k‖⁻¹ with hκdef
  have hκpos : ∀ t, 0 < κ t := fun t =>
    mul_pos (div_pos two_pos (hden t)) (inv_pos.2 (norm_pos_iff.2 (hy t)))
  have hcont_y : Continuous fun t : stdSimplex ℝ (Fin (n + 1)) =>
      ∑ k, (t : Fin (n + 1) → ℝ) k • q k :=
    continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_subtype_val).smul continuous_const
  have hκ : Continuous κ := by
    refine Continuous.mul (Continuous.div continuous_const ?_ fun t => (hden t).ne')
      (hcont_y.norm.inv₀ fun t => norm_ne_zero_iff.2 (hy t))
    exact continuous_const.add
      (continuous_const.inner (continuous_subtype_val.comp ρ.continuous))
  have hρa : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      extChartAt (𝓡 n) x (ρ t) = κ t • ∑ k, (t : Fin (n + 1) → ℝ) k • a k := by
    intro t
    have hA : A (ρ t).1 =
        ‖∑ k, (t : Fin (n + 1) → ℝ) k • q k‖⁻¹ • ∑ k, (t : Fin (n + 1) → ℝ) k • a k := by
      rw [hρval, map_smul, hAsum]
    rw [hchart (ρ t) (hρne t), hA, smul_smul]
  have hbd : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, (t : Fin (n + 1) → ℝ) i = 0) →
      ∑ k, (t : Fin (n + 1) → ℝ) k • a k ≠ 0 := by
    rintro t ⟨i, hi⟩ h
    obtain ⟨ν, hν⟩ := key _ h
    have hν0 : ν = 0 := by
      have := hν i
      rw [hi] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (hlam i).ne'
    have h1 : ∑ k, (t : Fin (n + 1) → ℝ) k = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hν k, hν0, zero_mul]
    exact zero_ne_one (h1.symm.trans t.2.2)
  have hx0 : extChartAt (𝓡 n) x x = 0 := by
    rw [hchart x (fun h => by
      have h1 : x.1 = -x.1 := by
        conv_lhs => rw [h, coe_neg_sphere]
      have h2 : x.1 = 0 := by
        have h3 : (2 : ℝ) • x.1 = 0 := by
          rw [two_smul]
          nth_rewrite 1 [h1]
          exact neg_add_cancel _
        exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
      exact (ne_zero_of_mem_unit_sphere x) h2), hAx, smul_zero]
  obtain ⟨τ, w, u, hτ, hu, hw⟩ := exists_boundary_eq_sub_of_chart_ray_source (extChartAt (𝓡 n) x)
    (continuousOn_extChartAt_symm x) htgt hx0 ρ
    (fun t => by rw [hsrc]; exact hρne t) κ hκ hκpos a hρa hbd
  -- the interior point
  have ht₀mem : (fun k => lam k / ∑ k, lam k) ∈ stdSimplex ℝ (Fin (n + 1)) :=
    ⟨fun k => (div_pos (hlam k) hlamsum).le, by
      rw [← Finset.sum_div, div_self hlamsum.ne']⟩
  -- the basis of edge vectors
  have hli : LinearIndependent ℝ fun j : Fin n => a j.succ - a 0 := by
    rw [Fintype.linearIndependent_iff]
    intro μ hμ j
    have h1 : ∑ k, (Fin.cons (-∑ j, μ j) μ : Fin (n + 1) → ℝ) k • a k = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hμ]
      simp only [smul_sub, Finset.sum_sub_distrib, neg_smul, Finset.sum_smul]
      abel
    obtain ⟨ν, hν⟩ := key _ h1
    have hν0 : ν = 0 := by
      have h2 : ∑ k, (Fin.cons (-∑ j, μ j) μ : Fin (n + 1) → ℝ) k = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact neg_add_cancel _
      rw [Finset.sum_congr rfl fun k _ => hν k, ← Finset.mul_sum] at h2
      exact (mul_eq_zero.1 h2).resolve_right hlamsum.ne'
    have := hν j.succ
    rwa [Fin.cons_succ, hν0, zero_mul] at this
  let b₀ : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp)
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x) :=
    b₀.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hb : ∀ j : Fin n, b (finCongr finrank_euclideanSpace_fin.symm j) = a j.succ - a 0 := by
    intro j
    show (b₀.reindex (finCongr finrank_euclideanSpace_fin.symm))
      (finCongr finrank_euclideanSpace_fin.symm j) = a j.succ - a 0
    rw [Basis.reindex_apply, Equiv.symm_apply_apply]
    show (basisOfLinearIndependentOfCardEqFinrank' _ hli _) j = _
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  refine ⟨a, b, ⟨_, ht₀mem⟩, SingularSimplex.ofMap τ, w, u, fun _ => rfl, ?_, ?_, ?_, ?_, ?_,
    hsrc ▸ hu, hw⟩
  · intro i k hk
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = finCongr finrank_euclideanSpace_fin.symm j :=
      ⟨(finCongr finrank_euclideanSpace_fin.symm).symm i, (Equiv.apply_symm_apply _ _).symm⟩
    have hkj : k = j.succ := Fin.ext (by simpa using hk)
    rw [hb, hkj]
  · rw [basis_orientation_eq_sphereOrientation_iff]
    have hfam : (Fin.cons x.1 fun j : Fin n =>
        mvfderiv (𝓡 n) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) x
          (b (finCongr finrank_euclideanSpace_fin.symm j)) :
            Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) =
        Fin.cons x.1 fun j : Fin n =>
          (q j.succ - q 0) - ⟪x.1, q j.succ - q 0⟫ • x.1 := by
      congr 1
      funext j
      rw [hderiv, hb, ha]
      simp only
      rw [← map_sub, hBA]
    rw [hfam, det_cons_sub_smul, hx, det_cons_sum_smul]
    exact mul_pos_iff_of_pos_left hlamsum
  · intro k
    exact div_pos (hlam k) hlamsum
  · rw [hx0]
    have h1 : ∑ k, (lam k / ∑ k, lam k) • a k = (∑ k, lam k)⁻¹ • ∑ k, lam k • a k := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, div_eq_inv_mul]
    show ∑ k, (lam k / ∑ k, lam k) • a k = 0
    rw [h1, ← hAsum, ← hx, hAx, smul_zero]
  · intro t
    refine ⟨by rw [htgt]; exact Set.mem_univ _, ?_⟩
    have h1 : TopCat.toSSetObjEquiv
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) (op ⦋n⦌)
        (SingularSimplex.ofMap τ) = τ := SingularSimplex.toMap_ofMap τ
    rw [h1]
    exact hτ t

/-- Mathlib's chart of the sphere at `x` sends `x` to the origin. -/
theorem extChartAt_sphere_self (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    extChartAt (𝓡 n) x x = 0 := by
  obtain ⟨A, B, hBA, hAB, -, -, hchart, -⟩ := exists_linearMap_extChartAt_sphere n x
  have hxx : ⟪x.1, x.1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  have hAx : A x = 0 := by
    have h := hBA x
    rw [hxx, one_smul, sub_self] at h
    have h2 := hAB (A x)
    rw [h, map_zero] at h2
    exact h2.symm
  have hne : x ≠ -x := fun h => by
    have h1 : x.1 = -x.1 := by
      conv_lhs => rw [h, coe_neg_sphere]
    have h3 : (2 : ℝ) • x.1 = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h1]
      exact neg_add_cancel _
    exact (ne_zero_of_mem_unit_sphere x) ((smul_eq_zero.1 h3).resolve_left two_ne_zero)
  rw [hchart x hne, hAx, smul_zero]

/-- **The face through a point, as a small simplex of the chart.**  Let `x` be a point of the
sphere `Sⁿ` which is a combination with positive coefficients of `n + 1` linearly independent
vectors `q`, and let `V` be a neighbourhood of the origin of `ℝⁿ`.  Then the radial projection of
the affine simplex on `q` differs, by a boundary and a chain that misses both `x` and `-x`, from
a singular simplex `τ` which is affine in Mathlib's chart at `x`, lies in `V` in that chart and
has `x` in its interior; the edge vectors of `τ` form a basis of the tangent space at `x` which
is positive for the standard orientation exactly when `q` has positive determinant. -/
theorem exists_small_chart_simplex_of_mem_openCone (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (q : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) (hq : LinearIndependent ℝ q)
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ k, 0 < lam k)
    (hx : (x : EuclideanSpace ℝ (Fin (n + 1))) = ∑ k, lam k • q k)
    (h0 : ∀ t, SingularSimplex.toMap (affSimplex q) t ≠ 0)
    {V : Set (EuclideanSpace ℝ (Fin n))} (hV : V ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n))) :
    ∃ (a : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
      (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x))
      (t₀ : stdSimplex ℝ (Fin (n + 1)))
      (τ : (TopCat.toSSet.obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) _⦋n⦌)
      (w : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (n + 1))
      (u : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) n),
      (∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (k : Fin (n + 1)),
        (k : ℕ) = i + 1 → b i = a k - a 0) ∧
      (b.orientation = (sphereOrientation n).toFun x ↔
        0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det q) ∧
      (∀ k, 0 < t₀.1 k) ∧ ∑ k, t₀.1 k • a k = 0 ∧
      (∀ t : stdSimplex ℝ (Fin (n + 1)), ∑ k, t.1 k • a k ∈ V ∧
        TopCat.toSSetObjEquiv (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
            (op ⦋n⦌) τ t =
          (extChartAt (𝓡 n) x).symm (∑ k, t.1 k • a k)) ∧
      u ∈ singularChainsIn (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
        ({x}ᶜ ∩ {-x}ᶜ) n ∧
      singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (n + 1) w =
        Finsupp.single τ 1 - Finsupp.single (radialSimplex (affSimplex q) h0) 1 - u := by
  classical
  obtain ⟨A, B, hBA, hAB, hsrc, htgt, hchart, hderiv⟩ := exists_linearMap_extChartAt_sphere n x
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  set C : ℝ := ∑ k, ‖A (q k)‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => norm_nonneg _
  set r : ℝ := ε / (C + 1) with hr
  have hrpos : 0 < r := div_pos hε (by linarith)
  have hrC : r * C < ε := by
    rw [hr, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  set q' : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun k => r • q k with hq'
  have hq'li : LinearIndependent ℝ q' :=
    hq.units_smul fun _ => Units.mk0 r hrpos.ne'
  have hx' : (x : EuclideanSpace ℝ (Fin (n + 1))) = ∑ k, (lam k / r) • q' k := by
    rw [hx]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hq', smul_smul, div_mul_cancel₀ _ hrpos.ne']
  have haff : ∀ t, SingularSimplex.toMap (affSimplex q') t =
      r • SingularSimplex.toMap (affSimplex q) t := by
    intro t
    rw [toMap_affSimplex, toMap_affSimplex, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hq', smul_comm]
  have h0' : ∀ t, SingularSimplex.toMap (affSimplex q') t ≠ 0 := fun t => by
    rw [haff]
    exact smul_ne_zero hrpos.ne' (h0 t)
  have hrad : radialSimplex (affSimplex q') h0' = radialSimplex (affSimplex q) h0 := by
    refine SingularSimplex.ext_toMap fun t => Subtype.ext ?_
    rw [toMap_radialSimplex, toMap_radialSimplex, haff, norm_smul, Real.norm_of_nonneg hrpos.le,
      mul_inv, smul_smul, mul_assoc, mul_comm _ r, ← mul_assoc, inv_mul_cancel₀ hrpos.ne',
      one_mul]
  obtain ⟨a, b, t₀, τ, w, u, ha, hb, hor, ht₀, hcenter, hτ, hu, hw⟩ :=
    exists_chart_simplex_of_linearMap n x A B hBA hAB hsrc htgt hchart hderiv q' hq'li
      (fun k => lam k / r) (fun k => div_pos (hlam k) hrpos) hx' h0'
  refine ⟨a, b, t₀, τ, w, u, hb, ?_, ht₀, hcenter.trans (extChartAt_sphere_self n x), ?_, hu,
    hrad ▸ hw⟩
  · rw [hor]
    have hdet : (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det q' =
        r ^ (n + 1) * (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det q := by
      have h := ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det).toMultilinearMap.map_smul_univ
        (fun _ => r) q
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
      exact h
    rw [hdet]
    exact mul_pos_iff_of_pos_left (pow_pos hrpos _)
  · intro t
    refine ⟨hεV ?_, (hτ t).2⟩
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ∑ k, t.1 k • a k = r • ∑ k, t.1 k • A (q k) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ha, hq', map_smul, smul_comm]
    rw [h1, norm_smul, Real.norm_of_nonneg hrpos.le]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hrpos.le) hrC
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (t.2.1 k)]
    have hk1 : t.1 k ≤ 1 := by
      rw [← t.2.2]
      exact Finset.single_le_sum (fun i _ => t.2.1 i) (Finset.mem_univ k)
    exact mul_le_of_le_one_left (norm_nonneg _) hk1

end Manifold
