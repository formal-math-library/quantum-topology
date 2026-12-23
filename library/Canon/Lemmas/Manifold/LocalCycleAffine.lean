/-
A simplex which is affine in differentiable coordinates represents the orientation.
-/
import Canon.Lemmas.Manifold.LocalCycle

/-!
# Simplices which are affine in differentiable coordinates

Let `g` be a map from a normed space to an oriented manifold which is continuous near a point
`p`, sends no other nearby point to `g p`, and is differentiable at `p` with an invertible
derivative.  An affine simplex around `p`, read through `g`, represents the orientation of the
manifold at `g p`, with the sign given by the image of its frame of edge vectors under the
derivative.

* `Manifold.homologousRel_single_ofMap_of_homotopy`: a homotopy of singular simplices which
  keeps the boundary of the standard simplex in a subset makes them homologous relative to it;
* `Manifold.affine_add_smul_map_sub`, `Manifold.exists_affine_eq_add_smul_sub`,
  `Manifold.eq_of_affine_eq_of_linearIndependent`: images of affine simplices under affine
  maps, segments in affine simplices, uniqueness of barycentric coordinates;
* `Manifold.isLocalCycleAt_single_affineSimplexOn`: the simplex represents the orientation.

The proof has two homotopies, each of which keeps the boundary of the simplex away from the
point.  First the simplex is shrunk towards `p` by a small factor `s`, inside itself.  Then, in
the preferred chart at `g p`, the shrunk simplex is joined by straight segments to the affine
simplex with the vertices `φ(p) + s L (a k - p)`, where `φ` is `g` read in the chart and `L` its
derivative: the two differ by at most `ε s |a(t) - p|`, with `ε` as small as we like when `s` is
small, while `|L v| ≥ |v| / ‖L⁻¹‖`, so the segments miss `φ(p)` over the boundary of the
simplex, and they stay in the chart target, a neighbourhood of `φ(p)`.  The frame of the new
simplex is `s` times the frame `L (a k - a 0)`, which has the same orientation.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace Manifold

/-- A homotopy between two singular simplices which keeps the boundary of the standard simplex
inside a subset `S` makes the two simplices homologous relative to `S`. -/
theorem homologousRel_single_ofMap_of_homotopy {X : Type*} [TopologicalSpace X] (S : Set X)
    {n : ℕ} (H : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, X))
    (hS : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t i = 0) → ∀ s, H (t, s) ∈ S)
    {σ₀ σ₁ : C(stdSimplex ℝ (Fin (n + 1)), X)} (h₀ : ∀ t, σ₀ t = H (t, 0))
    (h₁ : ∀ t, σ₁ t = H (t, 1)) :
    HomologousRel S (Finsupp.single (SingularSimplex.ofMap σ₀) (1 : ℤ))
      (Finsupp.single (SingularSimplex.ofMap σ₁) 1) := by
  obtain ⟨w, u, hu, hw⟩ := exists_boundary_eq_sub_of_homotopy S H hS
  have e₀ : σ₀ = H.comp ⟨fun t => (t, 0), by fun_prop⟩ := ContinuousMap.ext h₀
  have e₁ : σ₁ = H.comp ⟨fun t => (t, 1), by fun_prop⟩ := ContinuousMap.ext h₁
  exact ⟨w, u, hu, by rw [hw, e₀, e₁]⟩

section Affine

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
  [ContinuousSMul ℝ F]

/-- A point of an affine simplex minus a fixed point is the combination of the vertices minus
the point. -/
theorem affine_sub_const_eq_sum {n : ℕ} (a : Fin (n + 1) → F) (q : F)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.affine a t - q = ∑ k, t k • (a k - q) := by
  simp only [SingularSimplex.affine_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    stdSimplex.sum_eq_one, one_smul]

/-- The affine simplex whose vertices are the images of the vertices `a k` under the affine map
`v ↦ y + s • L (v - q)` is the image of the affine simplex with the vertices `a k`. -/
theorem affine_add_smul_map_sub {F' : Type*} [AddCommGroup F'] [Module ℝ F']
    [TopologicalSpace F'] [ContinuousAdd F'] [ContinuousSMul ℝ F'] {n : ℕ}
    (a : Fin (n + 1) → F) (q : F) (L : F →ₗ[ℝ] F') (y : F') (s : ℝ)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.affine (fun k => y + s • L (a k - q)) t =
      y + s • L (SingularSimplex.affine a t - q) := by
  rw [affine_sub_const_eq_sum, SingularSimplex.affine_apply, map_sum, Finset.smul_sum]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, stdSimplex.sum_eq_one,
    one_smul, map_smul, smul_comm s]

/-- The segment from a point of an affine simplex to another one lies in the simplex. -/
theorem exists_affine_eq_add_smul_sub {n : ℕ} (a : Fin (n + 1) → F)
    (t₀ t : stdSimplex ℝ (Fin (n + 1))) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ t' : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t' =
      SingularSimplex.affine a t₀ +
        r • (SingularSimplex.affine a t - SingularSimplex.affine a t₀) := by
  have hmem : (1 - r) • (t₀ : Fin (n + 1) → ℝ) + r • (t : Fin (n + 1) → ℝ) ∈
      stdSimplex ℝ (Fin (n + 1)) :=
    convex_stdSimplex ℝ _ t₀.2 t.2 (sub_nonneg.2 h1) h0 (by ring)
  refine ⟨⟨_, hmem⟩, ?_⟩
  have hcoe : ∀ i, (⟨_, hmem⟩ : stdSimplex ℝ (Fin (n + 1))) i = (1 - r) * t₀ i + r * t i :=
    fun i => rfl
  simp only [SingularSimplex.affine_apply, hcoe, add_smul, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  module

/-- Barycentric coordinates in an affine simplex whose edge vectors out of the vertex `0` are
linearly independent are unique. -/
theorem eq_of_affine_eq_of_linearIndependent {n : ℕ} {a : Fin (n + 1) → F}
    (hli : LinearIndependent ℝ fun j : Fin n => a j.succ - a 0)
    {t t' : stdSimplex ℝ (Fin (n + 1))}
    (h : SingularSimplex.affine a t = SingularSimplex.affine a t') (k : Fin (n + 1)) :
    t k = t' k := by
  have h1 : ∑ k, t k • (a k - a 0) = ∑ k, t' k • (a k - a 0) := by
    rw [← affine_sub_const_eq_sum, ← affine_sub_const_eq_sum, h]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, sub_self, smul_zero, smul_zero, zero_add,
    zero_add] at h1
  have h2 : ∑ j : Fin n, (t j.succ - t' j.succ) • (a j.succ - a 0) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  have h3 := Fintype.linearIndependent_iff.1 hli _ h2
  have h4 : ∀ j : Fin n, t j.succ = t' j.succ := fun j => sub_eq_zero.1 (h3 j)
  have h5 : t 0 = t' 0 := by
    have e := stdSimplex.sum_eq_one t
    have e' := stdSimplex.sum_eq_one t'
    rw [Fin.sum_univ_succ] at e e'
    simp only [h4] at e
    linarith
  exact Fin.cases h5 h4 k

end Affine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **A simplex which is affine in differentiable coordinates represents the orientation.**
Let `g` be continuous on a neighbourhood `D` of the point `p` of a normed space `E₂`, with `p`
the only point of `D` over the interior point `g p` of `M`, and let `g`, read in the preferred
chart at `g p`, be differentiable at `p` with an invertible derivative `L`.  An affine
`n`-simplex in `D` with `p` in its open interior, read through `g`, with the sign `1` if `L`
carries its frame of edge vectors to a positive frame at `g p` and `-1` if to a negative one,
represents the orientation at `g p`. -/
theorem isLocalCycleAt_single_affineSimplexOn {o : Orientation I M} {n : ℕ}
    (hn : finrank ℝ E = n) {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {D : Set E₂} {g : E₂ → M} (hg : ContinuousOn g D) {p : E₂} (hD : D ∈ 𝓝 p)
    (hx : I.IsInteriorPoint (g p)) (hgp : ∀ q ∈ D, g q = g p → q = p) (L : E₂ ≃L[ℝ] E)
    (hL : HasFDerivAt (fun q => extChartAt I (g p) (g q)) (L : E₂ →L[ℝ] E) p)
    (a : Fin (n + 1) → E₂)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D)
    (t₀ : stdSimplex ℝ (Fin (n + 1))) (ht₀ : ∀ k, 0 < t₀ k)
    (h₀ : SingularSimplex.affine a t₀ = p)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (g p)))
    (hb : ∀ (i : Fin (finrank ℝ E)) (k : Fin (n + 1)), (k : ℕ) = i + 1 → b i = L (a k - a 0))
    (c : ℤ) (hc : b.orientation = o.toFun (g p) ∧ c = 1 ∨ b.orientation = -o.toFun (g p) ∧ c = -1) :
    IsLocalCycleAt o (Finsupp.single (affineSimplexOn hg a ha) c) (g p) := by
  subst hn
  set φ := extChartAt I (g p) with hφ
  -- the vertices are affinely independent, so `p` is not on the boundary of the simplex
  have hli : LinearIndependent ℝ fun j : Fin (finrank ℝ E) => a j.succ - a 0 := by
    have hbli : LinearIndependent ℝ
        (((L : E₂ →L[ℝ] E) : E₂ →ₗ[ℝ] E) ∘ fun j : Fin (finrank ℝ E) => a j.succ - a 0) := by
      have h := b.linearIndependent
      have hb' : ⇑b = fun j : Fin (finrank ℝ E) => L (a j.succ - a 0) :=
        funext fun j => hb j j.succ (Fin.val_succ j)
      rw [hb'] at h
      exact h
    exact LinearIndependent.of_comp _ hbli
  have hbd : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + 1)), (∃ i, t i = 0) →
      SingularSimplex.affine a t - p ≠ 0 := by
    rintro t ⟨i, hi⟩ ht
    have h1 := eq_of_affine_eq_of_linearIndependent hli ((sub_eq_zero.1 ht).trans h₀.symm) i
    rw [hi] at h1
    exact (ht₀ i).ne h1
  -- a bound for the simplex
  have hR : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + 1)),
      ‖SingularSimplex.affine a t - p‖ ≤ ∑ k, ‖a k - p‖ := by
    intro t
    rw [affine_sub_const_eq_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (stdSimplex.zero_le t k)]
    exact mul_le_of_le_one_left (norm_nonneg _) (stdSimplex.le_one t k)
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + 1)),
      ‖SingularSimplex.affine a t - p‖ ≤ R :=
    ⟨∑ k, ‖a k - p‖ + 1, by positivity, fun t => (hR t).trans (le_add_of_nonneg_right zero_le_one)⟩
  -- the derivative controls the chart near `p`
  set N := ‖(L.symm : E →L[ℝ] E₂)‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hNL : ∀ v : E₂, ‖v‖ ≤ N * ‖L v‖ := fun v => by
    have h1 := (L.symm : E →L[ℝ] E₂).le_opNorm (L v)
    simpa using h1
  set ε := 1 / (N + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεN : ε * N < 1 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have hder : ∀ᶠ q in 𝓝 p, ‖φ (g q) - φ (g p) - L (q - p)‖ ≤ ε * ‖q - p‖ :=
    hL.isLittleO.def hε0
  have hsrc : ∀ᶠ q in 𝓝 p, g q ∈ φ.source :=
    (hg.continuousAt hD).preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (g p))
  have htgt : φ.target ∈ 𝓝 (φ (g p)) :=
    mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1 (hder.and hsrc)
  obtain ⟨ρ, hρ, hρt⟩ := Metric.mem_nhds_iff.1 htgt
  obtain ⟨s, hs0, hs1, hsδ, hsρ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s * R < δ ∧
      s * R * (‖(L : E₂ →L[ℝ] E)‖ + ε) < ρ := by
    have hLε : 0 < ‖(L : E₂ →L[ℝ] E)‖ + ε := by positivity
    have hm0 : 0 < min δ (ρ / (‖(L : E₂ →L[ℝ] E)‖ + ε)) := lt_min hδ (div_pos hρ hLε)
    have h1 : min 1 (min δ (ρ / (‖(L : E₂ →L[ℝ] E)‖ + ε)) / (2 * R)) * R ≤
        min δ (ρ / (‖(L : E₂ →L[ℝ] E)‖ + ε)) / 2 := by
      calc _ ≤ min δ (ρ / (‖(L : E₂ →L[ℝ] E)‖ + ε)) / (2 * R) * R :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le
        _ = min δ (ρ / (‖(L : E₂ →L[ℝ] E)‖ + ε)) / 2 := by field_simp
    have h2 : min δ (ρ / (‖(L : E₂ →L[ℝ] E)‖ + ε)) * (‖(L : E₂ →L[ℝ] E)‖ + ε) ≤ ρ := by
      calc _ ≤ ρ / (‖(L : E₂ →L[ℝ] E)‖ + ε) * (‖(L : E₂ →L[ℝ] E)‖ + ε) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hLε.le
        _ = ρ := by field_simp
    refine ⟨min 1 (min δ (ρ / (‖(L : E₂ →L[ℝ] E)‖ + ε)) / (2 * R)),
      lt_min one_pos (by positivity), min_le_left _ _, ?_, ?_⟩
    · linarith [min_le_left δ (ρ / (‖(L : E₂ →L[ℝ] E)‖ + ε))]
    · nlinarith
  have hdist : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + 1)),
      dist (p + s • (SingularSimplex.affine a t - p)) p < δ := by
    intro t
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le]
    exact (mul_le_mul_of_nonneg_left (hR t) hs0.le).trans_lt hsδ
  -- first homotopy: the simplex shrinks towards `p` by the factor `s`
  have hP₁D : ∀ q : stdSimplex ℝ (Fin (finrank ℝ E + 1)) × unitInterval,
      p + (1 - (q.2 : ℝ) * (1 - s)) • (SingularSimplex.affine a q.1 - p) ∈ D := by
    intro q
    have h0 : 0 ≤ 1 - (q.2 : ℝ) * (1 - s) := by nlinarith [q.2.2.1, q.2.2.2]
    have h1 : 1 - (q.2 : ℝ) * (1 - s) ≤ 1 := by nlinarith [q.2.2.1, q.2.2.2]
    obtain ⟨t', ht'⟩ := exists_affine_eq_add_smul_sub a t₀ q.1 h0 h1
    rw [h₀] at ht'
    rw [← ht']
    exact ha t'
  let H₁ : C(stdSimplex ℝ (Fin (finrank ℝ E + 1)) × unitInterval, M) :=
    ⟨fun q => g (p + (1 - (q.2 : ℝ) * (1 - s)) • (SingularSimplex.affine a q.1 - p)),
      hg.comp_continuous (by fun_prop) hP₁D⟩
  have hH₁ : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + 1)), (∃ i, t i = 0) →
      ∀ r, H₁ (t, r) ∈ ({g p}ᶜ : Set M) := by
    intro t ht r hr
    have h1 := hgp _ (hP₁D (t, r)) hr
    have h2 : 0 < 1 - (r : ℝ) * (1 - s) := by nlinarith [r.2.1, r.2.2]
    rw [add_eq_left, smul_eq_zero] at h1
    exact hbd t ht (h1.resolve_left h2.ne')
  let σ₁ : C(stdSimplex ℝ (Fin (finrank ℝ E + 1)), M) := H₁.comp ⟨fun t => (t, 1), by fun_prop⟩
  have hσ₁ : ∀ t, σ₁ t = g (p + s • (SingularSimplex.affine a t - p)) := by
    intro t
    change g (p + (1 - ((1 : unitInterval) : ℝ) * (1 - s)) • (SingularSimplex.affine a t - p)) = _
    rw [Set.Icc.coe_one, one_mul, sub_sub_cancel]
  have hom₁ : HomologousRel {g p}ᶜ (Finsupp.single (affineSimplexOn hg a ha) (1 : ℤ))
      (Finsupp.single (SingularSimplex.ofMap σ₁) 1) := by
    refine homologousRel_single_ofMap_of_homotopy _ H₁ hH₁ (fun t => ?_) (fun t => rfl)
    change g (SingularSimplex.affine a t) =
      g (p + (1 - ((0 : unitInterval) : ℝ) * (1 - s)) • (SingularSimplex.affine a t - p))
    rw [Set.Icc.coe_zero, zero_mul, sub_zero, one_smul, add_sub_cancel]
  -- the shrunk simplex lies in the chart domain, where the derivative controls it
  have hsrc₁ : ∀ t, σ₁ t ∈ φ.source := fun t => by
    rw [hσ₁]
    exact (hδp (hdist t)).2
  have hrem : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + 1)),
      ‖φ (σ₁ t) - φ (g p) - s • L (SingularSimplex.affine a t - p)‖ ≤
        ε * s * ‖SingularSimplex.affine a t - p‖ := by
    intro t
    have h1 := (hδp (hdist t)).1
    rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_of_nonneg hs0.le, ← mul_assoc] at h1
    rw [hσ₁]
    exact h1
  have hφσ : Continuous fun t : stdSimplex ℝ (Fin (finrank ℝ E + 1)) => φ (σ₁ t) :=
    (continuousOn_extChartAt (I := I) (g p)).comp_continuous σ₁.continuous hsrc₁
  -- second homotopy: in the chart, straight to the affine simplex of the derivative
  have hQ : ∀ (t : stdSimplex ℝ (Fin (finrank ℝ E + 1))) (r : unitInterval),
      (1 - (r : ℝ)) • φ (σ₁ t) + (r : ℝ) • (φ (g p) + s • L (SingularSimplex.affine a t - p)) -
        φ (g p) = s • L (SingularSimplex.affine a t - p) +
          (1 - (r : ℝ)) • (φ (σ₁ t) - φ (g p) - s • L (SingularSimplex.affine a t - p)) := by
    intro t r
    module
  have hQtgt : ∀ q : stdSimplex ℝ (Fin (finrank ℝ E + 1)) × unitInterval,
      (1 - (q.2 : ℝ)) • φ (σ₁ q.1) +
        (q.2 : ℝ) • (φ (g p) + s • L (SingularSimplex.affine a q.1 - p)) ∈ φ.target := by
    intro q
    refine hρt ?_
    rw [Metric.mem_ball, dist_eq_norm, hQ]
    have h1 : ‖s • L (SingularSimplex.affine a q.1 - p)‖ ≤ s * (‖(L : E₂ →L[ℝ] E)‖ * R) := by
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      exact mul_le_mul_of_nonneg_left (((L : E₂ →L[ℝ] E).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hR q.1) (norm_nonneg _))) hs0.le
    have h2 : ‖(1 - (q.2 : ℝ)) •
        (φ (σ₁ q.1) - φ (g p) - s • L (SingularSimplex.affine a q.1 - p))‖ ≤ ε * s * R := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 q.2.2.2)]
      calc _ ≤ 1 * (ε * s * ‖SingularSimplex.affine a q.1 - p‖) :=
            mul_le_mul (by linarith [q.2.2.1]) (hrem q.1) (norm_nonneg _) zero_le_one
        _ ≤ ε * s * R := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left (hR q.1) (by positivity)
    calc _ ≤ s * (‖(L : E₂ →L[ℝ] E)‖ * R) + ε * s * R :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = s * R * (‖(L : E₂ →L[ℝ] E)‖ + ε) := by ring
      _ < ρ := hsρ
  have hQcont : Continuous fun q : stdSimplex ℝ (Fin (finrank ℝ E + 1)) × unitInterval =>
      (1 - (q.2 : ℝ)) • φ (σ₁ q.1) +
        (q.2 : ℝ) • (φ (g p) + s • L (SingularSimplex.affine a q.1 - p)) := by
    have h1 : Continuous fun q : stdSimplex ℝ (Fin (finrank ℝ E + 1)) × unitInterval =>
        φ (σ₁ q.1) := hφσ.comp continuous_fst
    have h2 : Continuous fun q : stdSimplex ℝ (Fin (finrank ℝ E + 1)) × unitInterval =>
        (q.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    have h3 : Continuous fun q : stdSimplex ℝ (Fin (finrank ℝ E + 1)) × unitInterval =>
        L (SingularSimplex.affine a q.1 - p) :=
      L.continuous.comp (((SingularSimplex.affine a).continuous.comp continuous_fst).sub
        continuous_const)
    exact ((continuous_const.sub h2).smul h1).add (h2.smul (continuous_const.add (h3.const_smul s)))
  let H₂ : C(stdSimplex ℝ (Fin (finrank ℝ E + 1)) × unitInterval, M) :=
    ⟨fun q => φ.symm ((1 - (q.2 : ℝ)) • φ (σ₁ q.1) +
      (q.2 : ℝ) • (φ (g p) + s • L (SingularSimplex.affine a q.1 - p))),
      (continuousOn_extChartAt_symm (I := I) (g p)).comp_continuous hQcont hQtgt⟩
  have hH₂ : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + 1)), (∃ i, t i = 0) →
      ∀ r, H₂ (t, r) ∈ ({g p}ᶜ : Set M) := by
    intro t ht r hr
    have h1 : (1 - (r : ℝ)) • φ (σ₁ t) +
        (r : ℝ) • (φ (g p) + s • L (SingularSimplex.affine a t - p)) = φ (g p) := by
      rw [← φ.right_inv (hQtgt (t, r))]
      exact congrArg φ hr
    have h2 := hQ t r
    rw [h1, sub_self] at h2
    have h3 : s * ‖L (SingularSimplex.affine a t - p)‖ ≤
        ε * s * ‖SingularSimplex.affine a t - p‖ := by
      have h4 : s • L (SingularSimplex.affine a t - p) = -((1 - (r : ℝ)) •
          (φ (σ₁ t) - φ (g p) - s • L (SingularSimplex.affine a t - p))) :=
        eq_neg_of_add_eq_zero_left h2.symm
      calc s * ‖L (SingularSimplex.affine a t - p)‖
          = ‖s • L (SingularSimplex.affine a t - p)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs0.le]
        _ = (1 - (r : ℝ)) *
            ‖φ (σ₁ t) - φ (g p) - s • L (SingularSimplex.affine a t - p)‖ := by
            rw [congrArg norm h4, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 r.2.2)]
        _ ≤ 1 * (ε * s * ‖SingularSimplex.affine a t - p‖) :=
            mul_le_mul (by linarith [r.2.1]) (hrem t) (norm_nonneg _) zero_le_one
        _ = ε * s * ‖SingularSimplex.affine a t - p‖ := one_mul _
    have h5 := mul_le_mul_of_nonneg_left (hNL (SingularSimplex.affine a t - p))
      (mul_nonneg hε0.le hs0.le)
    have h6 : ‖L (SingularSimplex.affine a t - p)‖ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have h7 : 0 < s * ‖L (SingularSimplex.affine a t - p)‖ * (1 - ε * N) :=
        mul_pos (mul_pos hs0 hpos) (by linarith)
      nlinarith
    have h8 : ‖SingularSimplex.affine a t - p‖ ≤ 0 := by
      have := hNL (SingularSimplex.affine a t - p)
      nlinarith
    exact hbd t ht (norm_le_zero_iff.1 h8)
  let τ : C(stdSimplex ℝ (Fin (finrank ℝ E + 1)), M) := H₂.comp ⟨fun t => (t, 1), by fun_prop⟩
  have hom₂ : HomologousRel {g p}ᶜ (Finsupp.single (SingularSimplex.ofMap σ₁) (1 : ℤ))
      (Finsupp.single (SingularSimplex.ofMap τ) 1) := by
    refine homologousRel_single_ofMap_of_homotopy _ H₂ hH₂ (fun t => ?_) (fun t => rfl)
    change σ₁ t = φ.symm ((1 - ((0 : unitInterval) : ℝ)) • φ (σ₁ t) +
      ((0 : unitInterval) : ℝ) • (φ (g p) + s • L (SingularSimplex.affine a t - p)))
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact (φ.left_inv (hsrc₁ t)).symm
  -- the affine simplex of the derivative and its frame
  have haff' : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + 1)),
      SingularSimplex.affine (fun k => φ (g p) + s • L (a k - p)) t =
        φ (g p) + s • L (SingularSimplex.affine a t - p) := fun t =>
    affine_add_smul_map_sub a p ((L : E₂ →L[ℝ] E) : E₂ →ₗ[ℝ] E) (φ (g p)) s t
  have hτ : ∀ t, τ t = φ.symm (SingularSimplex.affine (fun k => φ (g p) + s • L (a k - p)) t) := by
    intro t
    change φ.symm ((1 - ((1 : unitInterval) : ℝ)) • φ (σ₁ t) +
      ((1 : unitInterval) : ℝ) • (φ (g p) + s • L (SingularSimplex.affine a t - p))) = _
    rw [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul, haff']
  have htgt' : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + 1)),
      SingularSimplex.affine (fun k => φ (g p) + s • L (a k - p)) t ∈ φ.target := by
    intro t
    have h1 := hQtgt (t, 1)
    simp only [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul] at h1
    rw [haff']
    exact h1
  have hor : (b.unitsSMul fun _ => Units.mk0 s hs0.ne').orientation = b.orientation := by
    rw [Basis.orientation_unitsSMul]
    refine Module.Ray.units_smul_of_pos _ ?_ _
    simp only [Finset.prod_const, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_mk0]
    positivity
  obtain ⟨w, u, hu, hw⟩ := ((hom₁.trans hom₂).symm).zsmul c
  refine ⟨fun k => φ (g p) + s • L (a k - p), b.unitsSMul fun _ => Units.mk0 s hs0.ne', t₀,
    SingularSimplex.ofMap τ, w, u, c, ?_, ?_, ht₀, ?_, fun t => ⟨htgt' t, ?_⟩, hu, ?_⟩
  · intro i k hk
    rw [Basis.unitsSMul_apply, hb i k hk, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub,
      sub_sub_sub_cancel_right]
    rfl
  · rw [hor]
    exact hc
  · have h1 := haff' t₀
    rw [h₀, sub_self, map_zero, smul_zero, add_zero] at h1
    exact h1
  · change SingularSimplex.toMap (SingularSimplex.ofMap τ) t = _
    rw [SingularSimplex.toMap_ofMap, hτ]
    rfl
  · rw [hw, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]

end Manifold
