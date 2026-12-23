/-
Existence of a chart at a crossing of a diagram over a triangulated surface.
-/
import Canon.Lemmas.QuantumTrace.Unique.DiagramCrossing
import Canon.Lemmas.QuantumTrace.Unique.CollarJunction

/-!
# Existence of charts at the crossings of a diagram

At every crossing of a diagram of a stated tangle over a triangulated surface, all of whose
curves lie in one face, there is a chart of the plane of barycentric coordinates in which the
two branches of the crossing are the two coordinate axes (`Skein.IsCrossingChart`).  The chart
is the *corner map* `(u, v) ↦ γ₁ (τ₁ + c u) + γ₂ (τ₂ ± c v) - γ₁ τ₁` of the two branches, for a
small speed `c`.

## Main definitions and results

* `Skein.exists_injOn_add_of_linearIndependent`: for two smooth curves with linearly independent
  velocities at the times `τ₁`, `τ₂`, the sum `(s, s') ↦ γ₁ s + γ₂ s'` is injective near
  `(τ₁, τ₂)`.
* `Skein.cornerChart`, `Skein.fderiv_cornerChart_apply`, `Skein.planeJac_cornerChart`: the corner
  map of two curves of barycentric coordinates, its derivative and its Jacobian.
* `Skein.IsTangleDiagram.mem_Ioo_of_crossing`: a crossing of a diagram is not at an end of an
  arc.
* `Skein.IsTangleDiagram.exists_forall_dist_lt_imp_sameParam`: near the point of a crossing
  there are only the two branches of the crossing.
* `Skein.IsTangleDiagram.exists_isCrossingChart`: the chart at a crossing, with a positive
  Jacobian.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

/-! ### The corner map of two curves of barycentric coordinates -/

section Corner

variable {γ₁ γ₂ : ℝ → Fin 3 → ℝ} {τ₁ τ₂ : ℝ}

/-- Two smooth curves with linearly independent velocities at the times `τ₁`, `τ₂`: the sum
`(s, s') ↦ γ₁ s + γ₂ s'` is injective near `(τ₁, τ₂)`. -/
theorem exists_injOn_add_of_linearIndependent (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂)
    (hli : LinearIndependent ℝ ![deriv γ₁ τ₁, deriv γ₂ τ₂]) :
    ∃ ε > 0, ∀ s s' r r' : ℝ, |s - τ₁| < ε → |s' - τ₂| < ε → |r - τ₁| < ε → |r' - τ₂| < ε →
      γ₁ s + γ₂ s' = γ₁ r + γ₂ r' → s = r ∧ s' = r' := by
  set L : ℝ × ℝ →L[ℝ] Fin 3 → ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (deriv γ₁ τ₁)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv γ₂ τ₂)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hK : HasStrictFDerivAt (fun p : ℝ × ℝ => γ₁ p.1 + γ₂ p.2) L (τ₁, τ₂) := by
    have e₁ : HasStrictDerivAt γ₁ (deriv γ₁ τ₁) τ₁ := h₁.contDiffAt.hasStrictDerivAt (by simp)
    have e₂ : HasStrictDerivAt γ₂ (deriv γ₂ τ₂) τ₂ := h₂.contDiffAt.hasStrictDerivAt (by simp)
    exact (e₁.hasStrictFDerivAt.comp (τ₁, τ₂) hasStrictFDerivAt_fst).add
      (e₂.hasStrictFDerivAt.comp (τ₁, τ₂) hasStrictFDerivAt_snd)
  have hker : LinearMap.ker (L : ℝ × ℝ →ₗ[ℝ] Fin 3 → ℝ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    have h := LinearIndependent.pair_iff.1 hli a b (by simpa [hL] using hab)
    exact Prod.ext h.1 h.2
  obtain ⟨C, hC, hanti⟩ := (L : ℝ × ℝ →ₗ[ℝ] Fin 3 → ℝ).exists_antilipschitzWith hker
  have hc : (0 : NNReal) < (2 * C)⁻¹ := by positivity
  obtain ⟨t, ht, happ⟩ := hK.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨ε, hε, fun s s' r r' hs hs' hr hr' heq => ?_⟩
  have hp : ((s, s') : ℝ × ℝ) ∈ t := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hs, hs'⟩)
  have hq : ((r, r') : ℝ × ℝ) ∈ t := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hr, hr'⟩)
  have h1 := happ _ hp _ hq
  have h2 := hanti.le_mul_dist ((s, s') : ℝ × ℝ) (r, r')
  have h3 : ‖L ((s, s') - (r, r'))‖ ≤ ((2 * C)⁻¹ : NNReal) * ‖((s, s') : ℝ × ℝ) - (r, r')‖ := by
    have e : γ₁ s + γ₂ s' - (γ₁ r + γ₂ r') - L ((s, s') - (r, r')) = -L ((s, s') - (r, r')) := by
      rw [heq, sub_self, zero_sub]
    have h1' : ‖γ₁ s + γ₂ s' - (γ₁ r + γ₂ r') - L ((s, s') - (r, r'))‖ ≤
        ((2 * C)⁻¹ : NNReal) * ‖((s, s') : ℝ × ℝ) - (r, r')‖ := h1
    rwa [e, norm_neg] at h1'
  have h4 : dist ((s, s') : ℝ × ℝ) (r, r') = 0 := by
    have e : dist (L (s, s')) (L (r, r')) = ‖L ((s, s') - (r, r'))‖ := by
      rw [dist_eq_norm, map_sub]
    have h5 : dist ((s, s') : ℝ × ℝ) (r, r') ≤ C * (((2 * C)⁻¹ : NNReal) *
        dist ((s, s') : ℝ × ℝ) (r, r')) := by
      refine h2.trans ?_
      change (C : ℝ) * dist (L (s, s')) (L (r, r')) ≤ _
      rw [e, dist_eq_norm]
      exact mul_le_mul_of_nonneg_left h3 C.coe_nonneg
    have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast hC.ne'
    have e2 : (C : ℝ) * (((2 * C)⁻¹ : NNReal) * dist ((s, s') : ℝ × ℝ) (r, r')) =
        dist ((s, s') : ℝ × ℝ) (r, r') / 2 := by
      push_cast
      field_simp
    rw [e2] at h5
    linarith [dist_nonneg (x := ((s, s') : ℝ × ℝ)) (y := (r, r'))]
  have h6 := eq_of_dist_eq_zero h4
  exact ⟨congrArg Prod.fst h6, congrArg Prod.snd h6⟩

/-- The velocity of a smooth curve of barycentric coordinates lies in the plane of the vectors
with sum zero. -/
theorem deriv_sum_eq_zero {γ : ℝ → Fin 3 → ℝ} (h : ContDiff ℝ ∞ γ)
    (hs : ∀ τ, γ τ 0 + γ τ 1 + γ τ 2 = 1) (τ : ℝ) :
    deriv γ τ 0 + deriv γ τ 1 + deriv γ τ 2 = 0 := by
  have hd : HasDerivAt γ (deriv γ τ) τ := (h.differentiable (by simp)).differentiableAt.hasDerivAt
  have hi := hasDerivAt_pi.1 hd
  have h3 : HasDerivAt (fun s => γ s 0 + γ s 1 + γ s 2)
      (deriv γ τ 0 + deriv γ τ 1 + deriv γ τ 2) τ := ((hi 0).add (hi 1)).add (hi 2)
  have h4 : HasDerivAt (fun s => γ s 0 + γ s 1 + γ s 2) 0 τ := by
    simp only [hs]
    exact hasDerivAt_const τ 1
  exact h3.unique h4

/-- Two linearly independent velocities of curves of barycentric coordinates have a nonzero
determinant in the coordinates `1` and `2`. -/
theorem deriv_mul_deriv_sub_ne_zero (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂)
    (hs₁ : ∀ τ, γ₁ τ 0 + γ₁ τ 1 + γ₁ τ 2 = 1) (hs₂ : ∀ τ, γ₂ τ 0 + γ₂ τ 1 + γ₂ τ 2 = 1)
    (hli : LinearIndependent ℝ ![deriv γ₁ τ₁, deriv γ₂ τ₂]) :
    deriv γ₁ τ₁ 1 * deriv γ₂ τ₂ 2 - deriv γ₁ τ₁ 2 * deriv γ₂ τ₂ 1 ≠ 0 := by
  intro hD
  have ha := deriv_sum_eq_zero h₁ hs₁ τ₁
  have hb := deriv_sum_eq_zero h₂ hs₂ τ₂
  have e1 := LinearIndependent.pair_iff.1 hli (deriv γ₂ τ₂ 2) (-(deriv γ₁ τ₁ 2)) (by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination (deriv γ₂ τ₂ 2) * ha - (deriv γ₁ τ₁ 2) * hb - hD
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination hD
    · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring)
  have e2 := LinearIndependent.pair_iff.1 hli (deriv γ₂ τ₂ 1) (-(deriv γ₁ τ₁ 1)) (by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination (deriv γ₂ τ₂ 1) * ha - (deriv γ₁ τ₁ 1) * hb + hD
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -hD)
  have h2 : deriv γ₁ τ₁ 2 = 0 := neg_eq_zero.1 e1.2
  have h1 : deriv γ₁ τ₁ 1 = 0 := neg_eq_zero.1 e2.2
  have e3 := LinearIndependent.pair_iff.1 hli 1 0 (by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination ha - h1 - h2
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination h1
    · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination h2)
  exact one_ne_zero e3.1

/-- The *corner map* of two curves `γ₁`, `γ₂` of barycentric coordinates at the times `τ₁`,
`τ₂`, with the speeds `c₁`, `c₂`: the map `(u, v) ↦ γ₁ (τ₁ + c₁ u) + γ₂ (τ₂ + c₂ v) - γ₁ τ₁`.
Where the curves cross, at `γ₁ τ₁ = γ₂ τ₂`, it maps the two coordinate axes onto the two
curves. -/
def cornerChart (γ₁ γ₂ : ℝ → Fin 3 → ℝ) (τ₁ τ₂ c₁ c₂ : ℝ) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  γ₁ (τ₁ + c₁ * q.1) + γ₂ (τ₂ + c₂ * q.2) - γ₁ τ₁

/-- The corner map of two smooth curves is smooth. -/
theorem contDiff_cornerChart (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂) (τ₁ τ₂ c₁ c₂ : ℝ) :
    ContDiff ℝ ∞ (cornerChart γ₁ γ₂ τ₁ τ₂ c₁ c₂) := by
  unfold cornerChart
  fun_prop

/-- The derivative of the corner map of two smooth curves. -/
theorem fderiv_cornerChart_apply (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂)
    (τ₁ τ₂ c₁ c₂ : ℝ) (q w : ℝ × ℝ) :
    fderiv ℝ (cornerChart γ₁ γ₂ τ₁ τ₂ c₁ c₂) q w =
      (c₁ * w.1) • deriv γ₁ (τ₁ + c₁ * q.1) + (c₂ * w.2) • deriv γ₂ (τ₂ + c₂ * q.2) := by
  have a₁ : HasFDerivAt (fun q : ℝ × ℝ => τ₁ + c₁ * q.1) (c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul c₁).const_add τ₁
  have a₂ : HasFDerivAt (fun q : ℝ × ℝ => τ₂ + c₂ * q.2) (c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul c₂).const_add τ₂
  have d₁ : HasDerivAt γ₁ (deriv γ₁ (τ₁ + c₁ * q.1)) (τ₁ + c₁ * q.1) :=
    (h₁.differentiable (by simp)).differentiableAt.hasDerivAt
  have d₂ : HasDerivAt γ₂ (deriv γ₂ (τ₂ + c₂ * q.2)) (τ₂ + c₂ * q.2) :=
    (h₂.differentiable (by simp)).differentiableAt.hasDerivAt
  have hκ := ((d₁.hasFDerivAt.comp q a₁).add (d₂.hasFDerivAt.comp q a₂)).sub_const (γ₁ τ₁)
  have e : fderiv ℝ (cornerChart γ₁ γ₂ τ₁ τ₂ c₁ c₂) q = _ := hκ.fderiv
  rw [e]
  simp [smul_smul]

/-- The Jacobian of the corner map of two smooth curves. -/
theorem planeJac_cornerChart (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂)
    (τ₁ τ₂ c₁ c₂ : ℝ) (q : ℝ × ℝ) :
    planeJac (cornerChart γ₁ γ₂ τ₁ τ₂ c₁ c₂) q = c₁ * c₂ *
      (deriv γ₁ (τ₁ + c₁ * q.1) 1 * deriv γ₂ (τ₂ + c₂ * q.2) 2 -
        deriv γ₁ (τ₁ + c₁ * q.1) 2 * deriv γ₂ (τ₂ + c₂ * q.2) 1) := by
  simp only [planeJac, fderiv_cornerChart_apply h₁ h₂, mul_one, mul_zero, zero_smul, add_zero,
    zero_add, Pi.smul_apply, smul_eq_mul]
  ring

end Corner

/-! ### The curves of a diagram -/

section Diagram

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}
  {lam : Surface.IdealTriangulation S F E} {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ}
  {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}

/-- The curves of a diagram are smooth. -/
theorem IsTangleDiagram.contDiff_diagramCurve (hd : IsTangleDiagram lam g y f x)
    (k : Fin n ⊕ Fin m) : ContDiff ℝ ∞ (diagramCurve y x k) := by
  cases k with
  | inl i => exact contDiff_pi.2 (hd.isFaceLoop i).contDiff
  | inr j => exact contDiff_pi.2 (hd.isFaceStrand j).contDiff

/-- The barycentric coordinates of a point of a curve of a diagram add up to `1`. -/
theorem IsTangleDiagram.sum_diagramCurve (hd : IsTangleDiagram lam g y f x)
    (k : Fin n ⊕ Fin m) (τ : ℝ) :
    diagramCurve y x k τ 0 + diagramCurve y x k τ 1 + diagramCurve y x k τ 2 = 1 := by
  cases k with
  | inl i => exact (hd.isFaceLoop i).sum_eq τ
  | inr j => exact (hd.isFaceStrand j).sum_eq τ

/-- Two parameters of the curves of a diagram which are the same parameter of a curve, up to
the period of a closed curve, give the same point. -/
theorem IsTangleDiagram.diagramCurve_eq_of_sameParam (hd : IsTangleDiagram lam g y f x)
    {k k' : Fin n ⊕ Fin m} {τ τ' : ℝ} (h : KRel.SameParam k k' τ τ') :
    diagramCurve y x k τ = diagramCurve y x k' τ' := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · rfl
  · cases k with
    | inl i =>
      have hper : Function.Periodic (y i) 1 := (hd.isFaceLoop i).periodic
      have := hper.int_mul z τ
      rw [mul_one] at this
      exact this.symm
    | inr j => simp at hk

/-- A point of a curve of a diagram which is not an end of an arc has positive barycentric
coordinates. -/
theorem IsTangleDiagram.diagramCurve_pos (hd : IsTangleDiagram lam g y f x)
    {k : Fin n ⊕ Fin m} {τ : ℝ} (hk : k.isRight → τ ∈ Ioo (0 : ℝ) 1) (i : Fin 3) :
    0 < diagramCurve y x k τ i := by
  cases k with
  | inl i' => exact (hd.isFaceLoop i').pos τ i
  | inr j =>
    have hτ := hk rfl
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
    have hmem := (hd.isFaceStrand j).mem τ hτ'
    refine lt_of_le_of_ne (hmem.1.1 i) fun h0 => ?_
    rcases ((hd.isFaceStrand j).eq_zero_iff τ hτ').1 ⟨i, h0.symm⟩ with h | h
    · exact hτ.1.ne' h
    · exact hτ.2.ne h

/-- The time at the distance `d` from an end of the interval `[0, 1]`. -/
private def endTime (b : Bool) (d : ℝ) : ℝ := bif b then 1 - d else d

/-- **A crossing of a diagram is not at an end of an arc**: two ends of arcs at one point of a
side would run along the same collar line, and the curves would cross infinitely often. -/
theorem IsTangleDiagram.mem_Ioo_of_crossing [Subsingleton F] (hd : IsTangleDiagram lam g y f x)
    {j : Fin m} {k₂ : Fin n ⊕ Fin m} {τ₁ τ₂ : ℝ} (h₁ : τ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : τ₂ ∈ diagramDom n m k₂) (hne : ((Sum.inr j : Fin n ⊕ Fin m), τ₁) ≠ (k₂, τ₂))
    (heq : x j τ₁ = diagramCurve y x k₂ τ₂) : τ₁ ∈ Ioo (0 : ℝ) 1 := by
  by_contra hcon
  obtain ⟨b, hb⟩ : ∃ b, τ₁ = endParam b := by
    have h01 : τ₁ = 0 ∨ τ₁ = 1 := by
      by_contra h
      rw [not_or] at h
      exact hcon ⟨lt_of_le_of_ne h₁.1 (Ne.symm h.1), lt_of_le_of_ne h₁.2 h.2⟩
    rcases h01 with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨k, t, c, δ, hc, hδ, hcol⟩ := hd.collar j b
  have hp : x j τ₁ = Surface.collarPoint k t 0 := by
    have h := hcol τ₁ h₁ (by rw [hb, sub_self, abs_zero]; exact hδ.le)
    rw [h, hb, sub_self, abs_zero, mul_zero]
  have hz : diagramCurve y x k₂ τ₂ (k + 2) = 0 := by
    rw [← heq, hp, Surface.collarPoint_add_two]
  cases k₂ with
  | inl i => exact ((hd.isFaceLoop i).pos τ₂ (k + 2)).ne' hz
  | inr j' =>
    have h₂' : τ₂ ∈ Icc (0 : ℝ) 1 := h₂
    obtain ⟨b', hb'⟩ : ∃ b', τ₂ = endParam b' := by
      rcases ((hd.isFaceStrand j').eq_zero_iff τ₂ h₂').1 ⟨k + 2, hz⟩ with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨k', t', c', δ', hc', hδ', hcol'⟩ := hd.collar j' b'
    have hp' : x j' τ₂ = Surface.collarPoint k' t' 0 := by
      have h := hcol' τ₂ h₂' (by rw [hb', sub_self, abs_zero]; exact hδ'.le)
      rw [h, hb', sub_self, abs_zero, mul_zero]
    have hpp : Surface.collarPoint k t 0 = Surface.collarPoint k' t' 0 := by
      rw [← hp, ← hp']
      exact heq
    have hmem : Surface.collarPoint k t 0 ∈ Surface.idealTriangle :=
      hp ▸ (hd.isFaceStrand j).mem τ₁ h₁
    have ht' := (Surface.collarPoint_zero_mem_idealTriangle_iff k').1 (hpp ▸ hmem)
    have hkk : k = k' := by
      by_contra hkk
      have h0 : Surface.collarPoint k' t' 0 (k + 2) = 0 := by
        rw [← hpp, Surface.collarPoint_add_two]
      have key : ∀ a b : Fin 3, a ≠ b → a + 2 = b ∨ a + 2 = b + 1 := by decide
      rcases key k k' hkk with h | h
      · rw [h, Surface.collarPoint_self] at h0
        linarith [ht'.2]
      · rw [h, Surface.collarPoint_add_one] at h0
        linarith [ht'.1]
    subst hkk
    have htt : t = t' := by
      have h := congrFun hpp k
      rw [Surface.collarPoint_self, Surface.collarPoint_self] at h
      linarith
    subst htt
    -- the points of the common collar line near the side are crossings
    have hs₀ : 0 < min (min (c * δ) (c' * δ')) (min (c / 2) (c' / 2)) :=
      lt_min (lt_min (mul_pos hc hδ) (mul_pos hc' hδ')) (lt_min (half_pos hc) (half_pos hc'))
    have htime : ∀ (b : Bool) (d : ℝ), 0 ≤ d → d ≤ 1 / 2 →
        endTime b d ∈ Icc (0 : ℝ) 1 ∧ |endTime b d - endParam b| = d := by
      intro b d hd0 hd1
      cases b
      · refine ⟨⟨hd0, by change d ≤ 1; linarith⟩, ?_⟩
        change |d - 0| = d
        rw [sub_zero, abs_of_nonneg hd0]
      · refine ⟨⟨by change 0 ≤ 1 - d; linarith, by change 1 - d ≤ 1; linarith⟩, ?_⟩
        change |1 - d - 1| = d
        rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hd0]
    have hsub : (fun s : ℝ => (f j, Surface.collarPoint k t s)) ''
        Ioo 0 (min (min (c * δ) (c' * δ')) (min (c / 2) (c' / 2))) ⊆
          diagramCrossings g y f x := by
      rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      have hsc : s / c < δ ∧ s / c < 1 / 2 := by
        constructor
        · rw [div_lt_iff₀ hc]
          linarith [hs1.trans_le ((min_le_left _ _).trans (min_le_left _ _))]
        · rw [div_lt_iff₀ hc]
          linarith [hs1.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
      have hsc' : s / c' < δ' ∧ s / c' < 1 / 2 := by
        constructor
        · rw [div_lt_iff₀ hc']
          linarith [hs1.trans_le ((min_le_left _ _).trans (min_le_right _ _))]
        · rw [div_lt_iff₀ hc']
          linarith [hs1.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
      obtain ⟨hσ, hσd⟩ := htime b (s / c) (div_nonneg hs0.le hc.le) hsc.2.le
      obtain ⟨hσ', hσd'⟩ := htime b' (s / c') (div_nonneg hs0.le hc'.le) hsc'.2.le
      have e : x j (endTime b (s / c)) = Surface.collarPoint k t s := by
        rw [hcol _ hσ (by rw [hσd]; exact hsc.1.le), hσd, mul_div_cancel₀ _ hc.ne']
      have e' : x j' (endTime b' (s / c')) = Surface.collarPoint k t s := by
        rw [hcol' _ hσ' (by rw [hσd']; exact hsc'.1.le), hσd', mul_div_cancel₀ _ hc'.ne']
      refine ⟨Sum.inr j, Sum.inr j', endTime b (s / c), endTime b' (s / c'), hσ, hσ', ?_, ?_, ?_⟩
      · intro hEq
        have hj : j = j' := Sum.inr_injective (congrArg Prod.fst hEq)
        have hτ : endTime b (s / c) = endTime b' (s / c') := congrArg Prod.snd hEq
        subst hj
        have hbb : b ≠ b' := by
          rintro rfl
          exact hne (by rw [hb, hb'])
        have h1 := div_pos hs0 hc
        have h2 := div_pos hs0 hc'
        cases b <;> cases b' <;> simp only [endTime, cond_true, cond_false, ne_eq,
          not_true_eq_false, reduceCtorEq, not_false_eq_true] at hτ hbb
        · linarith [hsc.2, hsc'.2]
        · linarith [hsc.2, hsc'.2]
      · exact Prod.ext rfl e
      · exact Prod.ext (Subsingleton.elim _ _) e'
    have hinj : InjOn (fun s : ℝ => (f j, Surface.collarPoint k t s))
        (Ioo 0 (min (min (c * δ) (c' * δ')) (min (c / 2) (c' / 2)))) := by
      intro s _ s' _ hss
      have h := congrFun (congrArg Prod.snd hss) (k + 2)
      simpa only [Surface.collarPoint_add_two] using h
    exact ((Ioo_infinite hs₀).image hinj) (hd.finite.subset hsub)

/-- **The curves of a diagram near a crossing.**  Near the point of a crossing of a diagram
there are only the two branches of the crossing: a point of a curve of the diagram that is close
to the crossing has its parameter close to one of the two times of the crossing, up to the
period of a closed curve. -/
theorem IsTangleDiagram.exists_forall_dist_lt_imp_sameParam [Subsingleton F]
    (hd : IsTangleDiagram lam g y f x) {k₁ k₂ : Fin n ⊕ Fin m} {τ₁ τ₂ : ℝ}
    (h₁ : τ₁ ∈ diagramDom n m k₁) (h₂ : τ₂ ∈ diagramDom n m k₂) (hne : (k₁, τ₁) ≠ (k₂, τ₂))
    (heq : diagramCurve y x k₁ τ₁ = diagramCurve y x k₂ τ₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (k : Fin n ⊕ Fin m) (τ : ℝ), τ ∈ diagramDom n m k →
      dist (diagramCurve y x k τ) (diagramCurve y x k₁ τ₁) < δ →
      (∃ s, |s - τ₁| < ε ∧ KRel.SameParam k k₁ τ s) ∨
        ∃ s, |s - τ₂| < ε ∧ KRel.SameParam k k₂ τ s := by
  set Near : Fin n ⊕ Fin m → ℝ → Prop := fun k τ =>
    (∃ s, |s - τ₁| < ε ∧ KRel.SameParam k k₁ τ s) ∨
      ∃ s, |s - τ₂| < ε ∧ KRel.SameParam k k₂ τ s
  -- being near one of the two branches is an open condition
  have hopen : ∀ k, IsOpen {τ | Near k τ} := by
    intro k
    have key : ∀ (k' : Fin n ⊕ Fin m) (τ' : ℝ),
        IsOpen {τ | ∃ s, |s - τ'| < ε ∧ KRel.SameParam k k' τ s} := by
      intro k' τ'
      rw [Metric.isOpen_iff]
      rintro τ ⟨s, hs, hsp⟩
      refine ⟨ε - |s - τ'|, by linarith, fun σ hσ => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hσ
      refine ⟨s + (σ - τ), ?_, ?_⟩
      · calc |s + (σ - τ) - τ'| = |(s - τ') + (σ - τ)| := by ring_nf
          _ ≤ |s - τ'| + |σ - τ| := abs_add_le _ _
          _ < ε := by linarith
      · obtain ⟨hk, h | ⟨hl, z, hz⟩⟩ := hsp
        · exact ⟨hk, Or.inl (by rw [← h]; ring)⟩
        · exact ⟨hk, Or.inr ⟨hl, z, by rw [hz]; ring⟩⟩
    exact (key k₁ τ₁).union (key k₂ τ₂)
  -- a parameter in `[0, 1]` over the point of the crossing is one of the two branches
  have hnear : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      diagramCurve y x k τ = diagramCurve y x k₁ τ₁ → Near k τ := by
    intro k τ hτ hτp
    have hdom : ∀ τ' ∈ diagramDom n m k, diagramCurve y x k τ' = diagramCurve y x k₁ τ₁ →
        (k, τ') = (k₁, τ₁) ∨ (k, τ') = (k₂, τ₂) := by
      intro τ' hτ' h'
      rcases hd.double k k₁ k₂ τ' τ₁ τ₂ hτ' h₁ h₂ (Subsingleton.elim _ _)
        (Subsingleton.elim _ _) h' heq with h | h | h
      · exact Or.inl h
      · exact absurd h hne
      · exact Or.inr h
    have hof : ∀ τ' s : ℝ, KRel.SameParam k k τ s → τ' ∈ diagramDom n m k →
        diagramCurve y x k τ' = diagramCurve y x k₁ τ₁ → s = τ' → Near k τ := by
      intro τ' s hsp hτ' h' hs
      rcases hdom τ' hτ' h' with h | h
      · obtain ⟨hk, hτ₁⟩ := Prod.mk.inj h
        refine Or.inl ⟨τ₁, by simpa using hε, ?_⟩
        rw [← hk, ← hτ₁, ← hs]
        exact hsp
      · obtain ⟨hk, hτ₂⟩ := Prod.mk.inj h
        refine Or.inr ⟨τ₂, by simpa using hε, ?_⟩
        rw [← hk, ← hτ₂, ← hs]
        exact hsp
    by_cases hmem : τ ∈ diagramDom n m k
    · exact hof τ τ KRel.SameParam.rfl hmem hτp rfl
    · cases k with
      | inr j => exact absurd hτ hmem
      | inl i =>
        have hτ1 : τ = 1 := le_antisymm hτ.2 (not_lt.1 fun h => hmem ⟨hτ.1, h⟩)
        have h0 : diagramCurve y x (Sum.inl i) 0 = diagramCurve y x k₁ τ₁ := by
          rw [← hτp, hτ1]
          have h := (hd.isFaceLoop i).periodic 0
          rw [zero_add] at h
          exact h.symm
        exact hof 0 0 ⟨rfl, Or.inr ⟨rfl, -1, by rw [hτ1]; norm_num⟩⟩ ⟨le_rfl, zero_lt_one⟩ h0 rfl
  -- the bound for one curve, by compactness
  have hone : ∀ k, ∃ δ > 0, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (diagramCurve y x k τ) (diagramCurve y x k₁ τ₁) < δ → Near k τ := by
    intro k
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ∩ {τ | Near k τ}ᶜ) :=
      isCompact_Icc.inter_right (hopen k).isClosed_compl
    rcases (Icc (0 : ℝ) 1 ∩ {τ | Near k τ}ᶜ).eq_empty_or_nonempty with hemp | hne'
    · refine ⟨1, one_pos, fun τ hτ _ => ?_⟩
      by_contra hn
      have hmem : τ ∈ Icc (0 : ℝ) 1 ∩ {τ | Near k τ}ᶜ := ⟨hτ, hn⟩
      rw [hemp] at hmem
      exact hmem
    · have hcont : ContinuousOn
          (fun τ => dist (diagramCurve y x k τ) (diagramCurve y x k₁ τ₁))
          (Icc (0 : ℝ) 1 ∩ {τ | Near k τ}ᶜ) :=
        ((hd.contDiff_diagramCurve k).continuous.dist continuous_const).continuousOn
      obtain ⟨τ₀, hτ₀, hmin⟩ := hcomp.exists_isMinOn hne' hcont
      refine ⟨dist (diagramCurve y x k τ₀) (diagramCurve y x k₁ τ₁), ?_, fun τ hτ hlt => ?_⟩
      · exact lt_of_le_of_ne dist_nonneg fun h0 =>
          hτ₀.2 (hnear k τ₀ hτ₀.1 (dist_eq_zero.1 h0.symm))
      · by_contra hn
        exact absurd (hmin ⟨hτ, hn⟩) (not_le.2 hlt)
  choose δ hδ hP using hone
  refine ⟨Finset.univ.inf' ⟨k₁, Finset.mem_univ _⟩ δ,
    (Finset.lt_inf'_iff _).2 fun k _ => hδ k, fun k τ hτ hlt => ?_⟩
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := by
    cases k with
    | inl i => exact ⟨hτ.1, hτ.2.le⟩
    | inr j => exact hτ
  exact hP k τ hτ' (hlt.trans_le (Finset.inf'_le δ (Finset.mem_univ k)))

/-- **Existence of a chart at a crossing.**  At every crossing of a diagram all of whose curves
lie in one face, of the curve `k₁` at the time `τ₁` with the curve `k₂` at the time `τ₂`, there
is a chart in which the two branches are the coordinate axes; the first branch is run at a
positive speed and the Jacobian of the chart is positive on the square. -/
theorem IsTangleDiagram.exists_isCrossingChart [Subsingleton F]
    (hd : IsTangleDiagram lam g y f x) {k₁ k₂ : Fin n ⊕ Fin m} {τ₁ τ₂ : ℝ}
    (h₁ : τ₁ ∈ diagramDom n m k₁) (h₂ : τ₂ ∈ diagramDom n m k₂) (hne : (k₁, τ₁) ≠ (k₂, τ₂))
    (heq : diagramCurve y x k₁ τ₁ = diagramCurve y x k₂ τ₂) :
    ∃ (κ : ℝ × ℝ → Fin 3 → ℝ) (c₁ c₂ : ℝ), 0 < c₁ ∧ IsCrossingChart y x κ k₁ k₂ τ₁ τ₂ c₁ c₂ ∧
      ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-4 : ℝ) 4, 0 < planeJac κ (u, v) := by
  set γ₁ := diagramCurve y x k₁
  set γ₂ := diagramCurve y x k₂
  have hc₁ : ContDiff ℝ ∞ γ₁ := hd.contDiff_diagramCurve k₁
  have hc₂ : ContDiff ℝ ∞ γ₂ := hd.contDiff_diagramCurve k₂
  have hli : LinearIndependent ℝ ![deriv γ₁ τ₁, deriv γ₂ τ₂] :=
    hd.transverse k₁ k₂ τ₁ τ₂ h₁ h₂ hne (Subsingleton.elim _ _) heq
  -- the determinant of the two velocities and its sign
  set D : ℝ × ℝ → ℝ := fun p =>
    deriv γ₁ p.1 1 * deriv γ₂ p.2 2 - deriv γ₁ p.1 2 * deriv γ₂ p.2 1 with hD
  have hD0 : D (τ₁, τ₂) ≠ 0 := deriv_mul_deriv_sub_ne_zero hc₁ hc₂ (hd.sum_diagramCurve k₁)
    (hd.sum_diagramCurve k₂) hli
  have hDc : Continuous D := by
    have e₁ : Continuous (deriv γ₁) := hc₁.continuous_deriv (by simp)
    have e₂ : Continuous (deriv γ₂) := hc₂.continuous_deriv (by simp)
    have a : ∀ i, Continuous fun p : ℝ × ℝ => deriv γ₁ p.1 i := fun i =>
      (continuous_apply i).comp (e₁.comp continuous_fst)
    have b : ∀ i, Continuous fun p : ℝ × ℝ => deriv γ₂ p.2 i := fun i =>
      (continuous_apply i).comp (e₂.comp continuous_snd)
    exact ((a 1).mul (b 2)).sub ((a 2).mul (b 1))
  obtain ⟨σ, hσ, hσD⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * D (τ₁, τ₂) := by
    rcases lt_or_gt_of_ne hD0 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hev1 : ∀ᶠ p in 𝓝 (τ₁, τ₂), 0 < σ * D p :=
    (continuous_const.mul hDc).continuousAt.eventually (lt_mem_nhds hσD)
  -- the crossing is not at an end of an arc, so its point is in the open triangle
  have hint₁ : k₁.isRight → τ₁ ∈ Ioo (0 : ℝ) 1 := by
    intro hk
    cases k₁ with
    | inl i => simp at hk
    | inr j => exact hd.mem_Ioo_of_crossing h₁ h₂ hne heq
  have hint₂ : k₂.isRight → τ₂ ∈ Ioo (0 : ℝ) 1 := by
    intro hk
    cases k₂ with
    | inl i => simp at hk
    | inr j => exact hd.mem_Ioo_of_crossing h₂ h₁ (Ne.symm hne) heq.symm
  set K : ℝ × ℝ → Fin 3 → ℝ := fun p => γ₁ p.1 + γ₂ p.2 - γ₁ τ₁
  have hKc : Continuous K :=
    ((hc₁.continuous.comp continuous_fst).add (hc₂.continuous.comp continuous_snd)).sub
      continuous_const
  have hK0 : K (τ₁, τ₂) = γ₁ τ₁ := by
    change γ₁ τ₁ + γ₂ τ₂ - γ₁ τ₁ = γ₁ τ₁
    rw [← heq, add_sub_cancel_right]
  have hev2 : ∀ᶠ p in 𝓝 (τ₁, τ₂), ∀ i, 0 < K p i := by
    rw [eventually_all]
    intro i
    have hi : ContinuousAt (fun p => K p i) (τ₁, τ₂) :=
      ((continuous_apply i).comp hKc).continuousAt
    have h0 : 0 < K (τ₁, τ₂) i := by
      rw [hK0]
      exact hd.diagramCurve_pos hint₁ i
    exact hi.eventually (lt_mem_nhds h0)
  -- injectivity, and the other curves stay away
  obtain ⟨ε₀, hε₀, hinj⟩ := exists_injOn_add_of_linearIndependent hc₁ hc₂ hli
  obtain ⟨δ, hδ, hiso⟩ := hd.exists_forall_dist_lt_imp_sameParam h₁ h₂ hne heq hε₀
  have hev3 : ∀ᶠ p in 𝓝 (τ₁, τ₂), dist (K p) (γ₁ τ₁) < δ := by
    have hi : ContinuousAt (fun p => dist (K p) (γ₁ τ₁)) (τ₁, τ₂) :=
      (hKc.dist continuous_const).continuousAt
    have h0 : dist (K (τ₁, τ₂)) (γ₁ τ₁) < δ := by
      rw [hK0, dist_self]
      exact hδ
    exact hi.eventually (gt_mem_nhds h0)
  obtain ⟨ε₁, hε₁, hbox⟩ := Metric.mem_nhds_iff.1 (hev1.and (hev2.and hev3))
  -- the windows of the two branches
  have hwin : ∀ (k : Fin n ⊕ Fin m) (τ : ℝ), (k.isRight → τ ∈ Ioo (0 : ℝ) 1) →
      ∃ w > 0, k.isRight → 0 < τ - w ∧ τ + w < 1 := by
    intro k τ hk
    by_cases hr : k.isRight
    · have h := hk hr
      have hpos : 0 < min τ (1 - τ) := lt_min h.1 (by linarith [h.2])
      exact ⟨min τ (1 - τ) / 2, half_pos hpos, fun _ =>
        ⟨by linarith [min_le_left τ (1 - τ), h.1], by linarith [min_le_right τ (1 - τ), h.2]⟩⟩
    · exact ⟨1, one_pos, fun h => absurd h hr⟩
  obtain ⟨w₁, hw₁, hwin₁⟩ := hwin k₁ τ₁ hint₁
  obtain ⟨w₂, hw₂, hwin₂⟩ := hwin k₂ τ₂ hint₂
  -- the speed
  set c : ℝ := min (min ε₀ ε₁) (min w₁ w₂) / 5 with hc
  have hm : 0 < min (min ε₀ ε₁) (min w₁ w₂) := lt_min (lt_min hε₀ hε₁) (lt_min hw₁ hw₂)
  have hcpos : 0 < c := by positivity
  have h4ε₀ : 4 * c < ε₀ := by
    have := (min_le_left (min ε₀ ε₁) (min w₁ w₂)).trans (min_le_left ε₀ ε₁)
    rw [hc]; linarith
  have h4ε₁ : 4 * c < ε₁ := by
    have := (min_le_left (min ε₀ ε₁) (min w₁ w₂)).trans (min_le_right ε₀ ε₁)
    rw [hc]; linarith
  have h4w₁ : 4 * c < w₁ := by
    have := (min_le_right (min ε₀ ε₁) (min w₁ w₂)).trans (min_le_left w₁ w₂)
    rw [hc]; linarith
  have h4w₂ : 4 * c < w₂ := by
    have := (min_le_right (min ε₀ ε₁) (min w₁ w₂)).trans (min_le_right w₁ w₂)
    rw [hc]; linarith
  have hb₁ : ∀ u ∈ Icc (-4 : ℝ) 4, |τ₁ + c * u - τ₁| ≤ 4 * c := by
    intro u hu
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hcpos, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 hu) hcpos.le
  have hb₂ : ∀ v ∈ Icc (-4 : ℝ) 4, |τ₂ + σ * c * v - τ₂| ≤ 4 * c := by
    intro v hv
    rw [add_sub_cancel_left, abs_mul, abs_mul, hσabs, one_mul, abs_of_pos hcpos, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 hv) hcpos.le
  have hmem : ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-4 : ℝ) 4,
      ((τ₁ + c * u, τ₂ + σ * c * v) : ℝ × ℝ) ∈ Metric.ball ((τ₁, τ₂) : ℝ × ℝ) ε₁ := by
    intro u hu v hv
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨(hb₁ u hu).trans_lt h4ε₁, (hb₂ v hv).trans_lt h4ε₁⟩
  have hσc : σ * c ≠ 0 := by
    rcases hσ with rfl | rfl
    · rw [one_mul]; exact hcpos.ne'
    · rw [neg_one_mul]; exact (neg_neg_of_pos hcpos).ne
  have hjac : ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-4 : ℝ) 4,
      0 < planeJac (cornerChart γ₁ γ₂ τ₁ τ₂ c (σ * c)) (u, v) := by
    intro u hu v hv
    rw [planeJac_cornerChart hc₁ hc₂]
    have h := (hbox (hmem u hu v hv)).1
    have e : c * (σ * c) * (deriv γ₁ (τ₁ + c * u) 1 * deriv γ₂ (τ₂ + σ * c * v) 2 -
        deriv γ₁ (τ₁ + c * u) 2 * deriv γ₂ (τ₂ + σ * c * v) 1) =
          c * c * (σ * D (τ₁ + c * u, τ₂ + σ * c * v)) := by
      rw [hD]
      ring
    rw [e]
    exact mul_pos (mul_pos hcpos hcpos) h
  refine ⟨cornerChart γ₁ γ₂ τ₁ τ₂ c (σ * c), c, σ * c, hcpos, ?_, hjac⟩
  refine
    { mem₁ := h₁
      mem₂ := h₂
      ne := hne
      speed_ne := hcpos.ne'
      speed := by
        rcases hσ with rfl | rfl
        · exact Or.inl (one_mul c)
        · exact Or.inr (neg_one_mul c)
      contDiff := contDiff_cornerChart hc₁ hc₂ _ _ _ _
      injOn := ?_
      pos := fun u hu v hv i => (hbox (hmem u hu v hv)).2.1 i
      sum_eq := ?_
      axis₁ := ?_
      axis₂ := ?_
      window₁ := ?_
      window₂ := ?_
      column := ?_ }
  · rintro ⟨u, v⟩ ⟨hu, hv⟩ ⟨u', v'⟩ ⟨hu', hv'⟩ h
    have h' : γ₁ (τ₁ + c * u) + γ₂ (τ₂ + σ * c * v) = γ₁ (τ₁ + c * u') + γ₂ (τ₂ + σ * c * v') :=
      sub_left_injective h
    obtain ⟨e₁, e₂⟩ := hinj _ _ _ _ ((hb₁ u hu).trans_lt h4ε₀) ((hb₂ v hv).trans_lt h4ε₀)
      ((hb₁ u' hu').trans_lt h4ε₀) ((hb₂ v' hv').trans_lt h4ε₀) h'
    exact Prod.ext (mul_left_cancel₀ hcpos.ne' (add_left_cancel e₁))
      (mul_left_cancel₀ hσc (add_left_cancel e₂))
  · intro u _ v _
    have e₁ := hd.sum_diagramCurve k₁ (τ₁ + c * u)
    have e₂ := hd.sum_diagramCurve k₂ (τ₂ + σ * c * v)
    have e₃ := hd.sum_diagramCurve k₁ τ₁
    simp only [cornerChart, Pi.add_apply, Pi.sub_apply]
    linarith
  · intro u _
    change γ₁ (τ₁ + c * u) + γ₂ (τ₂ + σ * c * 0) - γ₁ τ₁ = γ₁ (τ₁ + c * u)
    rw [mul_zero, add_zero, ← heq, add_sub_cancel_right]
  · intro v _
    change γ₁ (τ₁ + c * 0) + γ₂ (τ₂ + σ * c * v) - γ₁ τ₁ = γ₂ (τ₂ + σ * c * v)
    rw [mul_zero, add_zero, add_sub_cancel_left]
  · intro hk
    rw [abs_of_pos hcpos]
    have h := hwin₁ hk
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro hk
    rw [abs_mul, hσabs, one_mul, abs_of_pos hcpos]
    have h := hwin₂ hk
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro k τ hτ u hu v hv hκ
    have hκ' : diagramCurve y x k τ =
        γ₁ (τ₁ + c * u) + γ₂ (τ₂ + σ * c * v) - γ₁ τ₁ := hκ
    have hdist : dist (diagramCurve y x k τ) (γ₁ τ₁) < δ := by
      rw [hκ']
      exact (hbox (hmem u hu v hv)).2.2
    have hτ₁ : |τ₁ - τ₁| < ε₀ := by rw [sub_self, abs_zero]; exact hε₀
    have hτ₂ : |τ₂ - τ₂| < ε₀ := by rw [sub_self, abs_zero]; exact hε₀
    rcases hiso k τ hτ hdist with ⟨s, hs, hsp⟩ | ⟨s, hs, hsp⟩
    · have e : diagramCurve y x k τ = γ₁ s := hd.diagramCurve_eq_of_sameParam hsp
      have h' : γ₁ s + γ₂ τ₂ = γ₁ (τ₁ + c * u) + γ₂ (τ₂ + σ * c * v) := by
        rw [← e, hκ', ← heq, sub_add_cancel]
      obtain ⟨e₁, e₂⟩ := hinj _ _ _ _ hs hτ₂ ((hb₁ u hu).trans_lt h4ε₀)
        ((hb₂ v hv).trans_lt h4ε₀) h'
      refine Or.inl ⟨?_, e₁ ▸ hsp⟩
      have h0 : σ * c * v = 0 := by linarith
      exact (mul_eq_zero.1 h0).resolve_left hσc
    · have e : diagramCurve y x k τ = γ₂ s := hd.diagramCurve_eq_of_sameParam hsp
      have h' : γ₁ τ₁ + γ₂ s = γ₁ (τ₁ + c * u) + γ₂ (τ₂ + σ * c * v) := by
        rw [← e, hκ', add_sub_cancel]
      obtain ⟨e₁, e₂⟩ := hinj _ _ _ _ hτ₁ hs ((hb₁ u hu).trans_lt h4ε₀)
        ((hb₂ v hv).trans_lt h4ε₀) h'
      refine Or.inr ⟨?_, e₂ ▸ hsp⟩
      have h0 : c * u = 0 := by linarith
      exact (mul_eq_zero.1 h0).resolve_left hcpos.ne'

end Diagram

end Skein
