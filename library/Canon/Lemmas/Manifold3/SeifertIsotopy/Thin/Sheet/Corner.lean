/-
Directions of the band at the ends of a level arc, and flow directions which cross corners there.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Outermost
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Sweep

/-!
# Corners of level arcs at the knot

The band with an arc of a level is a sheet whose end lines are the knot. At an end the arc leaves
the knot into the band, and two arcs which leave from different sheets are not in one direction.
So some direction which raises the height at unit speed crosses the corner which they form with
the knot.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_corner_velocity`
* `Manifold3.SeifertIsotopy.Thin.IsBandMap.sheet_directions_ne`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- A direction crosses a corner from the direction `d₁` to `d₂` at a knot of velocity `u`. -/
structure IsCornerVelocity (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (u d₁ d₂ X : EuclideanSpace ℝ (Fin 3)) : Prop where
  speed : D X = 1
  indep_fst : LinearIndependent ℝ ![d₁, u, X]
  indep_snd : LinearIndependent ℝ ![d₂, u, X]
  turn : ∃ P θ S : ℝ, d₂ = P • d₁ + θ • u + S • X ∧ (0 < θ ∨ θ = 0 ∧ P < 0)

/-- **A direction which crosses a corner.** -/
theorem exists_corner_velocity {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {u d₁ d₂ : EuclideanSpace ℝ (Fin 3)} (hu : D u ≠ 0) (h₁ : D d₁ = 0) (h₂ : D d₂ = 0)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hne : ∀ P : ℝ, 0 < P → d₂ ≠ P • d₁) :
    ∃ X, IsCornerVelocity D u d₁ d₂ X := by
  set κ := (D u)⁻¹
  have hκ : κ * D u = 1 := inv_mul_cancel₀ hu
  by_cases hdep : ∃ P : ℝ, d₂ = P • d₁
  · obtain ⟨P, rfl⟩ := hdep
    have hP : P < 0 := by
      refine lt_of_le_of_ne (not_lt.1 fun h => hne P h rfl) ?_
      rintro rfl
      exact hd₂ (zero_smul ℝ d₁)
    obtain ⟨n, hn, hnd⟩ : ∃ n, D n = 0 ∧ n ∉ Submodule.span ℝ {d₁} := by
      by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      have hle : LinearMap.ker D.toLinearMap ≤ Submodule.span ℝ {d₁} := fun n hn => hcon n hn
      have h3 := D.toLinearMap.finrank_range_add_finrank_ker
      have h4 := Submodule.finrank_mono hle
      rw [finrank_span_singleton hd₁] at h4
      have h5 := Submodule.finrank_le (LinearMap.range D.toLinearMap)
      rw [Module.finrank_self] at h5
      rw [finrank_euclideanSpace_fin] at h3
      omega
    have hli : LinearIndependent ℝ ![d₁, u, κ • u + n] := by
      refine Fintype.linearIndependent_iff.2 fun g hg => ?_
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
      have hD := congrArg D hg
      simp only [map_add, map_smul, h₁, hn, smul_eq_mul, map_zero, mul_zero, add_zero,
        zero_add] at hD
      have hg1 : g 1 + g 2 * κ = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_right hu
        linear_combination hD
      have hsum : g 0 • d₁ + g 2 • n = 0 := by
        rw [← hg, eq_neg_of_add_eq_zero_left hg1]
        module
      have hg2 : g 2 = 0 := by
        by_contra h0
        refine hnd (Submodule.mem_span_singleton.2 ⟨-(g 2)⁻¹ * g 0, ?_⟩)
        rw [eq_neg_of_add_eq_zero_left hsum |> fun e => (mul_smul (-(g 2)⁻¹) (g 0) d₁).trans
          (congrArg _ e), neg_smul, smul_neg, neg_neg, inv_smul_smul₀ h0]
      rw [hg2, zero_smul, add_zero] at hsum
      rw [hg2, zero_mul, add_zero] at hg1
      intro i
      fin_cases i
      · exact (smul_eq_zero.1 hsum).resolve_right hd₁
      · exact hg1
      · exact hg2
    refine ⟨κ • u + n, by simp [hn, hκ], hli, ?_, P, 0, 0, by simp, Or.inr ⟨rfl, hP⟩⟩
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have := Fintype.linearIndependent_iff.1 hli ![g 0 * P, g 1, g 2]
      (by simpa [Fin.sum_univ_three, mul_smul] using hg)
    fin_cases i
    · exact (mul_eq_zero.1 (this 0)).resolve_right hP.ne
    · exact this 1
    · exact this 2
  simp only [not_exists] at hdep
  have hpair : LinearIndependent ℝ ![d₁, d₂] :=
    (LinearIndependent.pair_iff' hd₁).2 fun P h => hdep P h.symm
  set X := κ • (u + d₁ - d₂)
  have hX : D X = 1 := by simp [X, h₁, h₂, hκ]
  have key : ∀ p q b c : ℝ, (p • d₁ + q • d₂) + b • u + c • X = 0 →
      p + c * κ = 0 ∧ q - c * κ = 0 ∧ b + c * κ = 0 := by
    intro p q b c h
    have hD := congrArg D h
    simp only [map_add, map_smul, h₁, h₂, hX, smul_eq_mul, map_zero, mul_zero, mul_one, add_zero,
      zero_add] at hD
    have hb : b + c * κ = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hu
      linear_combination hD + c * hκ
    have hs : (p + c * κ) • d₁ + (q - c * κ) • d₂ = 0 := by
      rw [← h, eq_neg_of_add_eq_zero_left hb]
      simp only [X]
      module
    exact ⟨(LinearIndependent.pair_iff.1 hpair _ _ hs).1,
      (LinearIndependent.pair_iff.1 hpair _ _ hs).2, hb⟩
  have hκ0 : κ ≠ 0 := inv_ne_zero hu
  refine ⟨X, hX, Fintype.linearIndependent_iff.2 fun g hg i => ?_,
    Fintype.linearIndependent_iff.2 fun g hg i => ?_, 1, 1, -D u, ?_, Or.inl one_pos⟩
  · obtain ⟨e1, e2, e3⟩ := key (g 0) 0 (g 1) (g 2) (by simpa [Fin.sum_univ_three] using hg)
    have h2 : g 2 = 0 := (mul_eq_zero.1 (by linarith : g 2 * κ = 0)).resolve_right hκ0
    rw [h2, zero_mul, add_zero] at e1 e3
    fin_cases i <;> assumption
  · obtain ⟨e1, e2, e3⟩ := key 0 (g 0) (g 1) (g 2) (by simpa [Fin.sum_univ_three] using hg)
    have h2 : g 2 = 0 := (mul_eq_zero.1 (by linarith : g 2 * κ = 0)).resolve_right hκ0
    rw [h2, zero_mul] at e2 e3
    rw [sub_zero] at e2
    rw [add_zero] at e3
    fin_cases i <;> assumption
  · simp only [X, smul_smul, neg_mul, mul_comm (D u), hκ]
    module

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M}

/-- The sheet of an arc in the band, with coordinates along the arc and along the knot. -/
def arcSheet (a : ℝ × ℝ → M) (lam : ℝ) (w : ℝ → ℝ × ℝ) (p : ℝ × ℝ) : M :=
  a (w p.1 + (0, lam * p.2))

/-- The sheet of a smooth arc is smooth. -/
theorem contMDiff_arcSheet (ha : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ a) (lam : ℝ) {w : ℝ → ℝ × ℝ}
    (hw : ContDiff ℝ ∞ w) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (arcSheet a lam w) :=
  ha.comp ((hw.comp contDiff_fst).add
    (contDiff_const.prodMk (contDiff_const.mul contDiff_snd))).contMDiff

/-- The differential of the sheet of an arc. -/
theorem sheetDifferential_arcSheet (ha : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ a) (lam : ℝ)
    {w : ℝ → ℝ × ℝ} (hw : ContDiff ℝ ∞ w) (p v : ℝ × ℝ) :
    sheetDifferential (arcSheet a lam w) p v =
      sheetDifferential a (w p.1 + (0, lam * p.2)) (v.1 • deriv w p.1 + (0, lam * v.2)) := by
  have hd := ((hw.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).add ((hasFDerivAt_const (0 : ℝ) p).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul lam))
  have h := ((ha.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hd.hasMFDerivAt).mfderiv
  show (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (arcSheet a lam w) p) v = _
  refine (congrArg (fun A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v) h).trans ?_
  show sheetDifferential a (w p.1 + (0, lam * p.2))
    (((ContinuousLinearMap.toSpanSingleton ℝ (deriv w p.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (0 : ℝ × ℝ →L[ℝ] ℝ).prod (lam • ContinuousLinearMap.snd ℝ ℝ ℝ)) v) = _
  congr 1

/-- The height does not change along an arc of its level, to first order. -/
theorem IsBandArc.fderiv_deriv_eq_zero {g : ℝ × ℝ → ℝ} {t : ℝ} {w : ℝ → ℝ × ℝ}
    (hw : IsBandArc g t w) (hg : ContDiff ℝ ∞ g) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    fderiv ℝ g (w y) (deriv w y) = 0 := by
  have h := ((hg.differentiable (by simp) (w y)).hasFDerivAt.comp_hasDerivAt y
    (hw.smooth.differentiable (by simp) y).hasDerivAt).hasDerivWithinAt (s := Icc (-1) 1)
  exact (uniqueDiffOn_Icc (by norm_num) y hy).eq_deriv _ h
    ((hasDerivWithinAt_const y (Icc (-1) 1) t).congr (fun r hr => hw.level r hr) (hw.level y hy))

/-- **An arc of a level leaves the edge into the strip**, where the height changes along the
edge. -/
theorem IsBandArc.start_mul_deriv_neg {g : ℝ × ℝ → ℝ} {t : ℝ} {w : ℝ → ℝ × ℝ}
    (hw : IsBandArc g t w) (hg : ContDiff ℝ ∞ g) (hedge : fderiv ℝ g (w (-1)) (0, 1) ≠ 0) :
    (w (-1)).1 * (deriv w (-1)).1 < 0 := by
  set e := (w (-1)).1
  have he : e * e = 1 := by
    rcases (abs_eq zero_le_one).1 hw.start with h | h <;> simp [e, h]
  have hd : HasDerivAt (fun y => e * (w y).1) (e * (deriv w (-1)).1) (-1) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := w (-1))).comp_hasDerivAt (-1 : ℝ)
      (hw.smooth.differentiable (by simp) (-1)).hasDerivAt).const_mul e
  refine lt_of_le_of_ne (le_of_tendsto hd.tendsto_slope_zero_right ?_) fun h0 => ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with s hs
    rw [smul_eq_mul, he]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs.1.le) (sub_nonpos.2 ?_)
    calc e * (w (-1 + s)).1 ≤ |e * (w (-1 + s)).1| := le_abs_self _
      _ ≤ 1 := by
        rw [abs_mul, show |e| = 1 from hw.start, one_mul]
        exact (hw.inside _ ⟨by linarith [hs.1], by linarith [hs.2]⟩).le
  · have hx : (deriv w (-1)).1 = 0 := (mul_eq_zero.1 h0).resolve_left fun h => by simp [h] at he
    have h1 := hw.fderiv_deriv_eq_zero hg (y := -1) (by simp)
    rw [fderiv_apply_prod, hx, zero_mul, zero_add, mul_eq_zero] at h1
    exact hw.velocity (-1) (by simp) (Prod.ext hx (h1.resolve_right hedge))

/-- The band carries the direction along an edge to the velocity of the knot. -/
theorem IsBandMap.smul_sheetDifferential_edge (B : IsBandMap γ α a) {lam μ e : ℝ}
    (hμ : ∀ u, a (e, lam * u + μ) = γ u) (s : ℝ) :
    lam • sheetDifferential a (e, lam * s + μ) (0, 1) = curveVelocity γ s := by
  have hk : HasDerivAt (fun u : ℝ => ((e, lam * u + μ) : ℝ × ℝ)) ((0 : ℝ), lam) s :=
    ((hasDerivAt_const s e).prodMk (((hasDerivAt_id s).const_mul lam).add_const μ)).congr_deriv
      (by simp)
  have h := curveVelocity_comp (k := fun u : ℝ => ((e, lam * u + μ) : ℝ × ℝ))
    (B.smooth.mdifferentiableAt (by simp)) hk
  rw [show (fun r => a (e, lam * r + μ)) = γ from funext hμ] at h
  rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  exact h.symm

/-- **The directions into two sheets at one point of the knot** are not positively proportional. -/
theorem IsBandMap.sheet_directions_ne (B : IsBandMap γ α a) {lam μ μ' e e' s : ℝ} (hlam : lam ≠ 0)
    (he : |e| = 1) (he' : |e'| = 1) (hμ : ∀ u, a (e, lam * u + μ) = γ u)
    (hμ' : ∀ u, a (e', lam * u + μ') = γ u)
    (hne : ∀ k : ℤ, ((e', lam * s + μ') : ℝ × ℝ) ≠ (e, lam * s + μ) + (0, (k : ℝ)))
    {v v' : ℝ × ℝ} (hv : e * v.1 < 0) (hv' : e' * v'.1 < 0) {P : ℝ} (hP : 0 < P) :
    sheetDifferential a (e', lam * s + μ') v' ≠
      P • sheetDifferential a (e, lam * s + μ) v := by
  intro heq
  have key : ∀ {e μ : ℝ}, |e| = 1 → (∀ u, a (e, lam * u + μ) = γ u) → ∀ v : ℝ × ℝ,
      sheetDifferential a (e, lam * s + μ) v = (-(e * v.1)) • inwardDirection a (e, lam * s + μ) +
        (v.2 / lam) • curveVelocity γ s := by
    intro e μ he hμ v
    have hee : e * e = 1 := by rcases (abs_eq zero_le_one).1 he with h | h <;> simp [h]
    rw [← B.smul_sheetDifferential_edge hμ s, smul_smul, div_mul_cancel₀ _ hlam,
      show inwardDirection a (e, lam * s + μ) =
        sheetDifferential a (e, lam * s + μ) (-e, 0) from rfl, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp [mul_right_comm, hee]
  rw [key he hμ v, key he' hμ' v'] at heq
  set c := -(e * v.1)
  set c' := -(e' * v'.1)
  have hc' : 0 < c' := neg_pos.2 hv'
  refine B.distinct_sheets (e, lam * s + μ) (e', lam * s + μ') ((abs_eq zero_le_one).1 he)
    ((abs_eq zero_le_one).1 he') ((hμ s).trans (hμ' s).symm) hne s (hμ s).symm (P * c / c')
    ((P * (v.2 / lam) - v'.2 / lam) / c') (div_pos (mul_pos hP (neg_pos.2 hv)) hc') ?_
  calc inwardDirection a (e', lam * s + μ') = c'⁻¹ • ((c' • inwardDirection a (e', lam * s + μ') +
        (v'.2 / lam) • curveVelocity γ s) - (v'.2 / lam) • curveVelocity γ s) := by
        rw [add_sub_cancel_right, inv_smul_smul₀ hc'.ne']
    _ = _ := by
        rw [heq]
        module

end Manifold3.SeifertIsotopy.Thin
