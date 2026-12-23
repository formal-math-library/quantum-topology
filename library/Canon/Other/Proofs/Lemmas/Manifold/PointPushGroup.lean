import Canon.Other.Proofs.Lemmas.Manifold.PointPush.Existence
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Pushes compose, and act on loops by conjugation

The composite of two pushes pushes along the product class and the inverse of a push along the
inverse class. A push along a class is homotopic to the identity through maps that carry the base
point along it, so it conjugates the fundamental group at that point by the class.

## Main results

* `Canon.IsPointPush.mul`, `Canon.IsPointPush.symm`: the group law;
* `Canon.IsPointPush.mapOfEq_eq`: the action on loops.
-/

noncomputable section

open scoped Manifold ContDiff unitInterval

namespace Canon.IsPointPush

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x₀ : M}
  {γ δ : FundamentalGroup M x₀} {φ ψ : M ≃ₘ⟮J, J⟯ M}

/-- A push fixes the base point. -/
theorem apply_base (h : IsPointPush x₀ γ φ) : φ x₀ = x₀ := by
  obtain ⟨Φ, -, -, h1, -, p, hp, -⟩ := h
  simpa [← h1] using (hp 1).symm.trans p.target

/-- The inverse diffeomorphism pushes along the inverse class. -/
theorem symm (h : IsPointPush x₀ γ φ) : IsPointPush x₀ γ⁻¹ φ.symm := by
  have hx := h.apply_base
  have hx' : φ.symm x₀ = x₀ := by
    conv_lhs => rw [← hx]
    exact φ.symm_apply_apply x₀
  obtain ⟨Φ, hΦ, h0, h1, hb, p, hp, hγ⟩ := h
  refine ⟨fun s => φ.symm.trans (Φ (1 - s)), ?_, fun x => ?_, fun x => ?_, fun t x hb' => ?_,
    p.symm, fun t => ?_, ?_⟩
  · exact hΦ.comp (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      (φ.symm.contMDiff.comp contMDiff_snd))
  · simp [h1]
  · simp [h0]
  · have hφ : φ.symm x = x := by
      conv_lhs => rw [← hb 1 x hb', h1]
      exact φ.symm_apply_apply x
    show Φ (1 - t) (φ.symm x) = x
    rw [hφ, hb _ x hb']
  · show p (unitInterval.symm t) = Φ (1 - t) (φ.symm x₀)
    rw [hp, hx', unitInterval.coe_symm_eq]
  · rw [← hγ]
    rfl

/-- A composite pushes along the product class, the right factor being pushed first. -/
theorem mul (hφ : IsPointPush x₀ γ φ) (hψ : IsPointPush x₀ δ ψ) :
    IsPointPush x₀ (γ * δ) (ψ.trans φ) := by
  have hx := hψ.apply_base
  obtain ⟨Φ, hΦ, h0, h1, hb, p, hp, rfl⟩ := hφ
  obtain ⟨Ψ, hΨ, k0, k1, kb, q, hq, rfl⟩ := hψ
  let r : Path x₀ x₀ :=
    { toFun := fun t => Φ t (Ψ t x₀)
      continuous_toFun := hΦ.continuous.comp (continuous_subtype_val.prodMk
        (hΨ.continuous.comp (continuous_subtype_val.prodMk continuous_const)))
      source' := by simp [h0, k0]
      target' := by
        have h := (hp 1).symm.trans p.target
        simp only [Set.Icc.coe_one] at h
        simp [k1, hx, h] }
  refine ⟨fun t => (Ψ t).trans (Φ t), hΦ.comp (contMDiff_fst.prodMk hΨ),
    fun x => by simp [h0, k0], fun x => by simp [h1, k1],
    fun t x hb' => by simp [kb t x hb', hb t x hb'], r, fun _ => rfl, ?_⟩
  rw [FundamentalGroup.mul_def]
  exact congrArg _ (Path.Homotopic.Quotient.eq.2 (PointPush.homotopic_trans
    (Φ := fun t => Ψ t) (Ψ := fun t => Φ t) hΨ.continuous
    hΦ.continuous (k0 x₀) h0 hq hp fun _ => rfl))

/-- A push conjugates the loops at its point by its class. -/
theorem mapOfEq_eq (h : IsPointPush x₀ γ φ) (δ : FundamentalGroup M x₀) :
    FundamentalGroup.mapOfEq ⟨φ, φ.continuous⟩ h.apply_base δ = γ * δ * γ⁻¹ := by
  have hφ : φ x₀ = x₀ := h.apply_base
  obtain ⟨Φ, hΦ, h0, h1, -, p, hp, rfl⟩ := h
  let F : (ContinuousMap.id M).Homotopy ⟨φ, φ.continuous⟩ :=
    { toFun := fun z => Φ z.1 z.2
      continuous_toFun :=
        hΦ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := h0
      map_one_left := h1 }
  obtain ⟨q, rfl⟩ : ∃ q : Path x₀ x₀, FundamentalGroup.fromPath (.mk q) = δ :=
    Quotient.inductionOn δ fun q => ⟨q, rfl⟩
  rw [eq_mul_inv_iff_mul_eq, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mul_def,
    FundamentalGroup.mul_def]
  refine Path.Homotopic.Quotient.eq.2 ?_
  obtain ⟨K⟩ := Path.Homotopic.map_trans_evalAt F q
  have hF : ∀ t, F.evalAt x₀ t = p t := fun t => (hp t).symm
  refine ⟨(K.symm.pathCast rfl hφ.symm).cast (Path.ext (funext fun t => ?_))
    (Path.ext (funext fun t => ?_))⟩
  · show ((F.evalAt x₀).trans (q.map φ.continuous)) t = _
    simp only [Path.trans_apply, hF]
    exact (Path.trans_apply p ((q.map φ.continuous).cast hφ.symm hφ.symm) t).symm
  · show ((q.map (map_continuous (ContinuousMap.id M))).trans (F.evalAt x₀)) t = _
    simp only [Path.trans_apply, hF]
    exact (Path.trans_apply q p t).symm

end Canon.IsPointPush

end
