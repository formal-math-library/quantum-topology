/-
Regularity models of pairs of a parameter and a solution.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.QuotientModel

/-!
# Regularity models with a free parameter

Let a map depend on a parameter in a space of finite dimension, on perturbations and on an
unknown, Fredholm in the unknown.  If the parameter is counted to the unknown the derivative stays
Fredholm, so a model of regularity modulo free rows for pairs of a parameter and a solution
follows from the data of the map.

## Main results

* `FarTopology.InstantonClosed.hasRegularityModel_of_parameter`: the model.
-/

open Filter Topology Module Set Function
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed

/-- An operator with a finite dimensional variable added to a Fredholm one is Fredholm, with the
sum of the ranges as range. -/
theorem fredholm_coprod {Y W L : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup L]
    [NormedSpace ℝ L] [CompleteSpace L] (A : Y →L[ℝ] L) (T : W →L[ℝ] L)
    [FiniteDimensional ℝ T.ker] (hcl : IsClosed (T.range : Set L))
    [FiniteDimensional ℝ (L ⧸ T.range)] :
    (A.coprod T).range = A.range ⊔ T.range ∧ FiniteDimensional ℝ (A.coprod T).ker ∧
      IsClosed ((A.coprod T).range : Set L) ∧ FiniteDimensional ℝ (L ⧸ (A.coprod T).range) := by
  have hr : (A.coprod T).range = A.range ⊔ T.range :=
    LinearMap.range_coprod (A : Y →ₗ[ℝ] L) (T : W →ₗ[ℝ] L)
  have hle : T.range ≤ (A.coprod T).range := hr.symm ▸ le_sup_right
  refine ⟨hr, ?_, Submodule.isClosed_mono_of_finiteDimensional_quotient hcl hle,
    Module.Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)⟩
  have hk : (A.coprod T).ker ⊓ LinearMap.ker (LinearMap.fst ℝ Y W) ≤
      T.ker.map (LinearMap.inr ℝ Y W) := by
    rintro ⟨y, w⟩ ⟨h, (hy : y = 0)⟩
    subst hy
    exact ⟨w, by simpa using h, rfl⟩
  exact Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.fst ℝ Y W)
    (Module.Finite.iff_fg.1 inferInstance)
    (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le hk)))

variable {E S X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

/-- **A model with a free parameter.**  A smooth equation in a parameter, a perturbation and an
unknown, Fredholm in the unknown, whose range, free subspace, parameters and directions give
everything, which sees the nearby pairs, and whose range with the parameters and the free subspace
decides regularity, gives a regularity model over the perturbations. -/
theorem hasRegularityModel_of_parameter {Y W L : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    {piece : E → Set S} {Reg : E → S → Prop} {cls : S → X} {dirs : Set E} {p : E} {u : S}
    (Φ : Submodule ℝ L) {U : Set ((Y × E) × W)} {F : (Y × E) × W → L} {y : Y} {w : W}
    (hU : IsOpen U) (hw : ((y, p), w) ∈ U) (hF : ContDiffOn ℝ ∞ F U) (h0 : F ((y, p), w) = 0)
    [FiniteDimensional ℝ
      ((fderiv ℝ F ((y, p), w)).comp (ContinuousLinearMap.inr ℝ (Y × E) W)).ker]
    (hcl : IsClosed
      (((fderiv ℝ F ((y, p), w)).comp (ContinuousLinearMap.inr ℝ (Y × E) W)).range : Set L))
    [FiniteDimensional ℝ
      (L ⧸ ((fderiv ℝ F ((y, p), w)).comp (ContinuousLinearMap.inr ℝ (Y × E) W)).range)]
    (hfull : ∀ l, ∃ dy, ∃ a ∈ Submodule.span ℝ dirs, ∃ dw,
      l - fderiv ℝ F ((y, p), w) ((dy, a), dw) ∈ Φ)
    (hreg : Reg p u → ∀ l, ∃ dy dw, l - fderiv ℝ F ((y, p), w) ((dy, 0), dw) ∈ Φ)
    (hsec : ∀ O ∈ 𝓝 ((y, p), w), ∃ N ∈ 𝓝 (cls u), ∀ᶠ q in 𝓝 p, ∀ v ∈ piece q, cls v ∈ N →
      ∃ y' w', ((y', q), w') ∈ O ∧ F ((y', q), w') = 0 ∧
        ((∀ l, ∃ dy dw, l - fderiv ℝ F ((y', q), w') ((dy, 0), dw) ∈ Φ) → Reg q v)) :
    HasRegularityModel piece Reg cls dirs p u := by
  set σ : E × (Y × W) →L[ℝ] (Y × E) × W :=
    ((ContinuousLinearMap.fst ℝ Y W ∘L ContinuousLinearMap.snd ℝ E _).prod
      (ContinuousLinearMap.fst ℝ E _)).prod
      (ContinuousLinearMap.snd ℝ Y W ∘L ContinuousLinearMap.snd ℝ E _)
  have hd : ∀ z ∈ σ ⁻¹' U, fderiv ℝ (F ∘ σ) z = (fderiv ℝ F (σ z)).comp σ := fun z hz =>
    (((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z
      σ.hasFDerivAt).fderiv
  have he : ∀ z ∈ σ ⁻¹' U, (fderiv ℝ (F ∘ σ) z).comp (ContinuousLinearMap.inr ℝ E (Y × W)) =
      ((fderiv ℝ F (σ z)).comp ((ContinuousLinearMap.inl ℝ (Y × E) W).comp
        (ContinuousLinearMap.inl ℝ Y E))).coprod
        ((fderiv ℝ F (σ z)).comp (ContinuousLinearMap.inr ℝ (Y × E) W)) := fun z hz => by
    rw [hd z hz]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [σ, ← map_add]
  obtain ⟨-, hker, hcl', hcok⟩ := fredholm_coprod
    ((fderiv ℝ F ((y, p), w)).comp ((ContinuousLinearMap.inl ℝ (Y × E) W).comp
      (ContinuousLinearMap.inl ℝ Y E))) _ hcl
  have he₀ : (fderiv ℝ (F ∘ σ) (p, (y, w))).comp (ContinuousLinearMap.inr ℝ E (Y × W)) =
      ((fderiv ℝ F ((y, p), w)).comp ((ContinuousLinearMap.inl ℝ (Y × E) W).comp
        (ContinuousLinearMap.inl ℝ Y E))).coprod
        ((fderiv ℝ F ((y, p), w)).comp (ContinuousLinearMap.inr ℝ (Y × E) W)) := he _ hw
  rw [← he₀] at hker hcl' hcok
  have htop : ∀ z ∈ σ ⁻¹' U, (∀ l, ∃ dy dw, l - fderiv ℝ F (σ z) ((dy, 0), dw) ∈ Φ) ↔
      ((fderiv ℝ (F ∘ σ) z).comp (ContinuousLinearMap.inr ℝ E (Y × W))).range ⊔ Φ = ⊤ := by
    intro z hz
    rw [Submodule.eq_top_iff']
    refine forall_congr' fun l => ?_
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨dy, dw, h⟩
      exact ⟨_, ⟨(dy, dw), rfl⟩, _, h, by simp [hd z hz, σ]⟩
    · rintro ⟨_, ⟨v, rfl⟩, f, hf, rfl⟩
      exact ⟨v.1, v.2, by simpa [hd z hz, σ] using hf⟩
  refine hasRegularityModel_of_free Φ (hU.preimage σ.continuous) (p := p) (w := (y, w)) hw
    (hF.comp σ.contDiff.contDiffOn (fun _ h => h)) h0 hcl' ?_
    (fun hr => (htop (p, (y, w)) hw).1 (hreg hr)) fun O hO => ?_
  · refine Submodule.eq_top_iff'.2 fun l => ?_
    obtain ⟨dy, a, ha, dw, h⟩ := hfull l
    refine Submodule.mem_sup.2 ⟨_, Submodule.add_mem_sup ⟨(dy, dw), rfl⟩ ⟨a, ha, rfl⟩, _, h, ?_⟩
    simp [hd (p, (y, w)) hw, σ, ← map_add]
  · set τ : (Y × E) × W → E × (Y × W) := fun z => (z.1.2, (z.1.1, z.2))
    have hτ : Continuous τ := by fun_prop
    obtain ⟨N, hN, hev⟩ := hsec (τ ⁻¹' O ∩ U)
      (Filter.inter_mem (hτ.continuousAt.preimage_mem_nhds hO) (hU.mem_nhds hw))
    refine ⟨N, hN, hev.mono fun q hq v hv hvN => ?_⟩
    obtain ⟨y', w', hO', h0', himp⟩ := hq v hv hvN
    exact ⟨(y', w'), hO'.1, h0', fun h => himp ((htop (q, (y', w')) hO'.2).2 h)⟩

end FarTopology.InstantonClosed

end
