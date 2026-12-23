/-
The spectral flow of paths of linearised Seiberg-Witten operators and the sign of a monopole.
-/
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.CompactResolvent
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Reducible
import Canon.Lemmas.SpectralFlow.CompactResolvent.Invariance
import Canon.SeibergWitten.Linearization

/-!
# The sign of a configuration is constant along paths without zero modes

On a closed three-manifold with a frame, for a smooth field without zeros, a continuous path of
configurations of class `L⁴` gives a path of linearised operators with a spectral flow, since
these operators are self-adjoint with compact resolvent and depend continuously on the
configuration.  For a path `γ s` of configurations whose operators have no kernel, the square
`(s, t) ↦ (t ψ_s, a_s)` compares the paths of the two signs: its top has flow zero and its bottom,
made of reducible configurations, has even flow, so by homotopy invariance the signs agree.

## Main results

* `SeibergWitten.eigenspace_linearizationOperator_eq_map`: eigenspaces in `L²`.
* `SeibergWitten.exists_isSpectralFlow_linearizationPath`: the flow of the definition exists.
* `SeibergWitten.isNondegenerate_iff_injective`: non-degeneracy is injectivity.
* `SeibergWitten.monopoleSign_eq_of_continuousOn`: constancy of the sign.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace SpectralFlow

/-- Eigenspaces of operators given by graphs which differ by an injective map of the target. -/
theorem eigenspace_range_prod_comp {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z] (e : Y →ₗ[ℝ] Z) (he : Function.Injective e)
    (f g : X →ₗ[ℝ] Y) (hf : Function.Injective f) (μ : ℝ) :
    eigenspace (LinearMap.range ((e ∘ₗ f).prod (e ∘ₗ g))).toLinearPMap μ =
      (eigenspace (LinearMap.range (f.prod g)).toLinearPMap μ).map e := by
  rw [eigenspace_range_prod (e ∘ₗ f) (e ∘ₗ g) (he.comp hf), eigenspace_range_prod _ _ hf, Submodule.map_comp,
    ← LinearMap.comp_smul, ← LinearMap.comp_sub,
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 he)]

end SpectralFlow

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

/-- A configuration of class `L²_1` as a configuration of class `L⁴`. -/
def configurationFour (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ) :
    Configuration he →L[ℝ] Lp C₇ 4 (frameVolume e) :=
  jetValueFour hE he C₇

/-- The spinor part of a configuration of class `L⁴`, with vanishing one-form. -/
def spinorPart (μ : Measure M) : Lp C₇ 4 μ →L[ℝ] Lp C₇ 4 μ :=
  ((ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ)) ∘L
    ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).compLpL 4 μ

/-- The one-form part of a configuration of class `L⁴`, with vanishing spinor. -/
def formPart (μ : Measure M) : Lp C₇ 4 μ →L[ℝ] Lp C₇ 4 μ :=
  ((ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)) ∘L
    ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).compLpL 4 μ

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M]
  [BorelSpace M] in
/-- The point `(t ψ, a)` of the segment of a configuration `(ψ, a)`. -/
theorem coeFn_smul_spinorPart_add_formPart (μ : Measure M) (c : Lp C₇ 4 μ) (t : ℝ) :
    (t • spinorPart μ c + formPart μ c : Lp C₇ 4 μ) =ᵐ[μ] fun x => (t • (c x).1, (c x).2) := by
  filter_upwards [Lp.coeFn_add (t • spinorPart μ c) (formPart μ c),
    Lp.coeFn_smul t (spinorPart μ c),
    ((ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ)) ∘L
      ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).coeFn_compLp c,
    ((ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)) ∘L
      ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).coeFn_compLp c] with x h1 h2 h3 h4
  have h3' : spinorPart μ c x = ((c x).1, 0) := h3
  have h4' : formPart μ c x = (0, (c x).2) := h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3', h4']
  simp

/-- The eigenspaces of the operator in classes of triples are those of the operator in `L²`. -/
theorem eigenspace_linearizationOperator_eq_map (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Lp C₇ 4 (frameVolume e)) {ψ : M → ℍ[ℝ]} {a : M → Fin 3 → ℝ}
    (hc : (c : M → C₇) =ᵐ[frameVolume e] fun x => (ψ x, a x)) (μ : ℝ) :
    SpectralFlow.eigenspace (linearizationOperator he u ψ a) μ =
      (SpectralFlow.eigenspace (SpectralFlow.CompactResolvent.toPMap (tripleIncl he)
        (linearizationL hE he hu c)) μ).map (tripleGerm (frameVolume e)) := by
  have h1 : sobolevInclusion he V₈ =
      (tripleGerm (frameVolume e)).comp (tripleIncl he).toLinearMap :=
    LinearMap.ext fun J => (tripleGerm_tripleIncl he J).symm
  have h2 : linearization he u ψ a =
      (tripleGerm (frameVolume e)).comp (linearizationL hE he hu c).toLinearMap :=
    LinearMap.ext fun J => (tripleGerm_linearizationL hE he hu c hc J).symm
  rw [linearizationOperator, h1, h2]
  exact SpectralFlow.eigenspace_range_prod_comp (tripleGerm (frameVolume e))
    (injective_tripleGerm _) (tripleIncl he).toLinearMap (linearizationL hE he hu c).toLinearMap
    (injective_tripleIncl he) μ

/-- The operators depend continuously on the configuration of class `L⁴`. -/
theorem continuous_linearizationL (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    Continuous (linearizationL hE he hu) := by
  rw [show linearizationL hE he hu = fun c => linearizationL hE he hu 0 +
    jetFieldMul hE he (potentialField he hu) c from funext (linearizationL_eq_add hE he hu)]
  exact continuous_const.add (jetFieldMul hE he (potentialField he hu)).continuous

/-- **Existence of the spectral flow** along a continuous path of configurations of class
`L⁴`. -/
theorem exists_isSpectralFlow_linearizationOperator (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {γ : ℝ → Lp C₇ 4 (frameVolume e)} {α β : ℝ} (hαβ : α ≤ β)
    (hγ : ContinuousOn γ (Icc α β)) :
    ∃ n, SpectralFlow.IsSpectralFlow
      (fun t => linearizationOperator he u (fun x => (γ t x).1) (fun x => (γ t x).2)) α β n :=
  have := completeSpace_frameSobolevJets (V := V₈) he
  SpectralFlow.CompactResolvent.exists_isSpectralFlow hαβ
    (F := fun t => linearizationL hE he hu (γ t))
    ((continuous_linearizationL hE he hu).comp_continuousOn hγ)
    (fun t _ => compactResolvent_linearizationL hE he hu (γ t))
    (tripleGerm (frameVolume e)) (injective_tripleGerm _)
    fun t _ μ => eigenspace_linearizationOperator_eq_map hE he hu (γ t) (ae_eq_refl _) μ

/-- The operator of a point of the segment of the sign is the one of the path. -/
theorem linearizationOperator_segment_eq (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) (c : Configuration he) (t : ℝ) :
    linearizationOperator he u
        (fun x => ((t • spinorPart (frameVolume e) (configurationFour hE he c) +
          formPart (frameVolume e) (configurationFour hE he c) : Lp C₇ 4 (frameVolume e)) x).1)
        (fun x => ((t • spinorPart (frameVolume e) (configurationFour hE he c) +
          formPart (frameVolume e) (configurationFour hE he c) : Lp C₇ 4 (frameVolume e)) x).2) =
      linearizationPath he u c t := by
  have h : ∀ᵐ x ∂frameVolume e, (t • spinorPart (frameVolume e) (configurationFour hE he c) +
      formPart (frameVolume e) (configurationFour hE he c) : Lp C₇ 4 (frameVolume e)) x =
        (t • (c.1 x).1.1, (c.1 x).1.2) := by
    filter_upwards [coeFn_smul_spinorPart_add_formPart (frameVolume e)
      (configurationFour hE he c) t, coeFn_jetValueFour hE he c] with x hx hc
    rw [hx, configurationFour, hc]
  unfold linearizationPath linearizationOperator
  congr 3
  refine LinearMap.ext fun J => Germ.coe_eq.2 (h.mono fun x hx => ?_)
  show linearizationAt he u x _ _ _ = linearizationAt he u x _ _ _
  simp only [hx]

/-- **The path of operators of the sign has a spectral flow.** -/
theorem exists_isSpectralFlow_linearizationPath (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) :
    ∃ n, SpectralFlow.IsSpectralFlow (linearizationPath he u c) 0 1 n := by
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_linearizationOperator hE he hu
    (γ := fun t => t • spinorPart (frameVolume e) (configurationFour hE he c) +
      formPart (frameVolume e) (configurationFour hE he c)) zero_le_one (by fun_prop)
  exact ⟨n, hn.congr_family fun t _ => linearizationOperator_segment_eq hE he c t⟩

/-- An operator has no kernel in `L²_1` exactly when zero is no eigenvalue. -/
theorem eigenspace_linearizationOperator_zero_eq_bot_iff
    (he : IsLocalFrameOn I E ∞ e univ) (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ) :
    SpectralFlow.eigenspace (linearizationOperator he u ψ a) 0 = ⊥ ↔
      Function.Injective (linearization he u ψ a) := by
  rw [linearizationOperator,
    SpectralFlow.eigenspace_range_prod _ _ (sobolevInclusion_triple_injective he), zero_smul, sub_zero,
    ← Submodule.map_bot (sobolevInclusion he V₈),
    (Submodule.map_injective_of_injective (sobolevInclusion_triple_injective he)).eq_iff,
    LinearMap.ker_eq_bot]

/-- **Non-degeneracy is injectivity**: an irreducible monopole is non-degenerate when its
operator has no kernel in `L²_1`. -/
theorem isNondegenerate_iff_injective (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (c : Configuration he) :
    IsNondegenerate he u η c ↔ IsMonopole he u η c ∧ IsIrreducible he u c ∧
      Function.Injective (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, ?_⟩⟩
  have := completeSpace_frameSobolevJets (V := V₈) he
  set d := configurationFour hE he c
  have hd : (d : M → C₇) =ᵐ[frameVolume e] fun x => ((c.1 x).1.1, (c.1 x).1.2) :=
    coeFn_jetValueFour hE he c
  have heq : linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) =
      (tripleGerm (frameVolume e)).comp (linearizationL hE he hu d).toLinearMap :=
    LinearMap.ext fun J => (tripleGerm_linearizationL hE he hu d hd J).symm
  have hinj : Function.Injective (linearizationL hE he hu d - (0 : ℝ) • tripleIncl he) := by
    rw [zero_smul, sub_zero]
    intro J K hJK
    refine h.2.2 ?_
    rw [heq]
    exact congrArg (tripleGerm (frameVolume e)) hJK
  have hsurj := ((compactResolvent_linearizationL hE he hu d).bijective_of_injective hinj).2
  rw [zero_smul, sub_zero] at hsurj
  rw [heq, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hsurj),
    range_tripleGerm]

/-- **The sign is constant** along a continuous path of configurations whose operators have no
kernel. -/
theorem monopoleSign_eq_of_continuousOn (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {c : ℝ → Configuration he} (hc : ContinuousOn c (Icc 0 1))
    (hker : ∀ s ∈ Icc (0 : ℝ) 1,
      Function.Injective (linearization he u (fun x => ((c s).1 x).1.1)
        (fun x => ((c s).1 x).1.2))) :
    monopoleSign he u (c 0) = monopoleSign he u (c 1) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  set P : ℝ × ℝ → Lp C₇ 4 (frameVolume e) := fun p =>
    p.2 • spinorPart (frameVolume e) (configurationFour hE he (c p.1)) +
      formPart (frameVolume e) (configurationFour hE he (c p.1))
  set φ : ℝ → ℝ → ℝ × ℝ := fun r τ =>
    ((1 - r) * min τ 1 + r * max (τ - 1) 0, (1 - r) * max (τ - 1) 0 + r * min τ 1)
  set D : ℝ → ℝ → ((ae (frameVolume e)).Germ V₈ →ₗ.[ℝ] (ae (frameVolume e)).Germ V₈) := fun r τ =>
    linearizationOperator he u (fun x => (P (φ r τ) x).1) (fun x => (P (φ r τ) x).2)
  have hφ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 2,
      φ r τ ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    intro r hr τ hτ
    have h1 : 0 ≤ min τ 1 := le_min hτ.1 zero_le_one
    have h2 : max (τ - 1) 0 ≤ 1 := max_le (by linarith [hτ.2]) zero_le_one
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · exact add_nonneg (mul_nonneg (by linarith [hr.2]) h1) (mul_nonneg hr.1 (le_max_right _ _))
    · nlinarith [hr.1, hr.2, min_le_right τ 1]
  have hP : ContinuousOn P (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => configurationFour hE he (c p.1))
        (Icc (0 : ℝ) 1 ×ˢ univ) :=
      (configurationFour hE he).continuous.comp_continuousOn
        (hc.comp continuousOn_fst fun p hp => hp.1)
    exact (continuousOn_snd.smul ((spinorPart _).continuous.comp_continuousOn h1)).add
      ((formPart _).continuous.comp_continuousOn h1)
  have hcont : ContinuousOn (fun p : ℝ × ℝ => linearizationL hE he hu (P (φ p.1 p.2)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2) :=
    (continuous_linearizationL hE he hu).comp_continuousOn
      (hP.comp (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) _)
        fun p hp => hφ p.1 hp.1 p.2 hp.2)
  -- the four sides of the square
  obtain ⟨n₀, hn₀⟩ := exists_isSpectralFlow_linearizationPath hE he hu (c 0)
  obtain ⟨n₁, hn₁⟩ := exists_isSpectralFlow_linearizationPath hE he hu (c 1)
  have hbottom : ∀ τ ∈ Icc (0 : ℝ) 1, D 0 τ =
      linearizationOperator he u (fun _ => 0) (fun x => ((c τ).1 x).1.2) := by
    intro τ hτ
    have h := linearizationOperator_segment_eq (u := u) hE he (c τ) 0
    simp only [linearizationPath, zero_smul] at h
    simpa [D, φ, P, min_eq_left hτ.2, max_eq_right (sub_nonpos.2 hτ.2)] using h
  have hright : ∀ τ ∈ Icc (0 : ℝ) 1, D 0 (τ + 1) = linearizationPath he u (c 1) τ := by
    intro τ hτ
    rw [← linearizationOperator_segment_eq hE he (c 1) τ]
    simp [D, φ, P, min_eq_right (by linarith [hτ.1] : (1 : ℝ) ≤ τ + 1), max_eq_left hτ.1]
  have hleft : ∀ τ ∈ Icc (0 : ℝ) 1, D 1 τ = linearizationPath he u (c 0) τ := by
    intro τ hτ
    rw [← linearizationOperator_segment_eq hE he (c 0) τ]
    simp [D, φ, P, min_eq_left hτ.2, max_eq_right (sub_nonpos.2 hτ.2)]
  have htop : ∀ τ ∈ Icc (0 : ℝ) 1, SpectralFlow.eigenspace (D 1 (τ + 1)) 0 = ⊥ := by
    intro τ hτ
    have h : D 1 (τ + 1) = linearizationPath he u (c τ) 1 := by
      rw [← linearizationOperator_segment_eq hE he (c τ) 1]
      simp [D, φ, P, min_eq_right (by linarith [hτ.1] : (1 : ℝ) ≤ τ + 1), max_eq_left hτ.1]
    rw [h, linearizationPath, eigenspace_linearizationOperator_zero_eq_bot_iff]
    simpa using hker τ hτ
  obtain ⟨m, hm⟩ := exists_isSpectralFlow_linearizationOperator hE he hu
    (γ := fun τ => P (φ 0 τ)) (α := 0) (β := 2) zero_le_two
    (hP.comp (by fun_prop) fun τ hτ => hφ 0 ⟨le_rfl, zero_le_one⟩ τ hτ)
  obtain ⟨mb, mr, hmb, hmr, hsum⟩ := hm.split zero_le_one one_le_two
  have hEven : Even mb :=
    even_of_isSpectralFlow_reducible he hu (fun τ x => ((c τ).1 x).1.2)
      (hmb.congr_family hbottom)
  have hmr1 : mr = n₁ := by
    have h := SpectralFlow.IsSpectralFlow.shift (D := D 0) (α := 0) (β := 1) 1
      (hn₁.congr_family fun τ hτ => (hright τ hτ).symm)
    norm_num at h
    exact hmr.unique h
  have hm' : SpectralFlow.IsSpectralFlow (D 1) 0 2 m :=
    SpectralFlow.CompactResolvent.isSpectralFlow_of_homotopy (γ := 0) (ν := 1) zero_le_two
      (tripleGerm (frameVolume e)) (injective_tripleGerm _)
      (G := fun r τ => linearizationL hE he hu (P (φ r τ)))
      (fun r _ τ _ μ => eigenspace_linearizationOperator_eq_map hE he hu _ (ae_eq_refl _) μ)
      (fun r _ τ _ => compactResolvent_linearizationL hE he hu _) hcont
      (fun r _ τ hτ => by
        rcases hτ with rfl | rfl <;> norm_num [φ])
      (u := 0) (u' := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hm
  obtain ⟨ml, mt, hml, hmt, hsum'⟩ := hm'.split zero_le_one one_le_two
  have hml0 : ml = n₀ := (hml.congr_family hleft).unique hn₀
  have hmt0 : mt = 0 := hmt.eq_zero_of_forall_eigenspace_zero fun τ hτ => by
    simpa using htop (τ - 1) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hpar : (Even n₀ ↔ Even n₁) := by
    have h : n₀ = mb + n₁ := by
      rw [← hml0, ← hmr1]
      linarith [hsum, hsum']
    rw [h, Int.even_add]
    exact ⟨fun hh => hh.1 hEven, fun hh => ⟨fun _ => hh, fun _ => hEven⟩⟩
  have hsign : ∀ (d : Configuration he) {k : ℤ},
      SpectralFlow.IsSpectralFlow (linearizationPath he u d) 0 1 k →
        (monopoleSign he u d = 1 ↔ Even k) := fun d k hk => by
    simp only [monopoleSign]
    split_ifs with h
    · obtain ⟨-, -, k', hk', hev⟩ := h
      exact iff_of_true rfl (hk'.unique hk ▸ hev)
    · exact iff_of_false (by norm_num) fun hev => h ⟨‹_›, hu, k, hk, hev⟩
  have hpm : ∀ d : Configuration he, monopoleSign he u d = 1 ∨ monopoleSign he u d = -1 :=
    fun d => by unfold monopoleSign; split_ifs <;> simp
  have h0 := hsign (c 0) hn₀
  have h1 := hsign (c 1) hn₁
  rcases hpm (c 0) with e0 | e0 <;> rcases hpm (c 1) with e1 | e1 <;> rw [e0, e1]
  · exact absurd (h1.2 (hpar.1 (h0.1 e0))) (by rw [e1]; norm_num)
  · exact absurd (h0.2 (hpar.2 (h1.1 e1))) (by rw [e0]; norm_num)

end SeibergWitten
