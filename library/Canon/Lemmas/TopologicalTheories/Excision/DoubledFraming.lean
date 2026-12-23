/-
Framings of the linearised operator of a cobordism and of the one with its 2-forms doubled.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.TopologicalTheories.Excision.WeightedSections

/-!
# Framings and the scale of an operator

The homotopies that orient the instantons of a cobordism double the self-dual summand of the
linearised operator.  This changes neither its kernel nor its image up to an isomorphism, and so it
changes no index.

## Main results

* `FarTopology.Excision.isFraming_carryBorder`: framings of an operator followed by an isomorphism.
* `FarTopology.Excision.isFraming_of_doubled`: the case of the doubled 2-forms.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.Excision

/-- A framing of an operator followed by an isomorphism of the right-hand sides, carried back, is one
of the operator. -/
theorem isFraming_carryBorder {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] (E : T ≃ₗ[ℝ] T) {D : U → T} {U₀ : Set U} {T₀ : Set T} {Q₀ : Set (U → ℝ)}
    (h₁ : MapsTo E T₀ T₀) (h₂ : MapsTo E.symm T₀ T₀) {f : Border U T}
    (h : f.IsFraming (fun u => E (D u)) U₀ T₀ Q₀) :
    (carryBorder E.symm id f).IsFraming D U₀ T₀ Q₀ := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  refine ⟨fun j => h₂ (h.1 j), h.2.1, h.2.2.1, h.2.2.2.1, fun g hg y => ?_⟩
  have e : ∀ x : U × (Fin m → ℝ), Border.extend D (fun j => E.symm (ψ j)) Q M x = (g, y) ↔
      Border.extend (fun u => E (D u)) ψ Q M x = (E g, y) := fun x => by
    refine Prod.mk_inj.trans (Iff.trans (and_congr_left fun _ => ?_) Prod.mk_inj.symm)
    rw [← E.injective.eq_iff, map_add, map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply]
  exact (existsUnique_congr fun x => and_congr_right fun _ => e x).2 (h.2.2.2.2 (E g) (h₁ hg) y)

variable {M M' W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
  {g : BifoldMetric A} {S : Set M} {S' : Set M'} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
  {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'}
  {collar : ℝ × M → W} {collar' : ℝ × M' → W}
  {e : CylindricalEnd g g₃ collar (Iio (-1))} {e' : CylindricalEnd g g₃' collar' (Ioi 1)}
  {P : BifoldBundle A} {ε : ℝ}

set_option maxSynthPendingDepth 3 in
/-- The 2-forms of a pair in the weighted Sobolev space may be scaled. -/
theorem scaled_mem_weightedValues {v : FrameZeroForm A × FrameTwoForm A}
    (hv : v ∈ weightedValues e e' P ε) (r : ℝ) : (v.1, r • v.2) ∈ weightedValues e e' P ε := by
  obtain ⟨φ, hφ, h⟩ := hv
  have h0 : P.IsTwoForm (0 : FrameTwoForm A) :=
    ⟨fun _ _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp,
      fun _ _ _ _ _ _ _ _ _ _ => by simp⟩
  refine ⟨fun n => ((φ n).1, r • (φ n).2), fun n => ⟨(hφ n).1, ?_, fun i z hz μ ν => ?_, ?_⟩, ?_⟩
  · simpa using isTwoForm_add_smul h0 (hφ n).2.1 r
  · have h1 := selfDual_add_smul (g := g) 0 (φ n).2 r i z μ ν
    rw [zero_add, (hφ n).2.2.1 i z hz μ ν] at h1
    refine h1.trans ?_
    simp [selfDual]
  · refine (hφ n).2.2.2.mono fun i z _ hz => ?_
    rw [valueAt, Prod.mk_eq_zero] at hz ⊢
    exact ⟨hz.1, (congrArg (r • ·) hz.2).trans (smul_zero r)⟩
  · have hb : ∀ (C : Set (Coord 4)), ∀ j ≤ 4, ∃ c : ℝ, ∀ z ∈ C,
        ‖iteratedFDeriv ℝ j (fun _ : Coord 4 => (ContinuousLinearMap.id ℝ End3).prodMap
          (r • ContinuousLinearMap.id ℝ (Fin 4 → Fin 4 → End3))) z‖ ≤ c := fun C j _ => by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact ⟨_, fun z _ => (norm_iteratedFDeriv_zero ..).le⟩
      · exact ⟨0, fun z _ => by simp [iteratedFDeriv_const_of_ne hj.ne']⟩
    exact h.apply (fun n => contDiffOn_valueAt (hφ n).1 (hφ n).2.1)
      (a := fun _ _ => (ContinuousLinearMap.id ℝ End3).prodMap
        (r • ContinuousLinearMap.id ℝ (Fin 4 → Fin 4 → End3))) (fun _ => contDiffOn_const)
      (fun _ _ _ _ => hb _) fun _ _ _ _ => hb _

set_option synthInstance.maxHeartbeats 100000 in
/-- An operator whose 2-forms are doubled has a framing with as many unknowns and equations as one of
the operator itself. -/
theorem isFraming_of_doubled {D : FrameOneForm A → FrameZeroForm A × FrameTwoForm A}
    {U₀ : Set (FrameOneForm A)} {Q₀ : Set (FrameOneForm A → ℝ)}
    {f : Border (FrameOneForm A) (FrameZeroForm A × FrameTwoForm A)}
    (h : f.IsFraming (fun u => CobordismData.deformed.doubled (D u)) U₀ (weightedValues e e' P ε)
      Q₀) :
    ∃ f' : Border (FrameOneForm A) (FrameZeroForm A × FrameTwoForm A), f'.m = f.m ∧ f'.n = f.n ∧
      f'.IsFraming D U₀ (weightedValues e e' P ε) Q₀ := by
  let E : (FrameZeroForm A × FrameTwoForm A) ≃ₗ[ℝ] FrameZeroForm A × FrameTwoForm A :=
    (LinearEquiv.refl ℝ (FrameZeroForm A)).prodCongr
      (LinearEquiv.smulOfNeZero ℝ (FrameTwoForm A) (2 : ℝ) two_ne_zero)
  refine ⟨carryBorder E.symm id f, ?_, ?_, isFraming_carryBorder E
    (fun v hv => scaled_mem_weightedValues hv 2) (fun v hv => ?_) h⟩
  · obtain ⟨m, n, ψ, Q, M⟩ := f
    rfl
  · obtain ⟨m, n, ψ, Q, M⟩ := f
    rfl
  · exact scaled_mem_weightedValues hv 2⁻¹

end FarTopology.Excision

end
