import Canon.Other.Proofs.Lemmas.Manifold.Regular.LevelSet

/-!
# Half space charts of a nonnegative region read on its boundary surface

An injective map of the region where a regular function is not negative becomes, in the
straightening of the zero set, a map of half of a neighbourhood of the origin, whose plane carries
any given injective parametrisation of the zero set.

## Main results

* `Canon.RegularFunction.exists_sideMap`
-/

noncomputable section

open Set Topology Filter

namespace Canon.RegularFunction

variable {f : RegularFunction} {M : Type*} [TopologicalSpace M]

/-- A map `h` of the region `0 ≤ f` into `S`, meeting `T` in the zero set only, gives in the
straightening at `Y 0` a map of the half `0 ≤ ε z` of a neighbourhood of the origin which on the
plane is `h` of the parametrisation `Y`. -/
theorem exists_sideMap {h : EuclideanSpace ℝ (Fin 3) → M} {S T : Set M}
    (hc : ContinuousOn h {q | 0 ≤ f.toFun q}) (hi : InjOn h {q | 0 ≤ f.toFun q})
    (hS : MapsTo h {q | 0 ≤ f.toFun q} S)
    (hT : ∀ q, 0 ≤ f.toFun q → (h q ∈ T ↔ f.toFun q = 0))
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : D ∈ 𝓝 0)
    {Y : EuclideanSpace ℝ (Fin 2) → f.ZeroSet} (hY : ContinuousOn Y D) (hYi : InjOn Y D)
    {ε : ℝ} (hε : ε ≠ 0) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin 3))) (A : EuclideanSpace ℝ (Fin 3) → M), W ∈ 𝓝 0 ∧
      ContinuousOn A (W ∩ {v | 0 ≤ ε * v 2}) ∧ InjOn A (W ∩ {v | 0 ≤ ε * v 2}) ∧
      (∀ v ∈ W, 0 ≤ ε * v 2 → A v ∈ S ∧ (A v ∈ T ↔ v 2 = 0)) ∧
      ∀ v ∈ W, v 2 = 0 → A v = h (incl (Y !₂[v 0, v 1])) := by
  set x := Y 0
  obtain ⟨hxs, hτ, -⟩ := spaceChart_spec x
  set τ := spaceChart x
  set π₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun v => !₂[v 0, v 1]
  have hπc : Continuous π₀ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) _)
  set w : EuclideanSpace ℝ (Fin 3) → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun v => (ε * v 2, proj x (incl (Y (π₀ v))))
  have hw : ContinuousOn w (π₀ ⁻¹' D) :=
    (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)).continuousOn.prodMk
      (((proj x).continuous.comp isEmbedding_incl.continuous).comp_continuousOn
        (hY.comp hπc.continuousOn fun v hv => hv))
  set W := (π₀ ⁻¹' D) ∩ {v | w v ∈ τ.target ∧ incl (Y (π₀ v)) ∈ τ.source}
  have h00 : π₀ 0 = 0 := by ext i; fin_cases i <;> simp [π₀]
  have hW : W ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) := by
    have hD' : π₀ ⁻¹' D ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) :=
      hπc.continuousAt.preimage_mem_nhds (h00.symm ▸ hD)
    have hw0 : w 0 = τ (incl x) := by simp [w, τ, spaceChart_incl, h00, x]
    refine inter_mem hD' (inter_mem ((hw.continuousAt hD').preimage_mem_nhds ?_) ?_)
    · exact τ.open_target.mem_nhds (hw0 ▸ τ.map_source hxs)
    · refine ((isEmbedding_incl.continuous.comp_continuousOn
        (hY.comp hπc.continuousOn fun v hv => hv)).continuousAt hD').preimage_mem_nhds
        (τ.open_source.mem_nhds ?_)
      simp only [Function.comp_apply, h00]
      exact hxs
  have hf : ∀ v ∈ W, f.toFun (τ.symm (w v)) = ε * v 2 := fun v hv => by
    have e := τ.right_inv hv.2.1
    rw [hτ] at e
    exact congrArg Prod.fst e
  refine ⟨W, fun v => h (τ.symm (w v)), hW, ?_, ?_, fun v hv hvε => ?_, fun v hv hv0 => ?_⟩
  · exact hc.comp (τ.continuousOn_symm.comp (hw.mono fun v hv => hv.1.1) fun v hv => hv.1.2.1)
      fun v hv => show 0 ≤ f.toFun _ from (hf v hv.1).symm ▸ hv.2
  · intro v hv u hu e
    have e' := τ.symm.injOn hv.1.2.1 hu.1.2.1 (hi (show 0 ≤ f.toFun _ from (hf v hv.1).symm ▸ hv.2)
      (show 0 ≤ f.toFun _ from (hf u hu.1).symm ▸ hu.2) e)
    obtain ⟨e2, eY⟩ := Prod.ext_iff.1 e'
    have h2 : v 2 = u 2 := mul_left_cancel₀ hε e2
    have hy : π₀ v = π₀ u := hYi hv.1.1 hu.1.1 (isEmbedding_incl.injective
      (τ.injOn hv.1.2.2 hu.1.2.2 (by rw [spaceChart_incl, spaceChart_incl]; exact Prod.ext rfl eY)))
    have h0 := congrArg (fun p => p 0) hy
    have h1 := congrArg (fun p => p 1) hy
    ext i
    fin_cases i
    · simpa [π₀] using h0
    · simpa [π₀] using h1
    · exact h2
  · have hq : 0 ≤ f.toFun (τ.symm (w v)) := (hf v hv).symm ▸ hvε
    exact ⟨hS hq, by rw [hT _ hq, hf v hv, mul_eq_zero, or_iff_right hε]⟩
  · have e : w v = τ (incl (Y (π₀ v))) := by simp [w, τ, spaceChart_incl, hv0]
    show h (τ.symm (w v)) = _
    rw [e, τ.left_inv hv.2.2]

end Canon.RegularFunction

end
