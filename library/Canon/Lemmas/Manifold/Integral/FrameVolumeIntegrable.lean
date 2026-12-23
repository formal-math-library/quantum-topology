/-
The integral of a form of top degree over a manifold with a frame, for forms which are only
integrable.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.Integral.FrameVolume

/-!
# Integrals of integrable forms of top degree over a parallelised manifold

`Manifold.integral_eq_integral_frameVolume` computes the integral of a form of top degree which
is continuous in charts, on a compact manifold with a frame, as an integral for the volume of
the frame.  The same formula holds for a form whose value on the frame is merely integrable for
that volume: this is the case of forms with components of Sobolev class, which need not be
continuous.

## Main results

* `Manifold.integral_eq_integral_frameVolume_of_integrable`: the formula for integrable forms.
* `Manifold.integral_eq_integral_frameVolume_of_hasCompactSupport`: the same for forms with
  compact support on a manifold which need not be compact.
* `Manifold.wedgeOne_mul_apply_frame`: the value on a frame of a three-manifold of the wedge
  product of a one-form and a two-form, both real valued.
* `Manifold.integral_wedgeOne_eq_integral_frameVolume`: the integral of such a product.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function

noncomputable section

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **Integration of an integrable form with compact support over a parallelised manifold.**  On a
manifold without boundary with a smooth frame `e`, ordered by `σ` so that it defines the
orientation `o` at every point, the integral of a form `α` of top degree whose value on the frame
is integrable for the volume measure of the frame and has compact support is the integral of that
function. -/
theorem integral_eq_integral_frameVolume_of_hasCompactSupport [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] (o : Orientation I M)
    (he : IsLocalFrameOn I E ∞ e univ) (σ : ι ≃ Fin (finrank ℝ E))
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex σ).orientation = o.toFun x)
    {k : ℕ} (h : k = finrank ℝ E) {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F}
    (hα : Integrable (fun x => α x (fun i => e (σ.symm (Fin.cast h i)) x)) (frameVolume e))
    (hαc : HasCompactSupport fun x => α x (fun i => e (σ.symm (Fin.cast h i)) x)) :
    integral I o α = ∫ x, α x (fun i => e (σ.symm (Fin.cast h i)) x) ∂frameVolume e := by
  classical
  set G : M → F := fun x => α x (fun i => e (σ.symm (Fin.cast h i)) x) with hG
  set ρ := (chartPartition I M).1 with hρ
  have hsub : ∀ c, tsupport (ρ c) ⊆ (chartAt H c).source := (chartPartition I M).2
  have hint : ∀ c : M, Integrable (fun x => ρ c x • G x) (frameVolume e) := fun c =>
    hα.bdd_smul 1 (ρ c).contMDiff.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (ρ.nonneg c x)]
        exact ρ.le_one c x)
  -- each chart integral is an integral for the volume of the frame
  have hpiece : ∀ c : M, chartIntegral I (finBasis ℝ E).addHaar
      (formDensity I o α h (finBasis ℝ E)) c (ρ c) = ∫ x, ρ c x • G x ∂frameVolume e := by
    intro c
    have hzero : ∀ x, x ∉ (chartAt H c).source → ρ c x • G x = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hsub c hx')), zero_smul]
    have ha : ∫ x, ρ c x • G x ∂frameVolume e = ∫ x, ρ c x • G x ∂chartVolume e c := by
      rw [← frameVolume_restrict_chartAt_source e c]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hzero x hx).symm
    have hmeas : AEStronglyMeasurable (fun x => ρ c x • G x) (chartVolume e c) := by
      rw [← frameVolume_restrict_chartAt_source e c]
      exact (hint c).aestronglyMeasurable.restrict
    rw [ha, integral_chartVolume he c hmeas]
    unfold chartIntegral
    refine setIntegral_congr_fun (measurableSet_extChartAt_target I c) fun y hy => ?_
    have hx := (extChartAt I c).map_target hy
    have key := toReal_chartDensity_smul_apply_frame I o he σ ho α h hx
    rw [(extChartAt I c).right_inv hy] at key
    show (ρ c _ * chartJac I c _) • formDensity I o α h (finBasis ℝ E) _ =
      (chartDensity e c y).toReal • (ρ c _ • G _)
    rw [mul_smul, ← key, smul_comm]
  -- only finitely many functions of the partition of unity do not vanish
  have hfin : {c | (support (ρ c) ∩ tsupport G).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hαc
  have hsupp : ∀ c, c ∉ hfin.toFinset → ∀ x, ρ c x • G x = 0 := by
    intro c hc x
    by_contra hne
    rw [smul_eq_zero, not_or] at hne
    exact hc (hfin.mem_toFinset.2 ⟨x, hne.1, subset_tsupport _ hne.2⟩)
  unfold integral
  rw [dif_pos h]
  refine (chartSum_eq_finsum_chartIntegral I o α h (finBasis ℝ E) (finBasis ℝ E).addHaar
    (fun c => ⇑(ρ c)) id).trans ?_
  simp only [id, hpiece]
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc => by
      by_contra hcn
      refine hc ?_
      simp [hsupp c hcn],
    ← integral_finsetSum _ fun c _ => hint c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ∑ c ∈ hfin.toFinset, ρ c x • G x = G x
  by_cases hx : G x = 0
  · simp [hx]
  · rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc => by
        by_contra hcn
        exact (smul_ne_zero hc hx) (hsupp c hcn x),
      ρ.sum_eq_one (mem_univ x), one_smul]

/-- **Integration of an integrable form over a parallelised manifold.**  Let `M` be a compact
manifold without boundary with a smooth frame `e`, ordered by `σ` so that it defines the
orientation `o` at every point.  The integral over `M` of a form `α` of top degree whose value
`α (e₁, …, eₙ)` on the frame is integrable for the volume measure of the frame is the integral
of that function; no continuity is asked of the form. -/
theorem integral_eq_integral_frameVolume_of_integrable [T2Space M] [CompactSpace M]
    [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] (o : Orientation I M)
    (he : IsLocalFrameOn I E ∞ e univ) (σ : ι ≃ Fin (finrank ℝ E))
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex σ).orientation = o.toFun x)
    {k : ℕ} (h : k = finrank ℝ E) {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] F}
    (hα : Integrable (fun x => α x (fun i => e (σ.symm (Fin.cast h i)) x)) (frameVolume e)) :
    integral I o α = ∫ x, α x (fun i => e (σ.symm (Fin.cast h i)) x) ∂frameVolume e :=
  integral_eq_integral_frameVolume_of_hasCompactSupport I o he σ ho h hα
    (HasCompactSupport.of_compactSpace _)

end General

section Three

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [IsManifold I ∞ M] in
/-- The wedge product of a real one-form `α` and a real two-form `β` on a three-manifold takes
on a triple of vector fields `e 0, e 1, e 2` the value
`∑ k, α (e k) * β (e (k + 1), e (k + 2))`, indices modulo three. -/
theorem wedgeOne_mul_apply_frame (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) :
    wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) α β x ![e 0 x, e 1 x, e 2 x] =
      ∑ k : Fin 3, α x (fun _ => e k x) * β x ![e (k + 1) x, e (k + 2) x] := by
  have h1 : ∀ v : TangentSpace I x, α x ![v] = α x (fun _ => v) := fun v => by
    congr 1
    funext i
    fin_cases i
    rfl
  have h2 : β x ![e 0 x, e 2 x] = -β x ![e 2 x, e 0 x] := by
    have h := (β x).toAlternatingMap.map_swap ![e 2 x, e 0 x] (show (0 : Fin 2) ≠ 1 by decide)
    have h' : (![e 2 x, e 0 x] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![e 0 x, e 2 x] := by
      funext i
      fin_cases i <;> rfl
    rw [h'] at h
    exact h
  rw [wedgeOne_apply_two, Fin.sum_univ_three, h1, h1, h1, h2]
  simp only [ContinuousLinearMap.mul_apply']
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  rw [e01, e02, e11, e12, e21, e22]
  ring

/-- **The integral of a product with compact support of a one-form and a two-form** on a
parallelised three-manifold without boundary, as the integral for the volume of the frame. -/
theorem integral_wedgeOne_eq_integral_frameVolume_of_hasCompactSupport [T2Space M]
    [SigmaCompactSpace M]
    [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] (o : Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hint : Integrable (fun x => ∑ k : Fin 3, α x (fun _ => e k x) *
      β x ![e (k + 1) x, e (k + 2) x]) (frameVolume e))
    (hsupp : HasCompactSupport fun x => ∑ k : Fin 3, α x (fun _ => e k x) *
      β x ![e (k + 1) x, e (k + 2) x]) :
    integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) α β) =
      ∫ x, ∑ k : Fin 3, α x (fun _ => e k x) * β x ![e (k + 1) x, e (k + 2) x]
        ∂frameVolume e := by
  have h3 : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  have hval : ∀ x, wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) α β x
      (fun i => e ((finCongr h3).symm (Fin.cast h3 i)) x) =
      ∑ k : Fin 3, α x (fun _ => e k x) * β x ![e (k + 1) x, e (k + 2) x] := by
    intro x
    rw [← wedgeOne_mul_apply_frame I α β x]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [integral_eq_integral_frameVolume_of_hasCompactSupport I o he (finCongr h3) ho h3
    (by simpa only [hval] using hint) (by simpa only [hval] using hsupp)]
  exact integral_congr_ae (Filter.Eventually.of_forall hval)

/-- **The integral of the product of a one-form and a two-form on a parallelised
three-manifold.**  On a compact three-manifold without boundary with a smooth frame `e` which
defines the orientation, the integral of the wedge product of a real one-form `α` and a real
two-form `β` is the integral, for the volume of the frame, of
`∑ k, α (e k) * β (e (k + 1), e (k + 2))`, as soon as this function is integrable. -/
theorem integral_wedgeOne_eq_integral_frameVolume [T2Space M] [CompactSpace M]
    [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] (o : Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
    (β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hint : Integrable (fun x => ∑ k : Fin 3, α x (fun _ => e k x) *
      β x ![e (k + 1) x, e (k + 2) x]) (frameVolume e)) :
    integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) α β) =
      ∫ x, ∑ k : Fin 3, α x (fun _ => e k x) * β x ![e (k + 1) x, e (k + 2) x]
        ∂frameVolume e :=
  integral_wedgeOne_eq_integral_frameVolume_of_hasCompactSupport I o he ho α β hint
    (HasCompactSupport.of_compactSpace _)

end Three

end Manifold
