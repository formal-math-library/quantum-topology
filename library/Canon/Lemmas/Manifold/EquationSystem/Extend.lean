/-
Extensions of systems of local equations.
-/
import Canon.Lemmas.Manifold.ClosedCriticalValues
import Canon.Lemmas.Manifold.EquationSystem.Exists

/-!
# Extensions of systems of local equations

Two systems of local equations of a submanifold of codimension two which agree on the overlap form
one system.  A system on a part of the submanifold is extended, if there are local equations near
each other point.

## Main results

* `Manifold.IsEquationSystem.sumElim`
* `Manifold.IsEquationSystem.exists_of_isCompact`: **a given system can be extended**.
-/

open Set Filter Function
open scoped ContDiff Manifold Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {ι κ : Type*} {U : ι → Set M} {V : κ → Set M} {e : ι → M → ℂ} {f : κ → M → ℂ}

/-- Two systems of local equations which agree on the overlap. -/
theorem IsEquationSystem.sumElim (h : IsEquationSystem I S U e) (h' : IsEquationSystem I S V f)
    (hc : ∀ i j x, x ∈ U i → x ∈ V j → IsConformalAt I (f j) (e i) x) :
    IsEquationSystem I S (Sum.elim U V) (Sum.elim e f) where
  isOpen := Sum.rec h.isOpen h'.isOpen
  contMDiffOn := Sum.rec h.contMDiffOn h'.contMDiffOn
  eq_zero_iff {i _} hx := match i with
    | .inl _ => h.eq_zero_iff hx
    | .inr _ => h'.eq_zero_iff hx
  surjective {i _} hx := match i with
    | .inl _ => h.surjective hx
    | .inr _ => h'.surjective hx
  isConformalAt {i j x} hx hy := match i, j with
    | .inl _, .inl _ => h.isConformalAt hx hy
    | .inl i, .inr j => (hc i j x hx hy).symm
    | .inr j, .inl i => hc i j x hy hx
    | .inr _, .inr _ => h'.isConformalAt hx hy

variable [IsManifold I ∞ M]

/-- The derivative is surjective near a point where it is. -/
theorem eventually_surjective_mfderiv {g : M → ℂ} {x : M} (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x)
    (hs : Surjective (mfderiv I 𝓘(ℝ, ℂ) g x)) :
    ∀ᶠ y in 𝓝 x, Surjective (mfderiv I 𝓘(ℝ, ℂ) g y) := by
  let T : M → E →L[ℝ] ℂ := inTangentCoordinates I 𝓘(ℝ, ℂ) id g (mfderiv I 𝓘(ℝ, ℂ) g) x
  have h1 {y : M} (hy : y ∈ (chartAt H x).source) :
      ∃ A : E ≃L[ℝ] E, ∀ v, T y v = (mfderiv I 𝓘(ℝ, ℂ) g y : E →L[ℝ] ℂ) (A v) := by
    obtain ⟨A, hA⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := x)
      ((extChartAt I x).map_source (x := y) (by rwa [extChartAt_source]))
    refine ⟨A, fun v => ?_⟩
    simp only [T]
    rw [inTangentCoordinates_eq_mfderiv_comp (by exact hy) (by rw [chartAt_self_eq]; trivial)]
    simp only [id_eq]
    rw [← hA, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id]
    rfl
  have h2 : Surjective (T x) := fun w => by
    obtain ⟨A, hA⟩ := h1 (mem_chart_source H x)
    obtain ⟨v, hv⟩ := hs w
    exact ⟨A.symm v, (hA _).trans ((congrArg (mfderiv I 𝓘(ℝ, ℂ) g x : E →L[ℝ] ℂ)
      (A.apply_symm_apply v)).trans hv)⟩
  have h3 : ContinuousAt T x := (hg.mfderiv_const (m := 0) (by simp)).continuousAt
  filter_upwards [h3.eventually (ClosedCriticalValues.eventually_surjective h2),
    (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy hy' w
  obtain ⟨A, hA⟩ := h1 hy'
  obtain ⟨v, hv⟩ := hy w
  exact ⟨A v, (hA v).symm.trans hv⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

/-- **A given system can be extended.**  It contains the submanifold near the closed set `C`, and
the submanifold has local equations near its other points, which form a compact set. -/
theorem IsEquationSystem.exists_of_isCompact (h : IsEquationSystem I S U e) (hS : IsClosed S)
    {C : Set M} (hC : IsClosed C) (hCU : S ∩ C ⊆ ⋃ i, U i) (hSC : IsCompact (S \ interior C))
    (hg : ∀ x ∈ S \ interior C, ∃ g : M → ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y ∧
      (y ∈ S ↔ g y = 0)) ∧ Surjective (mfderiv I 𝓘(ℝ, ℂ) g x)) :
    ∃ (b : Set M) (W : ι ⊕ b → Set M) (f : ι ⊕ b → M → ℂ), IsEquationSystem I S W f ∧
      S ⊆ ⋃ n, W n ∧ ∀ i, f (.inl i) = e i ∧ W (.inl i) ⊆ U i ∧ S ∩ C ∩ U i ⊆ W (.inl i) := by
  have h1 (x : M) : ∃ (O : Set M) (g : M → ℂ), IsOpen O ∧ (x ∈ S \ interior C → x ∈ O) ∧
      ∀ y ∈ O, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y ∧ (y ∈ S ↔ g y = 0) ∧
        Surjective (mfderiv I 𝓘(ℝ, ℂ) g y) := by
    by_cases hx : x ∈ S \ interior C
    · obtain ⟨g, hg, hgs⟩ := hg x hx
      obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1
        (hg.and (eventually_surjective_mfderiv hg.self_of_nhds.1 hgs))
      exact ⟨O, g, hOo, fun _ => hxO, fun y hy => ⟨(hO hy).1.1, (hO hy).1.2, (hO hy).2⟩⟩
    · exact ⟨∅, 0, isOpen_empty, fun h => absurd h hx, fun _ h => h.elim⟩
  choose O g hO hxO hOg using h1
  obtain ⟨b, hb⟩ := hSC.elim_finite_subcover O hO fun x hx => mem_iUnion.2 ⟨x, hxO x hx⟩
  exact ⟨b, exists_isEquationSystem hS hC (U := fun x : b => O x) (g := fun x : b => g x)
    (fun x => hO x) (fun x y hy => (hOg x y hy).1.contMDiffWithinAt)
    (fun x hx => by simpa using hb hx) (fun x y hy => (hOg x y hy).2.1.symm)
    (fun x y hy => (hOg x y hy.1).2.2) h hCU⟩

end Manifold
