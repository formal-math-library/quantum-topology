/-
Solutions over bifolds with ends tend to given critical connections of disconnected slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ComponentSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ExactLimits

/-!
# Solutions near given critical connections of slices with several components

Over a bifold of dimension four with cylindrical ends, whose slices may have several components, let
a solution over the orbifold be close to given critical connections of the slices. After a gauge
transformation it is a connection over the bifold which tends exponentially to these connections.

## Main result

* `RefinedNotions.exists_tendsTo_components_of_mem_near`
-/

open scoped Manifold ContDiff Quaternion
open InstantonWeb FurtherProofs.Orbifold FurtherProofs.Orbifold.Official SliceDatum
open GaugeAnalysis (isOneForm_sub)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace RefinedNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {κ : Type} [Finite κ] {g : BifoldMetric A} {P : BifoldBundle A}
  {N : κ → BifoldSlice} {ε ρ : κ → ℝ} [LindelofSpace W] [T2Space W] [MeasurableSpace W]
  [BorelSpace W] {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}

/-- **Solutions near the critical connections** `α` of the slices tend to them after a gauge
transformation. -/
theorem exists_tendsTo_components_of_mem_near (m : D.Model ho hA S δ) (hSl : ∀ e, (S e).IsLocal)
    (hS : ∀ e, (S e).IsRegular) {a : Bifold A → FormSpace} (ha : m.bundle.IsConnection a)
    {α : ∀ e, FrameOneForm (N e).atlas} (hα : ∀ e, (N e).bundle.IsConnection (α e))
    {X : ∀ e, {X // (S e).IsCritical X}}
    (hX : ∀ e, (X e).1 = toForm (N e).metric (N e).convex_domain (α e - (N e).form))
    (h : a ∈ m.ends.near X) (hs : ∀ e, ∃ r, (m.ends.toEnd e).IsSolutionAfter a r) {r : ℝ}
    (hr : 0 < r) : ∃ u ∈ m.bundle.gaugeGroup, ∃ B, P.IsConnection B ∧
      m.read (B - m.form) = m.bundle.gaugeTransform u a ∧ D.TendsTo B α r := by
  have hN (e : κ) : ((N e).datum (S e)).term.IsLocal := hSl e
  have h0 (e : κ) : Nonempty ((N e).datum (S e)).CriticalClass := ⟨⟦X e⟧⟩
  have hL := areLocalParts_component hN
  have h' := (QuaternionBundle.Ends.near_divide (W := m.ends)
    (ε' := fun e : Σ k, ConnectedComponents ((N k).datum (S k)).Slice => ε e.1) (fun _ => rfl) hL
    X).symm ▸ h
  obtain ⟨u, hu, A₁, -, hA₁, δ₀, hδ₀, hd⟩ :=
    QuaternionBundle.Ends.exists_orderSize_sub_le_exp_of_mem_near m.ends.components
      (fun e => isRegular_component (hN e.1) (hS e.1) e.2) ha h' fun e => by
        obtain ⟨r, hr⟩ := hs e.1
        refine ⟨max r 0, fun t y ht i => ?_⟩
        obtain ⟨ht1, ht0⟩ := max_lt_iff.1 ht
        have h1 := hr t (((N e.1).datum (S e.1)).inclusion e.2 y) ht1 i
        have h2 := (m.ends.toEnd e.1).isConnection_slice ha ht0
        have h3 := congrFun (hL.toFun_comp e h2) y
        rw [m.ends.slice_components]
        refine Eq.trans (congrArg₂ (· + ·) ?_ (congrArg (fun v => v i) h3)) h1
        exact congrArg _ (m.ends.components_map e (t, y))
  obtain ⟨B, hB, hBu, α', hα', hBα'⟩ :=
    m.exists_tendsTo_of_orderSize_le (X := X) (ha.gaugeTransform hu) (fun e t y ht => by
      obtain ⟨k, z, rfl⟩ := ((N e).datum (S e)).exists_inclusion_eq y
      exact hA₁ ⟨e, k⟩ t z ht) hδ₀ hd hr
  have h1 : α' = α := funext fun e => by
    have h2 := isOneForm_sub (hα' e).1 (N e).isConnection
    have h3 := isOneForm_sub (hα e) (N e).isConnection
    refine sub_left_injective (b := (N e).form) ?_
    show α' e - (N e).form = α e - (N e).form
    rw [← ofForm_toForm (N e).metric (N e).convex_domain h2, ← (hα' e).2, hX,
      ofForm_toForm (N e).metric (N e).convex_domain h3]
  exact ⟨u, hu, B, hB, hBu, h1 ▸ hBα'⟩

end RefinedNotions
