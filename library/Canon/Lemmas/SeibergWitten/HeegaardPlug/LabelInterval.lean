/-
Paths are near one generator as long as their spinors are large off its lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSlices

/-!
# Paths near a generator on an interval

The generator near which a path of pairs lies does not change as long as the spinors are large off
the lines of this generator.

## Main result

* `SeibergWitten.HeegaardPlug.IsNearLabel.of_isPreconnected`
-/

open Complex HeegaardFloer Metric Set SymmetricProductSpace Topology
open SeibergWitten.LargeField (alphaPath)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **A path near a generator** stays near it as long as its spinors are large off the lines of this
generator. -/
theorem IsNearLabel.of_isPreconnected {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε s s' : ℝ}
    {F : PlugField o ι a b c thin T L} {P : PathSequence o} {y : SymmetricProductSpace S g}
    {k n : ℕ} (h : IsNearLabel P F ε y k n s) (hF : F.IsThin) (hD : IsPlugDiagram a b c T)
    (hε : F.IsFine ε) (hy : ∀ p ∈ points y, p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b)
    (hPF : P.field n = F.toExactField) (hP : MonopoleFloer.IsSmoothFamily (P.path n)) {J : Set ℝ}
    (hJ : IsPreconnected J) (hs : s ∈ J) (hs' : s' ∈ J)
    (hα : ∀ s ∈ J, ∀ t, |t| ≤ 1 → ∀ z ∈ F.screen, ε ≤ ‖F.winding z‖ →
      (∀ p ∈ points y, ∀ q ∈ chartDisc p ε, ∀ t' ∈ Ioo 1 2, z ≠ F.page (q, t')) →
        7 / 8 ≤ ‖alphaPath (P.field n).isFrame (fun z => (P.field n).vector (P.direction z) z)
          (P.field n).field (P.path n) (s + t) z‖ ^ 2) :
    IsNearLabel P F ε y k n s' := by
  have hF1 : ∀ᶠ z in 𝓝ˢ F.screen, (∀ j, (P.field n).frame j z = (P.field n).frame j z) ∧
      (P.field n).field z = (P.field n).field z ∧
        (P.field n).field z ⬝ᵥ (P.field n).field z = 1 := by
    filter_upwards [hF.eventually_dotProduct_self hD.lt] with z hz
    exact ⟨fun _ => rfl, rfl, hPF ▸ hz⟩
  refine hJ.induction₂' (fun s s' => IsNearLabel P F ε y k n s → IsNearLabel P F ε y k n s')
    (fun s hs => ?_) (fun _ _ _ _ _ _ h h' h'' => h' (h h'')) hs hs' h
  have h1 : ∀ᶠ s' in 𝓝 s, ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ F.screen,
      ‖(P.path n (s' + q.1)).2 q.2 - (P.path n (s + q.1)).2 q.2‖ < 1 / 16 := by
    refine (isCompact_Icc.prod F.isCompact_screen).eventually_forall_of_forall_eventually
      fun q _ => ?_
    have h2 : Continuous fun z : ℝ × ℝ × M => ‖(P.path n (z.1 + z.2.1)).2 z.2.2 -
        (P.path n (s + z.2.1)).2 z.2.2‖ := by
      have h3 : Continuous fun p : ℝ × M => (P.path n p.1).2 p.2 := hP.2.continuous
      exact ((h3.comp (f := fun z : ℝ × ℝ × M => (z.1 + z.2.1, z.2.2)) (by fun_prop)).sub
        (h3.comp (f := fun z : ℝ × ℝ × M => (s + z.2.1, z.2.2)) (by fun_prop))).norm
    exact h2.continuousAt.eventually_lt_const (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s' h1 hs'
  refine ⟨fun h => h.of_norm_sub_le hD hε hy hF1 rfl hP hP (hα s hs) fun t ht z hz => ?_,
    fun h => h.of_norm_sub_le hD hε hy hF1 rfl hP hP (hα s' hs') fun t ht z hz => ?_⟩
  · exact (h1 (t, z) ⟨abs_le.1 ht, hz⟩).le
  · rw [norm_sub_rev]
    exact (h1 (t, z) ⟨abs_le.1 ht, hz⟩).le

end SeibergWitten.HeegaardPlug
