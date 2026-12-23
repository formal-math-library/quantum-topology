import Canon.Lemmas.Topology.TwoSidedBarBasic
import Mathlib.Topology.CompactOpen

/-!
# The two-sided bar construction: continuity in a parameter

A map from the product of `MulAction.TwoSidedBar H G F` with a locally compact space is
continuous as soon as it is continuous along the simplices over compact Hausdorff spaces. This
gives the joint continuity of the action of a locally compact group through the first factor.
-/

universe u

namespace MulAction.TwoSidedBar

variable {H G F : Type u} [Group G] [MulAction Gᵐᵒᵖ H] [MulAction G F]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace F]

/-- A map from the product of `B(H, G, F)` with a locally compact space `K` is continuous as
soon as its composites with the classes of the continuous maps from compact Hausdorff spaces to
the spaces `H × G^n × F × Δ^n`, times `K`, are continuous. -/
theorem continuous_uncurry_of_forall_compHaus {K : Type*} [TopologicalSpace K]
    [LocallyCompactSpace K] {Y : Type*} [TopologicalSpace Y] {f : TwoSidedBar H G F → K → Y}
    (h : ∀ (n : ℕ) (S : CompHaus.{u})
      (g : C(S, (H × (Fin n → G) × F) × stdSimplex ℝ (Fin (n + 1)))),
      Continuous fun q : S × K => f (mk (g q.1).1 (g q.1).2) q.2) :
    Continuous fun q : TwoSidedBar H G F × K => f q.1 q.2 := by
  have h₁ : ∀ p, Continuous (f p) := by
    intro p
    obtain ⟨n, b, s, rfl⟩ := exists_mk p
    exact (h n (CompHaus.of PUnit.{u + 1}) (ContinuousMap.const _ (b, s))).comp
      (f := fun k : K => ((PUnit.unit : PUnit.{u + 1}), k)) (by fun_prop)
  have h₂ : Continuous fun p => (⟨f p, h₁ p⟩ : C(K, Y)) :=
    continuous_of_forall_compHaus fun n S g => (ContinuousMap.curry ⟨_, h n S g⟩).continuous
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨_, h₂⟩

/-- A locally compact Hausdorff group which acts continuously on `H`, commuting with the right
action of `G`, acts continuously on `B(H, G, F)`: the action map `Γ × B(H, G, F) → B(H, G, F)`
is continuous for the product topology. -/
theorem continuous_smul {Γ : Type u} [TopologicalSpace Γ] [LocallyCompactSpace Γ] [T2Space Γ]
    [SMul Γ H] [SMulCommClass Γ Gᵐᵒᵖ H] [ContinuousSMul Γ H] :
    Continuous fun q : Γ × TwoSidedBar H G F => q.1 • q.2 := by
  have : Continuous fun q : TwoSidedBar H G F × Γ => q.2 • q.1 :=
    continuous_uncurry_of_forall_compHaus (f := fun p γ => γ • p) fun n S g =>
      continuous_mk (Z := S × Γ)
        (((continuous_snd.smul
          (continuous_fst.comp (continuous_fst.comp (g.continuous.comp continuous_fst))))).prodMk
          (continuous_snd.comp (continuous_fst.comp (g.continuous.comp continuous_fst))))
        (continuous_snd.comp (g.continuous.comp continuous_fst))
  exact this.comp continuous_swap

end MulAction.TwoSidedBar
