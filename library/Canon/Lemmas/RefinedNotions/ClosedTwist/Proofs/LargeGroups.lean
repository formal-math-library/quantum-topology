/-
Hat complexes over the integers are exact where the first Chern class is large on a surface.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.Proofs.PairReadings
import Canon.Lemmas.RefinedNotions.ClosedTwist.BlockMatrices
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.LargeValues
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnComplexes
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Proofs.MoveLoops

/-!
# Exact hat complexes over the integers

Where the first Chern class takes a value larger than `2 g - 2` on a surface of genus `g ≥ 1`, the
hat groups over the integers are zero for the systems with the absolute signs.  So in a pair of
families of a multi-diagram that lies in the manifold every cycle of the absolute signs is a
boundary.

## Main results

* `RefinedNotions.ClosedTwist.subsingleton_integralGroup_of_lt_abs`: the groups.
* `RefinedNotions.ClosedTwist.exists_differential_eq_of_lt_abs`: the pairs of a multi-diagram.
-/

open Set HeegaardFloer FloerAnalysis StatementNotions FloerAnalysis.TwoHandle
open RefinedNotions.SignedNaturality FurtherTheory.FloerNaturality
open FurtherProofs.ContactClass hiding integralGroup
open FloerTheory.GenericPaths (hasDomainAntichain_of_isAdmissibleFor isRegular_of_mem)
open scoped Manifold ENNReal

namespace RefinedNotions.ClosedTwist

variable {X : BasedThreeManifold} {θ : X.carrier → ℂ} {g : ℕ}

/-- **The adjunction inequality** for the hat groups over the integers, for systems with the
absolute signs. -/
theorem subsingleton_integralGroup_of_lt_abs {s : X.SpinClass} {k : ℤ}
    (hθ : Surface.IsOfType ↥{y | θ y = 1} g 0 0) (hg : 1 ≤ g)
    (hreg : ∀ y, θ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0)
    (hk : MonopoleFloer.HasChernValue X.orientation s θ k) (hlt : 2 * (g : ℤ) - 2 < |k|)
    {n : FloerVertex X .hat s} {o : n.diagram.Orientations} (ho : IsAbsoluteFor s o) :
    Subsingleton (integralGroup n o) := by
  obtain ⟨n₀, o₀, hd, h₀, hp⟩ := exists_subsingleton_plus_of_lt_abs hθ hg hreg hk hlt
  have hd' : 0 < n₀.diagram.genus + 1 - 1 := by omega
  have : Finite n₀.diagram.Generator := AnalyticBridge.finite_generator n₀.diagram
  have h1 : Subsingleton (integralGroup n₀ o₀) := subsingleton_hat_of_plus
    (c := signedCoefficients o₀ n₀.path (n₀.diagram.spinGenerators s)) (fun _ _ _ hk => if_pos hk)
    (levelDifferential_plus_comp_self_of_antichain (isRegular_of_mem hd' n₀.mem_generic)
      (hasDomainAntichain_of_isAdmissibleFor hd' n₀.isAdmissible) o₀) hp
  by_contra h
  obtain ⟨e, -⟩ := SignedFloerLimit.exists_isMoveComposite_of_isAbsoluteFor
    SignedFloerLimit.hasAbsoluteClass (fun _ => ho) (fun _ => h₀)
      (not_subsingleton_iff_nontrivial.1 h)
  exact h e.toEquiv.subsingleton

/-- **Every cycle of the absolute signs is a boundary** where the first Chern class is larger on a
surface than its genus allows. -/
theorem exists_differential_eq_of_lt_abs {M : MultiDiagram 4} [Subsingleton (Fin M.k)]
    {Δ : MultiAnalyticData M} {m : Fin M.k} {i j : Fin 4} {h : i < j} (E : PairEmbedding X Δ m h)
    {J : M.PathOn} (hJ : J ∈ GenericPaths E.diagram)
    (hθ : Surface.IsOfType ↥{y | θ y = 1} g 0 0) (hg : 1 ≤ g)
    (hreg : ∀ y, θ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0) {S : Set (M.Generator i j)}
    (hS : FlavourLevels.IsClassClosed (M.pair i j h.ne) S)
    (hv : ∀ x ∈ S, ∃ t k, x ∈ E.diagram.spinGenerators t ∧
      MonopoleFloer.HasChernValue X.orientation t θ k ∧ 2 * (g : ℤ) - 2 < |k|)
    {a : S →₀ ℤ} (h0 : (absoluteRule M.Surface M.d).differential m J S a = 0) :
    ∃ b, (absoluteRule M.Surface M.d).differential m J S b = a := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Finite (M.Generator i j) := (M.pair i j h.ne).finite_generator
  have hlabel (x : M.Generator i j) : x ∈ E.diagram.spinGenerators (spinLabel E.diagram x) :=
    (preimage_spinLabel E.diagram _).le rfl
  refine exists_matrixMap_eq_of_blocks (σ := fun x : M.Generator i j => spinLabel E.diagram x)
    (fun x y hxy => ?_) (fun x hx y hy => ?_) (fun x hx => ?_) h0
  · by_contra hne
    have : IsEmpty (Degeneration.Disc (M.curve i) (M.curve j) J x y) := ⟨fun φ => hne
      (SpinClass.eq_of_mem_spinGenerators_of_whitneyClass E.diagram (hlabel x) (hlabel y) φ.1.1)⟩
    exact hxy (finsum_of_isEmpty _)
  · exact (hS x y (SpinClass.joined_of_mem_spinGenerators E.diagram (hlabel x)
      (hy ▸ hlabel y))).1 hx
  · obtain ⟨t, k, hxt, hk, hlt⟩ := hv x hx
    obtain rfl : spinLabel E.diagram x = t := (preimage_spinLabel E.diagram t).ge hxt
    let A : Reading X := E.reading (J := fun _ _ => J) hJ
    let n : FloerVertex X .hat (spinLabel E.diagram x) :=
      { diagram := A.diagram
        path := A.path
        inclusion_basepoint := A.inclusion_basepoint
        isAdmissible := A.isAdmissible _
        mem_generic := A.mem_generic }
    obtain ⟨o, ho⟩ : ∃ o : n.diagram.Orientations, IsAbsoluteFor (spinLabel E.diagram x) o :=
      ⟨_, isAbsoluteFor_absoluteSystem _⟩
    have h1 := subsingleton_integralGroup_of_lt_abs hθ hg hreg hk hlt ho
    obtain ⟨ε, hε⟩ := ho
    have hd : 0 < n.diagram.genus + 1 - 1 := M.d_pos
    rw [show (fun x : M.Generator i j => spinLabel E.diagram x) ⁻¹' {spinLabel E.diagram x} =
      E.diagram.spinGenerators (spinLabel E.diagram x) from preimage_spinLabel E.diagram _]
    intro a ha
    refine exists_matrixMap_eq_of_subsingleton (c := officialCount n o) (ε := fun x => ε x.1)
      (fun x y => ?_) h1 ha
    refine (hε.pathCount_eq hd n.mem_generic.1
      (Placement.isLowRegular_of_mem_genericPaths hd n.mem_generic _) x y).trans ?_
    rw [SignRule.twist_one]
    rfl

end RefinedNotions.ClosedTwist
