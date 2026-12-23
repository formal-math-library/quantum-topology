/-
Perturbation schemes are choices of stable maps.
-/
import Canon.Geometry.SkeinCount.Scheme
import Canon.Lemmas.SkeinCount.StableMaps

/-!
# Perturbation schemes are choices of stable maps

A perturbation scheme is a path-connected space with a set of isomorphism classes of stable maps
for each of its points: every such choice is one, and the space of all stable maps has the same
points in every scheme.

## Main results

* `SkeinsOnBranes.PerturbationScheme.exists_moduli`: every choice of stable maps is a scheme.
* `SkeinsOnBranes.PerturbationScheme.existsUnique_equiv_point`: the points of two schemes
  correspond in exactly one way.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes.PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {T N : Type} [TopologicalSpace T] (Y : T → SymplecticForm 𝓘(ℝ, E) X × (N → X))
  (A : relativeHomology ℤ (univ : Set (X × T)) (track fun t => (Y t).2) (subset_univ _) 2)

attribute [local instance] PerturbationScheme.paramTopology

/-- **Every choice of stable maps is a perturbation scheme.**  For each parameter `l` in a
path-connected space `P` let `M l` be a set of stable maps of class `A`, closed under isomorphism.
There is a scheme with the parameters `P`, in which the maps of `l` are those in `M l`. -/
theorem exists_moduli {P : Type} [TopologicalSpace P] [PathConnectedSpace P] {time : P → T}
    (ht : Continuous time) {M : P → Set (NodalMap E X)}
    (hM : ∀ l, ∀ u ∈ M l, u.IsStableMap Y A (time l))
    (hiso : ∀ l u v, u.Isomorphic v → u ∈ M l → v ∈ M l) :
    ∃ (S : PerturbationScheme.{1} Y A) (e : P ≃ₜ S.Param), ∀ l, S.time (e l) = time l ∧
      ∀ u, u ∈ M l ↔ ∃ c ∈ S.moduli (e l), (S.curve c).Isomorphic u := by
  let r : Setoid {u : NodalMap E X // ∃ s, u.IsStableMap Y A s} :=
    ⟨fun u v => u.1.Isomorphic v.1, fun u => .refl u.1, fun h => h.symm, fun h h' => h.trans h'⟩
  have hout (u : {u : NodalMap E X // ∃ s, u.IsStableMap Y A s}) :
      (⟦u⟧ : Quotient r).out.1.Isomorphic u.1 := Quotient.mk_out (s := r) u
  let _ : TopologicalSpace (Quotient r) := ⊥
  have : DiscreteTopology (Quotient r) := ⟨rfl⟩
  exact ⟨{
    Point := Quotient r
    curve := fun c => c.out.1
    isCurveAt := fun c => c.out.2
    existsUnique := fun u s hu => ⟨⟦⟨u, s, hu⟩⟧, hout ⟨u, s, hu⟩, fun c hc =>
      c.out_eq.symm.trans (Quotient.sound hc)⟩
    hasCurveTopology := hasCurveTopology_of_discreteTopology _
    Param := P
    pathConnected := inferInstance
    time := time
    continuous_time := ht
    moduli := fun l => {c | c.out.1 ∈ M l}
    isCurveAt_time := fun l c hc => hM l _ hc }, Homeomorph.refl P, fun l => ⟨rfl, fun u =>
      ⟨fun hu => ⟨⟦⟨u, time l, hM l u hu⟩⟧, hiso l _ _ (hout _).symm hu, hout _⟩,
        fun ⟨_, hc, hcu⟩ => hiso l _ _ hcu hc⟩⟩⟩

variable {Y A}

/-- Each map that a point of one scheme names is named by exactly one point of any other. -/
theorem existsUnique_point (S S' : PerturbationScheme Y A) (c : S.Point) :
    ∃! c', (S'.curve c').Isomorphic (S.curve c) :=
  let ⟨s, hs⟩ := S.isCurveAt c
  S'.existsUnique _ s hs

/-- **The points of two schemes correspond in exactly one way**, namely so that they name isomorphic
maps. -/
theorem existsUnique_equiv_point (S S' : PerturbationScheme Y A) :
    ∃! φ : S.Point ≃ S'.Point, ∀ c, (S'.curve (φ c)).Isomorphic (S.curve c) := by
  choose φ hφ _ using existsUnique_point S S'
  choose ψ hψ _ using existsUnique_point S' S
  refine ⟨⟨φ, ψ, fun c => ?_, fun c => ?_⟩, hφ, fun f hf => Equiv.ext fun c =>
    (existsUnique_point S S' c).unique (hf c) (hφ c)⟩
  · exact (existsUnique_point S S c).unique ((hψ _).trans (hφ c)) (.refl _)
  · exact (existsUnique_point S' S' c).unique ((hφ _).trans (hψ c)) (.refl _)

end SkeinsOnBranes.PerturbationScheme
