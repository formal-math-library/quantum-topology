/-
The weights of curves for a perturbation that is one almost complex structure.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.UniqueTerm

/-!
# Weights for one almost complex structure

When a perturbation is one almost complex structure, the same for all bare maps, the curves that
have a weight are those that are cut out transversally, and the weight of such a curve is its sign.

## Main result

* `SkeinCount.hasWeight_iff_exists_hasSign`.
-/

open Filter Manifold Set
open scoped Manifold ContDiff Topology

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J J' : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}
  {Λ : Perturbation σ J (range i)} {u : BareMap (range i)} {w : ℚ}

/-- **The weight for one almost complex structure** `J'`: a holomorphic curve has the weight `w`
exactly when it is cut out transversally and `w` is its sign. -/
theorem hasWeight_iff_exists_hasSign (h : ∀ (v : BareMap (range i)) k p, Λ.branch v k p = J')
    (hJ' : IsAlmostComplexStructure J') (ht : σ.IsTamed J')
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hu : u.IsHolomorphic fun _ => J') :
    HasWeight 𝔰 Λ u w ↔ ∃ ε : ℤˣ, HasSign J' u.toFun i 𝔰 ε ∧ w = (ε : ℤ) := by
  have hk (k) : u.IsHolomorphic (Λ.branch u k) := by
    rwa [show Λ.branch u k = fun _ => J' from funext (h u k)]
  have hs (ε : ℤˣ) (hε : HasSign J' u.toFun i 𝔰 ε) : HasWeight 𝔰 Λ u (ε : ℤ) := by
    refine ⟨⟨⟨0, Λ.number_pos⟩, hk _⟩, fun _ => J', fun _ => ε,
      fun k _ => ⟨fun p x _ => congrFun (h u k p) x, hε⟩,
      ⟨univ, fun _ _ _ => .of_forall fun _ _ => trivial, trivial,
        fun v _ => ⟨1, fun k _ p x _ => congrFun (h v _ p) x⟩⟩, ?_⟩
    have : (Λ.number : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Λ.number_pos.ne'
    simp [hk, finsum_eq_sum_of_fintype, this]
  refine ⟨fun hw => ?_, fun ⟨ε, hε, hw⟩ => hw ▸ hs ε hε⟩
  obtain ⟨⟨k, hk'⟩, J₁, ε, h₁, -, -⟩ := id hw
  have h₂ := (BareCurves.hasSign_iff_hasSignFor _ _ _ _ _).1 (h₁ k hk').2
  have h₃ : HasSign J' u.toFun i 𝔰 (ε k) := by
    refine (BareCurves.hasSign_iff_hasSignFor _ _ _ _ _).2 ⟨hJ', ⟨σ, ht, hi⟩, h₂.2.2.1,
      h₂.2.2.2.congr ?_⟩
    have := ChartedSpace.locallyConnectedSpace E X
    refine eventually_nhdsSet_iff_forall.2 (forall_mem_range.2 fun p => ?_)
    filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with x hx
    rw [← (h₁ k hk').1 p x hx, h]
  exact ⟨ε k, h₃, hw.unique (hs _ h₃)⟩

end SkeinCount
