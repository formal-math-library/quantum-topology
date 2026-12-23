/-
Stable contractibility and the shift of degree.
-/
import Canon.Lemmas.Spectrum.LoopMapBijective

/-!
# Stable contractibility is invariant under the shift of degree

The frame `(T, n)` stands for the degree `n - dim T`.  Adding a fixed line to `T` and one circle
to `S^n` does not change the group, and looping lowers the degree by one.  So stable
contractibility is seen in the frames with a circle to spare, and a prespectrum is stably
contractible exactly when its loop prespectrum is.

## Main results

* `CoordinateFree.GPrespectrum.nonempty_homotopyGroup_equiv_of_lineData`: `(T + L, n + 1)` and
  `(T, n)` have equivalent groups.
* `CoordinateFree.GPrespectrum.isStablyContractible_iff_forall_succ`: the frames `(T, n + 1)`
  suffice.
* `CoordinateFree.GPrespectrum.isStablyContractible_loop_iff`: invariance under loops.
-/

universe w u v

open OnePoint Topology

noncomputable section

namespace CoordinateFree.GPrespectrum

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {X : GPrespectrum.{w, u, v} 𝒰} {H : Subgroup G}
  {T T' : 𝒰.indexingSet}

/-- Adding a fixed line to the indexing space and a circle to the sphere keeps the group: the
degree `(n + 1) - (dim T + 1)` is the degree `n - dim T`. -/
theorem nonempty_homotopyGroup_equiv_of_lineData (L : LineData T T') (n : ℕ) :
    Nonempty (X.homotopyGroup H T' (n + 1) ≃ X.homotopyGroup H T n) :=
  ⟨lineEquiv L (consFin n)⟩

/-- The sum of a space fixed by `H` and a fixed line is fixed by `H`. -/
theorem LineData.act_eq_self (L : LineData T T') (hT : ∀ g ∈ H, ∀ t ∈ T.1, 𝒰.act g t = t) :
    ∀ g ∈ H, ∀ t ∈ T'.1, 𝒰.act g t = t := by
  intro g hg t ht
  rw [L.hT] at ht
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 ht
  rw [map_add, hT g hg y hy, L.fix g z hz]

/-- A prespectrum is stably contractible when the groups at all frames `(T, n + 1)` vanish. -/
theorem isStablyContractible_iff_forall_succ :
    X.IsStablyContractible ↔ ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ T : 𝒰.indexingSet,
      (∀ g ∈ H, ∀ t ∈ T.1, 𝒰.act g t = t) → ∀ n, Subsingleton (X.homotopyGroup H T (n + 1)) := by
  refine ⟨fun h H hH T hT n => h H hH T hT (n + 1), fun h H hH T hT n => ?_⟩
  obtain ⟨T', L⟩ := someLine T
  obtain ⟨e⟩ := nonempty_homotopyGroup_equiv_of_lineData (X := X) (H := H) L n
  have := h H hH T' (L.act_eq_self hT) n
  exact e.symm.subsingleton

/-- The loop prespectrum is stably contractible exactly when the prespectrum is. -/
theorem isStablyContractible_loop_iff :
    X.loop.IsStablyContractible ↔ X.IsStablyContractible := by
  constructor
  · intro h
    refine isStablyContractible_iff_forall_succ.2 fun H hH T hT n => ?_
    have := h H hH T hT n
    exact (Equiv.ofBijective _ (loopMap_bijective X H T n)).symm.subsingleton
  · intro h H hH T hT n
    have := h H hH T hT (n + 1)
    exact (Equiv.ofBijective _ (loopMap_bijective X H T n)).subsingleton

end CoordinateFree.GPrespectrum

end
