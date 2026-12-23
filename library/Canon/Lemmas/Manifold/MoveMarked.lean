/-
Moving one marked point in every component of a manifold.
-/
import Canon.Lemmas.Manifold.MovePoints

/-!
# Moving one marked point in every component

Let `M` be a Hausdorff manifold without boundary with finitely many components, and let `Y₁` and
`Y₂` be two sets of points of `M` with exactly one point in every connected component.  There is
a diffeomorphism of `M` that maps `Y₁` onto `Y₂`, maps every component to itself and preserves
every orientation: in each component the point of `Y₁` is moved to the point of `Y₂` by a
diffeomorphism that fixes the points of the other components
(`Manifold.exists_diffeomorph_apply_eq_of_isPreconnected`).

## Main results

* `Manifold.exists_diffeomorph_image_eq_of_existsUnique_mk`: the statement above.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Moving one marked point in every component.**  Let `M` be a finite-dimensional Hausdorff
manifold all of whose points are interior points, locally connected and with finitely many
connected components, and let `Y₁` and `Y₂` be sets of points of `M` with exactly one point in
every component.  There is a diffeomorphism of `M` which maps `Y₁` onto `Y₂`, maps every
component to itself and preserves every orientation. -/
theorem exists_diffeomorph_image_eq_of_existsUnique_mk [LocallyConnectedSpace M]
    [Finite (ConnectedComponents M)] (hM : ∀ x : M, I.IsInteriorPoint x) {Y₁ Y₂ : Set M}
    (h₁ : ∀ c : ConnectedComponents M, ∃! x, x ∈ Y₁ ∧ ConnectedComponents.mk x = c)
    (h₂ : ∀ c : ConnectedComponents M, ∃! x, x ∈ Y₂ ∧ ConnectedComponents.mk x = c) :
    ∃ φ : M ≃ₘ⟮I, I⟯ M, φ '' Y₁ = Y₂ ∧
      (∀ x, ConnectedComponents.mk (φ x) = ConnectedComponents.mk x) ∧
      ∀ o : Orientation I M, o.Preserves o φ := by
  classical
  cases nonempty_fintype (ConnectedComponents M)
  have key : ∀ s : Finset (ConnectedComponents M), ∃ φ : M ≃ₘ⟮I, I⟯ M,
      (∀ x, ConnectedComponents.mk x ∉ s → φ x = x) ∧
      (∀ x, ConnectedComponents.mk (φ x) = ConnectedComponents.mk x) ∧
      (∀ x ∈ Y₁, ConnectedComponents.mk x ∈ s → φ x ∈ Y₂) ∧
      ∀ o : Orientation I M, o.Preserves o φ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl I M ∞, fun _ _ => rfl, fun _ => rfl,
        fun x _ hx => absurd hx (Finset.notMem_empty _), fun o => Orientation.Preserves.id o⟩
    | insert c s hc ih =>
      obtain ⟨φ, hφs, hφc, hφY, hφo⟩ := ih
      obtain ⟨y₁, ⟨hy₁, hy₁c⟩, hy₁u⟩ := h₁ c
      obtain ⟨y₂, ⟨hy₂, hy₂c⟩, -⟩ := h₂ c
      have hWeq : ConnectedComponents.mk ⁻¹' {c} = connectedComponent y₁ := by
        rw [← hy₁c, connectedComponents_preimage_singleton]
      have hWo : IsOpen (ConnectedComponents.mk ⁻¹' {c} : Set M) :=
        hWeq ▸ isOpen_connectedComponent
      have hWp : IsPreconnected (ConnectedComponents.mk ⁻¹' {c} : Set M) :=
        hWeq ▸ isPreconnected_connectedComponent
      obtain ⟨ψ, hψ, hψW, hψo, -⟩ := exists_diffeomorph_apply_eq_of_isPreconnected hWo hWp
        (fun x _ => hM x) (a := y₁) (b := y₂) hy₁c hy₂c
      have hψc : ∀ z, ConnectedComponents.mk (ψ z) = ConnectedComponents.mk z := by
        intro z
        by_cases hz : ConnectedComponents.mk z = c
        · have h1 : ConnectedComponents.mk (ψ z) = c := by
            by_contra h
            have h2 : ψ (ψ z) = ψ z := hψW _ h
            exact h ((congrArg ConnectedComponents.mk (ψ.injective h2)).trans hz)
          exact h1.trans hz.symm
        · rw [hψW z hz]
      refine ⟨φ.trans ψ, fun x hx => ?_, fun x => ?_, fun x hx hxs => ?_, fun o => ?_⟩
      · rw [Finset.mem_insert, not_or] at hx
        change ψ (φ x) = x
        rw [hφs x hx.2, hψW x hx.1]
      · change ConnectedComponents.mk (ψ (φ x)) = ConnectedComponents.mk x
        rw [hψc, hφc]
      · change ψ (φ x) ∈ Y₂
        rcases Finset.mem_insert.1 hxs with hxc | hxs'
        · have hxy : x = y₁ := hy₁u x ⟨hx, hxc⟩
          subst hxy
          rw [hφs x (hxc ▸ hc), hψ]
          exact hy₂
        · have h1 : φ x ∈ Y₂ := hφY x hx hxs'
          have h2 : ConnectedComponents.mk (φ x) ≠ c := fun h =>
            hc (h ▸ (hφc x).symm ▸ hxs')
          rw [hψW _ h2]
          exact h1
      · exact (hψo o).comp (hφo o) (ψ.contMDiff.mdifferentiable (by simp))
          (φ.contMDiff.mdifferentiable (by simp))
  obtain ⟨φ, -, hφc, hφY, hφo⟩ := key Finset.univ
  refine ⟨φ, ?_, hφc, hφo⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hφY x hx (Finset.mem_univ _)
  · intro hy
    obtain ⟨x, ⟨hx, hxc⟩, -⟩ := h₁ (ConnectedComponents.mk y)
    obtain ⟨z, -, hzu⟩ := h₂ (ConnectedComponents.mk y)
    exact ⟨x, hx, (hzu (φ x) ⟨hφY x hx (Finset.mem_univ _), (hφc x).trans hxc⟩).trans
      (hzu y ⟨hy, rfl⟩).symm⟩

end Manifold
