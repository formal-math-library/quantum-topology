/-
The element of a point of a Ptolemy variety in the extended Bloch group.
-/
import Canon.Lemmas.Ptolemy.BlochCycle
import Canon.Lemmas.Ptolemy.CollapseSignsPairing
import Canon.Ptolemy.BlochElement

/-!
# The element of a point of a Ptolemy variety

A point `c` of the Ptolemy variety of a closed 3-cycle of an oriented compact manifold has one
element `λ(c)`, for all logarithms and signs.  It lies in the extended Bloch group, and the opposite
orientation negates it.

## Main results

* `Ptolemy.blochElement_mem_blochGroup`: the element lies in the extended Bloch group.
* `Ptolemy.blochElement_eq_of_isLogarithm`: it does not depend on the logarithms.
* `Ptolemy.blochElement_neg_orientation`: the opposite orientation negates it.
* `Ptolemy.existsUnique_eq_blochElement`: a point has exactly one element.
-/

noncomputable section

open scoped Manifold

universe u v

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M] {τ : Type v} [Fintype τ]
  {g : TetrahedralGluing τ} {h : g.space ≃ₜ BoundaryCollapse M}
  {o : Manifold.Orientation (𝓡∂ 3) M} {ε ε' : τ → ℤ} {n : ℕ} {c ℓ ℓ' : τ → Index n → ℂ}

/-- The element of a point lies in the extended Bloch group. -/
theorem blochElement_mem_blochGroup (hε : HasCollapseSigns o g h ε) (hc : c ∈ variety g n)
    (hℓ : IsLogarithm g c ℓ) : blochElement g hε hc hℓ ∈ ExtendedBloch.blochGroup :=
  sum_simplexElement_mem_blochGroup g ε hc.1 (hε.partner_eq_neg hc.1) hc hℓ

/-- The element of a point does not depend on the logarithms. -/
theorem blochElement_eq_of_isLogarithm (hε : HasCollapseSigns o g h ε) (hc : c ∈ variety g n)
    (hℓ : IsLogarithm g c ℓ) (hℓ' : IsLogarithm g c ℓ') :
    blochElement g hε hc hℓ = blochElement g hε hc hℓ' :=
  sum_simplexElement_eq_of_isLogarithm g ε hc.1 (hε.partner_eq_neg hc.1) hc hℓ hℓ'

/-- The opposite orientation of the manifold negates the element of a point. -/
theorem blochElement_neg_orientation (hε : HasCollapseSigns o g h ε)
    (hε' : HasCollapseSigns (-o) g h ε') (hc : c ∈ variety g n) (hℓ : IsLogarithm g c ℓ) :
    blochElement g hε' hc hℓ = -blochElement g hε hc hℓ := by
  obtain rfl :=
    (existsUnique_hasCollapseSigns_of_compactSpace (-o) g h).unique hε' hε.neg_orientation
  simp [blochElement]

/-- A point of the Ptolemy variety of an oriented closed 3-cycle has exactly one element, for all
signs and all logarithms. -/
theorem existsUnique_eq_blochElement (o : Manifold.Orientation (𝓡∂ 3) M)
    (h : g.space ≃ₜ BoundaryCollapse M) (hc : c ∈ variety g n) :
    ∃! x, ∃ (ε : τ → ℤ) (hε : HasCollapseSigns o g h ε) (ℓ : τ → Index n → ℂ)
      (hℓ : IsLogarithm g c ℓ), x = blochElement g hε hc hℓ := by
  obtain ⟨ε, hε, hu⟩ := existsUnique_hasCollapseSigns_of_compactSpace o g h
  have hl : IsLogarithm g c fun t p => Complex.log (c t p) :=
    ⟨fun t p => Complex.exp_log (hc.2.1 t p),
      fun f p q hp hq => congrArg Complex.log (hc.2.2.1 f p q hp hq)⟩
  refine ⟨_, ⟨ε, hε, _, hl, rfl⟩, ?_⟩
  rintro x ⟨ε', hε', ℓ, hℓ, rfl⟩
  obtain rfl := hu ε' hε'
  exact blochElement_eq_of_isLogarithm hε hc hℓ hl

end Ptolemy

end
