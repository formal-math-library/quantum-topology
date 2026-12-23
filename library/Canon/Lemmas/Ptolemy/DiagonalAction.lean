/-
Diagonal matrices do not change the element of a Ptolemy point.
-/
import Canon.Ptolemy.BlochElement

/-!
# Diagonal matrices do not change the element of a Ptolemy point

Diagonal matrices at the vertices of a glued complex act on its Ptolemy variety: the number at an
integral point is multiplied by one factor for each vertex, which depends on the coordinate of the
point at that vertex alone. In a flattening each factor occurs once with each sign.

## Main results

* `Ptolemy.blochElement_diagonal`: the action of diagonal matrices does not change the element.
-/

noncomputable section

open scoped Manifold

universe u v

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) 1 M] {o : Manifold.Orientation (𝓡∂ 3) M} {τ : Type v} [Fintype τ]
  {g : TetrahedralGluing τ} {h : g.space ≃ₜ BoundaryCollapse M} {ε : τ → ℤ} {n : ℕ}
  {c ℓ : τ → Index n → ℂ}

/-- **Diagonal matrices.** A diagonal matrix at each vertex of the complex multiplies the number at
the point `p` by factors `exp (D t k (p k))`, one for each vertex `k` of the tetrahedron `t`. The
result is a point of the variety with the same element. -/
theorem blochElement_diagonal (hε : HasCollapseSigns o g h ε) (hc : c ∈ variety g n)
    (hℓ : IsLogarithm g c ℓ) (D : τ → Fin 4 → ℕ → ℂ) (h0 : ∀ t k, D t k 0 = 0)
    (hD : ∀ f k, k ≠ f.2 → D (g.partner f).1 (g.vertexMap f k) = D f.1 k) :
    ∃ (hc' : (fun t p => c t p * Complex.exp (∑ k, D t k (p.1 k))) ∈ variety g n)
      (hℓ' : IsLogarithm g _ fun t p => ℓ t p + ∑ k, D t k (p.1 k)),
      blochElement g hε hc' hℓ' = blochElement g hε hc hℓ := by
  have hglue : ∀ (f : τ × Fin 4) (p q : Index n), p.1 f.2 = 0 →
      (∀ k, q.1 (g.vertexMap f k) = p.1 k) →
        ∑ k, D f.1 k (p.1 k) = ∑ k, D (g.partner f).1 k (q.1 k) := fun f p q hp hq => by
    rw [← Equiv.sum_comp (g.vertexMap f) fun k => D (g.partner f).1 k (q.1 k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hq]
    by_cases hk : k = f.2
    · rw [hk, hp, h0, h0]
    · rw [hD f k hk]
  have e₁ : ∀ t (α : SubsimplexIndex n),
      ∑ k, D t k ((α.point 0 3 (by decide)).1 k) + ∑ k, D t k ((α.point 1 2 (by decide)).1 k) =
        ∑ k, D t k ((α.point 0 2 (by decide)).1 k) + ∑ k, D t k ((α.point 1 3 (by decide)).1 k) :=
    fun t α => by
      simp [Fin.sum_univ_four, SubsimplexIndex.point]
      ring
  have e₂ : ∀ t (α : SubsimplexIndex n),
      ∑ k, D t k ((α.point 0 1 (by decide)).1 k) + ∑ k, D t k ((α.point 2 3 (by decide)).1 k) =
        ∑ k, D t k ((α.point 0 2 (by decide)).1 k) + ∑ k, D t k ((α.point 1 3 (by decide)).1 k) :=
    fun t α => by
      simp [Fin.sum_univ_four, SubsimplexIndex.point]
      ring
  have hℓ' : IsLogarithm g (fun t p => c t p * Complex.exp (∑ k, D t k (p.1 k)))
      fun t p => ℓ t p + ∑ k, D t k (p.1 k) :=
    ⟨fun t p => by rw [Complex.exp_add, hℓ.1], fun f p q hp hq =>
      congrArg₂ (· + ·) (hℓ.2 f p q hp hq) (hglue f p q hp hq)⟩
  have hc' : (fun t p => c t p * Complex.exp (∑ k, D t k (p.1 k))) ∈ variety g n := by
    refine ⟨hc.1, fun t p => mul_ne_zero (hc.2.1 t p) (Complex.exp_ne_zero _), fun f p q hp hq =>
      congrArg₂ (· * Complex.exp ·) (hc.2.2.1 f p q hp hq) (hglue f p q hp hq), fun t α => ?_⟩
    have h₁ := congrArg Complex.exp (e₁ t α)
    have h₂ := congrArg Complex.exp (e₂ t α)
    simp only [Complex.exp_add] at h₁ h₂
    linear_combination Complex.exp (∑ k, D t k ((α.point 0 2 (by decide)).1 k)) *
      Complex.exp (∑ k, D t k ((α.point 1 3 (by decide)).1 k)) * hc.2.2.2 t α +
      c t (α.point 0 3 (by decide)) * c t (α.point 1 2 (by decide)) * h₁ +
      c t (α.point 0 1 (by decide)) * c t (α.point 2 3 (by decide)) * h₂
  refine ⟨hc', hℓ', Finset.sum_congr rfl fun t _ => congrArg (ε t • ·)
    (Finset.sum_congr rfl fun α _ => ?_)⟩
  congr 2
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change _ + _ + (_ + _) - (_ + _) - (_ + _) = _ + _ - _ - _
    linear_combination e₁ t α
  · change _ + _ + (_ + _) - (_ + _) - (_ + _) = _ + _ - _ - _
    linear_combination e₂ t α

end Ptolemy

end
