/-
The vertex of a minimal projection in a planar algebra and in a λ-lattice.
-/
import Canon.Lemmas.SharedLemmasB.LatticePrincipalGraph
import Canon.Lemmas.SmallIndexSubfactors.Duality.Vertices

/-!
# The vertex of a minimal projection

When the algebras of a λ-lattice are those of a subfactor planar algebra, the vertices of the two
principal graphs correspond, and the vertex of a minimal projection of the planar algebra
corresponds to the vertex of its image.

## Main result

* `exists_equiv_vertexMk`: the correspondence.
-/

namespace Published3.Links.PlanarAlgebra

open LambdaLattice PlanarEmbedding ShadedPlanar SmallIndexSubfactors
open SharedLemmasB.LatticePrincipalGraph

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {O : Operations P} {δ : ℝ} {L : LambdaLattice 𝔄} {φ : ∀ k, P (false, k) →ₗ[ℂ] 𝔄}

/-- The minimal projections outside the basic ideal are the same. -/
theorem isMinimalProjection_and_notMem_iff (hφ : IsRealization O L φ) (h : IsSubfactor O δ) {k : ℕ}
    (p : P (false, k)) : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal k ↔
      IsMinimalProjection (L.alg 0 k) (φ k p) ∧ φ k p ∉ L.basicIdeal k :=
  and_congr (hφ.isMinimalProjection_iff h p) (not_congr (by
    rw [← hφ.map_basicIdeal]
    exact (Function.Injective.mem_set_image (hφ.injective k)).symm))

/-- **The vertices of minimal projections correspond.** -/
theorem exists_equiv_vertexMk (hφ : IsRealization O L φ) (h : IsSubfactor O δ) :
    ∃ e : O.GraphVertex ≃ L.PrincipalVertex,
      ∀ {k : ℕ} (p : P (false, k)) (hp : O.IsMinimalProjection p ∧ p ∉ O.basicIdeal k),
        e (O.vertexMk p hp) = (vertexClass L k (φ k p)
          ((isMinimalProjection_and_notMem_iff hφ h p).1 hp).1
          ((isMinimalProjection_and_notMem_iff hφ h p).1 hp).2).1 := by
  let E : ∀ k, {p : P (false, k) // O.IsMinimalProjection p ∧ p ∉ O.basicIdeal k} ≃
      {p : 𝔄 // IsMinimalProjection (L.alg 0 k) p ∧ p ∉ L.basicIdeal k} := fun k =>
    Equiv.ofBijective (fun p => ⟨φ k p.1, (isMinimalProjection_and_notMem_iff hφ h p.1).1 p.2⟩)
      ⟨fun p q e => Subtype.ext (hφ.injective k (congrArg Subtype.val e)), fun ⟨y, hy⟩ => by
        obtain ⟨x, rfl⟩ := (hφ.mem_iff k y).1 hy.1.1
        exact ⟨⟨x, (isMinimalProjection_and_notMem_iff hφ h x).2 hy⟩, rfl⟩⟩
  exact ⟨Equiv.sigmaCongrRight fun k => Quot.congr (E k) fun p q => hφ.mvNEquiv_iff p.1 q.1,
    fun _ _ => rfl⟩

end Published3.Links.PlanarAlgebra
