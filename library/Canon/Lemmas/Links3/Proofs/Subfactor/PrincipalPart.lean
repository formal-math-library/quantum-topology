import Canon.Bridge.Proofs.Subfactor.Graph

/-!
# The principal graph of a sequence of algebras with projections

An increasing sequence of finite-dimensional algebras with Jones projections has a principal
graph: its vertices are the classes of minimal projections that do not lie in the ideal of the
Jones projection. The official graph `Subfactor.projectionGraph` takes the algebras inside one
ambient algebra; some proofs take a sequence of algebras with maps from each to the next, and the
graph `Canon.Subfactor.principalPart`. The two graphs are isomorphic.
-/

open Module
open scoped ComplexOrder

namespace Published3.Links

open Subfactor

universe v w

variable {𝔅 : Type v} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {A : ℕ → Type w} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {A₀ : ℕ → StarSubalgebra ℂ 𝔅} {e₀ : ℕ → 𝔅}

/-- **The two principal graphs.** Let `A₀ 0 ⊆ A₀ 1 ⊆ ⋯` be finite-dimensional subalgebras with a
faithful trace and with projections `e₀ (k + 1)` in `A₀ (k + 2)`, and let isomorphisms
`g k : A₀ k → A k` carry the inclusions to maps `ι k` and the projections to `e k`. Then a
bijection between the vertices of the two principal graphs keeps the base vertices and the numbers
of edges. -/
theorem exists_equiv_principalPart (e : ∀ k, A (k + 2)) (ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1))
    (g : ∀ k, A₀ k ≃⋆ₐ[ℂ] A k) (h₀ : Canon.Subfactor.IsMinimalProjection (1 : A 0))
    (h₁ : LambdaLattice.IsMinimalProjection (A₀ 0) 1 ∧ (1 : 𝔅) ∉ projectionIdeal A₀ e₀ 0)
    [∀ k, FiniteDimensional ℂ (A₀ k)] (t : 𝔅 →ₗ[ℂ] ℂ)
    (ht : ∀ k, ∀ x ∈ A₀ k, x ≠ 0 → 0 < t (star x * x))
    (he₀ : e₀ 0 = 0) (hmem : ∀ k, e₀ (k + 1) ∈ A₀ (k + 2)) (hmono : ∀ k, A₀ k ≤ A₀ (k + 1))
    (hι : ∀ k (x : A₀ k), ι k (g k x) = g (k + 1) ⟨x.1, hmono k x.2⟩)
    (he : ∀ k, g (k + 2) ⟨e₀ (k + 1), hmem k⟩ = e k) :
    ∃ f : ProjectionVertex A₀ e₀ ≃ (Canon.Subfactor.principalPart e ι h₀).V,
      f (projectionGraph A₀ e₀ h₁).base = (Canon.Subfactor.principalPart e ι h₀).base ∧
      ∀ x y, (Canon.Subfactor.principalPart e ι h₀).mult (f x) (f y) =
        (projectionGraph A₀ e₀ h₁).adj x y := by
  have hg : ∀ k, Function.Bijective (g k).toStarAlgHom := fun k => (g k).bijective
  have hnew : ∀ k (p : A₀ k), (LambdaLattice.IsMinimalProjection (A₀ k) p.1 ∧
      p.1 ∉ projectionIdeal A₀ e₀ k) ↔ Canon.Subfactor.IsMinimalProjection (g k p) ∧
        g k p ∉ Canon.Subfactor.basicIdeal e k := fun k p =>
    and_congr ((isMinimalProjection_iff_other (A₀ k) t (ht k) p).trans
      (isMinimalProjection_other_map_iff _ (hg k) p).symm) (not_congr
      (mem_basicIdeal_iff_other A₀ e₀ e (fun k => (g k).toStarAlgHom) he₀ hmem hg
        (fun k _ => he k) k p).symm)
  let F : ∀ k, {p : 𝔅 // LambdaLattice.IsMinimalProjection (A₀ k) p ∧
      p ∉ projectionIdeal A₀ e₀ k} ≃ Canon.Subfactor.NewProjection e k := fun k =>
    { toFun := fun p => ⟨g k ⟨p.1, p.2.1.1⟩, (hnew k ⟨p.1, p.2.1.1⟩).1 p.2⟩
      invFun := fun q => ⟨((g k).symm q.1).1, (hnew k _).2 (by
        rw [(g k).apply_symm_apply]; exact q.2)⟩
      left_inv := fun p => Subtype.ext (congrArg (fun z : A₀ k => (z : 𝔅))
        ((g k).symm_apply_apply ⟨p.1, p.2.1.1⟩))
      right_inv := fun q => Subtype.ext ((g k).apply_symm_apply q.1) }
  have hF : ∀ k p q, LambdaLattice.ProjectionEquiv (A₀ k) p.1 q.1 ↔
      (Canon.Subfactor.equivalenceSetoid e k).r (F k p) (F k q) := fun k p q => by
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      exact ⟨g k ⟨v, hv⟩, by rw [← map_star, ← map_mul]; exact congrArg (g k) (Subtype.ext h1),
        by rw [← map_star, ← map_mul]; exact congrArg (g k) (Subtype.ext h2)⟩
    · rintro ⟨v, h1, h2⟩
      obtain ⟨v, rfl⟩ : ∃ u, g k u = v := (g k).surjective v
      rw [← map_star, ← map_mul] at h1 h2
      exact ⟨v.1, v.2, congrArg Subtype.val ((g k).injective h1),
        congrArg Subtype.val ((g k).injective h2)⟩
  let f : ProjectionVertex A₀ e₀ ≃ (Canon.Subfactor.principalPart e ι h₀).V :=
    Equiv.sigmaCongrRight fun k => Quot.congr (F k) (hF k)
  have hup : ∀ (k : ℕ) a b, Canon.Subfactor.upEdges e ι (f ⟨k, a⟩) (f ⟨k + 1, b⟩) =
      finrank ℂ (projectionCorner A₀ (k + 1) a.out.1 b.out.1) := fun k a b => by
    have h := finrank_cornerSubspace_eq_corner A₀ (fun k => (g k).toStarAlgHom) hg (k + 1)
      ⟨a.out.1, hmono k a.out.2.1.1⟩ ⟨b.out.1, b.out.2.1.1⟩
    refine ((dif_pos rfl).trans ?_).trans h
    conv_lhs => rw [← Quot.out_eq a, ← Quot.out_eq b]
    exact congrArg (fun z => finrank ℂ (Canon.Subfactor.cornerSubspace z (F (k + 1) b.out).1))
      (hι k ⟨a.out.1, a.out.2.1.1⟩)
  have hzero : ∀ v w : ProjectionVertex A₀ e₀, w.1 ≠ v.1 + 1 →
      Canon.Subfactor.upEdges e ι (f v) (f w) = 0 := fun _ _ h => dif_neg h
  refine ⟨f, congrArg (Sigma.mk 0) (congrArg (Quot.mk _) (Subtype.ext (map_one (g 0)))), ?_⟩
  rintro ⟨k, a⟩ ⟨l, b⟩
  show Canon.Subfactor.upEdges e ι (f ⟨k, a⟩) (f ⟨l, b⟩) +
    Canon.Subfactor.upEdges e ι (f ⟨l, b⟩) (f ⟨k, a⟩) = _
  rcases eq_or_ne l (k + 1) with rfl | h1
  · rw [hup, hzero ⟨k + 1, b⟩ ⟨k, a⟩ (by simp; omega)]
    simp [projectionGraph]
  rcases eq_or_ne k (l + 1) with rfl | h2
  · rw [hup, hzero ⟨l + 1, a⟩ ⟨l, b⟩ h1]
    simp [projectionGraph, show l ≠ l + 1 + 1 by omega]
  · rw [hzero ⟨k, a⟩ ⟨l, b⟩ h1, hzero ⟨l, b⟩ ⟨k, a⟩ h2]
    simp [projectionGraph, h1, h2]

end Published3.Links
