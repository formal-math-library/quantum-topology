import Canon.Models.InvarianceOfDomain.Header

noncomputable section

open Set LocalHomologyPairs LocalHomologyTransport ConvexUnionLocalHomology

namespace InvarianceOfDomain

/-- Local homology at a point `x` of an open set `U` may be computed in `U`:
`H_k(U, U ∖ x; ℤ) ≃ H_k(M, M ∖ x; ℤ)`, by excision (Hatcher, Theorem 2.20). -/
def pointOpenEquiv {M : Type} [TopologicalSpace M] [T1Space M] {U : Set M} (hU : IsOpen U)
    (x : U) (k : ℕ) : LH ℤ U {x} k ≃ₗ[ℤ] LH ℤ M {(x : M)} k :=
  have hx : (Homeomorph.refl U) '' (Subtype.val ⁻¹' {(x : M)}) = {x} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact Subtype.ext hz
    · intro hy
      exact ⟨y, congrArg Subtype.val hy, rfl⟩
  (homeoEquiv ℤ (Homeomorph.refl U) hx k).symm.trans
    (openEquiv ℤ hU (by rw [closure_singleton]; exact singleton_subset_iff.2 x.2) k)

/-- A homeomorphism `h : U ≃ₜ V` of open sets identifies the local homology of `M` at `x ∈ U` with
that of `N` at `h x`: `H_k(M, M ∖ x; ℤ) ≃ H_k(N, N ∖ h x; ℤ)` (Hatcher, proof of Theorem 2.26). -/
def localHomeoEquiv {M N : Type} [TopologicalSpace M] [T1Space M] [TopologicalSpace N]
    [T1Space N] {U : Set M} {V : Set N} (hU : IsOpen U) (hV : IsOpen V) (h : U ≃ₜ V) (x : U)
    (k : ℕ) : LH ℤ M {(x : M)} k ≃ₗ[ℤ] LH ℤ N {(h x : N)} k :=
  (pointOpenEquiv hU x k).symm.trans
    ((homeoEquiv ℤ h (image_singleton (f := h) (a := x)) k).trans (pointOpenEquiv hV (h x) k))

/-- Invariance of dimension for finite-dimensional real normed spaces (Hatcher, Theorem 2.26): if a
nonempty open set of `E` is homeomorphic to an open set of `F`, then `E` and `F` have the same
dimension. -/
theorem finrank_eq_of_homeomorph {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V) (hne : U.Nonempty) (h : U ≃ₜ V) :
    Module.finrank ℝ E = Module.finrank ℝ F := by
  obtain ⟨x, hx⟩ := hne
  by_contra hmn
  have e : LH ℤ F {(h ⟨x, hx⟩ : F)} (Module.finrank ℝ E) ≃ₗ[ℤ] ℤ :=
    (localHomeoEquiv hU hV h ⟨x, hx⟩ _).symm.trans (localEquivAt ℤ rfl x)
  have := subsingleton_LH_at ℤ (F := F) rfl hmn (h ⟨x, hx⟩ : F)
  have : Subsingleton ℤ := e.symm.toEquiv.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : ℤ) 1)

/-- Invariance of dimension (Hatcher, Theorem 2.26): nonempty homeomorphic open sets of `ℝᵐ` and
`ℝⁿ` force `m = n`. -/
theorem invarianceOfDimension : InvarianceOfDimension := by
  intro m n U V hU hV hne ⟨h⟩
  have := finrank_eq_of_homeomorph hU hV hne h
  rwa [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at this

/-- Homeomorphic finite-dimensional real normed spaces have the same dimension (Hatcher,
Theorem 2.26, with `U` and `V` the whole spaces). -/
theorem finrank_eq_of_homeomorph_univ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : E ≃ₜ F) : Module.finrank ℝ E = Module.finrank ℝ F :=
  finrank_eq_of_homeomorph isOpen_univ isOpen_univ univ_nonempty
    ((Homeomorph.Set.univ E).trans (h.trans (Homeomorph.Set.univ F).symm))

end InvarianceOfDomain
