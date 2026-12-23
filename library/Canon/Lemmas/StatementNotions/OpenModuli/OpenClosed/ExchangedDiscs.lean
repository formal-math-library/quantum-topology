/-
The exchange of two discs on their determinant line.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.DetValues
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.SimplyConnected

/-!
# The exchange of two discs on their determinant line

## Main statements

* `StatementNotions.OpenModuli.ModuliSimplex.map_eq_smul`: automorphisms act by determinants.
* `StatementNotions.OpenModuli.exists_map_eq_negOnePow`: the exchange of two equal discs acts by a
  sign.
-/

open AlgebraicTopology CategoryTheory ChainFactorization Module Opposite Set

universe u

namespace StatementNotions.OpenModuli

variable {L : Type u} {α β : OpenClosedBoundary L} (K : Type u) [CommRing K] (d : ℤ)

/-- Automorphisms of a family of surfaces act by the power `d` of their determinants on
cohomology. -/
theorem ModuliSimplex.map_eq_smul {X : ModuliSimplex α β} (f : X ⟶ X) {ε ε' : ℤˣ}
    (hε : LinearMap.det (relativeCohomology.map ℤ ℤ 0 (total f) (mapsTo_empty _ ∅)) = ε)
    (hε' : LinearMap.det (relativeCohomology.map ℤ ℤ 1 (total f) (mapsTo_empty _ ∅)) = ε') (e : ℤ)
    (s : (detSystem K d α β).obj (op X) e) :
    (detSystem K d α β).map f.op e s = (((ε * ε') ^ d : ℤˣ) : ℤ) • s :=
  Subtype.ext (OpenClosedFamily.pull_eq_smul (isLineIso_total f) (exists_total_outgoingMap f) hε hε'
    (s : X.2.detSections K d e).1)

/-- The exchange of two equal discs acts by `(-1)^d` on their lines, which have the degree `2 d`. -/
theorem exists_map_eq_negOnePow (L : Type u) [Nonempty L] :
    ∃ (X : OpenClosedFamily (noBoundaries L).1 (noBoundaries L).1 0) (f : X.simplex ⟶ X.simplex),
      Nonempty ((detSystem K d _ _).obj (op X.simplex) (2 * d) ≃ₗ[K] K) ∧
        ∀ e s, (detSystem K d _ _).map f.op e s = (d.negOnePow : ℤ) • s := by
  obtain ⟨D, hD⟩ := exists_disc L 0
  obtain ⟨X, φ, hφ, h0, h1, h2⟩ := exists_exchange D
  have hX : X.degree = 2 := by
    rw [OpenClosedFamily.degree, h1, finrank_zero_of_subsingleton]
    rfl
  let f : X.simplex ⟶ X.simplex :=
    ⟨(id, φ), hφ.trans (OpenClosedFamily.isIso_of_eq X.comap_id.symm)⟩
  have hf : ModuliSimplex.total f = totalMap hφ.isEmbeddingFamily :=
    ContinuousMap.ext fun q => Prod.ext (simplexMap_id q.1) rfl
  refine ⟨X, f, (X.nonempty_lineEquiv K d).map (ModuliSimplex.valueEquiv
    (X := X.simplex) (by rw [hX, mul_comm])).trans, fun e s =>
      (ModuliSimplex.map_eq_smul K d f (ε := -1) (ε' := 1) (hf ▸ h0) ?_ e s).trans ?_⟩
  · exact LinearMap.det_eq_one_of_subsingleton _
  · rw [mul_one]
    rfl

end StatementNotions.OpenModuli
