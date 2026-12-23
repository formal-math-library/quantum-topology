/-
The torsion of a triangulated pair in a basis of its real cohomology.
-/
import Canon.Lemmas.Torsion.LatticeVolume
import Canon.Lemmas.Triangulation.PeriodCoordinates

/-!
# The torsion in a basis of real cohomology

Let `F` be the faces of a triangulation of `X` outside a subcomplex with union `R`, and `Z q`
harmonic cochains which have on the relative simplicial cycles the values of a basis `b q` of
`H^q(X, R; ℝ)`.  The square of the torsion is the alternating product, over any large range of
degrees, of the squared covolumes of the integral cohomology in the bases `b`
(`TriangulationB.exists_sq_value_eq_prod_of_basis`), so it depends on the pair and on `b` only.
-/

open AlgebraicTopology Matrix
open Gauge.IsReidemeisterTorsion (Face constCoboundary laplacian value)

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {R : Set X} {q : ℕ} {ι : Type*} [Fintype ι]

/-- The coordinates of an integral class in a basis of the real cohomology. -/
def basisCoordinates (b : Module.Basis ι ℝ (relativeCohomology ℝ X ℝ R q)) :
    relativeCohomology ℤ X ℤ R q →ₗ[ℤ] ι → ℝ :=
  b.equivFun.toLinearMap.toAddMonoidHom.toIntLinearMap ∘ₗ realClass X R q

end AlgebraicTopology

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] [T2Space X] (T : TriangulationB X)
  {F : Finset (Finset (Fin T.numVertices))} (hF : (F : Set (Finset (Fin T.numVertices))) ⊆ T.faces)
  (hup : ∀ s ∈ F, ∀ t ∈ T.faces, s ⊆ t → t ∈ F) {k : ℕ → ℕ}
  (Z : ∀ q, Matrix (Face F q × Fin 1) (Fin (k q)) ℝ)

include hup in
/-- **The torsion in a basis of real cohomology.** -/
theorem exists_sq_value_eq_prod_of_basis
    (hZ : ∀ q p, constCoboundary F ℝ p q * Z q = 0 ∧ (constCoboundary F ℝ q p)ᵀ * Z q = 0)
    (hdet : ∀ q, (laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ).det ≠ 0 ∧
      ((Z q)ᵀ * Z q).det ≠ 0)
    {R : Set X} (hR : T.outsideUnion F = R)
    (b : ∀ q, Module.Basis (Fin (k q)) ℝ (relativeCohomology ℝ X ℝ R q))
    (hper : ∀ q (i : Fin (k q)) (a : Face F q →₀ ℤ)
      (ha : T.faceChain hF q a ∈ relativeCycles X R q),
        a.sum (fun s m => (m : ℝ) * Z q (s, 0) i) =
          relativeCohomology.evalChain ℝ ℝ (T.faceChain hF q a) ha (b q i)) :
    (∀ q, ∃ (bH : Module.Basis (Fin (k q)) ℤ (relativeCohomology ℤ X ℤ R q ⧸
        Submodule.torsion ℤ (relativeCohomology ℤ X ℤ R q)))
      (c : Fin (k q) → relativeCohomology ℤ X ℤ R q),
        (∀ j, (Submodule.torsion ℤ _).mkQ (c j) = bH j) ∧
          Module.latticeVolume (basisCoordinates (b q)) c ≠ 0) ∧
    ∀ n, T.numVertices + 1 ≤ n →
      ∀ (bH : ∀ q, Module.Basis (Fin (k q)) ℤ (relativeCohomology ℤ X ℤ R q ⧸
          Submodule.torsion ℤ (relativeCohomology ℤ X ℤ R q)))
        (c : ∀ q, Fin (k q) → relativeCohomology ℤ X ℤ R q),
        (∀ q j, (Submodule.torsion ℤ _).mkQ (c q j) = bH q j) →
          value F (fun _ _ => 1) Z ^ 2 = ∏ q ∈ Finset.range n,
            Module.latticeVolume (basisCoordinates (b q)) (c q) ^ ((-1 : ℤ) ^ q) := by
  subst hR
  have hu := T.hasPeriodCoordinates_realClass hF Z (fun q => Equiv.refl (Fin (k q))) b hper
  refine ⟨fun q => ?_, fun n hn bH' c' hc' => ?_⟩
  · obtain ⟨bH, c, hc, hne, -⟩ :=
      T.exists_sq_value_eq_prod_range hF hup Z hZ hdet _ hu (n := T.numVertices + 1) le_rfl
    exact ⟨bH q, c q, hc q, hne q⟩
  · obtain ⟨bH, c, hc, -, hv⟩ := T.exists_sq_value_eq_prod_range hF hup Z hZ hdet _ hu hn
    rw [hv]
    refine Finset.prod_congr rfl fun q _ => ?_
    exact congrArg (· ^ ((-1 : ℤ) ^ q)) (Module.latticeVolume_eq _ (hc q) (hc' q))

end TriangulationB
