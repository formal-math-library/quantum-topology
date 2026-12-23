/-
The torsion of a triangulated pair from the integral cohomology and its periods.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.LatticeRank
import Canon.Lemmas.LinearAlgebra.TransposeKernel
import Canon.Lemmas.Triangulation.RelativeSimplicialCohomology

/-!
# The torsion of a triangulated pair from periods

Let `F` be the faces of a triangulation of `X` outside a subcomplex with union `S`, and `Z q`
harmonic cochains on them.  Let `u q` give real coordinates of the classes in `H^q(X, S; ℤ)` such
that on every relative simplicial cycle a class has the value of the combination of the columns
of `Z q` with these coordinates.  Then the square of the torsion is the alternating product of
the squared covolumes of the integral cohomology in the coordinates `u q`
(`TriangulationB.exists_sq_value_eq_prod_latticeVolume`): it depends only on the periods.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Matrix
open Gauge.IsReidemeisterTorsion (Face constCoboundary coboundaryInt laplacian value)

noncomputable section

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X)
  {F : Finset (Finset (Fin T.numVertices))} (hF : (F : Set (Finset (Fin T.numVertices))) ⊆ T.faces)

/-- The singular chain of an integer vector on the faces in `F`. -/
def faceChain (q : ℕ) : (Face F q →₀ ℤ) →ₗ[ℤ] singularChain X q :=
  T.toSingularChain q ∘ₗ Finsupp.lmapDomain ℤ ℤ (T.faceSimplex hF q)

variable [T2Space X] (hup : ∀ s ∈ F, ∀ t ∈ T.faces, s ⊆ t → t ∈ F)

include hF hup in
/-- The integral relative cohomology of a triangulated pair is finitely generated. -/
theorem finite_relativeCohomology (q : ℕ) :
    Module.Finite ℤ (relativeCohomology ℤ X ℤ (T.outsideUnion F) q) := by
  obtain ⟨π, hπ, -⟩ := T.exists_faceClass hF hup
  exact Module.Finite.of_surjective (π q) (hπ q)

include hup in
/-- A vector killed by the transpose of the coboundary is a relative cycle. -/
theorem faceChain_mem_relativeCycles {q : ℕ} {v : Face F q × Fin 1 → ℤ}
    (hv : (constCoboundary F ℤ q (q - 1))ᵀ *ᵥ v = 0) :
    T.faceChain hF q (Finsupp.equivFunOnFinite.symm fun s => v (s, 0)) ∈
      relativeCycles X (T.outsideUnion F) q := by
  classical
  set a := Finsupp.equivFunOnFinite.symm fun s => v (s, 0)
  cases q with
  | zero => exact mem_relativeCycles.2 (Submodule.zero_mem _)
  | succ p =>
    have hdot : ∀ z : Face F p × Fin 1 → ℤ,
        Finsupp.linearCombination ℤ (fun s => z (s, 0)) (T.faceBoundary hF p a) = 0 := fun z => by
      rw [T.linearCombination_faceBoundary hF, linearCombination_eq_sum]
      have h : (constCoboundary F ℤ (p + 1) p *ᵥ z) ⬝ᵥ v = 0 := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose]
        exact (congrArg (· ⬝ᵥ z) hv).trans (zero_dotProduct z)
      rw [← h, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fin.sum_univ_one, smul_eq_mul, mul_comm]
      rfl
    have ha : T.faceBoundary hF p a = 0 := Finsupp.ext fun s => by
      have h := hdot fun b => if b.1 = s then 1 else 0
      rw [linearCombination_eq_sum] at h
      simpa using h
    have h := (T.isHomologyIso_faceToOutside hF hup).comm p a
    rw [ha, map_zero] at h
    exact mem_relativeCycles.2 ((toOutside_eq_zero_iff _).1
      ((toOutside_singularChainBoundary _ p _).trans h.symm))

include hup in
/-- **A real cochain on the faces with zero periods is a coboundary.** -/
theorem exists_mulVec_eq_of_periods_eq_zero {q : ℕ} {D : Face F q × Fin 1 → ℝ}
    (hD : ∀ a : Face F q →₀ ℤ, T.faceChain hF q a ∈ relativeCycles X (T.outsideUnion F) q →
      a.sum (fun s m => (m : ℝ) * D (s, 0)) = 0) :
    ∃ c, constCoboundary F ℝ q (q - 1) *ᵥ c = D := by
  classical
  refine Matrix.exists_mulVec_eq_of_dotProduct_eq_zero _ fun x hx => ?_
  rw [← Gauge.IsReidemeisterTorsion.constCoboundary_map, ← transpose_map] at hx
  have hmem := Matrix.mem_span_intKer _ hx
  suffices hle : Submodule.span ℝ ((fun (v : Face F q × Fin 1 → ℤ) j => (v j : ℝ)) ''
      {v | (constCoboundary F ℤ q (q - 1))ᵀ *ᵥ v = 0}) ≤
        LinearMap.ker (dotProductBilin ℝ ℝ D) from LinearMap.mem_ker.1 (hle hmem)
  rw [Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  have h := hD _ (T.faceChain_mem_relativeCycles hF hup hv)
  rw [Finsupp.sum_fintype _ _ fun s => by rw [Int.cast_zero, zero_mul]] at h
  refine LinearMap.mem_ker.2 ?_
  rw [dotProductBilin_apply_apply, ← h, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.sum_univ_one, mul_comm]
  rfl

include hup in
/-- **The torsion of a triangulated pair from its periods.** -/
theorem exists_sq_value_eq_prod_latticeVolume {k : ℕ → ℕ}
    (Z : ∀ q, Matrix (Face F q × Fin 1) (Fin (k q)) ℝ)
    (hZ : ∀ q p, constCoboundary F ℝ p q * Z q = 0 ∧ (constCoboundary F ℝ q p)ᵀ * Z q = 0)
    (hdet : ∀ q, (laplacian F (fun _ _ => 1) q + Z q * (Z q)ᵀ).det ≠ 0 ∧
      ((Z q)ᵀ * Z q).det ≠ 0)
    (u : ∀ q, relativeCohomology ℤ X ℤ (T.outsideUnion F) q →ₗ[ℤ] Fin (k q) → ℝ)
    (hu : ∀ q (φ : relativeCocycles ℤ X ℤ (T.outsideUnion F) q) (a : Face F q →₀ ℤ),
      T.faceChain hF q a ∈ relativeCycles X (T.outsideUnion F) q →
        ((Finsupp.linearCombination ℤ φ.1 (T.faceChain hF q a) : ℤ) : ℝ) =
          a.sum fun s m => (m : ℝ) * (Z q *ᵥ u q (Submodule.Quotient.mk φ)) (s, 0)) :
    ∃ (bH : ∀ q, Module.Basis (Fin (k q)) ℤ (relativeCohomology ℤ X ℤ (T.outsideUnion F) q ⧸
        Submodule.torsion ℤ (relativeCohomology ℤ X ℤ (T.outsideUnion F) q)))
      (c : ∀ q, Fin (k q) → relativeCohomology ℤ X ℤ (T.outsideUnion F) q),
      (∀ q j, (Submodule.torsion ℤ _).mkQ (c q j) = bH q j) ∧
        (∀ q, Module.latticeVolume (u q) (c q) ≠ 0) ∧
        value F (fun _ _ => 1) Z ^ 2 = ∏ q ∈ Finset.range (T.numVertices + 1),
          Module.latticeVolume (u q) (c q) ^ ((-1 : ℤ) ^ q) := by
  classical
  obtain ⟨π, hπ, hker, hrestr⟩ := T.exists_faceClass hF hup
  have := T.finite_relativeCohomology hF hup
  have key := Gauge.IsReidemeisterTorsion.exists_sq_value_eq_prod_latticeVolume
    (H := fun q => relativeCohomology ℤ X ℤ (T.outsideUnion F) q) Z
    (T.constCoboundary_mul_constCoboundary hup hF) hZ hdet (π := π) hπ hker u fun q z => by
    obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (π q z)
    have hdiff : (z : Face F q × Fin 1 → ℤ) - T.restrictFaces hF ℤ q φ.1 ∈
        Module.coboundariesInt (coboundaryInt F) q := by
      have h : z - T.restrictCocycle hF q φ ∈ LinearMap.ker (π q) := by
        rw [LinearMap.mem_ker, map_sub, hrestr, hφ, sub_self]
      rw [hker] at h
      exact h
    set P := ((Z q)ᵀ * Z q)⁻¹ * (Z q)ᵀ
    have hPd : ∀ c, P *ᵥ (constCoboundary F ℝ q (q - 1) *ᵥ c) = 0 := fun c => by
      rw [mulVec_mulVec, Matrix.mul_assoc, ← transpose_transpose (constCoboundary F ℝ q (q - 1)),
        ← transpose_mul, (hZ q (q - 1)).2, transpose_zero, Matrix.mul_zero, zero_mulVec]
    obtain ⟨c, hc⟩ := T.exists_mulVec_eq_of_periods_eq_zero hF hup
      (D := (fun s => (T.restrictFaces hF ℤ q φ.1 s : ℝ)) - Z q *ᵥ u q (π q z)) fun a ha => by
        have h := hu q φ a ha
        rw [hφ, faceChain, LinearMap.comp_apply, ← T.linearCombination_restrictFaces hF,
          Finsupp.linearCombination_apply] at h
        simp only [Finsupp.sum, Int.cast_sum, smul_eq_mul, Int.cast_mul] at h
        simp only [Finsupp.sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h, sub_self]
    have hres : P *ᵥ (fun s => (T.restrictFaces hF ℤ q φ.1 s : ℝ)) = u q (π q z) := by
      have h := congrArg (P *ᵥ ·) hc
      simp only [mulVec_sub, hPd] at h
      rw [eq_comm, sub_eq_zero] at h
      rw [h, mulVec_mulVec, Matrix.mul_assoc,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet q).2), one_mulVec]
    obtain ⟨c', hc'⟩ : ∃ c', constCoboundary F ℝ q (q - 1) *ᵥ c' =
        fun s => ((z.1 s : ℝ) - (T.restrictFaces hF ℤ q φ.1 s : ℝ)) := by
      cases q with
      | zero =>
        refine ⟨0, ?_⟩
        rw [mulVec_zero]
        funext s
        have h := congrFun ((Submodule.mem_bot ℤ).1 hdiff) s
        simp [← Int.cast_sub, show z.1 s - T.restrictFaces hF ℤ 0 φ.1 s = 0 from h]
      | succ p =>
        obtain ⟨w, hw⟩ := hdiff
        refine ⟨fun b => (w b : ℝ), ?_⟩
        funext s
        rw [← Gauge.IsReidemeisterTorsion.constCoboundary_map, ← Int.cast_sub]
        have h : (constCoboundary F ℤ (p + 1) p *ᵥ w) s = z.1 s - T.restrictFaces hF ℤ (p + 1) φ.1 s :=
          congrFun hw s
        rw [← h]
        simp [mulVec, dotProduct]
    rw [← hres, ← sub_eq_zero, ← mulVec_sub, ← hPd (-c'), mulVec_neg, hc']
    exact congrArg (P *ᵥ ·) (funext fun s => by simp)
  exact key

end TriangulationB
