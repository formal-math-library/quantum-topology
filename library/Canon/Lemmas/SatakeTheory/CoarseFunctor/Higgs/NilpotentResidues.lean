import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Modification
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointForm

/-!
# Covectors with nilpotent residues

The residue form of a covector of the stack of bundles at a point of the curve takes values at the
tangent vectors with a simple pole.  They are the values of the Higgs field at the point.

## Main definitions

* `SatakeTheory.CoarseFunctor.HasNilpotentResidues`: these values are nilpotent.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open ClassicalLanglands.CurveBridge DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped PowerSeries LaurentSeries TensorProduct

/-- The residue of the trace form at a simple pole. -/
theorem HopfAlgebra.WeightRep.coeff_trace_mul_pole {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y}
    {n : ℕ} (M : WeightRep D.torus n) {K : Type u} [Field K] [Algebra k K]
    (v : tangentSpace k H K⟦X⟧) {y : K⟦X⟧ →ₐ[k] K} (hy : ∀ f, y f = PowerSeries.constantCoeff f)
    (ξ : PointDerivation k H) :
    (M.tangentMat (integral v) * M.tangentMat (pole k H K ξ)).trace.coeff (-1) =
      traceDual M (tangentBaseChange y v) ξ := by
  have h : pole k H K ξ = (HahnSeries.single (-1 : ℤ) (1 : K) : K⸨X⸩) •
      integral (tangentBaseChange (Algebra.ofId k K⟦X⟧) (pointTangent k H ξ)) := by
    rw [pole, integral, tangentBaseChange_comp]
    exact congrArg (fun f ↦ _ • tangentBaseChange f _) (Subsingleton.elim _ _)
  have h1 : traceDual M (tangentBaseChange y v) ξ = y (M.tangentMat v * M.tangentMat
      (tangentBaseChange (Algebra.ofId k K⟦X⟧) (pointTangent k H ξ))).trace :=
    (LinearMap.congr_fun (comp_traceDual y v) ξ).symm
  rw [h, map_smul, Matrix.mul_smul, Matrix.trace_smul, integral, integral,
    M.trace_tangentBaseChange, smul_eq_mul, HahnSeries.coeff_single_mul, sub_self, one_mul, h1, hy]
  exact (PowerSeries.coeff_coe _ 0).trans (by simp)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- The disc only depends on the point. -/
theorem pointCover_discι_congr {V : X.left.Opens} (hV : IsAffineOpen V) {s : Γ(X.left, V)}
    (hs : IsCoordinate X.hom s) {R : CommAlgCat.{u} k} {x x' : testScheme R ⟶ X} (h : x = x')
    (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (hx' : ⊤ ≤ x'.left ⁻¹ᵁ V) :
    (pointCover hx hV hs).discι = (pointCover hx' hV hs).discι := by
  subst h
  rfl

/-- The residue form only depends on the point. -/
theorem pointForm_congr [Algebra.FinitePresentation k H] {V : X.left.Opens} (hV : IsAffineOpen V)
    {s : Γ(X.left, V)} (hs : IsCoordinate X.hom s) {R : CommAlgCat.{u} k} {x x' : testScheme R ⟶ X}
    (h : x = x') (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (hx' : ⊤ ≤ x'.left ⁻¹ᵁ V)
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme R)}
    {σ : discOver k R ⟶ E.tot} (hσ : σ ≫ E.proj = (pointCover hx hV hs).discι)
    (hσ' : σ ≫ E.proj = (pointCover hx' hV hs).discι)
    (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R E))
    (v : tangentSpace k H (R : Type u)⸨X⸩) :
    pointForm hV hs hx hσ ξ v = pointForm hV hs hx' hσ' ξ v := by
  subst h
  rfl

variable [Algebra.FinitePresentation k H] {F : Type u} [Field F] [Algebra k F]
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (.of k F))}
  (η : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint (.of k F) E))

/-- A covector of the stack of bundles has **nilpotent residues** if the coefficients of simple
poles in its residue forms, at the points of the curve over the ground field, are nilpotent. -/
def HasNilpotentResidues : Prop :=
  ∀ ⦃V : X.left.Opens⦄ (hV : IsAffineOpen V) ⦃s : Γ(X.left, V)⦄ (hs : IsCoordinate X.hom s)
    (x : testScheme (CommAlgCat.of k k) ⟶ X)
    (hx : ⊤ ≤ (testHom (CommAlgCat.ofHom (Algebra.ofId k F)) ≫ x).left ⁻¹ᵁ V)
    ⦃σ : discOver k F ⟶ E.tot⦄ (hσ : σ ≫ E.proj = (pointCover hx hV hs).discι),
    ∃ a : F ⊗[k] Module.Dual k (PointDerivation k H), IsNilpotentCoadjoint a ∧
      ∀ d, coadjointValue a d = pointForm (R := .of k F) hV hs hx hσ η (pole k H F d)

end SatakeTheory.CoarseFunctor

end
