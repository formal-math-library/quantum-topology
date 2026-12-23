import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CupWeights
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.WeightGrading

/-!
# The weights of cohomology as the fibre functor theorem needs them

For any realisation and fundamental classes cohomology is finite dimensional, exact and faithful
and is graded by weight through the parts of weight; the weights of `IC_μ` lie in the closure of
its orbit, `μ` is one of them, at least two occur unless `μ` is central, when it is at most a
line; and cup product by the determinant class of each place raises the degree of a weight by two.

## Main results

* `LanglandsSatake.exists_weightData`: the data, in the shape of `fibreFunctor_clauses`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open SatakePackage

open LanglandsStatement _root_.LanglandsStatement LanglandsStatement.MatrixRealisation
  _root_.LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

/-- The weight grading of cohomology for fundamental classes with what the fibre functor theorem
asks of it, for every realisation. -/
theorem exists_weightData {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
    [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
    [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
    (γ : ∀ n, Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj
        (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) (d n))
    (hγ : ∀ n, IsFundamentalClass (γ n)) :
    ∃ (wt : (ρ.cohomology P γ).Grading (X →+ ℤ))
      (hc : ∀ i, ρ.CommutesWithCup γ (fun n => ρ.determinantClass i n)),
      (∀ A l, wt.part A l = ρ.closureWeightPart P γ A l) ∧
      (∀ (A : ρ.SatakeCategory P) (e : ℤ),
        ⨆ (b : X →+ ℤ) (_ : b P.twoRho = e), wt.part A b =
          (ρ.cohomologyGrading P γ).part A e) ∧
      (∀ (m l : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant m →
        ρ.IsIntersectionCohomologySystem P m A → wt.part A l ≠ ⊥ →
          P.grassmannianPoint l ∈ closure (P.arcOrbit m)) ∧
      (∀ (m : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant m →
        ρ.IsIntersectionCohomologySystem P m A → wt.part A m ≠ ⊥) ∧
      (∀ (c : X →+ ℤ) (A : ρ.SatakeCategory P), (∀ α ∈ P.positiveRoots, c α = 0) →
        ρ.IsIntersectionCohomologySystem P c A → Module.finrank k (wt.part A c) ≤ 1) ∧
      (∀ (l : X →+ ℤ) (A : ρ.SatakeCategory P), P.IsDominant l →
        (∃ α ∈ P.positiveRoots, l α ≠ 0) → ρ.IsIntersectionCohomologySystem P l A →
          ∃ a b, a ≠ b ∧ wt.part A a ≠ ⊥ ∧ wt.part A b ≠ ⊥) ∧
      (∀ (i : Fin ρ.count) (A : ρ.SatakeCategory P) (a : X →+ ℤ), ∀ v ∈ wt.part A a,
        ((ρ.cohomologyCupMap P (hc i)).app A).hom v ∈
          ⨆ (b : X →+ ℤ) (_ : b P.twoRho = a P.twoRho + 2), wt.part A b) := by
  have hwt : ∀ (A : ρ.SatakeCategory P) (l : X →+ ℤ),
      (weightGrading ρ P γ hG hγ).part A l = ρ.closureWeightPart P γ A l := fun _ _ => rfl
  have hdeg : ∀ (A : ρ.SatakeCategory P) (e : ℤ),
      ⨆ (b : X →+ ℤ) (_ : b P.twoRho = e), (weightGrading ρ P γ hG hγ).part A b =
        (ρ.cohomologyGrading P γ).part A e :=
    biSup_closureWeightPart_eq ρ P γ hG hγ
  refine ⟨weightGrading ρ P γ hG hγ, fun i => ρ.commutesWithCup_determinantClass i γ, hwt, hdeg,
    fun m l A hm hA h => mem_closure_of_closureWeightPart_ne_bot hG P ρ γ hγ hm hA (hwt A l ▸ h),
    fun m A hm hA => hwt A m ▸ closureWeightPart_self_ne_bot hG P ρ γ hγ hm hA,
    fun c A hc hA => hwt A c ▸ finrank_closureWeightPart_le_one hG P ρ γ hγ hc hA,
    fun l A hl hne hA => ?_,
    determinantCup_mem_biSup_twoRho ρ P (weightGrading ρ P γ hG hγ) hdeg⟩
  simpa only [hwt] using exists_two_closureWeightPart_ne_bot hG P ρ γ hγ hl hne hA

end SatakePackage.LanglandsSatake

end
