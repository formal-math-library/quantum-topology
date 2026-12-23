import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CommutesWithCup
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.GermWeights

/-!
# Cup products by the determinant classes and the weights of cohomology

Cup product by classes of degree two raises the degree of cohomology on the Satake category by
two. When the weights refine the degree, the weights `l` with `⟨2ρ, l⟩ = e` filling the degree
`e`, it takes a weight `l` to the sum of the weights `m` with `⟨2ρ, m⟩ = ⟨2ρ, l⟩ + 2`. The
determinant classes of every factor commute with the Gysin maps, so this holds for each of them.

## Main results

* `LanglandsSatake.classCupMap_mem_biSup_twoRho`: classes of degree two and the weights.
* `LanglandsSatake.determinantCup_mem_biSup_twoRho`: the determinant classes of all the factors.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open SatakePackage

open LanglandsStatement _root_.LanglandsStatement LanglandsStatement.MatrixRealisation
  _root_.LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

/-- Parts of equal degrees have the same elements. -/
private theorem mem_part_of_eq {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (part : ℤ → Submodule R V) {m n : ℤ} (h : m = n) {v : V} (hv : v ∈ part m) : v ∈ part n :=
  h ▸ hv

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

/-- If the weights of degree `e` fill the part of degree `e`, cup product by classes of degree
two takes the weight `l` to the weights of degree `⟨2ρ, l⟩ + 2`. -/
theorem classCupMap_mem_biSup_twoRho
    {c : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient n k))
      (structureModule (ρ.latticeAmbient n k)) 2} (hc : ρ.CommutesWithCup γ c)
    (wt : (ρ.cohomology P γ).Grading (X →+ ℤ))
    (hdeg : ∀ (A : ρ.SatakeCategory P) (e : ℤ),
      ⨆ (b : X →+ ℤ) (_ : b P.twoRho = e), wt.part A b = (ρ.cohomologyGrading P γ).part A e)
    (A : ρ.SatakeCategory P) (l : X →+ ℤ) (v : (ρ.cohomology P γ).obj A)
    (hv : v ∈ wt.part A l) :
    ((ρ.classCupMap P hc).app A).hom v ∈
      ⨆ (b : X →+ ℤ) (_ : b P.twoRho = l P.twoRho + 2), wt.part A b := by
  have hl : v ∈ (ρ.cohomologyGrading P γ).part A (l P.twoRho) :=
    (hdeg A _).le ((le_iSup₂ (f := fun (b : X →+ ℤ) (_ : b P.twoRho = l P.twoRho) => wt.part A b)
      l rfl) hv)
  rw [hdeg A]
  exact mem_part_of_eq ((ρ.cohomologyGrading P γ).part A) (m := l P.twoRho + (2 : ℕ))
    (n := l P.twoRho + 2) rfl (classCupMap_mem_part ρ P hc A (l P.twoRho) v hl)

/-- Cup product by the determinant class of any factor takes the weight `l` to the weights of
degree `⟨2ρ, l⟩ + 2`. -/
theorem determinantCup_mem_biSup_twoRho (wt : (ρ.cohomology P γ).Grading (X →+ ℤ))
    (hdeg : ∀ (A : ρ.SatakeCategory P) (e : ℤ),
      ⨆ (b : X →+ ℤ) (_ : b P.twoRho = e), wt.part A b = (ρ.cohomologyGrading P γ).part A e) :
    ∀ (i : Fin ρ.count) (A : ρ.SatakeCategory P) (l : X →+ ℤ), ∀ v ∈ wt.part A l,
      ((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)).app A).hom v ∈
        ⨆ (b : X →+ ℤ) (_ : b P.twoRho = l P.twoRho + 2), wt.part A b :=
  fun i A l v hv => by
    rw [cohomologyCupMap_eq]
    exact classCupMap_mem_biSup_twoRho ρ P (ρ.commutesWithCup_determinantClass i γ) wt hdeg A l v hv

end SatakePackage.LanglandsSatake

end
