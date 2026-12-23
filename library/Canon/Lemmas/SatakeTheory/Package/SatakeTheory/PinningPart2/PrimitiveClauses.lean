import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.WeightGrading
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Clauses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupProduct.Action
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.WeightShift

/-!
# The clauses on primitive classes of geometric Satake with the pinned dual group

For a pinned equivalence of the Satake category with the representations of the dual group, the
clauses on classes of the affine Grassmannian follow when actions raise degrees and commute with
the cup by the determinant class, a class that acts by zero is zero, and every homogeneous vector
of the centraliser of the principal nilpotent is the image of a class.

## Main results

* `SatakeTheory.primitive_clauses`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

open ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake HopfAlgebra

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  (hGd : IsReductive k Hd) {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)}
  (hdual : P.IsDual Pd) {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Braided]
  (wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ))
  (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
  {c : ρ.cohomology P.toBorelTorus γ ⟶ ρ.cohomology P.toBorelTorus γ}
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
    (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent
    S β)

include hG hGd hdual hγ hwt hS in
/-- **The clauses on primitive classes.** -/
theorem primitive_clauses
    (hgrad : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
      ∀ (A : ρ.SatakeCategory P.toBorelTorus) (e : ℤ),
        ∀ v ∈ (ρ.cohomologyGrading P.toBorelTorus γ).part A e,
          (η.app A).hom v ∈ (ρ.cohomologyGrading P.toBorelTorus γ).part A (e + a))
    (hcomm : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
      η ≫ c = c ≫ η)
    (hinj : ∀ (a : ℕ), ∀ x ∈ Paired.grassmannianCohomology ρ γ a,
      Paired.IsActionOf ρ γ P.toBorelTorus x 0 → x = 0)
    (hsurj : ∀ (a : ℕ) (ξ : PointDerivation k Hd), ξ ∈ principalCentralizer Pd →
      ξ ∈ rhoEigenspace Pd.torus (evalDegree k P.twoRho) (a : k) →
      ∃ x ∈ Paired.grassmannianCohomology ρ γ a, Paired.IsLieAlgebraImage ρ γ
          P.toBorelTorus S β x ξ) :
    (∀ (a : ℕ), ∀ x ∈ Paired.grassmannianCohomology ρ γ a,
      ∃ η, Paired.IsActionOf ρ γ P.toBorelTorus x η) ∧
    (∀ (a : ℕ) (x : Paired.LevelClasses ρ a), Paired.IsPrimitiveClass ρ γ P.toBorelTorus x →
      ∃ ξ, Paired.IsLieAlgebraImage ρ γ P.toBorelTorus S β x ξ) ∧
    (∀ (s : Finset ℕ) (x : ∀ a, Paired.LevelClasses ρ a) (ξ : ℕ → PointDerivation k Hd),
      (∀ a ∈ s, Paired.IsPrimitiveClass ρ γ P.toBorelTorus (x a) ∧
        Paired.IsLieAlgebraImage ρ γ P.toBorelTorus S β (x a) (ξ a)) →
      ∑ a ∈ s, ξ a = 0 → ∀ a ∈ s, x a = 0) ∧
    ∀ ζ : PointDerivation k Hd, ⁅ζ, Pd.principalNilpotent⁆ = 0 ↔
      ∃ (s : Finset ℕ) (x : ∀ a, Paired.LevelClasses ρ a) (ξ : ℕ → PointDerivation k Hd),
        (∀ a ∈ s, Paired.IsPrimitiveClass ρ γ P.toBorelTorus (x a) ∧
          Paired.IsLieAlgebraImage ρ γ P.toBorelTorus S β (x a) (ξ a)) ∧
        ζ = ∑ a ∈ s, ξ a := by
  have := hG.1
  have := finite_cohomology hG P.toBorelTorus ρ γ hγ
  have hdeg : ∀ (a : ℕ) (x : Paired.LevelClasses ρ a) η, Paired.IsActionOf ρ γ P.toBorelTorus x η →
      ∀ A l, ∀ v ∈ wt.part A l, (η.app A).hom v ∈
        ⨆ (l' : X →+ ℤ) (_ : l' P.twoRho = l P.twoRho + a), wt.part A l' :=
    fun a x η h A l v hv => app_mem_biSup_twoRho wt (fun B e => by
      simp only [hwt]
      exact biSup_closureWeightPart_eq ρ P.toBorelTorus γ hG hγ B e) η a (hgrad a x η h) A l hv
  obtain ⟨h3, h4⟩ := lieAlgebraImage_clauses (wt := wt.part) hS hdeg hcomm hinj
  exact ⟨fun a x hx => exists_isActionOf hx hγ,
    fun a x hx => exists_isLieAlgebraImage (wt := wt.part) hS hx, h3,
    fun ζ => ⟨exists_sum_isLieAlgebraImage (wt := wt.part) hS hG hGd hdual hsurj,
      fun ⟨s, x, ξ, h, hζ⟩ => hζ ▸ h4 s x ξ h⟩⟩

end SatakePackage.SatakeTheory

end
