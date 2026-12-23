import Canon.Lemmas.ClassicalLanglands.Connection.InvariantFrame
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.OperatorFrame

/-!
# The differential frame of an invariant frame

On a group scheme locally of finite type every derivation of the functions on an affine open is a
vector field, so an invariant frame of a smooth commutative group in characteristic zero frames
the differential operators on every affine open.

## Main results

* `ClassicalLanglands.InvariantFrame.exists_differentialFrame`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- On an affine open of a group scheme locally of finite type every derivation of the functions
is a vector field. -/
theorem surjective_vectorFieldDerivation [LocallyOfFiniteType G.hom] {U : G.left.Opens}
    (hU : IsAffineOpen U) : Function.Surjective (vectorFieldDerivation (G := G) (U := U)) := by
  obtain ⟨U₀, hU₀, ε, n, hb, hε⟩ := exists_cotangentChart (G := G)
  let := ε.toRingHom.toAlgebra
  obtain ⟨b⟩ := hb
  have : IsScalarTower k Γ(G.left, U₀) k := IsScalarTower.of_algebraMap_eq' ε.comp_algebraMap.symm
  let j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(G.left, U₀))) ⟶ G :=
    affineChart hU₀
  have : IsOpenImmersion j₀.left := isOpenImmersion_affineChart hU₀
  have h₀ : chartPoint k Γ(G.left, U₀) j₀ = 1 := hε
  choose P hP using fun i => exists_invariantVectorField
    (tangentOfDerivation j₀ h₀ (cotangentCoord b i))
  intro d
  obtain ⟨a, ha⟩ := (invariant_bijective_affine b j₀ h₀ P hP hU).2 d
  exact ⟨_, ha⟩

/-- An invariant frame of a smooth commutative group gives a frame of the differential operators
on every affine open. -/
theorem InvariantFrame.exists_differentialFrame [CharZero k] [IsCommMonObj G] [Smooth G.hom]
    (F : InvariantFrame G) {U : G.left.Opens} (hU : IsAffineOpen U) :
    ∃ Φ : DifferentialFrame Γ(G.left, U) (differentialOperatorsOn G U) F.rank,
      (∀ r, Φ.coeff r = mulOn G U r) ∧
        ∀ j, Φ.op j = (restrictVectorField (le_top : U ≤ ⊤) (F.field j)).1 :=
  ⟨globalDifferentialFrame F.field F.bracket_eq_zero
      (fun W hW => ⟨(vectorFieldDerivation_injective hW).comp (F.bijective W).1,
        (surjective_vectorFieldDerivation hW).comp (F.bijective W).2⟩) hU,
    fun _ => rfl, fun _ => rfl⟩

end SatakeTheory.RankOne.ClassicalLanglands

end
