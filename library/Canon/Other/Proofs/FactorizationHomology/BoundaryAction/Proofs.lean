import Canon.Other.Proofs.Category.RigidCompactlyGenerated
import Canon.Other.Proofs.FactorizationHomology.BoundaryAction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternUniversal
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.Exists
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# The moduli algebra of a punctured surface: proof

The modules over the algebra of a gluing pattern carry a universal cocone on the surface of the
pattern, and the algebra is its own algebra of internal endomorphisms.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

/-- The moduli algebra of the surface of a gluing pattern is the algebra of the pattern, and its
modules are the factorization homology of the surface.

Route: departs from Ben-Zvi, Brochier and Jordan, Theorem 5.14, in using no excision (their 5.2)
and no relative tensor product, so neither their Proposition 4.15 nor Theorem 4.13. The modules
over the pattern's algebra, whose existence is `GluingPattern.exists_patternAlgebra_of_rigid`, are
themselves shown to be the factorization homology. Their cocone is `GluingPattern.jumpCocone`: a
family of discs has the free module on its labels in the order of positions, discs passing each
other by the braiding and round a handle by that copy of the coend algebra. It is universal by
`GluingPattern.isUniversal_jumpCocone`, as its cocones of maps out are all cocones
(`GluingPattern.isEquivalence_homModel`): disc embeddings are families of framed points
(`GluingPattern.isEquivalence_shadow`), and every cocone is determined by its object at one disc
with an action of the algebra. Monadicity enters as `DiscCocone.isUniversal_of_homModel`. The
moduli algebra is the algebra itself, by evaluation of free modules
(`GluingPattern.exists_boundaryAction`), and the exchange relations, the last step of the
published proof, are `CoendAlgebra.jumpIso_two_points`. -/
theorem isModuliAlgebra_gluingPattern_proved (k : Type w) [Field k] (A : Type u) [Category.{v} A]
    [Abelian A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [BraidedCategory A] [BalancedBraided A] [IsRigidCompactlyGenerated k A]
    {n : ℕ} (P : GluingPattern n) :
    ∃ (D : PresentableLinearCategory.{w, v, max u v} k) (σ : DiscCocone k A D P.orientation)
      (T : P.markedInterval.BoundaryAction σ) (B : Mon A) (F : CoendAlgebra A) (a : Mon A)
      (e : Fin n → (({ X := F.pt, mon := F.monObj } : Mon A) ⟶ a)),
      σ.IsFactorizationHomology ∧ T.IsModuliAlgebra B ∧ IsPatternAlgebra P F a e ∧
        Nonempty (B ≅ a) ∧ Nonempty (D.carrier ≌ Mod A a.X) ∧
        Nonempty (Mod A a.X ≌ Mod A B.X) := by
  have := IsRigidCompactlyGenerated.isLocallyFinitelyPresentable (k := k) (C := A)
  have : IsLocallyPresentable.{v} A := ⟨⟨_, Cardinal.fact_isRegular_aleph0, inferInstance⟩⟩
  have := IsRigidCompactlyGenerated.preservesColimits_tensorLeft (k := k) (C := A)
  have hd := fun (x : A) (hx : IsFinitelyPresentable.{v} x) =>
    (IsRigidCompactlyGenerated.hasDuals_of_compact (k := k) x hx).1
  obtain ⟨F, a, e, ha⟩ := GluingPattern.exists_patternAlgebra_of_rigid (A := A) k P
  obtain ⟨T, hT⟩ := GluingPattern.exists_boundaryAction k P
    (GluingPattern.jumpsExchange_jumpIso hd ha.exchange)
    (fun p => CoendAlgebra.isMultiplicativeJump_jumpIso (e p) hd)
    fun p => CoendAlgebra.jumpIso_unit (e p) hd
  exact ⟨modPresentable a k, GluingPattern.jumpCocone k hd ha, T, a, F, a, e,
    (GluingPattern.isUniversal_jumpCocone k hd ha).isFactorizationHomology, hT, ha,
    ⟨Iso.refl a⟩, ⟨modPresentableEquiv a k⟩, ⟨CategoryTheory.Equivalence.refl⟩⟩

end Canon
