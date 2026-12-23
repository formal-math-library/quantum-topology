import Canon.Lemmas.LanglandsSpectral.LS.GroupResidueDuality
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport

/-!
# Irreducible local systems

A bundle with connection on a curve over a field is irreducible if no extension of the field gives
it a horizontal reduction to a proper parabolic subgroup.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  HopfAlgebra TensorProduct LanglandsSpectral

namespace ClassicalLanglands.LocalSystemPoint

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]

/-- A bundle with connection over a field is *irreducible* if over no extension of the field it has
a reduction to a proper parabolic subgroup that is compatible with the connections. -/
def IsIrreducible
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) : Prop :=
  ∀ (B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (_ : IsField B.toBunPoint.algebra) (_ : A ⟶ B) (H' : Type u) (_ : CommRing H')
    (_ : HopfAlgebra k H') (π : H →ₐc[k] H'), IsParabolic π →
    ∀ (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)))
      (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q B.toBunPoint.torsor),
      w.IsCompatible c' B.connection → Function.Injective π

/-- Extensions of the field keep irreducible bundles with connection irreducible. -/
theorem IsIrreducible.of_hom
    {A B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (h : A.IsIrreducible) (f : A ⟶ B) : B.IsIrreducible :=
  fun C hC g => h C hC (f ≫ g)

end ClassicalLanglands.LocalSystemPoint

end
