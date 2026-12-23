import Canon.Lemmas.Links3.Proofs.QuantumGroup.RankOneBraidingIso

/-!
# The braided category of tilting modules of quantum `sl₂`

The proofs make the tilting modules of quantum `sl₂`, at a parameter with a square root `s`, a
braided category `Canon.LusztigSpecialisation.rankOneBraided`.  The braiding of two tilting modules
is the official braiding `QuantumGroup.RestrictedUq.braiding` of type `A₁`.

## Main result

* `Published3.Links.RankOneTiltingBraided.rankOneBraided_braiding`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Published3.Links.RankOneTiltingBraided

open QuantumGroup QuantumGroup.RestrictedUq
open Canon (FinDimModule LusztigSpecialisation)
open Canon.LusztigSpecialisation (tiltingModules rankOneBraided)

variable {k : Type} [Field k] [CharZero k] [Algebra ℚ k] {s : kˣ}
  [(tiltingModules (Canon.CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)).IsMonoidal]
  {X Y : FinDimModule k (LusztigSpecialisation (CartanDatum.typeA 1).toOther
    (s ^ (CartanDatum.typeA 1).index))}

/-- **The braiding of tilting modules.**  The braiding of two tilting modules of quantum `sl₂` is
the official one.  The official parameter `s ^ D` is `s ^ 2`, as the Cartan matrix of type `A₁` has
determinant `D = 2`. -/
theorem rankOneBraided_braiding (hs : s ^ 2 = s ^ (CartanDatum.typeA 1).index)
    (hX : tiltingModules (Canon.CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) X)
    (hY : tiltingModules (Canon.CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index) Y) :
    ((rankOneBraided hs).braiding ⟨X, hX⟩ ⟨Y, hY⟩).hom.hom.hom.hom.hom =
      braiding (CartanDatum.typeA 1) s (otherRep (CartanDatum.typeA 1) _ X)
        (otherRep (CartanDatum.typeA 1) _ Y) [0] :=
  RankOneBraidingIso.rMatrixBraidingIso_hom hX.1 hY.1 hs

end Published3.Links.RankOneTiltingBraided

end
