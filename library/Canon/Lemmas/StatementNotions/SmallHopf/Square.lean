/-
The square of monoidal functors of the small quantum group.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Restriction
import Canon.Lemmas.StatementNotions.VectorProduct.TrivialModules
import Canon.QuantumGroup.FrobeniusAdjunction

/-!
# The square of the small quantum group

The small quantum group `u_q` acts trivially on the representations of `G`, restricted along the
quantum Frobenius homomorphism. So the functors from `Rep(G)` to `Rep(u_q)` through vector spaces
and through `Rep_q(G)` agree, as monoidal functors.

* `StatementNotions.SmallHopf.squareIso hq`: the isomorphism.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

variable (G) in
/-- The forgetful functor of `Rep(G)` is monoidal, by the identities. -/
@[instance_reducible]
def forgetMonoidal : (ClassicalRep.forget (G := G) (k := ℂ)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      μIso_hom_natural_right := fun _ _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      associativity := fun _ _ _ =>
        ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

attribute [local instance] forgetMonoidal

/-- **The square**: on a representation of `G` the small quantum group acts trivially. -/
def squareIso (hq : G.IsFrobeniusOrder q) :
    ClassicalRep.forget (G := G) (k := ℂ) ⋙ VectorProduct.trivialModules ℂ (SmallHopf G q) ≅
      ReductiveDatum.frobeniusPullback hq ⋙ restriction G q :=
  NatIso.ofComponents (fun V => BialgebraRep.isoMk
      (X := BialgebraRep.trivial (SmallHopf G q) V.V)
      (Y := (restriction G q).obj ((ReductiveDatum.frobeniusPullback hq).obj V))
      (LinearEquiv.refl ℂ V.V) fun h => LinearMap.ext fun v =>
        (localRep_apply_of_mem_smallInvariants
          (ReductiveDatum.mem_smallInvariants_pullback hq V v) h).symm)
    fun _ => rfl

instance (hq : G.IsFrobeniusOrder q) : NatTrans.IsMonoidal (squareIso hq).hom where
  unit := BialgebraRep.Hom.ext (LinearMap.ext fun _ => rfl)
  tensor _ _ := BialgebraRep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)

end StatementNotions.SmallHopf

end
