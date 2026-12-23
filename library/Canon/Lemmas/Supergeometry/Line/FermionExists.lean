import Canon.Lemmas.Supergeometry.Line.FermionPowers
import Canon.Lemmas.Supergeometry.Line.FlatFermion

/-!
# Existence of the Clifford twist

## Main definitions

* `Supermanifold.freeFermions n`: the Fock spaces of bordisms form the Clifford twist of degree `n`.
* `Supermanifold.FreeFermions.product`: the tensor product of two Clifford twists.

## Main results

* `Supermanifold.exists_freeFermions`: there is a twist of every degree.
* `Supermanifold.exists_fermionicPowers`: these twists are powers of the fermionic twist.
-/

open scoped Manifold TensorProduct

noncomputable section

namespace Supermanifold

open LineBordism MovingFrame

/-- The Fock spaces of bordisms form the Clifford twist. -/
def freeFermions (n : ℤ) : FreeFermions n ((flatCliffordTwist n).toLineTwist _ _) where
  insert B := insertion
  restrict_insert _ _ _ h L := Subtype.ext (funext fun s =>
    congrArg (1 ⊗ₜ ·) (wedge_map_restrict h L s).symm)
  sum_insert _ _ _ _ := sum_insertion
  isBasis_insert _ _ _ _ := isBasis_insertion
  map_insert φ _ _ hU _ _ := map_insertion φ hU
  union_insert w _ _ _ _ _ := union_insertion w
  glue_insert g _ _ _ _ _ := glue_insertion g
  glue_insert_self {S} A m hm U p ε h := (LocalSystem.Product.mul_toSection _ _ _).trans
    (Subtype.ext (funext fun s => by
      let F := A.1.refl.fockSystem n
      have h₁ := m.isGluing.fock_self hm p (h s)
      exact (congrArg (TensorProduct.mk ℝ (stalk S s.1) (F.fibre s.1) 1) h₁).trans
        ((map_zsmul (TensorProduct.mk ℝ (stalk S s.1) (F.fibre s.1) 1) _ _).trans
          (map_zsmul (F.value s) (-(n.sign * ε : ℤ)) (insertion (B := A.1.refl) [])).symm)))
  isPower := ⟨.ofFlat flatFermion, rfl⟩

/-- There is a Clifford twist of every degree. -/
theorem exists_freeFermions (n : ℤ) : ∃ T, Nonempty (FreeFermions n T) :=
  ⟨_, ⟨freeFermions n⟩⟩

/-- There are powers of the fermionic twist with free fermions in every degree. -/
theorem exists_fermionicPowers :
    ∃ P : FermionicPowers.{0}, ∀ n, Nonempty (FreeFermions n (P.twist n)) :=
  ⟨.ofFlat flatFermion, fun n => ⟨freeFermions n⟩⟩

/-- The tensor product of the twists of `|a|` and of `|b|` free fermions is that of `|a + b|` free
fermions, if `a` and `b` have the same sign. -/
def FreeFermions.product {a b : ℤ} (h : 0 ≤ a * b)
    {T T' P : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}} (F : FreeFermions a T) (F' : FreeFermions b T')
    (G : FreeFermions (a + b) P) : LineTwist.Product T T' P :=
  (cliffordProduct (Fock.isSplit_add h)).congr (F.twistIso (freeFermions a))
    (F'.twistIso (freeFermions b)) ((freeFermions (a + b)).twistIso G)

end Supermanifold

end
