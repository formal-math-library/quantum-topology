import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.FrobeniusSchur.AxisTurn
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.TensorCat.Modular

/-!
# The trace of a cyclic permutation of a tensor power

In a symmetric monoidal category with duals and the trivial twist, the symmetric group acts on
the tensor powers `X^{⊗(n+1)}` of an object, and a permutation that moves all the factors in
one cycle has the trace of the identity of `X`: its closure is a single loop.

* `BraidRep.ribbonTrace_whiskerLeft_comp_braidFirst`: one strand less.  An endomorphism of
  `X ⊗ T` put on the last factors of `X ⊗ (X ⊗ T)` and followed by the symmetry of the first two
  factors has the trace of the endomorphism: the partial trace of the symmetry of `X ⊗ X` over
  the first factor is the identity.
* `BraidRep.ribbonTrace_prod_map_gen`: the product of all the generators of the action on
  `X^{⊗(n+1)}`, in increasing order, has trace the dimension of `X`.
* `BraidRep.ribbonTrace_perm_cycle`: every cycle moving all the `n + 1` factors has trace the
  dimension of `X`; such cycles are conjugate to the rotation `x ↦ x + 1`, the permutation of the
  braid `σ_0 ⋯ σ_{n-1}`, and the trace is invariant under conjugation.
* `TensorCat.endScalar_ribbonTrace_perm_cycle`: the same as an identity of scalars, in a
  symmetric fusion category.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace BraidRep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C]

/-- The product of all the generators of the braid action on `X^{⊗(n+2)}`, in increasing order:
the product of all the generators on `X^{⊗(n+1)}`, on the last `n + 1` factors, followed by the
braiding of the first two factors. -/
theorem prod_map_gen_succ_hom (X : C) (n : ℕ) :
    ((List.finRange (n + 1)).map (gen X (n + 1))).prod.hom =
      X ◁ ((List.finRange n).map (gen X n)).prod.hom ≫ (braidFirst X (tensorPow X n)).hom := by
  let W : Aut (tensorPow X (n + 1)) →* Aut (tensorPow X (n + 2)) :=
    (tensorLeft X).mapAut (tensorPow X (n + 1))
  have h : ((List.finRange (n + 1)).map (gen X (n + 1))).prod =
      gen X (n + 1) 0 * W ((List.finRange n).map (gen X n)).prod := by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, map_list_prod,
      List.map_map]
    rfl
  rw [h]
  rfl

end Braided

section Symmetric

open TensorCat

variable [SymmetricCategory C] [RightRigidCategory C]

/-- One strand less: in a symmetric monoidal category with duals and the trivial twist, an
endomorphism `g` of `X ⊗ T` applied to the factor `X ⊗ T` of `X ⊗ (X ⊗ T)` and followed by the
symmetry of the first two factors has the trace of `g`. -/
theorem ribbonTrace_whiskerLeft_comp_braidFirst (X T : C) (g : X ⊗ T ⟶ X ⊗ T) :
    ribbonTrace (Iso.refl (𝟭 C)) (X ◁ g ≫ (braidFirst X T).hom) =
      ribbonTrace (Iso.refl (𝟭 C)) g := by
  have hθ : IsRibbon (Iso.refl (𝟭 C)) := isRibbon_refl_of_symmetric
  rw [hθ.ribbonTrace_eq_ribbonTrace_leftPartialTrace, braidFirst_hom,
    Pivotal.leftPartialTrace_comp_left, Pivotal.leftPartialTrace_whiskerRight,
    hθ.leftPartialTrace_braiding_self]
  simp

/-- In a symmetric monoidal category with duals and the trivial twist, the product of all the
generators of the action on `X^{⊗(n+1)}`, in increasing order, has the trace of the identity
of `X`. -/
theorem ribbonTrace_prod_map_gen (X : C) (n : ℕ) :
    ribbonTrace (Iso.refl (𝟭 C)) ((List.finRange n).map (gen X n)).prod.hom =
      ribbonDim (Iso.refl (𝟭 C)) X := by
  induction n with
  | zero => exact ribbonDim_eq_of_iso _ (ρ_ X)
  | succ n ih =>
    rw [prod_map_gen_succ_hom]
    exact (ribbonTrace_whiskerLeft_comp_braidFirst X (tensorPow X n) _).trans ih

/-- In a symmetric monoidal category with duals and the trivial twist, a cyclic permutation of
all the factors of a tensor power of `X` has the trace of the identity of `X`, for the action
`φ` of the symmetric group through which the braid group acts. -/
theorem ribbonTrace_perm_cycle (X : C) (n : ℕ)
    (φ : Equiv.Perm (Fin (n + 1)) →* Aut (tensorPow X (n + 1)))
    (hφ : rep X (n + 1) = φ.comp (Braid.BraidGroup.toPerm (n + 1)))
    (c : Equiv.Perm (Fin (n + 1))) (hc : c.IsCycle) (hcs : c.support.card = n + 1) :
    ribbonTrace (Iso.refl (𝟭 C)) (φ c).hom = ribbonDim (Iso.refl (𝟭 C)) X := by
  have hn : 2 ≤ n + 1 := hcs ▸ hc.two_le_card_support
  have h0 : (finRotate (n + 1)).IsCycle := isCycle_finRotate_of_le hn
  have hs0 : (finRotate (n + 1)).support.card = n + 1 := by
    rw [support_finRotate_of_le hn, Finset.card_univ, Fintype.card_fin]
  obtain ⟨g, hg⟩ := isConj_iff.1 (hc.isConj h0 (hcs.trans hs0.symm))
  have hrot : φ (finRotate (n + 1)) = ((List.finRange n).map (gen X n)).prod := by
    rw [← Braid.toPerm_torusBraid_one, ← MonoidHom.comp_apply, ← hφ, Braid.torusBraid, zpow_one,
      map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => rep_σ X n i)
  rw [← ribbonTrace_prod_map_gen X n, ← hrot, ← hg, map_mul, map_mul, map_inv]
  exact (ribbonTrace_conj _ (φ g) (φ c).hom).symm

end Symmetric

end BraidRep

namespace TensorCat

/-- In a symmetric fusion category with the trivial twist, a cyclic permutation of all the
factors of a tensor power of `X` has the trace of the identity of `X`: the closure of an
`(n + 1)`-cycle is one loop. -/
theorem endScalar_ribbonTrace_perm_cycle (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [SymmetricCategory C] [RightRigidCategory C] [IsFusion k C] (X : C) (n : ℕ)
    (φ : Equiv.Perm (Fin (n + 1)) →* Aut (BraidRep.tensorPow X (n + 1)))
    (hφ : BraidRep.rep X (n + 1) = φ.comp (Braid.BraidGroup.toPerm (n + 1)))
    (c : Equiv.Perm (Fin (n + 1))) (hc : c.IsCycle) (hcs : c.support.card = n + 1) :
    endScalar k (ribbonTrace (Iso.refl (𝟭 C)) (φ c).hom) =
      ribbonScalarDim k (Iso.refl (𝟭 C)) X := by
  rw [BraidRep.ribbonTrace_perm_cycle X n φ hφ c hc hcs]
  rfl

end TensorCat
