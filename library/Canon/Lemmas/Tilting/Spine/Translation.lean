/-
Translation across a wall: the indecomposable tilting module of a neighbouring weight as a
direct summand of a tensor product, with strong linkage of its Weyl factors.
-/
import Canon.Lemmas.Hopf.RepIso
import Canon.Lemmas.RootSystem.TensorMultiplicityOne
import Canon.Lemmas.RootSystem.Walls.Racah
import Canon.Lemmas.RootSystem.Walls.Reflection
import Canon.Lemmas.RootSystem.Walls.Transfer
import Canon.Lemmas.Tilting.Character.Tensor
import Canon.Lemmas.Tilting.General.Indecomposable
import Canon.Lemmas.Tilting.General.Weights
import Canon.Lemmas.Tilting.Ribbon.Monoidal
import Canon.Lemmas.Tilting.Spine.Summand
import Canon.Lemmas.Tilting.Spine.WeylFactors

/-!
# Translation across a wall

Let `ζ = s ^ D` be a unit of a field of characteristic zero and `ℓ` the order of `ζ ^ 2`,
for the Cartan datum `C` of a simple Lie algebra.  A Weyl factor of a tilting module `M` is a
weight `κ` whose Weyl character occurs in the character of `M`
(`C.weylMultiplicity (RestrictedUq.character M.ρ) κ ≠ 0`): the Weyl module of `κ` is a factor
of the Weyl filtrations of `M`.

`Tilting.exists_iso_prod_tensorObj_of_stronglyLinkedAt` is Lemma 11 of Sawin's paper on
quantum groups at roots of unity, in a form that differs from the print as we read it.  For dominant weights `a`, `x` in one
closed alcove, `a` on at most one wall with `x` not below it, one of them regular, and `γ` the
dominant conjugate of `x - a`: if all Weyl factors of `T(a)` are strongly linked to `a`, then
`T(x)` is a direct summand of `T(a) ⊗ T(γ)`, and all Weyl factors of `T(x)` are strongly
linked to `x`.

The proof.  A Weyl factor `κ` of `T(a) ⊗ T(γ)` comes from Weyl factors `a'` of `T(a)` and
`γ'` of `T(γ)` with a nonzero multiplicity `m_{γ'a'}^κ` of the classical Racah formula, so
`|κ - a'| ≤ |γ'| ≤ |γ| = |x - a|`.  If `κ` is linked to `x`, the transfer of strong linkage
(`IsSimple.stronglyLinkedAt_of_scaledWeightForm_le`) shows that `κ` is strongly linked to
`x`, as `a'` is strongly linked to `a`; in particular `κ` lies below `x`.  The Weyl module of
`x` is a factor of the tensor product, with multiplicity `m_{γa}^x = 1`.  So `x` is maximal
among the Weyl factors linked to it, and the indecomposable tilting module of highest weight
`x` splits off.  Its Weyl factors are Weyl factors of the tensor product linked to `x`.

The source takes `γ` in the Weyl alcove and claims, for the maximality, that a factor above
`x` comes from a factor of `T(a)` above `a`; the first is not always possible and the second
is not proved there.  Carrying strong linkage from `T(a)` to `T(x)` repairs the argument.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- **Sawin, Lemma 11, for every dominant `γ`, with strong linkage.**  Let `a`, `x` be
dominant weights such that no wall separates `a + ρ` and `x + ρ` strictly, `a + ρ` lies on at
most one wall and `x + ρ` is not below it, and `a` or `x` is regular; let `γ` be the dominant
conjugate of `x - a`.  If all Weyl factors of the indecomposable tilting module `T(a)` are
strongly linked to `a`, then `T(x)` is a direct summand of `T(a) ⊗ T(γ)`, and all Weyl
factors of `T(x)` are strongly linked to `x`.

The source proves the first half for a `γ` of the Weyl alcove, using a claim on the order of
the weights that the linkage principle does not give; carrying strong linkage along replaces
it. -/
theorem exists_iso_prod_tensorObj_of_stronglyLinkedAt (hC : C.IsSimple)
    (h0 : (0 : I → ℤ) ∈ C.alcove (orderOf ((s ^ C.index) ^ 2))) {a x γ : I → ℤ}
    (ha : C.IsDominant a) (hx : C.IsDominant x) (hγ : C.IsDominant γ)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) (hxa : w γ = x - a)
    (hax : C.NotSeparatedAt (orderOf ((s ^ C.index) ^ 2)) a x)
    (ha1 : ∀ β n β' n', C.IsWallAt (orderOf ((s ^ C.index) ^ 2)) β n →
      C.IsWallAt (orderOf ((s ^ C.index) ^ 2)) β' n' →
      C.corootPairing β (a + C.rho) = n → C.corootPairing β' (a + C.rho) = n' → β = β')
    (hreg : C.IsRegularAt (orderOf ((s ^ C.index) ^ 2)) a ∨
      C.IsRegularAt (orderOf ((s ^ C.index) ^ 2)) x)
    (habove : ∀ β n, C.IsWallAt (orderOf ((s ^ C.index) ^ 2)) β n →
      C.corootPairing β (a + C.rho) = n → n ≤ C.corootPairing β (x + C.rho))
    {Ta Tγ Tx : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hTa : IsIndecomposableTilting C (s ^ C.index) a Ta)
    (hTγ : IsIndecomposableTilting C (s ^ C.index) γ Tγ)
    (hTx : IsIndecomposableTilting C (s ^ C.index) x Tx)
    (hSL : ∀ κ, C.weylMultiplicity (RestrictedUq.character Ta.ρ) κ ≠ 0 →
      C.StronglyLinkedAt (orderOf ((s ^ C.index) ^ 2)) κ a) :
    (∃ R : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)),
        Nonempty (Ta ⊗ Tγ ≅ Hopf.FDRep.prod Tx R)) ∧
      ∀ κ, C.weylMultiplicity (RestrictedUq.character Tx.ρ) κ ≠ 0 →
        C.StronglyLinkedAt (orderOf ((s ^ C.index) ^ 2)) κ x := by
  have hfin : C.IsFiniteType := hC.1
  have hP : isTilting C (s ^ C.index) (Ta ⊗ Tγ) :=
    isTilting_tensorObj_of_isFiniteType C _ hfin hTa.1 hTγ.1
  -- the two tensor products `T(a) ⊗ T(γ)` and `T(γ) ⊗ T(a)` have the same Weyl factors
  have hswap : ∀ κ, C.weylMultiplicity (RestrictedUq.character (Ta ⊗ Tγ).ρ) κ =
      C.weylMultiplicity (RestrictedUq.character (Tγ ⊗ Ta).ρ) κ := fun κ => by
    rw [character_tensorObj C _ Ta Tγ hTa.1.1 hTγ.1.1,
      character_tensorObj C _ Tγ Ta hTγ.1.1 hTa.1.1, mul_comm]
  -- every Weyl factor of the tensor product that is linked to `x` is strongly linked to `x`
  have key : ∀ κ, C.weylMultiplicity (RestrictedUq.character (Ta ⊗ Tγ).ρ) κ ≠ 0 →
      C.IsLinkedAt (orderOf ((s ^ C.index) ^ 2)) x κ →
      C.StronglyLinkedAt (orderOf ((s ^ C.index) ^ 2)) κ x := by
    intro κ hκ hlink
    rw [hswap] at hκ
    obtain ⟨γ', a', hγ', ha', hm⟩ :=
      exists_tensorMultiplicity_ne_zero_of_weylMultiplicity_character_tensorObj_ne_zero C _ hfin
        hTγ.1 hTa.1 hκ
    obtain ⟨hγ'd, hγ'le⟩ :=
      (weylMultiplicity_character_of_isIndecomposableTilting C _ hfin hTγ).2 γ' hγ'
    have h1 : C.scaledWeightForm (κ - a') (κ - a') ≤ C.scaledWeightForm γ' γ' :=
      hfin.scaledWeightForm_sub_le_of_tensorMultiplicity_ne_zero hm
    have h2 : C.scaledWeightForm γ' γ' ≤ C.scaledWeightForm γ γ :=
      hfin.scaledWeightForm_le_of_sub_mem_closure C hγ hγ'd hγ'le
    have h3 : C.scaledWeightForm γ γ = C.scaledWeightForm (x - a) (x - a) := by
      rw [← hxa, C.scaledWeightForm_apply_apply hw]
    exact hC.stronglyLinkedAt_of_scaledWeightForm_le C h0 hax ha1 hreg habove (hSL a' ha') hlink
      (h3 ▸ h1.trans h2)
  -- the Weyl module of `x` is a factor of the tensor product
  have hxP : C.weylMultiplicity (RestrictedUq.character (Ta ⊗ Tγ).ρ) x ≠ 0 := by
    rw [hswap]
    refine weylMultiplicity_character_tensorObj_ne_zero C _ hfin hTγ.1 hTa.1 (a := γ) (b := a)
      ?_ ?_ ?_
    · rw [(weylMultiplicity_character_of_isIndecomposableTilting C _ hfin hTγ).1]
      exact one_ne_zero
    · rw [(weylMultiplicity_character_of_isIndecomposableTilting C _ hfin hTa).1]
      exact one_ne_zero
    · rw [hfin.tensorMultiplicity_eq_one_of_apply_eq_sub hγ ha hx hw hxa]
      exact one_ne_zero
  obtain ⟨T, R, hT, ⟨e⟩⟩ :=
    exists_iso_prod_of_weylMultiplicity_character_ne_zero C s hfin hP hxP fun κ hκ hl hge =>
      hfin.eq_of_sub_mem_closure hge ((key κ hκ hl).sub_mem_closure C)
  obtain ⟨f⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C _ hfin hT hTx
  refine ⟨⟨R, ⟨e ≪≫ Hopf.FDRep.prodIso f (Iso.refl R)⟩⟩, fun κ hκ => ?_⟩
  have hκT : C.weylMultiplicity (RestrictedUq.character T.ρ) κ ≠ 0 := by
    rwa [RestrictedUq.character_eq_of_isRepHom (Hopf.FDRep.linearEquivOfIso f)
      (Hopf.FDRep.isRepHom_linearEquivOfIso f)]
  exact key κ (weylMultiplicity_character_ne_zero_of_iso_prod C _ hfin hP e hκT)
    (isLinkedAt_of_weylMultiplicity_character_ne_zero C s hfin hTx hκ)

end Tilting
