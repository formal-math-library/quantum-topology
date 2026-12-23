/-
The count of the summands of a tilting module at a root of unity by alternating sums over the
affine Weyl group.
-/
import Canon.Lemmas.Tilting.FusionRules.AlcoveCount
import Canon.Lemmas.Tilting.FusionRules.Negligible
import Canon.Lemmas.Tilting.FusionRules.QuotientHom
import Canon.Lemmas.Tilting.FusionRules.QuotientSchur
import Canon.Lemmas.Tilting.General.HighestWeightDominant
import Canon.Lemmas.Tilting.General.Summand
import Canon.Lemmas.Tilting.TiltingIso

/-!
# The count of the summands of a tilting module

Let `C` be the Cartan datum of a simple Lie algebra and `ζ` a complex unit.  For a tilting module
`M` of the restricted quantum group at `ζ` and the indecomposable tilting module `T(z)` of a highest
weight `z` of the Weyl alcove, the space of morphisms from the class of `T(z)` to the class of `M`
in the quotient of the tilting modules by the negligible morphisms has the dimension
`a_z(M) = ∑ w, sgn(w) (M : Δ(w · z))`, the alternating sum over the affine Weyl group at the order
of `ζ` of the multiplicities of the Weyl characters in the formal character of `M`
(`Tilting.finrank_hom_quotient_eq_alcoveMultiplicity`).

Both sides are additive on direct sums and invariant under isomorphisms, so it is enough to
compare them on the indecomposable tilting modules.  For a highest weight in the alcove both
are `1` at `z` and `0` elsewhere; for a highest weight outside the alcove the module is
negligible and both are zero.  The properties of the quotient that enter (it is a fusion
category, the classes of the indecomposable tilting modules of the alcove are simple and
pairwise not isomorphic, the other indecomposable tilting modules have dimension zero and a
negligible identity) are hypotheses of the statement.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory Published3

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (ζ : ℂˣ)
  [Fact C.IsFiniteType] [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)]
  [(isTilting C ζ).IsMonoidal]

/-- **The count of the summands of a tilting module.**  Let `ζ` be a complex unit.  For a tilting
module `M` and the indecomposable tilting module `T(z)` of a highest weight `z` of the Weyl alcove,
the dimension of the space of morphisms from the class of `T(z)` to the class of `M`, in the
quotient of the tilting modules by the negligible morphisms, is the alternating sum over the affine
Weyl group of the multiplicities of the Weyl characters in the formal character of `M`.  The
hypotheses on the quotient: it is a fusion category (`hfus`), the classes of the indecomposable
tilting modules of the alcove are simple (`hsimple`) and pairwise not isomorphic (`hinj`), and an
indecomposable tilting module of a dominant highest weight outside the alcove has dimension zero and
a negligible identity (`hdim`). -/
theorem finrank_hom_quotient_eq_alcoveMultiplicity (hC : C.IsSimple)
    (hfus : TensorCat.IsFusion ℂ
      (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient)
    (hsimple : ∀ x ∈ C.alcove (orderOf (ζ ^ 2)), ∀ T : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj →
        Simple ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T))
    (hinj : ∀ x ∈ C.alcove (orderOf (ζ ^ 2)), ∀ y ∈ C.alcove (orderOf (ζ ^ 2)),
      ∀ T T' : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj → IsIndecomposableTilting C ζ y T'.obj →
      Nonempty ((TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ≅
        (TensorIdeal.negligible ℂ
          (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T') → x = y)
    (hdim : ∀ x : I → ℤ, C.IsDominant x → ∀ T : (isTilting C ζ).FullSubcategory,
      IsIndecomposableTilting C ζ x T.obj →
        (PivotalCategoryB.dim T ≠ 0 ↔ x ∈ C.alcove (orderOf (ζ ^ 2))) ∧
        (x ∉ C.alcove (orderOf (ζ ^ 2)) →
          𝟙 T ∈ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).hom T T))
    {z : I → ℤ} (hz : z ∈ C.alcove (orderOf (ζ ^ 2)))
    (Tz M : (isTilting C ζ).FullSubcategory) (hTz : IsIndecomposableTilting C ζ z Tz.obj) :
    (Module.finrank ℂ
        ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tz ⟶
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj M) : ℤ) =
      alternatingOrbitSum C (orderOf ζ)
        (C.weylMultiplicity (RestrictedUq.character M.obj.ρ)) z := by
  obtain ⟨M, hM⟩ := M
  refine isTilting_induction_of_isFiniteType C ζ hC.1
    (fun M => ∀ hM : isTilting C ζ M, (Module.finrank ℂ
        ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj Tz ⟶
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj ⟨M, hM⟩) : ℤ) =
      alternatingOrbitSum C (orderOf ζ) (C.weylMultiplicity (RestrictedUq.character M.ρ)) z)
    ?_ ?_ ?_ ?_ M hM hM
  · -- the zero module
    intro M hsub hM
    rw [finrank_hom_quotient_of_subsingleton C ζ Tz ⟨M, hM⟩ hsub,
      RestrictedUq.character_of_subsingleton, alternatingOrbitSum,
      finsum_eq_zero_of_forall_eq_zero fun w => by rw [C.weylMultiplicity_zero, mul_zero]]
    rfl
  · -- an indecomposable tilting module
    intro x M hx hM
    obtain ⟨hd, hn⟩ := hdim x
      (isDominant_of_isIndecomposableTilting_of_isFiniteType C ζ hC.1 hx) ⟨M, hM⟩ hx
    rw [finrank_hom_quotient_of_isIndecomposableTilting C ζ hfus hsimple hinj hz Tz ⟨M, hM⟩ hTz
      hx hn]
    by_cases hxa : x ∈ C.alcove (orderOf (ζ ^ 2))
    · rw [alcoveMultiplicity_of_mem_alcove C ζ hC hz hxa hx]
      split_ifs <;> rfl
    · rw [alcoveMultiplicity_eq_zero_of_dim_eq_zero C ζ hC hz ⟨M, hM⟩ hx
          (not_not.mp fun h => hxa (hd.mp h)),
        if_neg fun h : x = z => hxa (h ▸ hz)]
      rfl
  · -- a direct sum
    intro M N hPM hPN hMN
    obtain ⟨hM, hN⟩ := isTilting_of_prod C ζ hC.1 hMN
    rw [finrank_hom_quotient_prod C ζ Tz ⟨M, hM⟩ ⟨N, hN⟩ ⟨_, hMN⟩ ⟨Iso.refl _⟩, Nat.cast_add,
      hPM hM, hPN hN, ← alternatingOrbitSum_add C hC (by rwa [RootOfUnity.reducedOrder_orderOf])
        (C.finite_support_weylMultiplicity _) (C.finite_support_weylMultiplicity _)]
    refine congrArg (alternatingOrbitSum C (orderOf ζ) · z) (funext fun κ => ?_)
    exact (C.weylMultiplicity_add _ _ κ).symm.trans
      (congrArg (C.weylMultiplicity · κ) (RestrictedUq.character_prodRep M.ρ N.ρ).symm)
  · -- an isomorphic module
    intro M N ⟨e⟩ hPM hN
    have hM : isTilting C ζ M := isTilting_of_iso C ζ e.symm hN
    rw [← finrank_hom_quotient_congr C ζ Tz ⟨M, hM⟩ ⟨N, hN⟩ ⟨e⟩, hPM hM,
      RestrictedUq.character_eq_of_isRepHom (Hopf.FDRep.linearEquivOfIso e)
        (Hopf.FDRep.isRepHom_linearEquivOfIso e)]

end Tilting
