import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantStrata
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ConstantDual
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.PowerDivision
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.TorsionKernels
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.TorsionMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ValueSequences
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Constructible

/-!
# The dual of a constant sheaf on the closure of a stratum

Let `Λ_S(u)` be the constant `ℓ`-adic sheaf of rank one on the closure of a stratum of codimension
`c` on the stack of a closed braid, with Frobenius acting by the unit `u`. Up to a kernel that is
killed by `ℓ`, the cohomology of its dual is a part of `Λ_S(q ^ c / u)` in degree `2c`, and zero in
the other degrees.

## Main results

* `WebsterWilliamson.embedsUpTo_dual_constantValues`: the dual of the constant `ℓ`-adic sheaf as a
  part of the dual of the constant sheaf with values in the coefficients.
* `WebsterWilliamson.nonempty_dual_constantValues_iso`: the latter is a constant sheaf.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] [IsDomain O] [CharZero O]
  [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] (u : Oˣ) (Z : Set (SemiInvariant S)) (j : ℤ)

/-- The dual of the constant `ℓ`-adic sheaf and that of the constant sheaf with values in the
coefficients. -/
theorem embedsUpTo_dual_constantValues :
    let D := (sheafMaps (etaleTopology S F) O).obj (((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)
    EmbedsUpTo (ℓ : O)
      (D.obj (op ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z))))
      (D.obj (op ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (constantValues O) (scalarAut _ u) Z)))) := by
  obtain ⟨_, h⟩ := exists_shortExact_powerSystem (F := F) (NeZero.ne ℓ) u Z
  exact embedsUpTo_sheafMaps (etaleTopology S F) h
    ((shiftFunctorAdd' _ j (-1) (j - 1) (by ring)).symm.app _) fun X x ↦
      smul_derivedRestriction_eq_zero (V := locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅)
        (transition_powerSystem (ℓ : O) u Z) (isConstructible_quotients ℓ _ _) X _ x

end

variable (F : Type) in
/-- The twist of a sheaf of locally constant functions. -/
def locallyConstantTwistIso {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R)
    (u v : Rˣ) (Z : Set (SemiInvariant S)) :
    (unitTwist S F v).obj (locallyConstantSheaf F M (scalarAut _ u) Z) ≅
      locallyConstantSheaf F M (scalarAut _ (v * u)) Z :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun p ↦ Iso.refl (ModuleCat.of R
      (LocallyConstant (p.unop.locus Z) (M.obj (.op p.unop.level)))))
    fun {p q} f ↦ ModuleCat.hom_ext (LinearMap.ext fun
      (s : LocallyConstant (p.unop.locus Z) (M.obj (.op p.unop.level))) ↦
        LocallyConstant.ext fun P ↦ by
        let x := s (Chart.locusMap Z f.unop P)
        change (v ^ f.unop.power : Rˣ).1 • valueMap M (scalarAut M u) f.unop x =
          valueMap M (scalarAut M (v * u)) f.unop x
        rw [valueMap_scalarAut, valueMap_scalarAut, smul_smul, ← Units.val_mul, ← mul_zpow]))

/-- An exact functor and the cohomology of an object in one degree. -/
theorem nonempty_homology_single_map_iso {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (T : A ⥤ B) [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] {X : A} {Y : B} (e : T.obj X ≅ Y)
    (d j : ℤ) :
    Nonempty (T.obj ((Plus.homologyFunctor A j).obj (((Plus.singleFunctor A 0).obj X)⟦d⟧)) ≅
      (Plus.homologyFunctor B j).obj (((Plus.singleFunctor B 0).obj Y)⟦d⟧)) :=
  ⟨(T.mapDerivedPlusHomologyIso j).symm.app _ ≪≫ (Plus.homologyFunctor B j).mapIso
    ((T.mapDerivedPlus.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso
      ((singlePlusIso T).app X ≪≫ (Plus.singleFunctor B 0).mapIso e))⟩

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {q : Oˣ} (hq : (q : O) = Nat.card k)
  (S : Finset (Fin w.length)) (u : Oˣ) (j : ℤ)

include hq

/-- The dual of the constant sheaf with values in the coefficients on the closure of a stratum. -/
theorem nonempty_dual_constantValues_iso :
    Nonempty (((sheafMaps (etaleTopology (braidStack w k) F) O).obj (((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)).obj (op ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (constantValues O) (scalarAut _ u) (braidStack.letter w k '' S)))) ≅
          (Plus.homologyFunctor _ 0).obj (((Plus.singleFunctor _ 0).obj
            (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ (u⁻¹ * q ^ S.card))
              (braidStack.letter w k '' S)))⟦j - 2 * S.card⟧)) := by
  have h₁ := nonempty_foldr_closedPart_true_iso (F := F) (ℓ := ℓ) (∅ : Finset (Fin w.length)) 1 j hq
    S.nodup_toList
  let l := (S.toList.map (braidStack.letter w k)).reverse
  have hl : {c | c ∈ l} = braidStack.letter w k '' S := by ext; simp [l]
  have h₂ := nonempty_sheafMaps_locallyConstantSheaf_iso (constantValues O) (scalarAut _ u) l
    (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)
  have h₃ := (nonempty_sheafMaps_constantValues_iso (S := braidStack w k) (F := F) u).map (·.app
    (l.foldl (fun L c ↦ (closedPart F O c.openPart true).obj L)
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) 1 ∅))⟦j⟧)))
  simp only [Finset.toList_toFinset, Finset.sdiff_empty, Finset.empty_union, Finset.coe_empty,
    Set.image_empty, mul_one, map_one] at h₁
  rw [List.foldl_reverse, List.foldr_map] at h₂ h₃
  rw [hl] at h₂
  obtain ⟨e₁⟩ := h₁
  obtain ⟨e₂⟩ := h₂
  obtain ⟨e₃⟩ := h₃
  obtain ⟨e₄⟩ := nonempty_homology_single_map_iso (unitTwist _ F u⁻¹) (locallyConstantTwistIso F
    (adicQuotients ℓ O) (q ^ S.card) u⁻¹ (braidStack.letter w k '' S)) (j - 2 * S.card) 0
  exact ⟨e₂ ≪≫ e₃ ≪≫ (unitTwist _ F u⁻¹).mapIso ((Plus.homologyFunctor _ 0).mapIso e₁) ≪≫ e₄⟩

end WebsterWilliamson
