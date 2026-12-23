import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StrataDensity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ZeroStalks

/-!
# The support of a complex that is constructible along the strata

Let a complex be constructible along the strata of the space of a closed braid. If it vanishes on an
open part that meets every stratum, then it is zero.

## Main result

* `WebsterWilliamson.braidStack.isZero_of_strata`
-/

open CategoryTheory Limits Opposite DerivedCategory ZeroObject

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

variable (S F) in
/-- The Weil systems whose members are compatible with inverse images. -/
def cartesianSystem (R : Type) [CommRing R] : ObjectProperty (WeilSystem S F R) := fun V ↦
  ∀ m, IsCartesian S F R ((member m).obj V)

variable {R : Type} [CommRing R]

instance : (cartesianSystem S F R).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun m ↦
    (IsCartesian S F R).prop_of_isZero ((member m).map_isZero (isZero_zero _))⟩

instance : IsClosedUnderExact (cartesianSystem S F R) where
  prop_of_exact e₁ e₂ e₃ h₁ h₂ h₄ h₅ m :=
    IsClosedUnderExact.prop_of_exact (e₁.map (member m)) (e₂.map (member m)) (e₃.map (member m))
      (h₁ m) (h₂ m) (h₄ m) (h₅ m)

variable [S.IsAlgebraic] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The cohomology sheaves of a constructible complex are compatible with inverse images. -/
theorem cohomologyProperty_cartesianSystem {L : Plus (WeilSystem S F (IntegerRing E))}
    (hL : Weil.latticeComplex S F E L) : cohomologyProperty (cartesianSystem S F _) L :=
  prop_homologyFunctor_obj (P := cartesianSystem S F _) (fun _ h m _ _ ↦ (h m.unop).2.1) hL

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- If a complex vanishes on an open part that meets all strata, then its maps to a complex that is
constructible along the strata vanish on the cohomology sheaves. -/
theorem braidStack.homologyFunctor_map_eq_zero
    {K L : Plus (WeilSystem (braidStack w k) F (IntegerRing E))} (hK : Weil.latticeComplex _ F E K)
    (hL : ∀ (j : ℤ) (m : ℕᵒᵖ) (p : LisseEtale (braidStack w k) F) (J : Finset (Fin w.length)),
      Weil.IsLocallyConstantOn (((Plus.homologyFunctor _ j).obj L).obj.a.obj m)
        {P | ∀ a, entry a p.point ∈ P.asIdeal ↔ a ∈ J}) {U : OpenPart (braidStack w k)}
    (hU : ∀ J : Finset (Fin w.length), ∃ x ∈ U.1 F, ∀ a, entry a x = 0 ↔ a ∈ J)
    (hKU : IsZero ((Weil.restriction F U _).mapDerivedPlus.obj K)) (j : ℤ) (f : K ⟶ L) :
    (Plus.homologyFunctor _ j).map f = 0 := by
  refine ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun m ↦
    eq_zero_of_strata (cohomologyProperty_cartesianSystem hK j m) (fun p hp ↦ ?_) (hL j m) hU _)))
  let q : LisseEtale (Weil.openSubstack U) F :=
    ⟨⟨p.ring, p.structureMap, ⟨p.point, hp⟩⟩, p.finiteType, Weil.isSmooth_mk p.isSmooth hp⟩
  exact ModuleCat.subsingleton_of_isZero
    ((member m ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op q)).map_isZero
      (((Plus.homologyFunctor _ j).map_isZero hKU).of_iso
        (((Weil.restriction F U _).mapDerivedPlusHomologyIso j).symm.app K)))

/-- A complex that is constructible along the strata is zero, if it vanishes on an open part that
meets all strata. -/
theorem braidStack.isZero_of_strata {K : Plus (WeilSystem (braidStack w k) F (IntegerRing E))}
    (hK : Weil.latticeComplex _ F E K)
    (h : ∀ (j : ℤ) (m : ℕᵒᵖ) (p : LisseEtale (braidStack w k) F) (J : Finset (Fin w.length)),
      Weil.IsLocallyConstantOn (((Plus.homologyFunctor _ j).obj K).obj.a.obj m)
        {P | ∀ a, entry a p.point ∈ P.asIdeal ↔ a ∈ J}) {U : OpenPart (braidStack w k)}
    (hU : ∀ J : Finset (Fin w.length), ∃ x ∈ U.1 F, ∀ a, entry a x = 0 ↔ a ∈ J)
    (hKU : IsZero ((Weil.restriction F U _).mapDerivedPlus.obj K)) : IsZero K :=
  (isZero_iff_homology K).2 fun j ↦ (IsZero.iff_id_eq_zero _).2
    ((CategoryTheory.Functor.map_id _ K).symm.trans (homologyFunctor_map_eq_zero hK h hU hKU j _))

end WebsterWilliamson
