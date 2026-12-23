import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.EquivariantComplexes
import Canon.Lemmas.WebsterWilliamson.OpenSubstack.Algebraic
import Canon.Lemmas.WebsterWilliamson.OpenSubstack.SimplicialScheme

/-!
# The restriction of equivariant complexes to an open subspace

Let an algebraic group `G` act on a variety `X`, and let `U` be an open subspace of `X` that the
group preserves. The equivariant complexes of `X` are complexes on the simplicial scheme
`(G ^ n × X)_n`. Their restrictions to `(G ^ n × U)_n` are equivariant complexes of `U`.

## Main definitions

* `WebsterWilliamson.SimplicialEtale.openRestriction U R`: the restriction of sheaves to the
  simplicial scheme of an open substack.
* `WebsterWilliamson.Adic.equivariantModuleRestriction E U`: the restriction of `ℓ`-adic sheaves.
* `WebsterWilliamson.Adic.equivariantRestriction E U`: the restriction of equivariant complexes.
-/

open CategoryTheory Limits Opposite

noncomputable section

/-- A right exact functor preserves quotients by a number. -/
theorem CategoryTheory.Abelian.quotientMaps_map {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] (G : A ⥤ B) [G.Additive] [PreservesFiniteColimits G] {N : ℕ} {X Y : A}
    {π : X ⟶ Y} (h : quotientMaps N π) : quotientMaps N (G.map π) := by
  obtain ⟨h₁, ⟨h₂⟩⟩ := h
  have h₃ : N • 𝟙 (G.obj X) = G.map (N • 𝟙 X) := by rw [G.map_nsmul, G.map_id]
  rw [quotientMaps, h₃]
  exact ⟨(G.map_comp _ _).symm.trans ((congrArg G.map h₁).trans (G.map_zero _ _)),
    ⟨CokernelCofork.mapIsColimit _ h₂ G⟩⟩

namespace WebsterWilliamson

open QuotientStack

namespace SimplicialEtale

variable {k : Type} [Field k] {S : QuotientStack k} (U : OpenPart S) (R : Type) [CommRing R]

/-- The restriction of sheaves to the simplicial scheme of an open substack. -/
abbrev openRestriction : Sheaf (topology S.simplicialScheme) (ModuleCat.{0} R) ⥤
    Sheaf (topology (Weil.openSubstack U).simplicialScheme) (ModuleCat.{0} R) :=
  (openFunctor U).sheafPushforwardContinuous _ _ _

instance : (openRestriction U R).Additive where

instance (q : (SimplicialEtale S.simplicialScheme)ᵒᵖ) :
    HasLimitsOfShape (StructuredArrow q (openFunctor U).op) (ModuleCat.{0} R) :=
  hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _

instance : (openRestriction U R).IsLeftAdjoint :=
  ((openFunctor U).sheafAdjunctionCocontinuous _ _ _).isLeftAdjoint

end SimplicialEtale

namespace Adic

open SimplicialEtale

variable {k : Type} [Field k] {S : QuotientStack k} {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (U : OpenPart S)

/-- The restriction of `ℓ`-adic sheaves to the simplicial scheme of an open substack. -/
def equivariantModuleRestriction :
    EquivariantModule S E ⥤ EquivariantModule (Weil.openSubstack U) E :=
  mapPowerSystem ℓ (openRestriction U (IntegerRing E))

instance : (equivariantModuleRestriction E U).Additive :=
  inferInstanceAs (mapPowerSystem ℓ (openRestriction U _)).Additive

instance : PreservesFiniteLimits (equivariantModuleRestriction E U) :=
  inferInstanceAs (PreservesFiniteLimits (mapPowerSystem ℓ (openRestriction U _)))

instance : PreservesFiniteColimits (equivariantModuleRestriction E U) :=
  inferInstanceAs (PreservesFiniteColimits (mapPowerSystem ℓ (openRestriction U _)))

variable {E U} in
/-- The restriction of a constructible equivariant `ℓ`-adic sheaf without torsion is such a sheaf.
-/
theorem torsionFreeEquivariantSheaf_restriction {K : EquivariantModule S E}
    (hK : torsionFreeEquivariantSheaf S E K) :
    torsionFreeEquivariantSheaf (Weil.openSubstack U) E
      ((equivariantModuleRestriction E U).obj K) := by
  have hU := isEtaleFibration_openFunctor U
  refine ⟨fun m ↦ ⟨⟨fun q Z hZ hZ' ↦ ?_, fun f ↦ hU.isInverseImage ((hK.1 m).1.2 _)⟩,
    Abelian.quotientMaps_map (openRestriction U (IntegerRing E)) (hK.1 m).2⟩,
    fun m q ↦ hK.2 m (op ((openFunctor U).obj q.unop))⟩
  obtain ⟨V, hV, hV', h⟩ := (hK.1 m).1.1 ((openFunctor U).obj q) Z hZ hZ'
  exact ⟨V, hV, hV', (hU.isLocallyConstantOn_iff (isSchemeSite _)).2 h⟩

variable [Fintype k] [S.IsAlgebraic] [FiniteDimensional ℚ_[ℓ] E] [NeZero (ℓ : k)]

/-- The restriction of equivariant complexes to an open subspace. -/
def equivariantRestriction : (equivariantComplex S E).FullSubcategory ⥤
    (equivariantComplex (Weil.openSubstack U) E).FullSubcategory :=
  (equivariantComplex _ E).lift
    ((equivariantComplex S E).ι ⋙ (equivariantModuleRestriction E U).mapDerivedPlus) fun K ↦
      (generatedComplex_torsionFreeEquivariantSheaf _ E).le _ (generatedComplex_mapDerivedPlus
        (fun _ h ↦ torsionFreeEquivariantSheaf_restriction h)
          ((generatedComplex_torsionFreeEquivariantSheaf S E).ge _ K.property))

end Adic

end WebsterWilliamson
