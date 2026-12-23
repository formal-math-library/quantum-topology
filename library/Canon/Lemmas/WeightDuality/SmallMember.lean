import Canon.Lemmas.CategoryTheory.NoetherianLocalisation
import Canon.Lemmas.WeightDuality.FirstMember
import Canon.Lemmas.WeightDuality.NoetherianRestriction
import Canon.Lemmas.WeightDuality.SectionInverseImage

/-!
# First members of constructible complexes on small étale sites

The first member of an `ℓ`-adic system has a restriction to the small étale site of every affine
scheme over the quotient stack. For a constructible complex these restrictions are bounded complexes
whose cohomology sheaves are noetherian and killed by `ℓ`. If they are all zero, then so is the
complex.

## Main definition

* `WeightDuality.smallMember E p`: the first member on the small étale site of `p`.

## Main results

* `WeightDuality.isNoetherianObject_smallMember`
* `WeightDuality.exists_isLE_smallMember`
* `WeightDuality.isZero_of_smallMember`
-/

open CategoryTheory DerivedCategory Limits Opposite AlgebraicGeometry WebsterWilliamson
open EtaleDuality.AffineEtale Supplements.ModuleSystem Supplements.WebsterWilliamson
  QuotientStack

noncomputable section

attribute [local instance] QuotientStack.smallAlgebra

namespace WeightDuality

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

section

variable {R : Type} [CommRing R] {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- The restriction of a constructible sheaf to a small étale site is noetherian. -/
theorem isNoetherianObject_siteRestriction (hK : constructibleSheaf S F R K) (p : LisseEtale S F) :
    IsNoetherianObject ((siteRestriction (Scheme.AffineEtale.topology p.spectrum)
      (lisseEtaleTopology S F) (smallToLisse p) R).obj K) := by
  let := p.structureMap.toRingHom.toAlgebra
  have : Algebra.FiniteType F p.ring := p.finiteType
  have : IsNoetherianRing p.ring := Algebra.FiniteType.isNoetherianRing F p.ring
  have (U : p.spectrum.AffineEtale) : IsNoetherianRing (ring U) :=
    Algebra.FiniteType.isNoetherianRing p.ring (ring U)
  obtain ⟨ι, _, q, t, h⟩ := hasSections_univ ((constructibleSheaf_iff.1 hK).1 p)
  let e := Scheme.AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)
  let G := (siteRestriction (Scheme.AffineEtale.topology p.spectrum) (lisseEtaleTopology S F)
    (smallToLisse p) R).obj K
  have : IsNoetherianObject (e.functor.obj G) :=
    isNoetherianObject_of_sections (V := q) t fun U s w ↦ by
      obtain ⟨Y, f, hw, i, g, h⟩ := h U s w trivial
      exact ⟨Y, f, hw, .inr ⟨i, g, h⟩⟩
  exact ⟨isNoetherianObject.prop_of_iso (e.unitIso.symm.app G)
    (e.symm.toAdjunction.isNoetherianObject_obj (e.functor.obj G)).prop⟩

/-- A sheaf is zero, if its restrictions to the small étale sites are. -/
theorem isZero_of_siteRestriction
    (h : ∀ p : LisseEtale S F, IsZero ((siteRestriction (Scheme.AffineEtale.topology p.spectrum)
      (lisseEtaleTopology S F) (smallToLisse p) R).obj K)) : IsZero K := by
  refine (IsZero.iff_id_eq_zero _).2 (Sheaf.hom_ext (NatTrans.ext (funext fun p ↦ ?_)))
  obtain ⟨c, i, j, hij, -⟩ := exists_smallToLisse (LisseEtale.IsEtale.id (p := p.unop))
  have h₀ : IsZero (K.obj.obj (op ((smallToLisse p.unop).obj c))) :=
    ((sheafToPresheaf _ _).map_isZero (h p.unop)).obj (op c)
  have h₁ : K.obj.map j.op ≫ K.obj.map i.op = 𝟙 (K.obj.obj p) := by
    rw [← K.obj.map_comp, ← op_comp, hij, op_id, K.obj.map_id]
  exact h₁.symm.trans ((congrArg (· ≫ _) (h₀.eq_of_tgt _ 0)).trans zero_comp)

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

variable (E) in
/-- The first member of an `ℓ`-adic system on the small étale site of a scheme over the stack. -/
def smallMember (p : LisseEtale S F) : Adic.ModuleSystem S F E ⥤
    Sheaf (Scheme.AffineEtale.topology p.spectrum) (ModuleCat.{0} (IntegerRing E)) :=
  member S F E 1 ⋙ siteRestriction _ _ (smallToLisse p) _

instance (p : LisseEtale S F) : (smallMember E p).Additive :=
  inferInstanceAs (member S F E 1 ⋙ siteRestriction _ _ (smallToLisse p) _).Additive

instance (p : LisseEtale S F) : PreservesFiniteLimits (smallMember E p) :=
  comp_preservesFiniteLimits _ _

instance (p : LisseEtale S F) : PreservesFiniteColimits (smallMember E p) :=
  comp_preservesFiniteColimits _ _

variable [∀ p : LisseEtale S F, HasDerivedCategory.{1}
    (Sheaf (Scheme.AffineEtale.topology p.spectrum) (ModuleCat.{0} (IntegerRing E)))]

/-- The cohomology sheaves of the first member are killed by `ℓ`. -/
theorem smul_homology_smallMember (p : LisseEtale S F)
    (K : DerivedCategory (Adic.ModuleSystem S F E)) (j : ℤ) :
    ℓ • 𝟙 ((homologyFunctor _ j).obj ((smallMember E p).mapDerivedCategory.obj K)) = 0 := by
  let V := (homologyFunctor _ j).obj K
  let G := siteRestriction (Scheme.AffineEtale.topology p.spectrum) (lisseEtaleTopology S F)
    (smallToLisse p) (IntegerRing E)
  let e : _ ≅ G.obj ((member S F E 1).obj V) := ((smallMember E p).mapDerivedHomologyIso j).app K
  have h₀ : ℓ • 𝟙 ((member S F E 1).obj V) = 0 :=
    (congrArg (· • _) (pow_one ℓ)).symm.trans (V.property 1)
  have h : ℓ • 𝟙 (G.obj ((member S F E 1).obj V)) = 0 := by
    rw [← G.map_id, ← G.map_nsmul, h₀, G.map_zero]
  simpa using congr(e.hom ≫ $h ≫ e.inv)

variable [S.IsAlgebraic] [FiniteDimensional ℚ_[ℓ] E] [NeZero (ℓ : k)]
  {K : Plus (Adic.ModuleSystem S F E)}

/-- The cohomology sheaves of the first member of a constructible complex are noetherian. -/
theorem isNoetherianObject_smallMember (hK : Adic.constructibleComplex S F E K)
    (p : LisseEtale S F) (j : ℤ) : IsNoetherianObject
      ((homologyFunctor _ j).obj ((smallMember E p).mapDerivedCategory.obj (Plus.ι.obj K))) := by
  have := isNoetherianObject_siteRestriction ((triangEnvelope_iff.1 hK).1 j (op 1)) p
  exact ⟨isNoetherianObject.prop_of_iso
    (((smallMember E p).mapDerivedHomologyIso j).app (Plus.ι.obj K)).symm this.prop⟩

/-- The first member of a constructible complex is bounded. -/
theorem exists_isLE_smallMember (hK : Adic.constructibleComplex S F E K) (p : LisseEtale S F) :
    ∃ a b : ℤ, ((smallMember E p).mapDerivedCategory.obj (Plus.ι.obj K)).IsGE a ∧
      ((smallMember E p).mapDerivedCategory.obj (Plus.ι.obj K)).IsLE b := by
  obtain ⟨a, ha⟩ := K.property
  obtain ⟨b, hb⟩ := exists_isLE_of_triangEnvelope hK
  have : (Plus.ι.obj K).IsGE a := ha
  have : (Plus.ι.obj K).IsLE b := (K.isLE_ι_obj_iff b).2 hb
  let e (j : ℤ) := ((smallMember E p).mapDerivedHomologyIso j).app (Plus.ι.obj K)
  exact ⟨a, b, (isGE_iff _ _).2 fun j hj ↦
    ((smallMember E p).map_isZero (isZero_of_isGE _ a j hj)).of_iso (e j), (isLE_iff _ _).2
      fun j hj ↦ ((smallMember E p).map_isZero (isZero_of_isLE _ b j hj)).of_iso (e j)⟩

/-- A constructible complex is zero, if its first members on all schemes over the stack are. -/
theorem isZero_of_smallMember (hK : Adic.constructibleComplex S F E K)
    (h : ∀ p : LisseEtale S F, IsZero ((smallMember E p).mapDerivedCategory.obj (Plus.ι.obj K))) :
    IsZero K :=
  isZero_of_member_one hK fun i ↦ isZero_of_siteRestriction fun p ↦
    ((homologyFunctor _ i).map_isZero (h p)).of_iso
      (((smallMember E p).mapDerivedHomologyIso i).app K.obj).symm

end WeightDuality
