import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.SmallSite
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.Atlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.Restriction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeSpaces

/-!
# The lisse-étale site and the étale site of the simplicial scheme

Both sites have étale coverings, and the étale morphisms to a scheme over the simplicial scheme are
the same on both sites.

## Main definitions

* `WebsterWilliamson.SimplicialEtale.lisseFunctor S`: the functor from the schemes that are étale
  over the simplicial scheme to the lisse-étale site.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

namespace QuotientStack.LisseEtale

variable {k : Type} [Field k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

/-- The lisse-étale site has étale coverings. -/
theorem isSchemeSite : IsSchemeSite (lisseEtaleTopology S F) (toTop S F) (etale S F) where
  of_isIso f _ := GeometricPoint.isEtale_of_isIso f
  comp_mem hf hg := hf.comp hg
  mem_iff := .rfl
  exists_pullback _ _ hh := hh.exists_pullback

variable {S F} {p q r : LisseEtale S F}

/-- A map of functions gives a morphism to a scheme over the quotient stack, if it does so over a
base. -/
theorem exists_hom (f : q ⟶ p) (b : r ⟶ p) (g : r.ring →ₐ[k] q.ring)
    (h : g.comp b.algHom = f.algHom) : ∃ e : q ⟶ r, e.algHom = g ∧ e ≫ b = f := by
  refine ⟨.mk g ?_ ((mapGroup g b.translation)⁻¹ * f.translation) ?_, rfl,
    Hom.ext h (mul_inv_cancel_left _ _)⟩
  · rw [← b.comp_structureMap, ← AlgHom.comp_assoc, h, f.comp_structureMap]
  · rw [mul_smul, f.translation_smul, inv_smul_eq_iff, ← mapPoint_smul, b.translation_smul,
      ← mapPoint_comp, h]

end QuotientStack.LisseEtale

namespace SimplicialEtale

section

variable {k : Type} [Field k] (X : CommAlgCat.{0} k ⥤ SSet.{0})

/-- The étale morphisms between schemes over a simplicial scheme. -/
def etale : MorphismProperty (SimplicialEtale X) := fun _ _ f ↦ IsEtale f

variable {X} {p q r : SimplicialEtale X}

theorem isEtale_of_isIso (f : p ⟶ q) [IsIso f] : IsEtale f := by
  have h₁ := IsIso.hom_inv_id f
  have h₂ := IsIso.inv_hom_id f
  refine ⟨⟨(inv f).face, congr(($h₂).face), congr(($h₁).face)⟩, .of_bijective
    (Function.bijective_iff_has_inverse.2 ⟨(inv f).algHom, fun x ↦ ?_, fun x ↦ ?_⟩)⟩
  · exact congr(($h₂).algHom x)
  · exact congr(($h₁).algHom x)

/-- A map of functions lifts to a morphism over an étale scheme in the same degree, if it does so
over the base. -/
theorem exists_hom (h : p ⟶ r) (b : q ⟶ r) [IsIso b.face] (g : q.ring →ₐ[k] p.ring)
    (e : g.comp b.algHom = h.algHom) : ∃ f : p ⟶ q, f ≫ b = h ∧ f.algHom = g := by
  refine ⟨homMk (inv b.face ≫ h.face) g ?_, Hom.ext (IsIso.hom_inv_id_assoc _ _) e, rfl⟩
  rw [faceSimplex_comp, faceSimplex_simplex, ← e, mapSimplex_comp, ← faceSimplex_simplex,
    mapSimplex_faceSimplex, ← faceSimplex_comp, IsIso.inv_hom_id, faceSimplex_id]

variable (X)

/-- The étale site of a simplicial scheme has étale coverings. -/
theorem isSchemeSite : IsSchemeSite (topology X) (spectrum X) (etale X) where
  of_isIso f _ := isEtale_of_isIso f
  comp_mem hf hg := hf.comp hg
  mem_iff := .rfl
  exists_pullback _ _ hh := hh.exists_pullback

end

open QuotientStack

variable {k : Type} [Field k] (S : QuotientStack k) [S.IsAlgebraic]

/-- The functor from the schemes that are étale over the simplicial scheme of a quotient stack to
the lisse-étale site of the quotient stack. -/
def lisseFunctor : SimplicialEtale S.simplicialScheme ⥤ LisseEtale S k :=
  cechFunctor S ⋙ CechSite.proj _

theorem lisseFunctor_comp_toTop :
    lisseFunctor S ⋙ LisseEtale.toTop S k = spectrum S.simplicialScheme := rfl

/-- The étale morphisms to a scheme over the simplicial scheme are the same on both sites. -/
theorem isEtaleFibration_lisseFunctor :
    IsEtaleFibration (lisseFunctor S) (etale _) (LisseEtale.etale S k) where
  map_mem hf := hf.2
  exists_lift {p r} b hb := by
    have hr : Algebra.FiniteType k r.ring :=
      RingHom.finiteType_algebraMap.1 ((RingHom.ext r.structureMap.commutes :
        r.structureMap.toRingHom = algebraMap k r.ring) ▸ r.finiteType)
    have hb' := isEtalePoint_mapSimplex p.isEtalePoint b.algHom hb.formallyEtale
    let q := p.restrict b.algHom hr hb'
    let f := p.restrictMap b.algHom hr hb'
    have h : ((lisseFunctor S).map f).algHom = b.algHom := algHom_cechFunctor_map f
    obtain ⟨e, he, h⟩ := LisseEtale.exists_hom ((lisseFunctor S).map f) b (AlgHom.id k r.ring)
      ((AlgHom.id_comp b.algHom).trans h.symm)
    have : IsIso e := LisseEtale.isIso_of_bijective (he ▸ Function.bijective_id)
    exact ⟨q, f, asIso e, ⟨inferInstanceAs (IsIso (𝟙 _)), hb⟩, h.symm⟩
  exists_map {p q r} h b hb g e := by
    have := hb.1
    obtain ⟨f, h₁, h₂⟩ := exists_hom h b g.algHom congr(($e).algHom)
    refine ⟨f, h₁, LisseEtale.hom_ext_of_comp ((lisseFunctor S).map b) h₂ ?_⟩
    rw [e, ← h₁, Functor.map_comp]

end SimplicialEtale

end WebsterWilliamson
