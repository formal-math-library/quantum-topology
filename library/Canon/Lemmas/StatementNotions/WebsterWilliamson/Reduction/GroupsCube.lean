import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.SpectralMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.MapsEquiv

/-!
# Cubes of groups of maps

Let families of objects of an abelian category and of coefficients be given, with an endomorphism
of the first family. Over the vertices of a cube, the parts of the groups of maps that belong to a
set of generalised eigenvalues form a cube of modules.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.groupsCube`: the cube.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.IsMapsEquiv.nonempty_groupsCube_iso`: families with the
  same groups have isomorphic cubes.
-/

universe w v v' u u'

open CategoryTheory DerivedCategory

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {K : Type} [Field K] {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {R : Type} [CommRing R] [Linear R A] [Algebra R K] {I J : Type} [Preorder I] [Preorder J] {m : ℕ}

/-- The groups of maps between two families over the vertices of a cube: the parts of the numbers
in `Ω`. -/
def groupsCube {P : J ⥤ A} (t : P ⟶ P) (L : I ⥤ DerivedCategory A) (j : Finset (Fin m) ⥤ Jᵒᵖ)
    (i : Finset (Fin m) ⥤ I) (Ω : Set K) (a : ℤ) : Finset (Fin m) ⥤ ModuleCat.{w} K :=
  j.prod' (i ⋙ L) ⋙ spectralMaps Ω R t a

/-- Families with the same groups have isomorphic cubes. -/
theorem IsMapsEquiv.nonempty_groupsCube_iso {B : Type u'} [Category.{v'} B] [Abelian B]
    [HasDerivedCategory.{w} B] [Linear R B] {P : J ⥤ A} {t : P ⟶ P} {L : I ⥤ DerivedCategory A}
    {P' : J ⥤ B} {t' : P' ⟶ P'} {L' : I ⥤ DerivedCategory B} (h : IsMapsEquiv R K t L t' L')
    (j : Finset (Fin m) ⥤ Jᵒᵖ) (i : Finset (Fin m) ⥤ I) (Ω : Set K) (a : ℤ) :
    Nonempty (groupsCube (R := R) t L j i Ω a ≅ groupsCube (R := R) t' L' j i Ω a) := by
  obtain ⟨e, he, he'⟩ := h
  have h T : ∀ x ∈ spectralPart Ω (Maps.map (t.app (j.obj T).unop) (𝟙 (L.obj (i.obj T))) a),
      (e _ _ a).toLinearMap x ∈ spectralPart Ω (Maps.map (t'.app _) (𝟙 _) a) :=
    map_mem_spectralPart Ω (he' _ _ a)
  have h' T : ∀ x ∈ spectralPart Ω (Maps.map (t'.app (j.obj T).unop) (𝟙 (L'.obj (i.obj T))) a),
      (e _ _ a).symm.toLinearMap x ∈ spectralPart Ω (Maps.map (t.app _) (𝟙 _) a) :=
    map_mem_spectralPart Ω fun x ↦ (e _ _ a).symm_apply_eq.2 (by rw [he']; simp)
  exact ⟨NatIso.ofComponents (fun T ↦ LinearEquiv.toModuleIso <|
    .ofLinearMap (LinearMap.restrict _ (h T)) (LinearMap.restrict _ (h' T))
      (LinearMap.ext fun x ↦ Subtype.ext ((e _ _ a).apply_symm_apply x.1))
      (LinearMap.ext fun x ↦ Subtype.ext ((e _ _ a).symm_apply_apply x.1)))
    fun f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| he _ _ a x.1⟩

end StatementNotions.WebsterWilliamson.Edge
