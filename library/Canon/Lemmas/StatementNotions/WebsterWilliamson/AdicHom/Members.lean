import Canon.Lemmas.StatementNotions.WebsterWilliamson.AdicHom.TorsionTargets
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.ExtComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.InverseImageMaps

/-!
# The members of the complex of the maps to a complex of torsion elements

Let `K` be a complex of adic systems, and let `L` be the system of the torsion elements of a complex
`I`. Then the member of level `m` of the complex `Hom(K, L)` of the sheaves of maps is the complex
of the maps from the member of `K` of level `m` to `I`.

## Main definitions and results

* `WebsterWilliamson.inverseImageHomMap`: the map between these complexes.
* `WebsterWilliamson.isIso_inverseImageHomMap_sectR`: it is an isomorphism.
-/

open CategoryTheory Limits Opposite CochainComplex.HomComplex Supplements.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {J : GrothendieckTopology C} {T : GrothendieckTopology D} {R : Type}
  [CommRing R] (u : C ⥤ D) [u.IsContinuous J T]
  {K L : CochainComplex (Sheaf T (ModuleCat.{0} R)) ℤ}
  {I : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ} (l : (inverseImageComplex J T R u).obj L ⟶ I)

/-- The map from the inverse image of `Hom(K, L)` to the complex of the maps from the inverse image
of `K` to `I` that a map from the inverse image of `L` to `I` defines. -/
def inverseImageHomMap : (inverseImageComplex J T R u).obj ((homFunctor T R).obj (op K, L)) ⟶
    (homFunctor J R).obj (op ((inverseImageComplex J T R u).obj K), I) :=
  (inverseImageHom J T R u).app (op K, L) ≫ (homFunctor J R).map (Prod.mkHom (𝟙 _) l)

theorem isIso_inverseImageHomMap (h : ∀ (X : C) p q, Function.Bijective
    fun z : (Over.forget (u.obj X)).op ⋙ (K.X p).obj ⟶ (Over.forget _).op ⋙ (L.X q).obj ↦
      Functor.whiskerLeft (Over.post u).op z ≫ Functor.whiskerLeft (Over.forget X).op (l.f q).hom) :
    IsIso (inverseImageHomMap u (K := K) l) := by
  refine isIso_of_isIso_sections fun n X ↦ ?_
  let a := cochainMap R (𝟙 (restrictedComplex ((inverseImageComplex J T R u).obj K) X.unop))
    (restrictedMap l X.unop) n
  have e : ((inverseImageHomMap u (K := K) l).f n).hom.app X =
      shrinkMap (a ∘ₗ pullCochain u X.unop) :=
    shrinkMap_comp _ _
  refine e ▸ isIso_shrinkMap ((congrArg Function.Bijective (funext fun z ↦ ?_)).mpr
    (Function.Bijective.piMap fun t : Triplet n ↦ h X.unop t.p t.q))
  exact funext fun ⟨p, q, hpq⟩ ↦
    (cochainMap_v R _ _ (pullCochain u X.unop z) p q hpq).trans (Category.id_comp _)

end

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {c m : ℕ} [EssentiallySmall.{0} (ℕ × C)]
  {K L : CochainComplex (Sheaf (levelTopology ℕ J) (ModuleCat.{0} R)) ℤ}
  {I : CochainComplex (Sheaf J (ModuleCat.{0} R)) ℤ}
  {l : (inverseImageComplex J (levelTopology ℕ J) R (Prod.sectR m C)).obj L ⟶ I}

/-- Let `K` be a complex of adic systems, and `L` the system of the torsion elements of a complex
`I`. The members of `Hom(K, L)` are the complexes of the maps from the members of `K` to `I`. -/
theorem isIso_inverseImageHomMap_sectR
    (hK : ∀ n, IsAdicSystem c ((sheafSystem ℕ J _).obj (K.X n)))
    (e : ∀ n, (sheafSystem ℕ J _).obj (L.X n) ≅ (torsionSystem c).obj (I.X n))
    (hl : ∀ n, l.f n = (e n).hom.app (op m) ≫ (torsionι c (op m)).app (I.X n)) :
    IsIso (inverseImageHomMap (Prod.sectR m C) (K := K) l) := by
  refine isIso_inverseImageHomMap _ _ fun p i j ↦
    (congrArg Function.Bijective (funext fun β ↦ ?_)).mpr
      ((restrictedMapsEquiv p _ _).bijective.comp (bijective_torsionPart (e j) (hK i)))
  refine Eq.symm ((restrictedMapsEquiv_comp ((restrictedMapsEquiv p _ _).symm
    (levelPart p le_rfl β)) ((e j).hom.app (op m) ≫ (torsionι c (op m)).app (I.X j))).trans ?_)
  rw [LinearEquiv.apply_symm_apply, levelPart_refl, hl]
  rfl

end WebsterWilliamson
