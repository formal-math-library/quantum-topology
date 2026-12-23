import Canon.HigherCat.Gamma.Witnesses.GammaNerve
import Canon.HigherCat.Gamma.Witnesses.IsoNerveHoCat
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.AdditionalLemmas.GammaBraided
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable
import Canon.Lemmas.Links2.GammaCategory.UnderlyingSum

/-!
# Rigid symmetric monoidal categories as symmetric monoidal `(∞, 1)`-categories with duals

A functor `G` from Segal's category to categories that satisfies Segal's condition is a symmetric
monoidal category, and `HigherCat.gammaNerve G` is the symmetric monoidal `(∞, 1)`-category of
its classification diagrams. It has duals exactly when every object of `G⟨1⟩` has a right dual
(`AdditionalLemmas.hasDuals_gammaNerve_iff`). For the functor of the sum diagrams in a symmetric
monoidal category `C`, whose value at `⟨1⟩` is `C`, this says that every object of `C` has a right
dual (`AdditionalLemmas.hasDuals_gammaCategory_iff`).

In particular the categories of oriented bordisms have duals, the dual of a manifold being the
manifold with the opposite orientation (`AdditionalLemmas.hasDuals_bordisms`).
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace Published2

namespace AdditionalLemmas

/-- A monoidal functor that is an equivalence preserves and reflects right duals. -/
theorem nonempty_hasRightDual_obj_iff {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] (x : C) :
    Nonempty (HasRightDual (F.obj x)) ↔ Nonempty (HasRightDual x) :=
  ⟨fun ⟨_⟩ => ⟨hasRightDualOfEquivalence (F := F) F.asEquivalence.toAdjunction x⟩,
    fun ⟨d⟩ => ⟨@HasRightDual.mk _ _ _ _ _ (Functor.Monoidal.mapExactPairing F x d.rightDual)⟩⟩

/-- The values of a functor from Segal's category to categories, as the homotopy categories of
their classification diagrams. -/
noncomputable def toHoDiagram (G : SegalGamma ⥤ Cat.{u, u}) : G ⟶ hoDiagram (gammaNerve G) where
  app m := (isoNerveHo (G.obj m)).toCatHom
  naturality _ _ f := congrArg Functor.toCatHom (isoNerveHo_comp_map (G.map f).toFunctor).symm

/-- A symmetric monoidal category in Segal's form has duals, as a symmetric monoidal
`(∞, 1)`-category, exactly when each of its objects has a right dual. -/
theorem hasDuals_gammaNerve_iff {G : SegalGamma ⥤ Cat.{u, u}} (hG : SegalDiagram G) :
    letI := hG.monoidalCategory
    HasDuals (gammaNerve G) ↔ ∀ x : gammaLevel G 1, Nonempty (HasRightDual x) := by
  have hA := isSymmetricMonoidal_gammaNerve G hG
  have hP := CobordismLow.DualLink.segalDiagram_hoDiagram hA
  rw [CobordismLow.DualLink.hasDuals_iff_forall_isDualizable hA]
  simp only [CobordismLow.DualLink.isDualizable_iff_hasRightDual hA]
  let n := hG.monoidalCategory
  let := hG.symmetricCategory
  let m := hP.monoidalCategory
  let := hP.symmetricCategory
  obtain ⟨b, -⟩ := exists_braided (toHoDiagram G) hG hP
  have : (isoNerveHo (G.obj (1 : ℕ))).IsEquivalence :=
    { essSurj := ⟨fun y => (isoNerveHo_obj_surjective y).imp fun _ h => ⟨eqToIso h⟩⟩ }
  have key := fun x => @nonempty_hasRightDual_obj_iff _ _ _ _ n m
    (isoNerveHo (G.obj (1 : ℕ))) b.toMonoidal this x
  refine ⟨fun h x => (key x).1 (h _), fun h x => ?_⟩
  obtain ⟨y, hy⟩ := isoNerveHo_obj_surjective (C := gammaLevel G 1) (hoCat.mk x)
  exact hy ▸ (key y).2 (h y)

/-- A symmetric monoidal category, as a symmetric monoidal `(∞, 1)`-category, has duals exactly
when each of its objects has a right dual. -/
theorem hasDuals_gammaCategory_iff (C : Type u) [Category.{u} C] [MonoidalCategory C]
    [SymmetricCategory C] :
    HasDuals (gammaNerve (SumDiagram.gammaCategory C)) ↔ ∀ x : C, Nonempty (HasRightDual x) := by
  let m := (SumDiagram.segalDiagram_gammaCategory C).monoidalCategory
  let := (SumDiagram.segalDiagram_gammaCategory C).symmetricCategory
  obtain ⟨b⟩ := SumDiagram.nonempty_braided_underlying C
  have key := fun x => @nonempty_hasRightDual_obj_iff _ _ _ _ m _ (SumDiagram.underlying C)
    b.toMonoidal inferInstance x
  refine (hasDuals_gammaNerve_iff (SumDiagram.segalDiagram_gammaCategory C)).trans
    ⟨fun h x => ?_, fun h x => (key x).1 (h _)⟩
  obtain ⟨y, rfl⟩ := (SumDiagram.underlying C).bijective_obj.2 x
  exact (key y).2 (h y)

/-- The oriented bordisms between closed manifolds of dimension `m`, up to diffeomorphism, form a
symmetric monoidal `(∞, 1)`-category with duals: the dual of a manifold is the manifold with the
opposite orientation. -/
theorem hasDuals_bordisms (m : ℕ) :
    HasDuals (gammaNerve (SumDiagram.gammaCategory (BordismB.ClosedOrientedManifold m))) :=
  (hasDuals_gammaCategory_iff _).2 fun _ => ⟨inferInstance⟩

end AdditionalLemmas
