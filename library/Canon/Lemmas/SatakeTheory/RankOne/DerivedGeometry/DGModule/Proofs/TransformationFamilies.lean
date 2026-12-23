import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.InfinityCat.NerveVerticalIsoHomotopy
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DGModule.Proofs.StrictModelsTransformation

/-!
# Natural transformations of semifree tuples give equivalent families of modules

A natural transformation of functors to semifree tuples that fixes algebras and positions gives a
homotopy of their families of modules over the algebras and the positions.  If the edges of its
components are invertible, the families are naturally equivalent over this base.

## Main results

* `DerivedGeometry.SemifreeTuples.areNaturallyEquivalentOver_toFamily`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SemifreeTuples

open _root_.DerivedGeometry _root_.DerivedGeometry.SemifreeTuples

variable {k : Type u} [CommRing k]

/-- The positions of semifree tuples in the family of modules. -/
theorem toFamily_moduleFamilyToNFin_app (d : SimplexCategoryᵒᵖ)
    (x : (nerve (SemifreeTuples k)).obj d) :
    (toFamily k ≫ moduleFamilyToNFin k).app d x =
      x ⋙ tupleConstantForms k ⋙ moduleTuplesToFinPtd k :=
  CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
    d.unop.len (x ⋙ tupleConstantForms k)

variable [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C] {F F' : C ⥤ SemifreeTuples k}

/-- **A transformation with invertible components gives equivalent families.** -/
theorem areNaturallyEquivalentOver_toFamily (τ : F ⟶ F')
    (hA : ∀ c, ∃ e : (SemifreeTuples.toAlgebra k).obj (F.obj c) =
      (SemifreeTuples.toAlgebra k).obj (F'.obj c),
        (SemifreeTuples.toAlgebra k).map (τ.app c) = eqToHom e)
    (hI : ∀ c, ∃ e : SemifreeTuple.index (F.obj c) = SemifreeTuple.index (F'.obj c),
      (τ.app c).hom.indexHom = eqToHom e)
    (hτ : ∀ c, (moduleFamily k).IsInvertibleEdge (edge (τ.app c))) :
    AreNaturallyEquivalentOver (moduleFamilyProj k) (nerveMap F ≫ toFamily k)
      (nerveMap F' ≫ toFamily k) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  refine areNaturallyEquivalentOver_of_transformation (InfinityCat.nerveHomotopy τ ≫ toFamily k) ?_
    ?_ ?_
    fun c => ?_
  · rw [ι₀_nerveHomotopy_assoc]
  · rw [ι₁_nerveHomotopy_assoc]
  · let t (d : SimplexCategoryᵒᵖ) (σ : (nerve C ⊗ Δ[1]).obj d) :=
      (SimplexCategory.toCat.map (stdSimplex.objEquiv σ.2)).toFunctor.prod' σ.1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [moduleFamilyProj, Category.assoc, lift_fst]
      rw [show toFamily k ≫ moduleFamilyToAlgebra k = _ from tupleConstantForms_toAlgebra]
      ext d σ
      refine congrArg (fun G => (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app d (t d σ ⋙ G))
        (CoherentNerve.uncurry_mk₁_comp_eq τ
          (SemifreeTuples.toAlgebra k ⋙ algebraConstantForms k) fun c => ?_)
      obtain ⟨e, he⟩ := hA c
      exact ⟨congrArg (algebraConstantForms k).obj e,
        (congrArg (algebraConstantForms k).map he).trans (eqToHom_map _ e)⟩
    · simp only [moduleFamilyProj, Category.assoc, lift_snd]
      ext d σ
      refine (toFamily_moduleFamilyToNFin_app d _).trans (Eq.trans ?_
        (toFamily_moduleFamilyToNFin_app d _).symm)
      refine congrArg (t d σ ⋙ ·) (CoherentNerve.uncurry_mk₁_comp_eq τ
        (tupleConstantForms k ⋙ moduleTuplesToFinPtd k) fun c => ?_)
      obtain ⟨e, he⟩ := hI c
      refine ⟨congrArg (fun m : FinPtd.{u} => FinPtd.of.{u + 1} m.card) e, ?_⟩
      have key : ∀ {X Y : FinPtd.{u}} (v : X ⟶ Y) (h : X = Y), v = eqToHom h →
          (show FinPtd.of.{u + 1} X.card ⟶ FinPtd.of.{u + 1} Y.card from v) =
            eqToHom (congrArg (fun m : FinPtd.{u} => FinPtd.of.{u + 1} m.card) h) := by
        intro X Y v h hv
        subst h hv
        rfl
      exact key _ e ((tupleExtension_indexHom (τ.app c).hom (op ⦋0⦌)).trans he)
  · obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
    refine (isInvertibleEdge_iff_edge _).2
      (cast (congrArg (moduleFamily k).IsInvertibleEdge ?_) (hτ c))
    refine Eq.symm ((SSet.yonedaEquiv_comp _ _).trans ?_)
    exact congrArg ((toFamily k).app (op ⦋1⦌)) (component_nerveHomotopy τ c)

end SatakeTheory.RankOne.DerivedGeometry.SemifreeTuples

end
