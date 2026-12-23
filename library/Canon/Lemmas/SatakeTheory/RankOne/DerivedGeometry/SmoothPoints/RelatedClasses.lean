import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Homotopy
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Localisation.ZeroHomology
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Compatibility
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointInvariance
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.HomFlatBaseChange
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothPoints.CommonRefinement

/-!
# Related classes along all maps between smooth points

Let `Y` have quasi-smooth smooth points of finite type. An edge between two of them, smooth or
not, factors up to homotopy through a refinement smooth over both, as a smooth map followed by a
section of a smooth map. So every class of degree two of its source has a related class of its
target.

## Main results

* `DerivedGeometry.exists_path_of_compStruct`: triangles of algebras give paths of maps.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat MonoidalCategory CartesianMonoidalCategory
open InfinityCat (IsInvertibleEdge IsEquivalence)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **Triangles of algebras give paths of maps.** -/
theorem exists_path_of_compStruct [Algebra ℚ k] {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {f : R.1 ⟶ S.1} {g : S.1 ⟶ T.1} {h : R.1 ⟶ T.1}
    (c : Edge.CompStruct (algebraEdge f) (algebraEdge g) (algebraEdge h)) :
    ∃ H : R.1 ⟶ PathForms.obj T.1,
      H ≫ PathForms.eval T.1 0 = f ≫ g ∧ H ≫ PathForms.eval T.1 1 = h := by
  have := quasicategory_dgAlgebra k
  obtain ⟨c₀⟩ := (nerve.nonempty_compStruct_iff (algebraMapHom f) (algebraMapHom g)
    (algebraMapHom (f ≫ g))).2 (homOfMap_comp f g).symm
  have c₀' : Edge.CompStruct (algebraEdge f) (algebraEdge g) (algebraEdge (f ≫ g)) :=
    c₀.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
  have heq := ((InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨c⟩).symm.trans
    ((InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨c₀'⟩)
  obtain ⟨t⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (algebraEdge h)
    (Edge.id (algebraVertex T)) (algebraEdge (f ≫ g))).2
    (((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans
      heq)
  have hid : (DGAlgebra k).σ 0 (algebraVertex T) =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 (show (semifreeAlgebras k).Obj from T))) :=
    (SSet.σ_naturality_apply _ (0 : Fin 1) _).symm.trans
      (congrArg _ (nerve.σ_zero_nerveEquiv_symm _))
  obtain ⟨r, hr₁, hr₀⟩ := (CoherentNerve.exists_two_simplex_iff
    (X := show (semifreeAlgebras k).Obj from R) (Y := T)
    (homOfMap (f ≫ g)) (homOfMap h)).1 ⟨t.simplex, t.d₀.trans hid, t.d₁, t.d₂⟩
  refine ⟨mapsUnderFormsEquiv R.1 T.1 (op ⦋1⦌) r, ?_, ?_⟩
  · refine PathForms.comp_eval_eq_of_comp_map 1 ?_
    refine (mapsUnderFormsEquiv_map _ r).symm.trans ?_
    exact (congrArg _ hr₁).trans (mapsUnderFormsEquiv_homOfMap (f ≫ g))
  · refine PathForms.comp_eval_eq_of_comp_map 0 ?_
    refine (mapsUnderFormsEquiv_map _ r).symm.trans ?_
    exact (congrArg _ hr₀).trans (mapsUnderFormsEquiv_homOfMap h)

/-- The identity map gives the identity edge. -/
theorem algebraEdge_id_edge_eq (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) [Algebra ℚ k] :
    (algebraEdge (𝟙 R.1)).edge = (Edge.id (algebraVertex R)).edge := by
  have h : algebraMapHom (R := R) (S := R) (𝟙 R.1) =
      𝟙 (show (semifreeAlgebras k).Obj from R) := homOfMap_id
  rw [algebraEdge, h]
  let R' : (semifreeAlgebras k).Obj := R
  exact congrArg SSet.Edge.edge ((congrArg
    (fun e : SSet.Edge (nerveEquiv.symm R') (nerveEquiv.symm R') =>
      e.map (CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
    (nerve.edgeMk_id R')).trans (SSet.Edge.map_id _ _))

end SatakeTheory.RankOne.DerivedGeometry

end
