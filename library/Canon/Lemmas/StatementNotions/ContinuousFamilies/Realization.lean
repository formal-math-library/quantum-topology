/-
The space of piecewise-linear homeomorphisms as a geometric realisation.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.FineMonoid
import Canon.Lemmas.StatementNotions.SimplicialMonoid.Realization

/-!
# The realisation of the piecewise-linear families of homeomorphisms

The piecewise-linear families of homeomorphisms of a manifold that fix its boundary are the
simplices of a simplicial monoid.  Every point of its geometric realisation stands for a
homeomorphism: the point of a family with given barycentric coordinates is the member of the family
at this parameter.  This map to the fine space of homeomorphisms is continuous and multiplicative.

## Main definitions

* `PLBlob.homeoOfPoint X`: the homeomorphism that a point of the realisation stands for.

## Main results

* `PLBlob.toFine_point`: the point of a family stands for a member of the family.
* `PLBlob.joined_homeoOfPoint`: a point is joined by a path to the vertex of its homeomorphism.
* `PLBlob.toSingularMonoid_comp_homeoOfPoint`: the evaluation of a piecewise-linear family.
-/

open CategoryTheory Function Opposite Simplicial SSet StatementNotions.SimplicialMonoid Topology

universe w

noncomputable section

namespace PLBlob

variable {k : ℕ} (X : Manifold (k + 1))

/-- The families as singular simplices of the fine space, a map of simplicial sets. -/
def familyInclusion :
    forgetMonoid (homeoMonoid X) ⟶ TopCat.toSSet.obj (.of (FineHomeoSpace X)) :=
  Functor.whiskerRight (toFineMonoid X) (forget MonCat)

/-- The continuous map from the realisation to the fine space that is given by the families. -/
def toFine : C(Realization (homeoMonoid X), FineHomeoSpace X) :=
  ((sSetTopAdj.homEquiv _ _).symm (familyInclusion X)).hom

variable {X}

/-- The point of a family with the barycentric coordinates `t` stands for the member of the family
at the parameter `t`. -/
theorem toFine_point {n : ℕ} (σ : (forgetMonoid (homeoMonoid X)) _⦋n⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    toFine X (Realization.point σ t) = FineHomeoSpace.family (homeoSimplices.family σ) t := by
  have h := toSSetObjEquiv_homEquiv ((sSetTopAdj.homEquiv _ _).symm (familyInclusion X)) σ t
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

variable (X)

/-- **The homeomorphism that a point of the realisation stands for.** -/
def homeoOfPoint : Realization (homeoMonoid X) →* FineHomeoSpace X where
  toFun := toFine X
  map_one' := by
    rw [← Realization.point_one (n := 0) default, toFine_point]
    rfl
  map_mul' p q := by
    obtain ⟨n, σ, τ, -, t, rfl, rfl, -⟩ := Realization.exists_point_eq p q q
    rw [Realization.point_mul_point, toFine_point, toFine_point, toFine_point]
    rfl

theorem continuous_homeoOfPoint : Continuous (homeoOfPoint X) := (toFine X).continuous

variable {X}

/-- Every point is joined by a path to the vertex that stands for the same homeomorphism. -/
theorem joined_homeoOfPoint (p : Realization (homeoMonoid X)) :
    Joined p (Realization.point (A := homeoMonoid X) (homeoOfPoint X p).vertex default) := by
  have h : homeoSimplices.eval (homeoOfPoint X p).vertex default = toFine X p := rfl
  generalize (homeoOfPoint X p).vertex = g at h ⊢
  obtain ⟨n, σ, -, -, t, rfl, -, -⟩ := Realization.exists_point_eq p p p
  rw [toFine_point] at h
  let w : Fin 2 → SingularSubdivision.Splx n := ![stdSimplex.vertex 0, t]
  let τ : (forgetMonoid (homeoMonoid X)) _⦋1⦌ := homeoSimplices.mk
    (fun s => homeoSimplices.eval σ (SingularSubdivision.affine w s))
    ((homeoSimplices.isPLFamily_eval σ).comp_param (isPL_affine w))
    (fun _ => homeoSimplices.bijective_eval σ _) fun _ => homeoSimplices.eval_incl σ _
  have hv (i : Fin 2) (s : stdSimplex ℝ (Fin 1)) : SingularSubdivision.affine w
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).toOrderHom s) = w i := by
    rw [Subsingleton.elim s (stdSimplex.vertex 0), stdSimplex.map_vertex]
    exact SingularSubdivision.affine_vertex w i
  have h₀ : (forgetMonoid (homeoMonoid X)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ =
      (forgetMonoid (homeoMonoid X)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op τ := by
    refine homeoSimplices.ext (funext fun s => congrArg (homeoSimplices.eval σ) ?_)
    refine .trans ?_ (hv 0 s).symm
    rw [Subsingleton.elim s (stdSimplex.vertex 0)]
    exact stdSimplex.map_vertex _ _
  have h₁ : g = (forgetMonoid (homeoMonoid X)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op τ := by
    refine homeoSimplices.ext (funext fun s => ?_)
    rw [Subsingleton.elim s default, h]
    exact congrArg (homeoSimplices.eval σ) (hv 1 default).symm
  rw [h₁, Realization.point_const]
  refine .trans (y := Realization.point σ (stdSimplex.vertex 0)) ?_ (.trans
    (y := Realization.point τ (stdSimplex.vertex 0)) ?_ ?_)
  · exact (PathConnectedSpace.joined _ _).map (Realization.point σ).continuous
  · rw [← Realization.point_const _ _ default, ← Realization.point_const _ _ default, h₀]
  · exact (PathConnectedSpace.joined _ _).map (Realization.point τ).continuous

/-- The vertex that stands for the same homeomorphism as a given point lies in its component. -/
theorem π₀_mk_homeoOfPoint (p : (singularSimplices (Realization (homeoMonoid X))) _⦋0⦌) :
    π₀.mk (X := simplices.{0, w}.obj (singularSimplices (Realization (homeoMonoid X)))) ⟨p⟩ =
      π₀.mk (X := simplices.{0, w}.obj (singularSimplices (Realization (homeoMonoid X))))
        ⟨(toSingularMonoid (homeoMonoid X)).app (op ⦋0⦌)
          (homeoOfPoint X
            (TopCat.toSSetObj₀Equiv (X := .of (Realization (homeoMonoid X))) p)).vertex⟩ := by
  obtain ⟨γ⟩ := joined_homeoOfPoint
    (TopCat.toSSetObj₀Equiv (X := .of (Realization (homeoMonoid X))) p)
  let e := TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm γ)
  refine π₀.sound (Edge.mk ⟨e.edge⟩ (ULift.ext _ _ ?_) (ULift.ext _ _ ?_))
  · exact e.src_eq.trans (Equiv.symm_apply_apply _ p)
  · exact e.tgt_eq.trans ((Equiv.symm_apply_eq _).2
      (toSSetObjEquiv_unit (homeoMonoid X) (n := 0) _ default).symm)

variable (X)

/-- A piecewise-linear family, as a singular simplex of the realisation, gives itself. -/
theorem toSingularMonoid_comp_homeoOfPoint : toSingularMonoid (homeoMonoid X) ≫
    singularSimplicesMap (homeoOfPoint X) (continuous_homeoOfPoint X) = toFineMonoid X := by
  have h := (sSetTopAdj.homEquiv _ _).apply_symm_apply (familyInclusion X)
  rw [Adjunction.homEquiv_unit] at h
  ext j σ
  exact congr($(NatTrans.congr_app h j) σ)

end PLBlob

end
