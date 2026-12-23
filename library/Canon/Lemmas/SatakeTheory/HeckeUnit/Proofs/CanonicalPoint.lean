import Canon.Lemmas.LanglandsTheory.CurveLine.PointArrows
import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.LineFibre

/-!
# The canonical crystal point of a corepresented functor

The point of a functor over an algebra gives a crystal point over its reduction.  A point of the de
Rham prestack over the resolution of the algebra with the same image over the reduction is the dg
point of this crystal point.

## Main results

* `SatakeTheory.HeckeUnit.eq_dgPoint_reductionPoint`
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial InfinityCat CartesianMonoidalCategory
open scoped Polynomial TensorProduct
open DerivedGeometry DerivedGeometry.Prestack ReducedPoints LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory.HeckeUnit

section

variable {k : Type u} [Field k] [CharZero k] {G : CommAlgCat.{u} k ⥤ Type u}

/-- The point of an algebra in its reduction, as a point of crystals. -/
abbrev reductionPoint {O : CommAlgCat.{u} k} (η₀ : G.obj O) :
    CrystalPoint (ClassicalPrestack.ofFunctor G) :=
  ⟨O, Functor.elementsMk G ((resolvedReduction k).obj O)
    (G.map ((CommAlgCat.toReduction k).app O ≫ (resolvedReductionIso k).inv.app O) η₀), rfl⟩

omit [CharZero k] in
/-- The ring of a point is that of its image. -/
theorem pointRing_eq_of_app_eq {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) (p : Y ⟶ B)
    {y : Y _⦋0⦌} {b : B _⦋0⦌} (h : p.app _ y = b) :
    nerveEquiv (π.app _ b) = pointRing π p y := by
  subst h
  rfl

omit [CharZero k] in
/-- `π₀` of the animated algebra of a semifree algebra. -/
theorem ringAt_eq {A : (animatedAlgebras k) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hA : (toAnimated k).app _ (algebraVertex R) = A) :
    ringAt A = (RanContractible.semifreePiZero k).obj R :=
  (pointRing_eq_of_app_eq (animatedAlgebras.piZero k) (toAnimated k) hA).trans
    ((pointMap_of_nerveMap _ _ (RanContractible.ofNerve_piZero k)).choose R)

omit [CharZero k] in
/-- Points of the de Rham prestack of a functor are a point over the reduction and an algebra. -/
theorem deRham_ext {x x' : ((functorDeRham k).obj G).points _⦋0⦌}
    (h : (functorDeRhamToReduced G).app _ x = (functorDeRhamToReduced G).app _ x')
    (h' : ((functorDeRham k).obj G).proj.app _ x = ((functorDeRham k).obj G).proj.app _ x') :
    x = x' :=
  ((Types.isPullback_iff _ _ _ _).1 ((isPullback_functorDeRhamToReduced G).map
    ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.1 x x' ⟨h, h'⟩

omit [CharZero k] in
/-- Elements over reduced algebras are determined as elements. -/
theorem elementsBaseMap_injective {p p' : ((reducedAlgebras k).ι ⋙ G).Elements}
    (h : (elementsBaseMap (reducedAlgebras k).ι G).obj p =
      (elementsBaseMap (reducedAlgebras k).ι G).obj p') : p = p' := by
  obtain ⟨⟨P, hP⟩, x⟩ := p
  obtain ⟨⟨P', hP'⟩, x'⟩ := p'
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
  obtain rfl : P = P' := h₁
  exact congrArg (Sigma.mk _) (eq_of_heq h₂)

omit [CharZero k] in
/-- The point over the reduction is the element. -/
theorem functorDeRhamToReduced_eq {x : ((functorDeRham k).obj G).points _⦋0⦌} {P : RedAlg k}
    {g : G.obj P.obj} (hx : ((DerivedGeometry.fibreProduct
      (ClassicalPrestack.ofFunctor G).pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫
        fst _ _).app (op ⦋0⦌) x = nerveEquiv.symm (Functor.elementsMk G P.obj g)) :
    (functorDeRhamToReduced G).app (op ⦋0⦌) x =
      nerveEquiv.symm (Functor.elementsMk ((reducedAlgebras k).ι ⋙ G) P g) := by
  refine nerveEquiv.injective (elementsBaseMap_injective ?_)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (functorDeRhamToReduced_element G) (op ⦋0⦌)) x
  exact congrArg nerveEquiv (h.trans hx)

/-- The point over the reduction of a crystal point. -/
theorem functorDeRhamToReduced_toDeRham (c : CrystalPoint (ClassicalPrestack.ofFunctor G))
    {P : RedAlg k} {x : G.obj P.obj} (hc : c.pt = Functor.elementsMk G P.obj x) :
    (functorDeRhamToReduced G).app (op ⦋0⦌)
        ((CrystalPoint.toDeRham (ClassicalPrestack.ofFunctor G)).app _ (nerveEquiv.symm c)) =
      nerveEquiv.symm (Functor.elementsMk ((reducedAlgebras k).ι ⋙ G) P x) :=
  functorDeRhamToReduced_eq ((ConcreteCategory.congr_hom (NatTrans.congr_app
    ((isPullback_fibreProduct (ClassicalPrestack.ofFunctor G).pointsProjection
      (animatedAlgebras.reducedPiZero k)).lift_fst _ _
        (CrystalPoint.nerveMap_toPoint_proj (ClassicalPrestack.ofFunctor G))) (op ⦋0⦌))
      (nerveEquiv.symm c)).trans ((nerveMap_app_symm _ _).trans (congrArg nerveEquiv.symm hc)))

/-- The canonical point over the reduction, read along an equality of algebras. -/
theorem elementsMk_reduction_eq {O b : CommAlgCat.{u} k} (η₀ : G.obj O)
    (hb : b = (resolvedSemifree k ⋙ RanContractible.semifreePiZero k).obj O) :
    Functor.elementsMk ((reducedAlgebras k).ι ⋙ G) (reduction.obj b)
        (G.map (((resolvedPiZeroIso k).symm.app O ≪≫ eqToIso hb.symm).hom ≫
          (CommAlgCat.toReduction k).app b) η₀) =
      Functor.elementsMk ((reducedAlgebras k).ι ⋙ G)
        (reduction.obj ((resolvedSemifree k ⋙ RanContractible.semifreePiZero k).obj O))
        (G.map ((CommAlgCat.toReduction k).app O ≫ (resolvedReductionIso k).inv.app O) η₀) := by
  subst hb
  refine congrArg (fun f => Functor.elementsMk ((reducedAlgebras k).ι ⋙ G) _ (G.map f η₀)) ?_
  have h := (CommAlgCat.toReduction k).naturality ((resolvedPiZeroIso k).inv.app O)
  have h' : (resolvedReductionIso k).inv.app O =
      (CommAlgCat.nilradicalReduction k).map ((resolvedPiZeroIso k).inv.app O) :=
    Category.id_comp _
  rw [h']
  exact (congrArg (· ≫ _) (Category.comp_id _)).trans h

/-- **A dg point over the resolution of an algebra with the canonical point is the crystal
point.** -/
theorem eq_dgPoint_reductionPoint {O : CommAlgCat.{u} k} (η₀ : G.obj O)
    {y : (dgPoints ((functorDeRham k).obj G) : SSet.{u + 1}) _⦋0⦌} {A : (animatedAlgebras k) _⦋0⦌}
    (hA : (toAnimated k).app _ (algebraVertex (resolvedObj k O)) = A)
    (hy : (dgPoints.algebra _).app _ y = algebraVertex (resolvedObj k O))
    (hp : (functorDeRhamToReduced G).app (op ⦋0⦌) ((dgPoints.point _).app _ y) =
      nerveEquiv.symm (Functor.elementsMk ((reducedAlgebras k).ι ⋙ G)
        (reduction.obj (ringAt A))
        (G.map (((resolvedPiZeroIso k).symm.app O ≪≫ eqToIso (ringAt_eq hA).symm).hom ≫
          (CommAlgCat.toReduction k).app _) η₀))) :
    y = CrystalPoint.dgPoint (reductionPoint η₀) := by
  have ha := hy.trans (CrystalPoint.algebra_dgPoint (reductionPoint η₀)).symm
  refine Subtype.ext (Prod.ext (deRham_ext ?_ ?_) ha)
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app ((isPullback_dgPoints _).lift_fst _ _
      (CrystalPoint.toDeRham_proj (ClassicalPrestack.ofFunctor G))) (op ⦋0⦌))
        (nerveEquiv.symm (reductionPoint η₀))
    exact hp.trans ((congrArg nerveEquiv.symm (elementsMk_reduction_eq η₀ (ringAt_eq hA))).trans
      ((functorDeRhamToReduced_toDeRham (reductionPoint η₀) rfl).symm.trans
        (congrArg ((functorDeRhamToReduced G).app (op ⦋0⦌)) h.symm)))
  · exact y.2.trans ((congrArg ((toAnimated k).app _) ha).trans
      (CrystalPoint.dgPoint (reductionPoint η₀)).2.symm)

end

end SatakeTheory.HeckeUnit
