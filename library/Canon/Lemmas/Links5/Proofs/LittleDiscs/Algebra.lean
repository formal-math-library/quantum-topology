/-
Algebras over little discs in two presentations, moved by isometries.
-/
import Canon.Lemmas.Links5.Proofs.LittleDiscs.Nerve
import Canon.Lemmas.Links5.Proofs.SegalDiagram
import Canon.Lemmas.Published5.LittleDiscs.InertEdges
import Canon.Published5.DiscAlgebra

/-!
# Algebras over little discs in two presentations, moved by isometries

An algebra over little discs in a symmetric monoidal quasicategory `S` is a section of the diagram
of `S`, in the sense of `Canon.DiscAlgebra`.  Sections are maps to the relative nerve of the
diagram, so it is an algebra in the sense of `Published5.DiscAlgebra` in the symmetric monoidal
infinity-category of `S`.  An isometry moves the algebra in the same way in both senses.

## Main definitions and results

* `Links5.LittleDiscs.algebraEquiv n S`: algebras are the same in both presentations.
* `Links5.LittleDiscs.algebraEquiv_moved`: so are algebras moved by an isometry.
-/

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial Operad SimplicialCategory InfinityCat

noncomputable section

namespace Links5.LittleDiscs

open Canon (SegalGamma)
open Published5 (LittleDiscs LittleDiscsOperad)
open SegalDiagram (toPointed base infinityCategory sectionEquiv)

variable {n : ℕ}

/-- The isomorphism of the nerves lies over the nerve of pointed finite sets. -/
theorem nerveIso_hom_comp_proj (n : ℕ) :
    (nerveIso n).hom ≫ LittleDiscsOperad.proj n =
      Canon.LittleDiscs.toGamma n ≫ CategoryTheory.nerveMap FinPtd.ofSegal.{0} := by
  ext d S
  change CoherentNerve.toNerveApp _ d.unop.len (EnrichedFunctor.comp SSet.{0} S (functor n)) = _
  unfold CoherentNerve.toNerveApp
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq (funext fun k => ?_)
  change Published5.LittleDiscs.Slot.index (((CoherentNerve.underlying
    (EnrichedFunctor.comp SSet.{0} S (functor n))).map
      (CoherentNerve.edgePath _ _ _)).1 k) = _
  rw [CoherentNerve.underlying_map, Published5.LittleDiscs.homEquiv'_symm_eq]
  exact index_slotAt _ _ k

/-- The isomorphism of the nerves in the universe `u`. -/
def liftNerveIso (n : ℕ) : SSet.uliftFunctor.{u, 0}.obj (Canon.LittleDiscs.nerve n) ≅
    LittleDiscsOperad.lift.{u} n :=
  SSet.uliftFunctor.{u, 0}.mapIso (nerveIso n)

/-- The isomorphism of the nerves in the universe `u` lies over the nerve of pointed finite
sets. -/
theorem liftNerveIso_hom_comp_liftProj (n : ℕ) :
    (liftNerveIso.{u} n).hom ≫ LittleDiscsOperad.liftProj n =
      toPointed (Canon.LittleDiscs.toGamma n) ≫ base.hom := by
  ext d x
  exact congrArg (fun y => (y ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} _))
    (congrArg (fun F => F.app d x.down) (nerveIso_hom_comp_proj n))

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}}

/-- The map of infinity-operads of an algebra. -/
def algebraMap (A : Canon.DiscAlgebra n S) :
    LittleDiscsOperad.lift.{u} n ⟶ (infinityCategory S).total :=
  (liftNerveIso n).inv ≫ (sectionEquiv S _ A.toSection).1

/-- The map of an algebra lies over the nerve of pointed finite sets. -/
theorem algebraMap_comp_proj (A : Canon.DiscAlgebra n S) :
    algebraMap A ≫ (infinityCategory S).proj = LittleDiscsOperad.liftProj n := by
  rw [algebraMap, Category.assoc, Iso.inv_comp_eq, liftNerveIso_hom_comp_liftProj]
  exact (sectionEquiv S _ A.toSection).2

/-- The map of an algebra sends inert edges to inert edges. -/
theorem isOperadMap_algebraMap (A : Canon.DiscAlgebra n S) :
    IsOperadMap (LittleDiscsOperad.liftProj n) (infinityCategory S).proj (algebraMap A) := by
  refine ⟨algebraMap_comp_proj A, fun e he => ⟨?_, ?_⟩⟩
  · exact (congrArg (fun F => NFin.IsInertEdge (F.app _ e)) (algebraMap_comp_proj A)).mpr he.1
  · refine (SegalDiagram.isCoCartesianEdge_sectionEquiv_iff A.toSection
      ((liftNerveIso n).inv.app _ e).down).2 (A.inert _ ?_)
    have h := (Iso.inv_comp_eq (liftNerveIso.{u} n)).2 (liftNerveIso_hom_comp_liftProj n).symm
    exact (congrArg (fun F => NFin.IsInertEdge (F.app _ e)) h).mpr he.1

/-- The algebra of a map of infinity-operads to the infinity-category of `S`. -/
def ofAlgebraMap (F : LittleDiscsOperad.lift.{u} n ⟶ (infinityCategory S).total)
    (hF : IsOperadMap (LittleDiscsOperad.liftProj n) (infinityCategory S).proj F) :
    Canon.DiscAlgebra n S where
  toSection := (sectionEquiv S _).symm ⟨(liftNerveIso n).hom ≫ F,
    (Category.assoc _ _ _).trans ((congrArg ((liftNerveIso n).hom ≫ ·) hF.1).trans
      (liftNerveIso_hom_comp_liftProj n))⟩
  inert e he := by
    refine (SegalDiagram.isCoCartesianEdge_sectionEquiv_iff _ e).1 ?_
    rw [Equiv.apply_symm_apply]
    refine (hF.2 ((liftNerveIso n).hom.app _ ⟨e⟩) ((isInertEdgeOver_liftProj_iff _).2 ?_)).2
    exact (congrArg (fun F : SSet.uliftFunctor.{u, 0}.obj _ ⟶ NFin.{u} => NFin.IsInertEdge (F.app (op ⦋1⦌) (ULift.up e)))
      (liftNerveIso_hom_comp_liftProj n)).mpr he

/-- An algebra over little discs is determined by its section. -/
theorem discAlgebra_ext {A B : Canon.DiscAlgebra n S} (h : A.toSection = B.toSection) : A = B := by
  obtain ⟨s, _⟩ := A
  obtain ⟨t, _⟩ := B
  obtain rfl : s = t := h
  rfl

/-- A map that is the map of an algebra gives this algebra back. -/
theorem ofAlgebraMap_eq {F : LittleDiscsOperad.lift.{u} n ⟶ (infinityCategory S).total}
    (hF : IsOperadMap (LittleDiscsOperad.liftProj n) (infinityCategory S).proj F)
    {A : Canon.DiscAlgebra n S} (h : F = algebraMap A) : ofAlgebraMap F hF = A := by
  subst h
  exact discAlgebra_ext ((sectionEquiv S _).symm_apply_eq.2
    (Subtype.ext (Iso.hom_inv_id_assoc _ _)))

/-- The map of the algebra of a map. -/
theorem algebraMap_ofAlgebraMap {F : LittleDiscsOperad.lift.{u} n ⟶ (infinityCategory S).total}
    (hF : IsOperadMap (LittleDiscsOperad.liftProj n) (infinityCategory S).proj F) :
    algebraMap (ofAlgebraMap F hF) = F := by
  rw [algebraMap, ofAlgebraMap, Equiv.apply_symm_apply]
  exact Iso.inv_hom_id_assoc _ _

section Operad

variable {P : SSet.{u}} {q : P ⟶ NFin.{u}}

/-- The map of infinity-operads of the algebra of a map. -/
theorem toMap_ofMap {F : LittleDiscsOperad.lift.{u} n ⟶ P}
    (hF : IsOperadMap (LittleDiscsOperad.liftProj n) q F) :
    (Published5.DiscAlgebra.ofMap F hF).toMap = F :=
  (homVertexEquiv _ _).symm_apply_apply F

/-- An algebra is determined by its map of infinity-operads. -/
theorem algebra_ext {A B : Published5.DiscAlgebra n q} (h : A.toMap = B.toMap) : A = B :=
  Subtype.ext ((homVertexEquiv _ _).symm.injective h)

end Operad

/-- **Algebras over little discs are the same in both presentations.** -/
def algebraEquiv (n : ℕ) (S : Canon.SymmetricMonoidalQuasicategory.{u}) :
    Canon.DiscAlgebra n S ≃ Published5.DiscAlgebra n (infinityCategory S).proj where
  toFun A := .ofMap (algebraMap A) (isOperadMap_algebraMap A)
  invFun B := ofAlgebraMap B.toMap B.isOperadMap_toMap
  left_inv _ := ofAlgebraMap_eq _ (toMap_ofMap _)
  right_inv _ := algebra_ext ((toMap_ofMap _).trans (algebraMap_ofAlgebraMap _))

/-- The map of infinity-operads of an algebra in the other presentation. -/
theorem toMap_algebraEquiv (A : Canon.DiscAlgebra n S) :
    (algebraEquiv n S A).toMap = algebraMap A :=
  toMap_ofMap (isOperadMap_algebraMap A)

variable (g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

/-- The map of an algebra moved by an isometry is the action of the isometry on little discs
followed by the map of the algebra. -/
theorem algebraMap_moved (A : Canon.DiscAlgebra n S) :
    algebraMap (A.moved g) = (Published5.LittleDiscs.liftIso g).hom ≫ algebraMap A := by
  have hg : (Published5.LittleDiscs.liftIso.{u} g).hom ≫ (liftNerveIso n).inv =
      (liftNerveIso n).inv ≫ SSet.uliftFunctor.{u, 0}.map (Canon.LittleDiscs.moveMap g) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg SSet.uliftFunctor.{u, 0}.map (moveMap_comp_nerveIso_hom g).symm).trans
        (CategoryTheory.Functor.map_comp _ _ _))
  have key : ∀ (p : Canon.LittleDiscs.nerve n ⟶ CategoryTheory.nerve SegalGamma)
      (h : Canon.LittleDiscs.moveMap g ≫ Canon.LittleDiscs.toGamma n = p),
      (sectionEquiv S p (h ▸ A.toSection.pullback (Canon.LittleDiscs.moveMap g))).1 =
        SSet.uliftFunctor.{u, 0}.map (Canon.LittleDiscs.moveMap g) ≫
          (sectionEquiv S _ A.toSection).1 := by
    rintro _ rfl
    exact congrArg Subtype.val (SegalDiagram.sectionEquiv_pullback A.toSection _)
  rw [algebraMap, algebraMap, ← Category.assoc, hg, Category.assoc]
  exact congrArg _ (key _ (Canon.LittleDiscs.moveMap_toGamma g))

/-- **An algebra over little discs moved by an isometry is the same in both presentations.** -/
theorem algebraEquiv_moved (A : Canon.DiscAlgebra n S) :
    algebraEquiv n S (A.moved g) = (algebraEquiv n S A).moved g := by
  refine algebra_ext ?_
  rw [toMap_algebraEquiv, algebraMap_moved, ← toMap_algebraEquiv]
  exact (toMap_ofMap _).symm

end Links5.LittleDiscs
