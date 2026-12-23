import Canon.Lemmas.LanglandsStatement.Whittaker.PairInverse
import Canon.Lemmas.MainEquivalence.Exponential.CrystalClasses
import Canon.Lemmas.MainEquivalence.Exponential.FirstOrder
import Canon.Lemmas.MainEquivalence.Exponential.Frames

/-!
# Comparison of a sheaf on the line with the crystal of a module

Points of an affine scheme with compatible classes are points of the de Rham prestack of the line.
If the modules of a sheaf at these points are homotopy equivalent to those of the crystal of a
module, then at each point there is a map of pairs that is invertible on classes.

## Main definitions and results

* `LanglandsStatement.elementsLift`: compatible classes, as a functor.
* `LanglandsStatement.crystalPairs`: the crystal of a module, as a functor to pairs.
* `LanglandsStatement.exists_pair_comparison`: the map at a point.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat DerivedGeometry DerivedGeometry.SmoothCrystals CommDGAlgCat

namespace LanglandsStatement

section Lift

variable {A C : Type*} [Category* A] [Category* C] (F : C ⥤ A) {P : A ⥤ Type*}

/-- A compatible family of elements, as a functor to the category of elements. -/
@[simps]
def elementsLift (x : ∀ c, P.obj (F.obj c))
    (hx : ∀ {c d : C} (g : c ⟶ d), P.map (F.map g) (x c) = x d) : C ⥤ P.Elements where
  obj c := ⟨F.obj c, x c⟩
  map g := ⟨F.map g, hx g⟩
  map_id c := Subtype.ext (F.map_id c)
  map_comp f g := Subtype.ext (F.map_comp f g)

variable {F}

/-- Every functor to the category of elements over `F` is one of these. -/
theorem exists_elementsLift_eq (Φ : C ⥤ P.Elements) (h : Φ ⋙ CategoryOfElements.π P = F) :
    ∃ x hx, elementsLift F x hx = Φ := by
  subst h
  exact ⟨fun c => (Φ.obj c).2, fun g => (Φ.map g).2, rfl⟩

end Lift

section Comparison

variable {k R : Type u} [CommRing k] [Algebra ℚ k] [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]
  {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  {Q : PointModels k R} {N : ModuleCat.{u} (differentialOperators k R)}

variable (Q N) in
/-- The pairs of the crystal of a module, as a functor. -/
abbrev crystalPairs : ClassicalPoint k R ⥤ SemifreePair k :=
  CategoryTheory.Prod.sectL (ClassicalPoint k R) (PointModels.resolvedSingle N) ⋙ Q.crystal ⋙
    DGModulePair.resolution k

variable {P : ObjectProperty (ClassicalPoint k R)}
  {x : ∀ c, (semifreeClasses k).obj ((P.ι ⋙ Q.alg ⋙ algebraConstantForms k).obj c)}
  {hx : ∀ {c d} (g : c ⟶ d),
    (semifreeClasses k).map ((P.ι ⋙ Q.alg ⋙ algebraConstantForms k).map g) (x c) = x d}
  {H : nerve P.FullSubcategory ⊗ Δ[1] ⟶ moduleFamily k}
  (hH₀ : ι₀ ≫ H = nerveMap (elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx) ≫
    classesFamily e)
  (hH₁ : ι₁ ≫ H = nerveMap (P.ι ⋙ crystalPairs Q N) ≫ SemifreePair.toFamily k)
  (hN : H ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1))
  (hA : H ≫ moduleFamilyToAlgebra k = fst _ _ ≫
    nerveMap (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) ≫
      CoherentNerve.ofNerve (semifreeAlgebras k).Obj)
  (hI : IsInvertibleTransformation H)

include hH₀ hH₁ hN hA hI in
/-- The comparison at a point: a map of pairs over the algebra, with an inverse on classes. -/
theorem exists_pair_comparison (z : P.FullSubcategory) :
    ∃ (t : classesPair e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj z) ⟶
        Q.crystalPair N z.obj)
      (s : Q.crystalPair N z.obj ⟶
        classesPair e ((elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx).obj z)),
      SemifreePair.edge t = SSet.yonedaEquiv (lift (const (nerveEquiv.symm z)) (𝟙 Δ[1]) ≫ H) ∧
        (∀ a, zeroHomologyMap (SemifreePair.algMap t) a = a) ∧
        (∀ c, SemifreePair.pushClass s (SemifreePair.pushClass t c) = c) ∧
        ∀ c, SemifreePair.pushClass t (SemifreePair.pushClass s c) = c := by
  let E := elementsLift (P.ι ⋙ Q.alg ⋙ algebraConstantForms k) x hx
  let v : (nerve P.FullSubcategory) _⦋0⦌ := nerveEquiv.symm z
  let L : (Δ[1] : SSet.{u + 1}) ⟶ moduleFamily k := lift (const v) (𝟙 Δ[1]) ≫ H
  have hL : L ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    rw [Category.assoc, hN, SSet.comp_const]
  let ε : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  have hc : SSet.yonedaEquiv L = L.app _ ε :=
    (congrArg SSet.yonedaEquiv (Category.id_comp L).symm).trans (SSet.yonedaEquiv_comp _ _)
  obtain ⟨t, ht⟩ := SemifreePair.exists_edgeMap L hL ε
    (X := classesPair e (E.obj z)) (Y := Q.crystalPair N z.obj)
    (by
      refine Eq.trans (congrArg tupleOf ?_) (tupleOf_classesFamily e _)
      refine (SSet.δ_naturality_apply L 1 ε).trans ((congrArg _ hc.symm).trans
        ((δ_one_component H v).trans ((ConcreteCategory.congr_hom
          (NatTrans.congr_app hH₀ (op ⦋0⦌)) v).trans ?_)))
      exact congrArg ((classesFamily e).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    (by
      refine Eq.trans (congrArg tupleOf ((SSet.δ_naturality_apply L 0 ε).trans
        ((congrArg _ hc.symm).trans ((δ_zero_component H v).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app hH₁ (op ⦋0⦌)) v))))) ?_
      rfl)
  have ht' : SemifreePair.edge t = SSet.yonedaEquiv L := ht.trans hc.symm
  have := quasicategory_moduleFamily (k := k)
  obtain ⟨s, hs, hst, hts⟩ := SemifreePair.exists_inverse t
    (ht' ▸ (isInvertibleEdge_iff_edge _).1 (hI v))
  refine ⟨t, s, ht', fun a => ?_, hst, hts⟩
  let X : (semifreeAlgebras k).Obj := (E.obj z).1
  have hid : underlyingAlgMap (𝟙 X) = 𝟙 X.1 :=
    (congrArg underlyingAlgMap homOfMap_id.symm).trans (underlyingAlgMap_homOfMap _)
  have halg : SemifreePair.algMap t = underlyingAlgMap (𝟙 X) := by
    refine SemifreePair.algMap_eq_of_edge t ?_
    refine Eq.trans ?_ (algebraEdge_underlyingAlgMap (𝟙 X)).symm
    refine (congrArg _ ht').trans ((SSet.yonedaEquiv_comp L _).symm.trans ?_)
    have hLA : L ≫ moduleFamilyToAlgebra k =
        SSet.const ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
          (nerveEquiv.symm X)) := by
      refine (Category.assoc _ _ _).trans ((congrArg (lift (const v) (𝟙 Δ[1]) ≫ ·) hA).trans
        ((lift_fst_assoc _ _ _).trans ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))))
      exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl)
    refine (congrArg SSet.yonedaEquiv hLA).trans ((SSet.yonedaEquiv_const_one _).trans ?_)
    refine (SSet.σ_naturality_apply _ 0 _).symm.trans ?_
    exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
      (Edge.ext_iff.1 (nerve.edgeMk_id X)).symm
  refine (congrArg (fun φ => zeroHomologyMap φ a) (halg.trans hid)).trans ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

end Comparison

end LanglandsStatement

end
