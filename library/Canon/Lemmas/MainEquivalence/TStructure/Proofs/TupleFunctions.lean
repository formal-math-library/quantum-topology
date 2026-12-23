import Canon.Lemmas.MainEquivalence.TStructure.Proofs.ZeroPoints
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.CurveUnits

/-!
# Functions on a prestack with tuples of points of a curve

The functions on the tuples of points of a curve are constant.  So a function on the product of such
tuples with a prestack is zero as soon as it is zero at one tuple over each rational point.

## Main results

* `SatakeTheory.MainEquivalence.hasConstantFunctions_pointsStack`: functions on tuples.
* `SatakeTheory.MainEquivalence.eq_zero_of_map_tuples`: functions on the product.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack LanglandsStatement
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.MainEquivalence

section Rational

variable {k : Type u} [Field k] {Z : ClassicalPrestack k}

/-- A rational point at all points of a functor. -/
theorem exists_constant {P : Z.obj} (hP : Function.Bijective (algebraMap k (Z.p.obj P)))
    (F : CommAlgCat.{u} k ⥤ Type u) :
    ∃ K : (ofFunctor F).toBasedCategory ⥤ᵇ Z.toBasedCategory, ∀ x, Nonempty (P ⟶ K.obj x) := by
  have : IsIso (CommRingCat.ofHom (algebraMap k (Z.p.obj P))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hP
  have h : IsIso (pointSpec P).hom :=
    inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (Z.p.obj P)))))
  let t (T : Over (Spec (CommRingCat.of k))) : T ⟶ pointSpec P :=
    Over.homMk (T.hom ≫ inv (pointSpec P).hom) ((Category.assoc _ _ _).trans
      ((congrArg (T.hom ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)))
  have ht {T : Over (Spec (CommRingCat.of k))} (f g : T ⟶ pointSpec P) : f = g :=
    Over.OverMorphism.ext ((cancel_mono (pointSpec P).hom).1 ((Over.w f).trans (Over.w g).symm))
  let α : F ⟶ (Scheme.schemePoints (.of k)).obj (pointSpec P) :=
    { app R := ↾fun _ => t _
      naturality R S f := by
        ext x
        exact ht _ _ }
  exact ⟨(ofFunctorMap α).comp (Z.pointFunctor (𝟙 (pointSpec P))), fun x =>
    ⟨((Z.sliceSection (𝟙 (pointSpec P))).obj ((ofFunctorMap α).obj x)).2.down⟩⟩

/-- A pair over a rational algebra from its parts. -/
theorem nonempty_hom_of_fst {A B : ClassicalPrestack k} {P Q : (A.prod B).obj}
    (hP : Function.Bijective (algebraMap k ((A.prod B).p.obj P))) (φ : P.fst ⟶ Q.fst)
    (ψ : P.snd ⟶ Q.snd) : Nonempty (P ⟶ Q) := by
  have h {C : CommAlgCat.{u} k} (f g : A.p.obj P.fst ⟶ C) : f = g :=
    CommAlgCat.hom_ext (AlgHom.ext fun x => by
      obtain ⟨c, rfl⟩ := hP.2 x
      exact (AlgHom.commutes _ c).trans (AlgHom.commutes _ c).symm)
  exact ⟨⟨φ, ψ, h _ _⟩⟩

/-- Maps of rational points are invertible. -/
theorem isIso_of_bijective_algebraMap {a b : Z.obj}
    (ha : Function.Bijective (algebraMap k (Z.p.obj a)))
    (hb : Function.Bijective (algebraMap k (Z.p.obj b))) (m : a ⟶ b) : IsIso m := by
  have h : (Z.p.map m).hom ∘ algebraMap k (Z.p.obj a) = algebraMap k (Z.p.obj b) :=
    funext (AlgHom.commutes (Z.p.map m).hom)
  have : IsIso (Z.p.map m) := (ConcreteCategory.isIso_iff_bijective _).2
    ((Function.Bijective.of_comp_iff _ ha).1 (h ▸ hb))
  have := Z.isStronglyCocartesian m
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso Z.p (Z.p.map m) m

end Rational

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] (ι : Type u) [Finite ι]

/-- Functions on the tuples of points of a curve are constant. -/
theorem hasConstantFunctions_pointsStack : HasConstantFunctions (pointsStack X ι).deRham := by
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  obtain ⟨x⟩ := LanglandsTheory.nonempty_rationalPoint X
  obtain ⟨z⟩ := nonempty_point_functorDeRham ((algSpec (CommRingCat.of k)).rightOp ⋙
    ClassicalLanglands.markedPoints X ι) fun _ => x
  have := isIso_stackTuples X ι
  have := DerivedGeometry.Prestack.isEquivalence_sheafPullback_of_isIso (stackTuples X ι)
  exact (HasConstantFunctions.of_isDeterminedAt (Tori.isDeterminedAt_tuplesDeRham
    (z ≫ stackTuples X ι))).of_fullyFaithful (stackTuples X ι)

variable {X ι} {Z W : ClassicalPrestack k}

/-- **Functions on the product with tuples of points** are determined at one tuple over each
rational point. -/
theorem eq_zero_of_map_tuples (hZ : (Z.prod (pointsStack X ι)).HasSmoothCharts)
    (R : W.toBasedCategory ⥤ᵇ (Z.prod (pointsStack X ι)).toBasedCategory)
    (hR : ∀ P : Z.obj, Function.Bijective (algebraMap k (Z.p.obj P)) →
      ∃ w, Function.Bijective (algebraMap k (W.p.obj w)) ∧ Nonempty ((R.obj w).fst ⟶ P))
    {f : End (unitObject (Z.prod (pointsStack X ι)).deRham)}
    (hf : (hoPull (deRhamMap R)).map f = 0) : f = 0 := by
  refine eq_zero_of_zeroPoints hZ fun b hb => ?_
  obtain ⟨w, hw, ⟨m⟩⟩ := hR b.fst hb
  obtain ⟨K, hK⟩ := exists_constant (P := b.fst) hb ((algSpec (CommRingCat.of k)).rightOp ⋙
    ClassicalLanglands.markedPoints X ι)
  let F := prodLift K (𝟙 (pointsStack X ι).toBasedCategory)
  let g : End ((hoPull (deRhamMap F)).obj (unitObject _)) := (hoPull (deRhamMap F)).map f
  have hz : zeroPoints f (R.obj w) := (zeroPoints_map_iff R w).1
    ((congrArg (chartRestriction w).map hf).trans ((chartRestriction w).map_zero _ _))
  have hw' : Function.Bijective (algebraMap k ((Z.prod (pointsStack X ι)).p.obj (R.obj w))) :=
    (R.w_obj w).symm ▸ hw
  have : Nontrivial ((pointsStack X ι).p.obj (R.obj w).snd) :=
    (R.obj w).base_eq.symm ▸ hw'.1.nontrivial
  obtain ⟨q⟩ := nonempty_hom_of_fst (Q := F.obj (R.obj w).snd) hw' (m ≫ (hK _).some) (𝟙 _)
  have hg : g = 0 := (hasConstantFunctions_pointsStack X ι).eq_zero_of_zeroPoints
    (hoPull_obj_unitObject _) ((zeroPoints_map_iff F (R.obj w).snd).2 (zeroPoints_of_hom q hz))
  obtain ⟨q'⟩ := nonempty_hom_of_fst (Q := F.obj b.snd) hb (hK _).some (𝟙 _)
  have := isIso_of_bijective_algebraMap hb (b := F.obj b.snd)
    ((F.w_obj b.snd).symm ▸ b.base_eq.symm ▸ hb) q'
  refine zeroPoints_of_hom (inv q') ((zeroPoints_map_iff F b.snd).1 ?_)
  exact (congrArg (chartRestriction b.snd).map hg).trans ((chartRestriction b.snd).map_zero _ _)

end SatakeTheory.MainEquivalence

end
