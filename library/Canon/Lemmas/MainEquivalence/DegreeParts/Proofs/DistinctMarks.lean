import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.DiagonalParts
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadTuples

/-!
# Tuples of distinct points as a functor of points

The prestack of tuples of distinct points of a curve, a part of the prestack of all tuples, is the
de Rham prestack of a functor of points on algebras: of the tuples that are distinct over every
field.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.1.

## Main definitions

* `SatakeTheory.MainEquivalence.distinctMarks`: the functor of points.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_subprestack_of_injective`: discrete left fibrations that
  are injective on points.
* `SatakeTheory.MainEquivalence.exists_iso_distinctTuples`: its de Rham prestack.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  InfinityCat LanglandsStatement LanglandsSpectral
open DerivedGeometry.Prestack (algebraPoints)

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry.Prestack Tori

section Subfunctors

variable {k : Type u} [CommRing k] {U V : Prestack k}

/-- **A discrete left fibration that is injective on points** is the inclusion of a part. -/
theorem exists_iso_subprestack_of_injective {a : V ⟶ U}
    (ha : IsDiscreteLeftFibration (Hom.points a))
    (hinj : Function.Injective ((Hom.points a).app (op ⦋0⦌))) {S : Set (U.points _⦋0⦌)}
    (hS : ∀ a b, SSet.Edge a b → a ∈ S → b ∈ S)
    (h : Set.range ((Hom.points a).app (op ⦋0⦌)) = S) :
    ∃ e : V ≅ subprestack U hS, e.hom ≫ subprestackMap U hS = a := by
  have hr := range_le_fullSubcomplex (P := S) (Hom.points a) fun y => h ▸ ⟨y, rfl⟩
  let f := Subcomplex.lift (Hom.points a) hr
  have hf : f ≫ (InfinityCat.fullSubcomplex U.points S).ι = Hom.points a :=
    Subcomplex.lift_ι _ hr
  have : IsIso f := ha.isIso_of_bijective (isDiscreteLeftFibration_fullSubcomplex_ι hS) f hf
    ⟨fun x y e => hinj (congrArg Subtype.val e), fun y => by
      obtain ⟨x, hx⟩ := h.superset ((vertex_mem_fullSubcomplex_iff _).1 y.2)
      exact ⟨x, Subtype.ext hx⟩⟩
  let s : V ⟶ subprestack U hS := ObjectProperty.homMk (Over.homMk f
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.proj) hf).trans (Hom.points_proj a))))
  have : IsIso s := by
    have : IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map s) := ‹IsIso f›
    exact isIso_of_reflects_iso s (ObjectProperty.ι _ ⋙ Over.forget _)
  exact ⟨asIso s, ObjectProperty.hom_ext _ (Over.OverMorphism.ext hf)⟩

end Subfunctors

variable {k : Type u} [Field k]

/-- The element of a point of the de Rham prestack of a functor of points. -/
def deRhamElement (F : CommAlgCat.{u} k ⥤ Type u)
    (v : ((functorDeRham k).obj F).points _⦋0⦌) : F.Elements :=
  nerveEquiv ((deRhamElements F).app (op ⦋0⦌) v)

/-- The points of the de Rham prestack of a subfunctor are those with elements in it. -/
theorem range_functorDeRham_subfunctor {F : CommAlgCat.{u} k ⥤ Type u} (U : Subfunctor F) :
    Set.range ((Hom.points ((functorDeRham k).map U.ι)).app (op ⦋0⦌)) =
      {v | (deRhamElement F v).2 ∈ U.obj (deRhamElement F v).1} := by
  refine Set.eq_of_subset_of_subset ?_ fun v hv => ?_
  · rintro _ ⟨v, rfl⟩
    exact (deRhamElement U.toFunctor v).2.2
  · obtain ⟨⟨n, A⟩, hA⟩ := v
    obtain ⟨e, rfl⟩ : ∃ e, nerveEquiv.symm e = n := ⟨nerveEquiv n, nerveEquiv.symm_apply_apply n⟩
    exact ⟨⟨(nerveEquiv.symm ⟨e.1, ⟨e.2, hv⟩⟩, A), hA⟩, Subtype.ext (Prod.ext
      (ComposableArrows.ext₀ rfl) rfl)⟩

/-- The points of the de Rham prestack of a subfunctor are points of that of the functor. -/
theorem injective_functorDeRham_subfunctor {F : CommAlgCat.{u} k ⥤ Type u} (U : Subfunctor F) :
    Function.Injective ((Hom.points ((functorDeRham k).map U.ι)).app (op ⦋0⦌)) := by
  rintro ⟨⟨n, A⟩, hA⟩ ⟨⟨n', A'⟩, hA'⟩ h
  obtain ⟨e, rfl⟩ : ∃ e, nerveEquiv.symm e = n := ⟨nerveEquiv n, nerveEquiv.symm_apply_apply n⟩
  obtain ⟨e', rfl⟩ : ∃ e, nerveEquiv.symm e = n' := ⟨nerveEquiv n', nerveEquiv.symm_apply_apply n'⟩
  have h₁ := congrArg (deRhamElement F) h
  have h₂ : A = A' := congrArg (fun v => v.1.2) h
  obtain ⟨R, x, hx⟩ := e
  obtain ⟨R', x', hx'⟩ := e'
  obtain rfl : R = R' := congrArg Sigma.fst h₁
  obtain rfl : x = x' := eq_of_heq (Sigma.mk.inj h₁).2
  subst h₂
  rfl

variable (X : Over (Spec (CommRingCat.of k))) (K : Type u)

/-- The tuples of points that are distinct over every field. -/
def distinctMarks : Subfunctor (marks (algebraPoints X) K) where
  obj R := {x | IsDistinctTuple (X := X) (R := R) (ULift.up x)}
  map f _ hx := IsDistinctTuple.map hx f

/-- A tuple of points is in the part of distinct points when its element is. -/
theorem mem_distinctPoints_iff (t : (tuplesDeRham X K).points _⦋0⦌) : t ∈ distinctPoints X K ↔
    (deRhamElement _ ((Hom.points (tuplesMarks X K).hom).app (op ⦋0⦌) t)).2 ∈
      (distinctMarks X K).obj
        (deRhamElement _ ((Hom.points (tuplesMarks X K).hom).app (op ⦋0⦌) t)).1 := by
  have h : deRhamElement _ ((Hom.points (tuplesMarks X K).hom).app (op ⦋0⦌) t) =
      (lowerElements (tupleMarks X K).hom).obj (nerveEquiv ((pullback.snd
        (animatedAlgebras.reducedPiZero k)
          (nerveMap (CategoryOfElements.π (tupleFunctor X K)))).app (op ⦋0⦌) t)) :=
    congrArg nerveEquiv (ConcreteCategory.congr_hom
      (NatTrans.congr_app (tuplesMarks_elements X K) (op ⦋0⦌)) t)
  rw [h]
  rfl

/-- The functor of tuples of distinct points as a part of all tuples. -/
def distinctMarksToTuples :
    (functorDeRham k).obj (distinctMarks X K).toFunctor ⟶ tuplesDeRham X K :=
  (functorDeRham k).map (distinctMarks X K).ι ≫ (tuplesMarks X K).inv

/-- Its points are the tuples of distinct points. -/
theorem range_distinctMarksToTuples :
    Set.range ((Hom.points (distinctMarksToTuples X K)).app (op ⦋0⦌)) = distinctPoints X K := by
  ext t
  refine Iff.trans ?_ ((Set.ext_iff.1 (range_functorDeRham_subfunctor (distinctMarks X K))
    ((Hom.points (tuplesMarks X K).hom).app _ t)).trans (mem_distinctPoints_iff X K t).symm)
  have h₁ (v) : (Hom.points (tuplesMarks X K).hom).app (op ⦋0⦌)
      ((Hom.points (tuplesMarks X K).inv).app _ v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg Hom.points (tuplesMarks X K).inv_hom_id) (op ⦋0⦌)) v
  have h₂ (v) : (Hom.points (tuplesMarks X K).inv).app (op ⦋0⦌)
      ((Hom.points (tuplesMarks X K).hom).app _ v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg Hom.points (tuplesMarks X K).hom_inv_id) (op ⦋0⦌)) v
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, (h₁ _).symm⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, (congrArg ((Hom.points (tuplesMarks X K).inv).app _) hv).trans (h₂ t)⟩

/-- **Tuples of distinct points** are the de Rham prestack of their functor of points. -/
theorem exists_iso_distinctTuples :
    ∃ e : (functorDeRham k).obj (distinctMarks X K).toFunctor ≅ distinctTuples X K,
      e.hom ≫ distinctInclusion X K = distinctMarksToTuples X K := by
  have h : Function.Injective ((Hom.points (tuplesMarks X K).inv).app (op ⦋0⦌)) :=
    Function.LeftInverse.injective (g := (Hom.points (tuplesMarks X K).hom).app (op ⦋0⦌)) fun v =>
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg Hom.points (tuplesMarks X K).inv_hom_id) (op ⦋0⦌)) v
  have h' : Function.Injective ((Hom.points (distinctMarksToTuples X K)).app (op ⦋0⦌)) :=
    h.comp (injective_functorDeRham_subfunctor (distinctMarks X K))
  refine exists_iso_subprestack_of_injective (IsDiscreteLeftFibration.of_comp
    (isDiscreteLeftFibration_nerveElements _ _) ?_) h' distinctPoints_closed
      (range_distinctMarksToTuples X K)
  exact (congrArg IsDiscreteLeftFibration (Hom.points_proj (distinctMarksToTuples X K))).mpr
    (isDiscreteLeftFibration_functorDeRham _)

end SatakeTheory.MainEquivalence
