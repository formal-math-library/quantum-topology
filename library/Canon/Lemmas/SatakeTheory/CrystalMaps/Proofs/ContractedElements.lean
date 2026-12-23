import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootFamily
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ConstantFunctions
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.LineInvariance

/-!
# Contractions of functors of elements

Let a functor of sets on the points of a prestack in groupoids contract to another one along the
affine line.  Then functions on the de Rham prestack of its elements are constant if they are so for
the other one.

## Main results

* `SatakeTheory.isIso_lift_elementsPrestack`: the points with a point of a functor over their algebra.
* `SatakeTheory.HasConstantFunctions.of_contraction`: the contraction.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry DerivedGeometry
open DerivedGeometry.Prestack hiding deRham deRhamMap
open DerivedGeometry.ClassicalPrestack (deRham deRhamMap elementsPrestack elementsProj ofFunctor)
open LanglandsStatement (schemeDeRham)

noncomputable section

namespace SatakeTheory

variable {k : Type u}

section Times

variable [CommRing k] (P : ClassicalPrestack k) (Φ : CommAlgCat.{u} k ⥤ Type u)

/-- The point of the functor. -/
def elementsPoint :
    (elementsPrestack P (P.p ⋙ Φ)).toBasedCategory ⥤ᵇ (ofFunctor Φ).toBasedCategory where
  toFunctor := InfinityCat.elementsBaseMap P.p Φ
  w := rfl

/-- **The points of a prestack with a point of a functor over their algebra** form the product. -/
theorem isIso_lift_elementsPrestack : IsIso (prod.lift
    (deRhamMap (elementsProj P (P.p ⋙ Φ))) (deRhamMap (elementsPoint P Φ))) := by
  let c := prod.lift (deRhamMap (elementsProj P (P.p ⋙ Φ))) (deRhamMap (elementsPoint P Φ))
  have h : IsPullback (Hom.points (deRhamMap (elementsProj P (P.p ⋙ Φ))))
      (Hom.points (deRhamMap (elementsPoint P Φ))) P.deRham.proj (ofFunctor Φ).deRham.proj :=
    ClassicalPrestack.isPullback_points_deRhamMap_toPoint
      (X := P) (P := ofFunctor Φ) (t := elementsProj P (P.p ⋙ Φ)) (a := elementsPoint P Φ)
      (InfinityCat.isPullback_nerve_elementsBaseMap P.p Φ)
  have hc : Hom.points c = h.isoPullback.hom :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans h.isoPullback_hom_fst.symm)
      ((pullback.lift_snd _ _ _).trans h.isoPullback_hom_snd.symm)
  have : IsIso ((Over.forget _).map c.hom) := (congrArg IsIso hc).mpr h.isoPullback.isIso_hom
  have : IsIso c.hom := isIso_of_reflects_iso c.hom (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map c) := this
  exact isIso_of_fully_faithful (ObjectProperty.ι _) c

variable {P} {Φ}

/-- The map of a morphism of prestacks is determined by its functor. -/
theorem deRhamMap_congr {Q : ClassicalPrestack k} {F G : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (h : F.toFunctor = G.toFunctor) : deRhamMap F = deRhamMap G := by
  obtain ⟨F, _⟩ := F
  obtain ⟨G, _⟩ := G
  obtain rfl : F = G := h
  rfl

theorem deRhamMap_id (P : ClassicalPrestack k) :
    deRhamMap (BasedFunctor.id P.toBasedCategory) = 𝟙 P.deRham := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  ext d ⟨⟨x, a⟩, h⟩
  rfl

end Times

variable [Field k]

/-- The points of the affine line are the elements of the algebras. -/
def forgetToLine : forget (CommAlgCat.{u} k) ⟶
    (Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k (MvPolynomial (Fin 1) k)))) where
  app R := TypeCat.ofHom fun t => (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (MvPolynomial.aeval fun _ : Fin 1 => t)).op
  naturality R S f := ConcreteCategory.hom_ext _ _ fun t => by
    refine Eq.trans ?_ ((algSpec (CommRingCat.of k)).map_comp f.op (CommAlgCat.ofHom
      (MvPolynomial.aeval fun _ : Fin 1 => t)).op)
    exact congrArg (fun g => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op g))
      (CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun _ => by simp; rfl))

instance : IsIso (forgetToLine (k := k)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun R => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun a b h => ?_, fun x => ?_⟩
  · have h' := congrArg Quiver.Hom.unop (algSpec.fullyFaithful.map_injective h)
    simpa using DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h') (MvPolynomial.X 0)
  · obtain ⟨f, rfl⟩ := algSpec.fullyFaithful.map_surjective x
    refine ⟨f.unop.hom (MvPolynomial.X 0), congrArg (fun g => (algSpec (CommRingCat.of k)).map
      (Quiver.Hom.op g)) (CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i => ?_))⟩
    simp [Subsingleton.elim i 0]
    rfl

variable [CharZero k]

/-- **Pullback to the points with an element of their algebra** is fully faithful. -/
theorem full_and_faithful_sheafPullback_elementsProj_forget (P : ClassicalPrestack k) :
    (sheafPullback (deRhamMap (elementsProj P (P.p ⋙ forget (CommAlgCat.{u} k))))).Full ∧
    (sheafPullback (deRhamMap (elementsProj P (P.p ⋙ forget (CommAlgCat.{u} k))))).Faithful := by
  let Φ := forget (CommAlgCat.{u} k)
  have := isIso_lift_elementsPrestack P Φ
  have h : (sheafPullback (toPoint ((functorDeRham k).obj Φ))).Full ∧
      (sheafPullback (toPoint ((functorDeRham k).obj Φ))).Faithful := by
    rw [show toPoint ((functorDeRham k).obj Φ) = (functorDeRham k).map forgetToLine ≫ toPoint _ from
      LanglandsSpectral.hom_ext_point _ _]
    exact full_and_faithful_sheafPullback_comp _ full_and_faithful_sheafPullback_toPoint_line
  obtain ⟨_, _⟩ := h
  rw [← prod.lift_fst (deRhamMap (elementsProj P (P.p ⋙ Φ))) (deRhamMap (elementsPoint P Φ))]
  exact full_and_faithful_sheafPullback_comp _
    (LanglandsSpectral.full_and_faithful_sheafPullback_prodFst P.deRham ((functorDeRham k).obj Φ))

section Contraction

variable {P : ClassicalPrestack k} {A A' : P.obj ⥤ Type u}

omit [CharZero k] in
/-- The homotopy on elements. -/
def elementsHomotopy (h : ∀ z, A.obj z → P.p.obj z → A.obj z)
    (hh : ∀ {z z' : P.obj} (m : z ⟶ z') (a : A.obj z) (t : P.p.obj z),
      A.map m (h z a t) = h z' (A.map m a) ((P.p.map m).hom t)) :
    (elementsPrestack (elementsPrestack P A) ((elementsPrestack P A).p ⋙
      forget (CommAlgCat.{u} k))).toBasedCategory ⥤ᵇ (elementsPrestack P A).toBasedCategory where
  obj x := ⟨x.1.1, h x.1.1 x.1.2 x.2⟩
  map {x y} m := ⟨m.1.1, (hh m.1.1 x.1.2 x.2).trans (congrArg₂ (h y.1.1) m.1.2 m.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- The elements with a constant. -/
def elementsConstant (P : ClassicalPrestack k) (c : k) : P.toBasedCategory ⥤ᵇ
    (elementsPrestack P (P.p ⋙ forget (CommAlgCat.{u} k))).toBasedCategory where
  obj x := ⟨x, algebraMap k (P.p.obj x) c⟩
  map m := ⟨m, (P.p.map m).hom.commutes c⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

/-- The map of elements of a transformation. -/
def elementsTrans (η : A ⟶ A') :
    (elementsPrestack P A).toBasedCategory ⥤ᵇ (elementsPrestack P A').toBasedCategory where
  toFunctor := CategoryOfElements.map η
  w := rfl

omit [CharZero k] in
theorem deRhamMap_elementsTrans_comp {A'' : P.obj ⥤ Type u} (η : A ⟶ A') (θ : A' ⟶ A'') :
    deRhamMap (elementsTrans η) ≫ deRhamMap (elementsTrans θ) = deRhamMap (elementsTrans (η ≫ θ)) :=
  (LanglandsTheory.Hecke.deRhamMap_comp _ _).symm

omit [CharZero k] in
theorem deRhamMap_elementsTrans_id (A : P.obj ⥤ Type u) :
    deRhamMap (elementsTrans (𝟙 A)) = 𝟙 (deRham (elementsPrestack P A)) :=
  deRhamMap_id _

/-- **Functions on elements are constant if they are so after a contraction** along the line. -/
theorem HasConstantFunctions.of_contraction (r : A ⟶ A') (j : A' ⟶ A)
    (h : ∀ z, A.obj z → P.p.obj z → A.obj z)
    (hh : ∀ {z z' : P.obj} (m : z ⟶ z') (a : A.obj z) (t : P.p.obj z),
      A.map m (h z a t) = h z' (A.map m a) ((P.p.map m).hom t))
    (h₀ : ∀ z a, h z a 0 = j.app z (r.app z a)) (h₁ : ∀ z a, h z a 1 = a)
    (hA' : HasConstantFunctions (deRham (elementsPrestack P A'))) :
    HasConstantFunctions (deRham (elementsPrestack P A)) := by
  have hc {X Y Z : ClassicalPrestack k} {F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
      {G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory} {K : X.toBasedCategory ⥤ᵇ Z.toBasedCategory}
      (e : (F.comp G).toFunctor = K.toFunctor) : deRhamMap F ≫ deRhamMap G = deRhamMap K :=
    (LanglandsTheory.Hecke.deRhamMap_comp F G).symm.trans (deRhamMap_congr e)
  let e (c : k) : A ⟶ A :=
    { app := fun z => TypeCat.ofHom fun a => h z a (algebraMap k (P.p.obj z) c)
      naturality := fun z z' m => ConcreteCategory.hom_ext _ _ fun a =>
        ((hh m a _).trans (congrArg (h z' (A.map m a)) ((P.p.map m).hom.commutes c))).symm }
  have he {c : k} {f : A ⟶ A} (hf : ∀ z a, h z a (algebraMap k (P.p.obj z) c) = f.app z a) :
      deRhamMap (elementsConstant _ c) ≫ deRhamMap (elementsHomotopy h hh) =
        deRhamMap (elementsTrans f) :=
    hc (congrArg CategoryOfElements.map (show e c = f from
      NatTrans.ext (funext fun z => ConcreteCategory.hom_ext _ _ (hf z))))
  have := (full_and_faithful_sheafPullback_elementsProj_forget (elementsPrestack P A)).1
  refine hA'.of_homotopy (q := deRhamMap (elementsProj (elementsPrestack P A) _))
    (h := deRhamMap (elementsHomotopy h hh)) (e₀ := deRhamMap (elementsConstant _ 0))
    (e₁ := deRhamMap (elementsConstant _ 1)) (r := deRhamMap (elementsTrans r))
    (j := deRhamMap (elementsTrans j)) ?_ ?_ ?_ ?_
  · exact (hc (K := BasedFunctor.id _) rfl).trans (deRhamMap_id _)
  · exact (hc (K := BasedFunctor.id _) rfl).trans (deRhamMap_id _)
  · exact (he (f := r ≫ j) fun z a => by rw [map_zero]; exact h₀ z a).trans
      (deRhamMap_elementsTrans_comp r j).symm
  · exact (he (f := 𝟙 A) fun z a => by rw [map_one]; exact h₁ z a).trans
      (deRhamMap_elementsTrans_id A)

end Contraction

end SatakeTheory

end
