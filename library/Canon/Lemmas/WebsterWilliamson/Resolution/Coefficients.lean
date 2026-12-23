import Canon.Lemmas.EtaleDuality.Coefficients.RestrictScalars
import Canon.Lemmas.WebsterWilliamson.Resolution.Acyclic
import Canon.Lemmas.WebsterWilliamson.Resolution.SmallClasses

/-!
# Classes of sheaves on a quotient stack and restriction of scalars

Let `B` be an algebra over `A` and `V` a sheaf of modules over `B` on a quotient stack. The classes
of `V` on an affine scheme over the stack do not depend on whether `V` is regarded as a sheaf of
modules over `B` or over `A`. Hence the question whether a presheaf is acyclic for `V` does not
depend on the coefficients.

## Main definitions

* `CategoryTheory.coefficientUnit J φ p`: the map from the free sheaf of an object to the one with
  other coefficients.

## Main results

* `WebsterWilliamson.Resolution.bijective_coefficientUnit_comp`
* `WebsterWilliamson.Resolution.isAcyclicBelow_restrictScalars_iff`
-/

universe w w' v v' u u'

open CategoryTheory Limits Opposite AlgebraicGeometry Abelian WeightDuality EtaleDuality
  StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {C : Type u} [Category.{v} C] {R : Type v} [Ring R] {𝒯 : ∀ X : C, Set (CoverFunctor X)}

/-- Natural retractions give natural retractions for an isomorphic presheaf. -/
theorem HasRetractions.of_iso {F G : Cᵒᵖ ⥤ ModuleCat.{v} R} (e : F ≅ G) (hF : HasRetractions 𝒯 F) :
    HasRetractions 𝒯 G := fun X T hT ↦ by
  obtain ⟨r⟩ := hF X T hT
  have h {Y Y' : C} (f : Y ⟶ Y') (x : G.obj (op Y')) :
      F.map f.op (e.inv.app _ x) = e.inv.app _ (G.map f.op x) :=
    congr($(e.inv.naturality f.op) x).symm
  exact ⟨{
    toLinearMap E := (e.hom.app _).hom ∘ₗ r.toLinearMap E ∘ₗ
      LinearMap.pi fun i ↦ (e.inv.app _).hom ∘ₗ LinearMap.proj i
    map {E E'} f x :=
      (congrArg (fun y ↦ e.hom.app _ (r.toLinearMap E y)) (funext fun i ↦ (h _ _).symm)).trans
        ((congrArg (e.hom.app _) (r.map f _)).trans congr($(e.hom.naturality f.left.op) _))
    restrict E x :=
      (congrArg (fun y ↦ e.hom.app _ (r.toLinearMap E y)) (funext fun i ↦ (h _ _).symm)).trans
        ((congrArg (e.hom.app _) (r.restrict E _)).trans congr(($(e.inv_hom_id)).app _ x)) }⟩

end StatementNotions.EtaleCohomology

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {A B : Type v} [CommRing A]
  [CommRing B] (φ : A →+* B)

/-- The restriction of scalars of sheaves of modules. -/
abbrev Sheaf.restrictScalars : Sheaf J (ModuleCat.{v} B) ⥤ Sheaf J (ModuleCat.{v} A) :=
  sheafCompose J (ModuleCat.restrictScalars φ)

instance : (Sheaf.restrictScalars J φ).Additive where

variable [HasSheafify J (ModuleCat.{v} A)] [HasSheafify J (ModuleCat.{v} B)]

instance : PreservesFiniteColimits (Sheaf.restrictScalars J φ) := by
  have := (sheafComposeAdjunction J
    (ModuleCat.restrictCoextendScalarsAdj.{v, v, v} φ)).leftAdjoint_preservesColimits
  infer_instance

instance : PreservesFiniteLimits (Sheaf.restrictScalars J φ) := by
  have := (Sheaf.adjunction J
    (ModuleCat.extendRestrictScalarsAdj.{v, v, v} φ)).rightAdjoint_preservesLimits
  infer_instance

/-- The map from the free sheaf of an object to the one with other coefficients. -/
def coefficientUnit (p : C) : (freeSheaf J A).obj (yoneda.obj p) ⟶
    (Sheaf.restrictScalars J φ).obj ((freeSheaf J B).obj (yoneda.obj p)) :=
  (Equiv.ofBijective _ (bijective_app_yonedaSection p
    ((Sheaf.restrictScalars J φ).obj _))).symm (yonedaSection J B p)

variable {J}

theorem coefficientUnit_app_yonedaSection (p : C) :
    (coefficientUnit J φ p).hom.app (op p) (yonedaSection J A p) = yonedaSection J B p :=
  (Equiv.ofBijective _ (bijective_app_yonedaSection p
    ((Sheaf.restrictScalars J φ).obj _))).apply_symm_apply _

theorem coefficientUnit_naturality {p q : C} (f : p ⟶ q) :
    (freeSheaf J A).map (yoneda.map f) ≫ coefficientUnit J φ q = coefficientUnit J φ p ≫
      (Sheaf.restrictScalars J φ).map ((freeSheaf J B).map (yoneda.map f)) := by
  refine (bijective_app_yonedaSection p ((Sheaf.restrictScalars J φ).obj
    ((freeSheaf J B).obj (yoneda.obj q)))).1 ?_
  refine (congrArg ((coefficientUnit J φ q).hom.app (op p)) (map_yonedaSection f)).trans ?_
  refine (NatTrans.naturality_apply (coefficientUnit J φ q).hom f.op _).trans ?_
  refine (congrArg (((freeSheaf J B).obj (yoneda.obj q)).obj.map f.op)
    (coefficientUnit_app_yonedaSection φ q)).trans ?_
  exact (map_yonedaSection f).symm.trans (congrArg (((freeSheaf J B).map (yoneda.map f)).hom.app
    (op p)) (coefficientUnit_app_yonedaSection φ p)).symm

/-- The maps from the free sheaf of an object do not depend on the coefficients. -/
theorem bijective_coefficientUnit_comp_map (p : C) (V : Sheaf J (ModuleCat.{v} B)) :
    Function.Bijective fun g : (freeSheaf J B).obj (yoneda.obj p) ⟶ V ↦
      coefficientUnit J φ p ≫ (Sheaf.restrictScalars J φ).map g := by
  refine (Function.Bijective.of_comp_iff' (bijective_app_yonedaSection (R := A) p
    ((Sheaf.restrictScalars J φ).obj V)) _).1 ?_
  have h (g : (freeSheaf J B).obj (yoneda.obj p) ⟶ V) :
      g.hom.app (op p) ((coefficientUnit J φ p).hom.app (op p) (yonedaSection J A p)) =
        g.hom.app (op p) (yonedaSection J B p) :=
    congrArg (g.hom.app (op p)) (coefficientUnit_app_yonedaSection φ p)
  exact (congrArg Function.Bijective (funext h)).mpr (bijective_app_yonedaSection p V)

end CategoryTheory

namespace WebsterWilliamson.Resolution

section PullClass

/-- If bijections identify two functions, then one is surjective if and only if the other one is. -/
theorem surjective_iff_of_bijective {α β γ δ : Type*} {f : α → β} {g : γ → δ} {a : α → γ}
    {b : β → δ} (ha : Function.Bijective a) (hb : Function.Bijective b)
    (h : ∀ x, b (f x) = g (a x)) : Function.Surjective f ↔ Function.Surjective g := by
  rw [← Function.Surjective.of_comp_iff' hb, ← Function.Surjective.of_comp_iff g ha.surjective]
  exact Iff.of_eq (congrArg _ (funext h))

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A] [Abelian A] [HasExt.{w} A]
  {T : (C ⥤ Type v) ⥤ A} {V : A} {X X' Y Y' : C ⥤ Type v} {m : ℕ}

theorem bijective_pullClass (e : X ≅ Y) :
    Function.Bijective (pullClass T e.hom : Ext (T.obj Y) V m → _) :=
  Function.bijective_iff_has_inverse.2 ⟨pullClass T e.inv,
    fun x ↦ by rw [pullClass_pullClass, e.inv_hom_id, pullClass_id],
    fun x ↦ by rw [pullClass_pullClass, e.hom_inv_id, pullClass_id]⟩

theorem surjective_pullClass_iff (e : X ≅ X') (i : Y ≅ Y') {f : Y ⟶ X} {f' : Y' ⟶ X'}
    (h : f ≫ e.hom = i.hom ≫ f') : Function.Surjective (pullClass T f : Ext (T.obj X) V m → _) ↔
      Function.Surjective (pullClass T f' : Ext (T.obj X') V m → _) :=
  (surjective_iff_of_bijective (bijective_pullClass e) (bijective_pullClass i) fun x ↦ by
    rw [pullClass_pullClass, pullClass_pullClass, h]).symm

variable {D : Type*} [Category* D] [Abelian D] [HasExt.{w'} D] (E : D ⥤ A) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] {P P' : A} {Q Q' W : D}
  {u : P ⟶ E.obj Q} {u' : P' ⟶ E.obj Q'} {g : P' ⟶ P} {h : Q' ⟶ Q}

/-- The maps of classes given by an exact functor are compatible with inverse images. -/
theorem mk₀_comp_mapExactFunctor (e : g ≫ u = u' ≫ E.map h) (x : Ext Q W m) :
    (Ext.mk₀ u').comp (((Ext.mk₀ h).comp x (zero_add m)).mapExactFunctor E) (zero_add m) =
      (Ext.mk₀ g).comp ((Ext.mk₀ u).comp (x.mapExactFunctor E) (zero_add m)) (zero_add m) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc, ← e,
    Ext.mk₀_comp_mk₀_assoc]

end PullClass

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
  [HasExt.{w} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} A))]

/-- An injective sheaf has no higher classes after restriction of scalars. -/
theorem ext_lisseFree_eq_zero (q : LisseEtale S F)
    (I : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} B)) [Injective I] {n : ℕ}
    (x : Ext (lisseFree A q) ((Sheaf.restrictScalars _ φ).obj I) (n + 1)) : x = 0 := by
  obtain ⟨d, ⟨e⟩⟩ := exists_iso_ofSmall (Y := Over.mk (𝟙 q)) .id
  let e' : (smallToLisse q).obj d ≅ q := (Over.forget q).mapIso e.symm
  let T := yoneda ⋙ CategoryTheory.freeSheaf (lisseEtaleTopology S F) A
  let R := siteRestriction (Scheme.AffineEtale.topology q.spectrum) (lisseEtaleTopology S F)
    (smallToLisse q) B
  have : R.PreservesInjectiveObjects := by
    have : PreservesFiniteLimits (smallExtension B q) := inferInstance
    exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      ((smallToLisse q).sheafAdjunctionContinuous _ _ _)
  have := R.injective_obj I
  have h := (hasRetractions_restrictScalars φ (hasRetractions_of_injective
    (AffineEtale.enoughCovers_etaleCovers q.spectrum B) (R.obj I))).of_iso
      ((sheafToPresheaf _ _).mapIso ((Scheme.AffineEtale.sheafEquiv q.spectrum _).unitIso.app
        ((siteRestriction _ _ (smallToLisse q) A).obj ((Sheaf.restrictScalars _ φ).obj I))))
  have h' (y : Ext (lisseFree A ((smallToLisse q).obj d)) ((Sheaf.restrictScalars _ φ).obj I)
      (n + 1)) : y = 0 :=
    (bijective_smallUnit_comp.{w, 0} d _ (n + 1)).1
      ((ext_freeSheaf_eq_zero d h _).trans (ext_freeSheaf_eq_zero d h _).symm)
  have he : T.map e'.inv ≫ T.map e'.hom = 𝟙 _ := by rw [← T.map_comp, e'.inv_hom_id, T.map_id]
  have key := (congrArg (fun y ↦ (Ext.mk₀ (T.map e'.inv)).comp y (zero_add _))
    (h' ((Ext.mk₀ (T.map e'.hom)).comp x (zero_add _)))).trans (Ext.comp_zero ..)
  rwa [Ext.mk₀_comp_mk₀_assoc, he, Ext.mk₀_id_comp] at key

variable [HasExt.{w'} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} B))]

/-- The classes of a sheaf on an object do not depend on the coefficients. -/
theorem bijective_coefficientUnit_comp (q : LisseEtale S F)
    (V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} B)) (n : ℕ) :
    Function.Bijective fun x : Ext (lisseFree B q) V n ↦ (Ext.mk₀ (coefficientUnit _ φ q)).comp
      (x.mapExactFunctor (Sheaf.restrictScalars _ φ)) (zero_add n) :=
  bijective_precomp_mapExtAddHom (Sheaf.restrictScalars _ φ)
    (bijective_coefficientUnit_comp_map φ q) (fun I _ _ x ↦ ext_lisseFree_eq_zero φ q I x) V n

/-- The change of the coefficients commutes with inverse images. -/
theorem coefficientUnit_comp_pullClass {p q : LisseEtale S F} (f : p ⟶ q)
    {V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} B)} {n : ℕ} (x : Ext (lisseFree B q) V n) :
    (Ext.mk₀ (coefficientUnit _ φ p)).comp ((pullClass (CategoryTheory.freeSheaf _ B)
        (yoneda.map f) x).mapExactFunctor (Sheaf.restrictScalars _ φ)) (zero_add n) =
      pullClass (CategoryTheory.freeSheaf _ A) (yoneda.map f)
        ((Ext.mk₀ (coefficientUnit _ φ q)).comp
          (x.mapExactFunctor (Sheaf.restrictScalars _ φ)) (zero_add n)) :=
  mk₀_comp_mapExactFunctor (Sheaf.restrictScalars _ φ) (coefficientUnit_naturality φ f) x

/-- Let the products of `G` with representable presheaves be representable. Whether `G` is acyclic
for a sheaf of modules does not depend on the coefficients. -/
theorem isAcyclicBelow_restrictScalars_iff {M : ℕ∞} {G : (LisseEtale S F)ᵒᵖ ⥤ Type}
    (hG : ∀ {Z : (LisseEtale S F)ᵒᵖ ⥤ Type}, (∃ p : LisseEtale S F, Nonempty (yoneda.obj p ≅ Z)) →
      ∃ p : LisseEtale S F, Nonempty (yoneda.obj p ≅ FunctorToTypes.prod Z G))
    (V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} B)) :
    IsAcyclicBelow (CategoryTheory.freeSheaf _ A) ((Sheaf.restrictScalars _ φ).obj V)
        (fun Z ↦ ∃ p : LisseEtale S F, Nonempty (yoneda.obj p ≅ Z)) M G ↔
      IsAcyclicBelow (CategoryTheory.freeSheaf _ B) V
        (fun Z ↦ ∃ p : LisseEtale S F, Nonempty (yoneda.obj p ≅ Z)) M G := by
  refine forall₄_congr fun Z hZ m _ ↦ ?_
  obtain ⟨r, ⟨i⟩⟩ := hG hZ
  obtain ⟨p, ⟨e⟩⟩ := hZ
  obtain ⟨f, hf⟩ := yoneda.map_surjective (i.hom ≫ FunctorToTypes.prod.fst ≫ e.inv)
  have h : yoneda.map f ≫ e.hom = i.hom ≫ FunctorToTypes.prod.fst := by simp [hf]
  refine (surjective_pullClass_iff e i h).symm.trans (Iff.trans ?_ (surjective_pullClass_iff e i h))
  exact (surjective_iff_of_bijective (bijective_coefficientUnit_comp φ p V m)
    (bijective_coefficientUnit_comp φ r V m) (coefficientUnit_comp_pullClass φ f)).symm

end WebsterWilliamson.Resolution
