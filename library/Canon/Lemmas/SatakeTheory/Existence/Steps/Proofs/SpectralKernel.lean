import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantSections
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UniversalValues
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.ZeroPart
import Canon.Lemmas.SatakeTheory.Existence.Steps.Proofs.LinkedKernel
import Canon.Lemmas.SatakeTheory.Existence.Steps.Proofs.TupleLabels
import Canon.Lemmas.SatakeTheory.Existence.TrivialBundles

/-!
# Sheaves on tuples with bundles, restricted to trivial bundles

The tuples with a point of a prestack `W` for each class of linked labels have a section over the
tuples, whose values are one point `π` of `W`.  Let pullback of sheaves along the section `π` of all
products `W × K` be faithful.  Then over one operation the morphisms of sheaves that vanish on the
section are nilpotent, and they are zero where no labels meet.

## Main results

* `SatakeTheory.exists_linkedIso`: the tuples with bundles are linked families.
* `SatakeTheory.eq_zero_of_separate`: morphisms where no labels meet.
* `SatakeTheory.kernelClass_ofPoint_le`, `SatakeTheory.isNilpotentClass_ofPoint`: morphisms over one
  operation.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  ClassicalLanglands
open LanglandsStatement.FactorisationOperation (labelMap labelMap_comp colour Label)

noncomputable section

namespace SatakeTheory

open DerivedGeometry.Prestack LanglandsTheory.Kashiwara

/-- The values of a constant section of a power. -/
theorem variablePower.value_constant {N S A V : SSet.{u}} {p : N ⟶ S} {a : S ⟶ A} {q : V ⟶ A}
    (v : A ⟶ V) (hv : v ≫ q = 𝟙 A) {n : SimplexCategoryᵒᵖ} (x : S.obj n) (z : N.obj n)
    (h : p.app n z = x) : value ((constant p a v hv).app n x) z h = v.app n (a.app n x) :=
  (value_lift _ _ (by simp [hv]) _ _ _).trans
    (congrArg (fun y => v.app n (a.app n y)) (fst_pullbackPoint _ _ _ _ _))

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  (π : point k ⟶ W)

omit [CharZero k] in
/-- The tuples with trivial bundles have the operations of the tuples. -/
theorem spectralSpace.ofPoint_toOperation :
    spectralSpace.ofPoint X π ≫ spectralSpace.toOperation X W = (operationTuples X).hom ≫ fst _ _ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (operationTuples X).hom ≫ fst _ _)
    (spectralSpace.ofPoint_hom X π)).trans (Category.id_comp _))

omit [CharZero k] in
/-- The tuples with trivial bundles have the algebras of the tuples. -/
theorem spectralSpace.ofPoint_toAlgebras :
    spectralSpace.ofPoint X π ≫ spectralSpace.toAlgebras X W = operationTuples.toAlgebras X :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ operationTuples.toAlgebras X)
    (spectralSpace.ofPoint_hom X π)).trans (Category.id_comp _))

section Labelled

variable {π} {T U : Prestack k} {t : T.points ⟶ (operationTuples X).left} {J : Type}
  {l : ∀ x : T.points _⦋0⦌, J → TupleLabel X (tupleAt t x)} (hl : IsLabelling t l)
  (ht : t ≫ operationTuples.toAlgebras X = T.proj) {p : U ⟶ T}
  {b : U.points ⟶ (spectralSpace X W).left}
  (sq : IsPullback b (Hom.points p) (spectralSpace X W).hom t) {s : T ⟶ U} (hs : s ≫ p = 𝟙 T)
  (hsb : Hom.points s ≫ b = t ≫ spectralSpace.ofPoint X π)
include hl ht sq hs hsb

omit [CharZero k] in
/-- **The tuples with bundles on a labelled prestack** are linked families, and those with trivial
bundles have constant members. -/
theorem exists_linkedIso :
    ∃ e : U.points ≅ (linkedFamilies W.proj T.proj (meetingLocus t l) : SSet.{u + 1}),
      Hom.points p = e.hom ≫ linkedFamilies.proj _ _ _ ∧
        IsFamilyOf e s (𝟙 _) fun _ => toPoint _ ≫ π := by
  have key : ∀ v, t ≫ operationTuples.toAlgebras X = v →
      ∃ e : (linkedFamilies W.proj v (meetingLocus t l) : SSet.{u + 1}) ⟶ (spectralSpace X W).left,
        IsPullback e (linkedFamilies.proj W.proj v (meetingLocus t l)) (spectralSpace X W).hom t ∧
        ∀ {n : SimplexCategoryᵒᵖ} (x : (linkedFamilies W.proj v (meetingLocus t l) :
          SSet.{u + 1}).obj n) (j : J), ∃ z h,
            variablePower.value (p := (classesOver X).hom) (a := operationTuples.toAlgebras X)
              (q := W.proj) (e.app n x) z h = (linkedFamilies.member W.proj _ _ j).app n x := by
    rintro _ rfl
    exact hl.exists_isPullback_value W
  obtain ⟨e, he, hv⟩ := key _ ht
  have h₁ := IsPullback.isoIsPullback_hom_fst _ _ sq he
  have h₂ := IsPullback.isoIsPullback_hom_snd _ _ sq he
  refine ⟨IsPullback.isoIsPullback _ _ sq he, h₂.symm, ?_, fun j => ?_⟩
  · exact (congrArg (Hom.points s ≫ ·) h₂).trans (congrArg (fun f => Hom.points f) hs)
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    let i := IsPullback.isoIsPullback _ _ sq he
    let x' := (Hom.points s).app n x
    obtain ⟨z, h, hz⟩ := hv (i.hom.app n x') j
    have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app hsb n) x
    have h₄ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x'
    have hx := h₄.trans h₃
    refine hz.symm.trans ((variablePower.value_congr hx z h (h.trans (congrArg _ hx))).trans ?_)
    exact (variablePower.value_constant _ (Over.w π.hom) _ _ _).trans
      (congrArg ((Hom.points π).app n) (ConcreteCategory.congr_hom (NatTrans.congr_app ht n) x))

variable [Finite J]
  (hπ : ∀ K : Prestack k, (sheafHomotopyMap (prod.lift (toPoint K ≫ π) (𝟙 K))).Faithful)
  (hW : PreservesFiniteProductsOfPoints W.obj)
include hπ hW

/-- **Where no labels meet**, only zero vanishes at the trivial bundles. -/
theorem eq_zero_of_separate (h : ∀ i j x, x ∈ meetingLocus t l i j → i = j) {M N : SheafHomotopy U}
    {φ : M ⟶ N} (hφ : (sheafHomotopyMap s).map φ = 0) : φ = 0 := by
  obtain ⟨e, hp, he⟩ := exists_linkedIso hl ht sq hs hsb
  have hx (x : U.points _⦋0⦌) :
      pointRing (animatedAlgebras.piZero k) (t ≫ operationTuples.toAlgebras X)
        ((Hom.points (𝟙 U ≫ p)).app _ x) = pointRing (animatedAlgebras.piZero k) U.proj x :=
    pointRing_eq_of_app_eq _ (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((congrArg (Hom.points (𝟙 U ≫ p) ≫ ·) ht).trans (Hom.points_proj (𝟙 U ≫ p))) _) x)
  refine eq_zero_of_section (Category.id_comp (𝟙 U)) (map_eq_zero_of_decided hπ
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp.symm).trans (Hom.points_proj _))) hW he
    hp (R := ⊥) (fun i j x h' => ⟨h i j _ h', hx x ▸ nontrivial_of_mem_meetingLocus h'⟩)
    (fun i j x h' hx' => ?_) hφ)
  obtain rfl : i = j := h'
  exact mem_meetingLocus_of_eq rfl (hx x ▸ hx')

end Labelled

section Operation

variable (ρ : FactorisationOperation.{u + 1})

variable (X) in
/-- The tuples over one operation with trivial bundles. -/
@[reducible] def spectralPrestack.ofPoint : tuplePrestack X ρ ⟶ spectralPrestack X W ρ :=
  operationPrestackMap (g := spectralSpace.ofPoint X π) (spectralSpace.ofPoint_toOperation π)
    (spectralSpace.ofPoint_toAlgebras π) _ _ ρ

omit [CharZero k] in
/-- Relations between labels at the tuples over one operation. -/
theorem tupleOver_iff (P : ∀ e : (operationTupleFunctor X).Elements, TupleLabel X e →
    TupleLabel X e → Prop) (i j : Label ρ) (w : (tuplePrestack X ρ).points _⦋0⦌)
    (h : (tupleAt (pullback.snd _ _) w).1.1 = ρ) :
    P (tupleOver X ρ w).1 (labelMap (eqToHom (tupleOver X ρ w).2) i)
        (labelMap (eqToHom (tupleOver X ρ w).2) j) ↔
      P (tupleAt (pullback.snd _ _) w) (labelMap (eqToHom h) i) (labelMap (eqToHom h) j) := by
  have key : ∀ {e : (operationTupleFunctor X).Elements} (h : e.1.1 = ρ)
      (b : (classicalTuples X ρ).obj), b.1 = e →
        (P b.1 (labelMap (eqToHom b.2) i) (labelMap (eqToHom b.2) j) ↔
          P e (labelMap (eqToHom h) i) (labelMap (eqToHom h) j)) := by
    rintro _ h b rfl
    exact Iff.rfl
  exact key h _ (tupleOver_val w)

variable [IsSmoothProjectiveCurve X.hom]

variable (X) in
/-- The labels of an operation with output of Hecke kind, at the tuples over it. -/
@[reducible] def heckeTupleLabels :
    PointLabels X (classicalTuples X ρ) {_j : Label ρ // (colour ρ).isHecke = true} :=
  (PointLabels.ofTuples X ρ).relabel Subtype.val

/-- **Over one operation** the morphisms of sheaves that vanish at trivial bundles vanish where any
two labels agree or are disjoint. -/
theorem kernelClass_ofPoint_le
    (hπ : ∀ K : Prestack k, (sheafHomotopyMap (prod.lift (toPoint K ≫ π) (𝟙 K))).Faithful)
    (hW : PreservesFiniteProductsOfPoints W.obj) :
    kernelClass (sheafHomotopyMap (spectralPrestack.ofPoint X π ρ)) ≤
      (heckeTupleLabels X ρ).strataClass (spectralTuple X W ρ ≫ (classicalTuplesIso X ρ).inv) := by
  let p := spectralTuple X W ρ
  have ht : pullback.snd _ _ ≫ (operationTuples X).hom ≫ fst _ _ =
    (SSet.const (nerveEquiv.symm ρ) : (tuplePrestack X ρ).points ⟶ _) :=
    pullback.condition.symm.trans (SSet.comp_const _ _)
  have hs := spectralSpace.ofPoint_toOperation (X := X) π
  obtain ⟨e, hp, he⟩ := exists_linkedIso (π := π) (isLabelling_labelMap ht) rfl (p := p)
    (isPullback_operationPointsMap rfl ρ) (s := spectralPrestack.ofPoint X π ρ)
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (operationPointsMap_section rfl (spectralSpace.ofPoint_hom X π) hs ρ)))
    (operationPointsMap_snd hs ρ)
  intro M N φ hφ R
  let x := heckeTupleLabels X ρ
  let Z := x.part R R (p ≫ (classicalTuplesIso X ρ).inv)
  let r : Z ⟶ spectralPrestack X W ρ := subprestackMap _ (subprestack.preimage_closed
    (x.deRhamSet_locus_closed (R := R) (C := R)) (p ≫ (classicalTuplesIso X ρ).inv))
  have hx (y : Z.points _⦋0⦌) : tupleOver X ρ ((Hom.points (r ≫ p)).app _ y) ∈ x.locus R R :=
    ((InfinityCat.vertex_mem_fullSubcomplex_iff y.1).1 y.2 :)
  have hy (y : Z.points _⦋0⦌) :
      pointRing (animatedAlgebras.piZero k) (tuplePrestack X ρ).proj
        ((Hom.points (r ≫ p)).app _ y) = pointRing (animatedAlgebras.piZero k) Z.proj y :=
    pointRing_eq_of_app_eq _ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Hom.points_proj (r ≫ p)) _) y)
  refine map_eq_zero_of_decided hπ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hp.symm).trans (Hom.points_proj _))) hW he hp (r := r) (R := R)
    (fun i j y h => ⟨by_contra fun h' => ?_, hy y ▸ nontrivial_of_mem_meetingLocus h⟩)
    (fun i j y h h' => mem_meetingLocus_of_eq ?_ ((hy y).symm ▸ h')) hφ
  · exact (tupleOver_iff ρ (LabelsMeet X) i.1 j.1 _ (operation_tupleAt ht _)).2 h
      ((hx y).2 i j h')
  · exact (tupleOver_iff ρ (fun e a b => e.2.down.1 a = e.2.down.1 b) i.1 j.1 _
      (operation_tupleAt ht _)).1 ((hx y).1 i j h)

/-- **Over one operation** the morphisms of sheaves that vanish at trivial bundles are nilpotent. -/
theorem isNilpotentClass_ofPoint
    (hπ : ∀ K : Prestack k, (sheafHomotopyMap (prod.lift (toPoint K ≫ π) (𝟙 K))).Faithful)
    (hW : PreservesFiniteProductsOfPoints W.obj) :
    IsNilpotentClass (kernelClass (sheafHomotopyMap (spectralPrestack.ofPoint X π ρ))) :=
  ((heckeTupleLabels X ρ).isNilpotentClass_strataClass _).mono (kernelClass_ofPoint_le π ρ hπ hW)

end Operation

end SatakeTheory

end
