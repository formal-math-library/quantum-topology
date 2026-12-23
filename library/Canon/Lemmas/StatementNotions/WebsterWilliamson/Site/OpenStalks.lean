import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemLimits
import Canon.StatementNotions.WebsterWilliamson.Extension
import Canon.StatementNotions.WebsterWilliamson.Stalk
import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Stalks and open substacks

The stalks of the extension by zero of a Weil sheaf on an open substack are the stalks of the sheaf
at the points of the open substack, and zero at the other points.
-/

open CategoryTheory Limits GrothendieckTopology.Point.ofIsCofiltered

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

section

variable (P : GeometricPoint S F)

/-- The image of a geometric point in the space. -/
def QuotientStack.GeometricPoint.point : S.Points F := mapPoint P.value P.scheme.point

/-- The value of a semi-invariant function at a geometric point. -/
def QuotientStack.GeometricPoint.semiValue (c : SemiInvariant S) : F :=
  P.value (c.value P.scheme.point)

theorem mem_openPart_iff {P : GeometricPoint S F} {c : SemiInvariant S} :
    P.point ∈ c.openPart.1 F ↔ P.semiValue c ≠ 0 := by
  rw [← isUnit_iff_ne_zero]
  exact (congrArg IsUnit (c.map_value P.value P.scheme.point)).to_iff.symm

end

variable {U : OpenPart S}

/-- A scheme over a scheme in an open substack lies in the open substack. -/
theorem point_mem_of_hom {p q : LisseEtale S F} (f : p ⟶ q)
    (h : mapPoint f.algHom q.point ∈ U.1 p.ring) : p.point ∈ U.1 p.ring :=
  ((U.1 _).smul_mem_iff' f.translation).1 (f.translation_smul ▸ h)

theorem mapPoint_mem_iff {P : GeometricPoint S F} {p : LisseEtale S F} (f : P.scheme ⟶ p) :
    mapPoint (P.value.comp f.algHom) p.point ∈ U.1 F ↔ P.point ∈ U.1 F := by
  have h : mapGroup P.value f.translation • P.point = mapPoint (P.value.comp f.algHom) p.point :=
    (mapPoint_smul ..).symm.trans ((congrArg _ f.translation_smul).trans (mapPoint_comp ..).symm)
  exact h ▸ (U.1 F).smul_mem_iff' _

theorem point_mem_iff {P Q : GeometricPoint S F} (f : P ⟶ Q) :
    P.point ∈ U.1 F ↔ Q.point ∈ U.1 F :=
  (mapPoint_mem_iff f.1).symm.trans
    (congrArg (mapPoint · Q.scheme.point ∈ U.1 F) f.2.2).to_iff

variable {R : Type} [CommRing R] [IsAlgClosure k F] {P : GeometricPoint S F}

/-- A point of an open substack has neighbourhoods in it. -/
theorem exists_point_mem (hP : P.point ∈ U.1 F) {X : LisseEtale S F} (x : P.toPoint.fiber.obj X) :
    ∃ (Y : LisseEtale S F) (f : Y ⟶ X) (y : P.toPoint.fiber.obj Y),
      P.toPoint.fiber.map f y = x ∧ Y.point ∈ U.1 Y.ring := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨W, f, rfl⟩ := fiberMk_jointly_surjective x
  obtain ⟨I, hI⟩ := U.2 _ W.left.scheme.point
  obtain ⟨d, hd, hd'⟩ : ∃ d ∈ I, W.left.value d ≠ 0 := by
    by_contra! h
    exact top_ne_bot (((hI F W.left.value).1 ((point_mem_iff W.hom).2 hP)).symm.trans
      ((Ideal.map_eq_bot_iff_le_ker _).2 h))
  obtain ⟨Q, a, ha⟩ := W.left.exists_isUnit hd'
  let W' : Over P := Over.mk (a ≫ W.hom)
  let a' : W' ⟶ W := Over.homMk a
  refine ⟨Q.scheme, a.1 ≫ f, fiberMk (U := W') (𝟙 Q.scheme), ?_, point_mem_of_hom a.1
    ((hI _ _).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hd) ha))⟩
  refine (fiber_map_fiberMk _ _ _).trans ((congrArg fiberMk (Category.id_comp (a.1 ≫ f))).trans ?_)
  exact fiberMk_map_comp (p := Over.forget P ⋙ GeometricPoint.forget) a' f

/-- A point with a neighbourhood in an open substack lies in it. -/
theorem point_mem {X : LisseEtale S F} (x : P.toPoint.fiber.obj X) (hX : X.point ∈ U.1 X.ring) :
    P.point ∈ U.1 F := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨W, f, rfl⟩ := fiberMk_jointly_surjective x
  exact (point_mem_iff W.hom).1
    (OpenPart.map W.left.value (point_mem_of_hom f (OpenPart.map f.algHom hX)))

omit [IsAlgClosure k F] in
/-- A map of sheaves that is an isomorphism on an open substack is one on the sections there. -/
theorem bijective_app {K L : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (g : K ⟶ L)
    [hg : IsIso ((sheafRestriction F U R).map g)] {Y : LisseEtale S F}
    (hY : Y.point ∈ U.1 Y.ring) : Function.Bijective (g.hom.app (.op Y)) := by
  let Y' : LisseEtale (openSubstack U) F :=
    ⟨⟨Y.ring, Y.structureMap, ⟨Y.point, hY⟩⟩, Y.finiteType, isSmooth_mk Y.isSmooth hY⟩
  have : IsIso (((sheafRestriction F U R).map g).hom.app (.op Y')) := inferInstance
  exact ConcreteCategory.bijective_of_isIso (((sheafRestriction F U R).map g).hom.app (.op Y'))

/-- A map of sheaves that is an isomorphism on an open substack is one on the stalks there. -/
theorem isIso_sheafFiber_map (hP : P.point ∈ U.1 F)
    {K L : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (g : K ⟶ L)
    [IsIso ((sheafRestriction F U R).map g)] : IsIso (P.toPoint.sheafFiber.map g) := by
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun b ↦ ?_⟩
  · refine (injective_iff_map_eq_zero (P.toPoint.sheafFiber.map g).hom).2 fun a ha ↦ ?_
    obtain ⟨X, x, z, rfl⟩ := P.toPoint.toPresheafFiber_jointly_surjective (P := K.obj) a
    have h : P.toPoint.toPresheafFiber X x L.obj (g.hom.app _ z) =
        P.toPoint.toPresheafFiber X x L.obj 0 :=
      (P.toPoint.toPresheafFiber_naturality_apply g.hom X x z).symm.trans
        (ha.trans (map_zero (P.toPoint.toPresheafFiber X x L.obj).hom).symm)
    obtain ⟨Z, f, y, rfl, hf⟩ := (P.toPoint.toPresheafFiber_eq_iff' ..).1 h
    obtain ⟨Y, f', y, rfl, hY⟩ := exists_point_mem hP y
    have h' : K.obj.map f'.op (K.obj.map f.op z) = 0 := by
      refine (bijective_app g hY).1 ?_
      rw [map_zero, NatTrans.naturality_apply, NatTrans.naturality_apply, hf, map_zero, map_zero]
    refine (P.toPoint.toPresheafFiber_w_apply f _ K.obj z).symm.trans ?_
    refine (P.toPoint.toPresheafFiber_w_apply f' y K.obj (K.obj.map f.op z)).symm.trans ?_
    rw [h']
    exact map_zero (P.toPoint.toPresheafFiber Y y K.obj).hom
  · obtain ⟨X, x, z, rfl⟩ := P.toPoint.toPresheafFiber_jointly_surjective (P := L.obj) b
    obtain ⟨Y, f, y, rfl, hY⟩ := exists_point_mem hP x
    obtain ⟨t, ht⟩ := (bijective_app g hY).2 (L.obj.map f.op z)
    refine ⟨P.toPoint.toPresheafFiber Y y K.obj t, ?_⟩
    refine (P.toPoint.toPresheafFiber_naturality_apply g.hom Y y t).trans ?_
    rw [ht]
    exact P.toPoint.toPresheafFiber_w_apply f y L.obj z

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

variable [IsAlgClosure k F] {U : OpenPart S} {P : GeometricPoint S F} (hP : P.point ∉ U.1 F)
  {R : Type} [CommRing R]

include hP

theorem isEmpty_fiber (m : ℕ) {Y : Chart S F} (hY : Y.point ∈ U.1 Y.ring) :
    IsEmpty ((P.toPoint.map (LisseEtale.charts S F m) (etaleTopology S F)).fiber.obj Y) := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨⟨X, x⟩, f, -⟩ := fiberMk_jointly_surjective y
  exact hP (point_mem x (Charts.openSubstack_of_hom F U f hY))

theorem subsingleton_hom (m : ℕ) (V : WeilSystem (openSubstack U) F R) (A : ModuleCat.{0} R) :
    Subsingleton (V ⟶ (restriction F U R).obj ((toSystem S F R).obj
      ((P.toPoint.map (LisseEtale.charts S F m) (etaleTopology S F)).skyscraperSheaf A))) := by
  refine ⟨fun f g ↦ ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext
    (funext fun i ↦ ObjectProperty.hom_ext _ (NatTrans.ext
      (funext fun Y ↦ Limits.Pi.hom_ext _ _ fun y ↦ ?_)))))⟩
  have := isEmpty_fiber hP m (Y := ((openInclusion F U).obj Y.unop).toChart i.unop)
    Y.unop.point.2
  exact this.elim y

/-- The stalks of an extension by zero vanish outside the open substack. -/
theorem isZero_sheafFiber_leftAdjoint (V : WeilSystem (openSubstack U) F R) (m : ℕᵒᵖ) :
    IsZero (P.toPoint.sheafFiber.obj (((restriction F U R).leftAdjoint.obj V).obj.a.obj m)) := by
  let Q := P.toPoint.map (LisseEtale.charts S F m.unop) (etaleTopology S F)
  let M := (toSystem S F R).objPreimage ((restriction F U R).leftAdjoint.obj V)
  let e : (toSystem S F R).obj M ≅ (restriction F U R).leftAdjoint.obj V :=
    (toSystem S F R).objObjPreimageIso _
  let e' : Q.sheafFiber.obj M ≅
      P.toPoint.sheafFiber.obj (((restriction F U R).leftAdjoint.obj V).obj.a.obj m) :=
    (P.toPoint.sheafFiberMapIso (LisseEtale.charts S F m.unop) (etaleTopology S F) _).app M ≪≫
      P.toPoint.sheafFiber.mapIso ((((Endofunctor.Algebra.forget _).mapIso
        ((ObjectProperty.ι _).mapIso e))).app m)
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) e'.symm
  refine (Q.skyscraperSheafAdjunction.homEquiv M _).injective ((toSystem S F R).map_injective ?_)
  refine (cancel_epi e.inv).1 ?_
  refine ((Adjunction.ofIsRightAdjoint (restriction F U R)).homEquiv V _).injective ?_
  exact (subsingleton_hom hP m.unop V (Q.sheafFiber.obj M)).elim _ _

end WebsterWilliamson
