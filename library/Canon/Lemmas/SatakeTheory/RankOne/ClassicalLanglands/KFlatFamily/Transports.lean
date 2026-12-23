import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Slots
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.DerivedAdjunctionModel
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.KFlatTensorFunctor

/-!
# Inverse images and tensor products as coCartesian morphisms of tuples

The unit of inverse image is a natural strongly coCartesian morphism of tuples over a morphism of
schemes and the identity of one point, and the pure tensors are one over the identity of a scheme
and the fold map of two points.

## Main definitions and results

* `AlgebraicGeometry.Scheme.ComplexMultilinearMap.extendAll`: variables named by a full subtype.
* `AlgebraicGeometry.Scheme.KFlatTuple.pullbackTrans`, `isStronglyCocartesian_pullbackTrans_app`.
* `AlgebraicGeometry.Scheme.KFlatTuple.tensorTrans`, `isStronglyCocartesian_tensorTrans_app`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Opposite InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{u}}

namespace ComplexMultilinearMap

variable {f : Y ⟶ X} {α : Type} [Fintype α] [LinearOrder α] {p : α → Prop} [DecidablePred p]
  {K : α → CochainComplex X.Modules ℤ} {T : CochainComplex Y.Modules ℤ}

omit [Fintype α] [DecidablePred p] in
/-- Changing a variable of a family over a full subtype. -/
theorem update_restrict (h : ∀ a, p a) {U : X.Opens}
    (x : ∀ a : Subtype p, GradedSection (K a.1) U) (a : Subtype p)
    (z : GradedSection (K a.1) U) :
    (fun b => Function.update x a z ⟨b, h b⟩) =
      Function.update (fun b => x ⟨b, h b⟩) a.1 z := funext fun b => by
  obtain ⟨a, ha⟩ := a
  rcases eq_or_ne b a with rfl | hb
  · simp
  · rw [Function.update_of_ne hb, Function.update_of_ne fun e => hb (congrArg Subtype.val e)]

/-- A multilinear map as one in the variables of a subtype that contains them all. -/
def extendAll (h : ∀ a, p a) (u : ComplexMultilinearMap f K T) :
    ComplexMultilinearMap f (fun a : Subtype p => K a.1) T where
  app U x n := u.app U (fun a => x ⟨a, h a⟩) n
  app_eq_zero U x n hn := u.app_eq_zero U _ n (by
    rwa [← Equiv.sum_comp (Equiv.subtypeUnivEquiv h).symm (fun a => (x a).1)] at hn)
  map_add U x a m v w n := by
    simpa only [update_restrict h x a] using u.map_add U (fun b => x ⟨b, h b⟩) a.1 m v w n
  map_smul U x a m r v n := by
    simpa only [update_restrict h x a] using u.map_smul U (fun b => x ⟨b, h b⟩) a.1 m r v n
  naturality i x n := u.naturality i _ n
  leibniz U x n := by
    refine (u.leibniz U _ n).trans ?_
    rw [← Equiv.sum_comp (Equiv.subtypeUnivEquiv h).symm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine congrArg₂ (fun s y => s • y) (congrArg Int.negOnePow ?_) ?_
    · rw [Finset.sum_filter, Finset.sum_filter,
        ← Equiv.sum_comp (Equiv.subtypeUnivEquiv h).symm]
      rfl
    · exact congrArg (fun y => u.app U y (n + 1))
        (update_restrict h x ⟨a, h a⟩ (x ⟨a, h a⟩).differential).symm

/-- Renaming the variables keeps universality. -/
theorem IsUniversal.extendAll (h : ∀ a, p a) {u : ComplexMultilinearMap f K T}
    (hu : u.IsUniversal) : (u.extendAll h).IsUniversal := by
  intro n G φ
  have key : ∀ {U : X.Opens} (x : ∀ a, GradedSection (K a) U) (a : α) (z : GradedSection (K a) U),
      (fun b : Subtype p => Function.update x a z b.1) =
        Function.update (fun b : Subtype p => x b.1) ⟨a, h a⟩ z := fun x a z => funext fun b => by
    obtain ⟨b, hb⟩ := b
    rcases eq_or_ne b a with rfl | hne
    · simp
    · rw [Function.update_of_ne hne,
        Function.update_of_ne fun e => hne (congrArg Subtype.val e)]
  let φ' : DegreeMultilinearMap f K G n :=
    { app := fun U x => φ.app U fun b => x b.1
      app_eq_zero := fun U x hn => φ.app_eq_zero U _ (by
        rwa [← Equiv.sum_comp (Equiv.subtypeUnivEquiv h).symm])
      map_add := fun U x a m v w => by
        simpa only [key x a] using φ.map_add U (fun b => x b.1) ⟨a, h a⟩ m v w
      map_smul := fun U x a m r v => by
        simpa only [key x a] using φ.map_smul U (fun b => x b.1) ⟨a, h a⟩ m r v
      naturality := fun hle x => φ.naturality hle _ }
  obtain ⟨H, hH, huniq⟩ := hu n G φ'
  exact ⟨H, fun U x => hH U fun a => x ⟨a, h a⟩,
    fun H' hH' => huniq H' fun U x => hH' U fun b => x b.1⟩

section Square

variable {L : α → CochainComplex X.Modules ℤ} {T' : CochainComplex Y.Modules ℤ}

/-- Maps of the variables and of the values commute with two multilinear maps. -/
def IsSquare (φ : ∀ a, K a ⟶ L a) (u : ComplexMultilinearMap f K T)
    (u' : ComplexMultilinearMap f L T') (b : T ⟶ T') : Prop :=
  ∀ U (x : ∀ a, GradedSection (K a) U) (q : ℤ),
    (b.f q).app (f ⁻¹ᵁ U) (u.app U x q) = u'.app U (fun a => (x a).mapHom (φ a)) q

/-- Renaming the variables keeps commuting squares. -/
theorem IsSquare.extendAll (h : ∀ a, p a) {φ : ∀ a, K a ⟶ L a} {u : ComplexMultilinearMap f K T}
    {u' : ComplexMultilinearMap f L T'} {b : T ⟶ T'} (hu : IsSquare φ u u' b) :
    IsSquare (fun a : Subtype p => φ a.1) (u.extendAll h) (u'.extendAll h) b :=
  fun U x q => hu U (fun a => x ⟨a, h a⟩) q

end Square

/-- The pure tensors are natural. -/
theorem isSquare_toTensor {K L : Fin 2 → CochainComplex X.Modules ℤ} (φ : ∀ a, K a ⟶ L a) :
    IsSquare φ (toTensor K) (toTensor L) (tensorComplexMap (φ 0) (φ 1)) :=
  fun _ x q => tensorComplexMap_tensorValue (φ 0) (φ 1) (x 0) (x 1) q

end ComplexMultilinearMap

namespace KFlatTuple

open _root_.AlgebraicGeometry.Scheme.KFlatTuple
open _root_.AlgebraicGeometry.Scheme.ComplexMultilinearMap
  SatakeTheory.RankOne.AlgebraicGeometry.Scheme.ComplexMultilinearMap

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {X Y : P.FullSubcategory}

/-- A square of tuples commutes if the multilinear maps do with the maps of complexes. -/
theorem comp_ofHoms_eq_of_isSquare {n m : ℕ}
    {K L : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory} (χ : ∀ i, K i ⟶ L i)
    {T T' : Fin m → (isKFlatQuasicoherent Y.obj.left).FullSubcategory} (b : Y.obj ⟶ X.obj)
    (α : Fin n → Option (Fin m))
    (u : ∀ j, ComplexMultilinearMap b.left (fun p : {p : Fin n // α p = some j} => (K p.1).obj)
      (T j).obj)
    (u' : ∀ j, ComplexMultilinearMap b.left (fun p : {p : Fin n // α p = some j} => (L p.1).obj)
      (T' j).obj) (a : ∀ j, T j ⟶ T' j)
    (h : ∀ j, ComplexMultilinearMap.IsSquare (fun p : {p : Fin n // α p = some j} => (χ p.1).hom)
      (u j) (u' j)
      (a j).hom) :
    (⟨b, α, u⟩ : (⟨X, n, K⟩ : KFlatTuple P) ⟶ ⟨Y, m, T⟩) ≫ ofHoms a =
      ofHoms χ ≫ (⟨b, α, u'⟩ : (⟨X, n, L⟩ : KFlatTuple P) ⟶ ⟨Y, m, T'⟩) :=
  comp_ofHoms_eq_ofHoms_comp χ b α u u' a fun j U x q => h j U (fun p => x p.1) q

/-- The unit of inverse image, as a morphism of tuples of one complex. -/
def pullbackHom (f : Y ⟶ X) (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    (⟨X, 1, fun _ => K⟩ : KFlatTuple P) ⟶
      ⟨Y, 1, fun _ => (kFlatPullback f.hom.left).obj K⟩ where
  base := f.hom
  index := some
  map j :=
    letI := uniqueFiber j
    toPullback f.hom.left fun _ : {i : Fin 1 // some i = some j} => K.obj

/-- The unit of inverse image is strongly coCartesian over the edge of a derived pullback. -/
theorem isStronglyCocartesian_pullbackHom (f : Y ⟶ X)
    (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    (proj.{u} (P := P)).IsStronglyCocartesian
      ((f.op, 𝟙 (FinPtd.of.{u + 1} 1)) :
        ((op X, FinPtd.of 1) : _ × FinPtd.{u + 1}) ⟶ (op Y, FinPtd.of 1))
      (pullbackHom f K) :=
  isStronglyCocartesian_of_isUniversal (pullbackHom f K) fun j =>
    let : Unique {i : Fin 1 // some i = some j} := uniqueFiber j
    isUniversal_toPullback f.hom.left fun _ : {i : Fin 1 // some i = some j} => K.obj

/-- The unit of inverse image as a natural transformation of tuples. -/
def pullbackTrans (f : Y ⟶ X) :
    fibreFunctor X ⋙ Functor.Fiber.fiberInclusion ⟶
      kFlatPullback f.hom.left ⋙ fibreFunctor Y ⋙ Functor.Fiber.fiberInclusion where
  app K := pullbackHom f K
  naturality K L φ := by
    refine (comp_ofHoms_eq_ofHoms_comp (K := fun _ : Fin 1 => K) (L := fun _ : Fin 1 => L)
      (T := fun _ : Fin 1 => (kFlatPullback f.hom.left).obj K)
      (T' := fun _ : Fin 1 => (kFlatPullback f.hom.left).obj L) (fun _ => φ) f.hom some
      (pullbackHom f K).map (pullbackHom f L).map (fun _ => (kFlatPullback f.hom.left).map φ)
      fun j U x q => ?_).symm
    let : Unique {i : Fin 1 // some i = some j} := uniqueFiber j
    refine Eq.trans ?_ (congrArg (pullbackSec f.hom.left (L.obj.X q) U)
      (GradedSection.component_mapHom φ.hom
        (x (default : {i : Fin 1 // some i = some j}).1) q).symm)
    exact (congr(($((pullbackPushforwardAdjunction f.hom.left).unit.naturality (φ.hom.f q))).app U
      ((x (default : {i : Fin 1 // some i = some j}).1).component q))).symm

theorem isStronglyCocartesian_pullbackTrans_app (f : Y ⟶ X)
    (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    (proj.{u} (P := P)).IsStronglyCocartesian
      ((f.op, 𝟙 (FinPtd.of.{u + 1} 1)) :
        ((op X, FinPtd.of 1) : _ × FinPtd.{u + 1}) ⟶ (op Y, FinPtd.of 1))
      ((pullbackTrans f).app K) :=
  isStronglyCocartesian_pullbackHom f K

theorem fold_eq_some (j : Fin 1) (i : Fin 2) : FinPtd.fold.{u + 1} 2 i = some j :=
  congrArg some (Subsingleton.elim _ _)

/-- The pure tensors, as a morphism from a pair to a tuple of one complex. -/
def tensorHom (K : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    (⟨X, 2, K⟩ : KFlatTuple P) ⟶
      ⟨X, 1, fun _ => (kFlatTensor X.obj.left).obj (K 0, K 1)⟩ where
  base := 𝟙 X.obj
  index := FinPtd.fold.{u + 1} 2
  map j := (toTensor fun a => (K a).obj).extendAll (fold_eq_some.{u} j)

/-- The pure tensors are strongly coCartesian over the fold map. -/
theorem isStronglyCocartesian_tensorHom
    (K : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    (proj.{u} (P := P)).IsStronglyCocartesian
      ((𝟙 (op X), FinPtd.fold.{u + 1} 2) :
        ((op X, FinPtd.of 2) : _ × FinPtd.{u + 1}) ⟶ (op X, FinPtd.of 1))
      (tensorHom K) :=
  isStronglyCocartesian_of_isUniversal (tensorHom K) fun j =>
    (isUniversal_toTensor fun a => (K a).obj).extendAll (fold_eq_some.{u} j)

variable (X) in
/-- The pure tensors as a natural transformation of tuples. -/
def tensorTrans :
    tupleFunctor X 2 ⋙ Functor.Fiber.fiberInclusion ⟶
      (Pi.eval _ 0).prod' (Pi.eval _ 1) ⋙ kFlatTensor X.obj.left ⋙ fibreFunctor X ⋙
        Functor.Fiber.fiberInclusion where
  app K := tensorHom K
  naturality K L φ := by
    exact (comp_ofHoms_eq_of_isSquare (K := K) (L := L)
      (T := fun _ : Fin 1 => (kFlatTensor X.obj.left).obj (K 0, K 1))
      (T' := fun _ : Fin 1 => (kFlatTensor X.obj.left).obj (L 0, L 1)) φ (𝟙 X.obj)
      (FinPtd.fold.{u + 1} 2) (tensorHom K).map (tensorHom L).map
      (fun _ => (kFlatTensor X.obj.left).map (show (K 0, K 1) ⟶ (L 0, L 1) from (φ 0, φ 1)))
      fun j => (isSquare_toTensor fun a => (φ a).hom).extendAll (fold_eq_some.{u} j)).symm

theorem isStronglyCocartesian_tensorTrans_app
    (K : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    (proj.{u} (P := P)).IsStronglyCocartesian
      ((𝟙 (op X), FinPtd.fold.{u + 1} 2) :
        ((op X, FinPtd.of 2) : _ × FinPtd.{u + 1}) ⟶ (op X, FinPtd.of 1))
      ((tensorTrans X).app K) :=
  isStronglyCocartesian_tensorHom K

end KFlatTuple

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
