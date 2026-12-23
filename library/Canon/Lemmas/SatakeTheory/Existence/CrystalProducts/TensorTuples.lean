import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Transports
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.TuplePowers

/-!
# Tensor products of D-modules as coCartesian maps of tuples

A horizontal bilinear map of K-flat complexes of D-modules is a map from a pair to a tuple of one
complex, strongly coCartesian over the fold map if it is universal.  So are the tensors of sections,
naturally in both complexes.

## Main definitions and results

* `SatakeTheory.bilinearHom`: the map of tuples, with `SatakeTheory.tupleMap_bilinearHom` and
  `SatakeTheory.isStronglyCocartesian_bilinearHom`.
* `SatakeTheory.exists_foldHom`: the tensors of sections.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry InfinityCat
  HomologicalComplex
open ComplexShape (up)
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap KFlatTuple)
open DerivedGeometry.DModuleTuple

noncomputable section

namespace SatakeTheory

/-- Naming the variables by a subtype that contains them all keeps horizontal maps. -/
theorem isHorizontalMultilinear_extendAll {k : Type u} [CommRing k]
    {X Y : Over (Spec (CommRingCat.of k))} {f : Y ⟶ X} {α : Type} [Fintype α] [LinearOrder α]
    {p : α → Prop} [DecidablePred p] (h : ∀ a, p a)
    {K : α → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
    {L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ}
    {φ : ComplexMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a))
      ((forgetActionComplex Y).obj L)} (hφ : IsHorizontalMultilinear φ) :
    IsHorizontalMultilinear (K := fun a : Subtype p => K a.1) (L := L) (φ.extendAll h) := by
  intro U x n r c m hx U' hU v hv
  refine (hφ U (fun a => x ⟨a, h a⟩) n (fun a => r ⟨a, h a⟩) (fun a => c ⟨a, h a⟩)
    (fun a => m ⟨a, h a⟩) (fun a => hx ⟨a, h a⟩) U' hU v hv).trans ?_
  refine ((Equiv.subtypeUnivEquiv h).sum_comp _).symm.trans (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (fun y => functionSMul _ _ (restrictDSection _ hU (φ.app U y n))) ?_
  exact (ComplexMultilinearMap.update_restrict (K := fun a => (forgetActionComplex X).obj (K a))
    h x a ⟨(x a).1, m a i⟩).symm

section Generic

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {X : P.FullSubcategory}
  (U : ∀ Y : Over (Spec (CommRingCat.of k)), (isKFlatDModuleComplex Y).FullSubcategory →
    (Scheme.isKFlatQuasicoherent Y.left).FullSubcategory)
  {K K' : Fin 2 → (isKFlatDModuleComplex X.obj).FullSubcategory}
  {L L' : (isKFlatDModuleComplex X.obj).FullSubcategory}
  (v : ComplexMultilinearMap (𝟙 X.obj.left) (fun a => (U X.obj (K a)).obj) (U X.obj L).obj)
  (v' : ComplexMultilinearMap (𝟙 X.obj.left) (fun a => (U X.obj (K' a)).obj) (U X.obj L').obj)

/-- A bilinear map as a map from a pair to a tuple of length one. -/
def foldTupleHom : valueTuple (P := P) U ⟨X, 2, K⟩ ⟶ valueTuple U ⟨X, 1, fun _ => L⟩ where
  base := 𝟙 X.obj
  index := FinPtd.fold.{u + 1} 2
  map j := v.extendAll (KFlatTuple.fold_eq_some.{u} j)

/-- Its component is universal if the bilinear map is. -/
theorem isUniversal_foldTupleHom_map (hv : v.IsUniversal) (j : Fin 1) :
    ((foldTupleHom (P := P) U v).map j).IsUniversal :=
  hv.extendAll (KFlatTuple.fold_eq_some.{u} j)

/-- Maps that commute with bilinear maps give a commuting square of tuples of modules. -/
theorem tupleHom_foldTupleHom (f : ∀ i, U X.obj (K i) ⟶ U X.obj (K' i))
    (g : U X.obj L ⟶ U X.obj L')
    (h : ∀ (W : X.obj.left.Opens) (x : ∀ a, GradedSection (U X.obj (K a)).obj W) (q : ℤ),
      (g.hom.f q).app W (v.app W x q) = v'.app W (fun a => (x a).mapHom (f a).hom) q) :
    tupleHom (P := P) U f ≫ foldTupleHom U v' = foldTupleHom U v ≫
      tupleHom (K := fun _ : Fin 1 => L) (L := fun _ => L') U fun _ => g :=
  (KFlatTuple.comp_ofHoms_eq_ofHoms_comp f (𝟙 X.obj) (FinPtd.fold.{u + 1} 2)
    (foldTupleHom (P := P) U v).map (foldTupleHom (P := P) U v').map (fun _ => g)
    fun _ W x q => h W x q).symm

/-- A property of the component of the fold map, read on the schemes of the tuples or on `X`. -/
theorem foldTupleHom_component_iff {j : Fin 1}
    (H : ∀ (Y Z : Over (Spec (CommRingCat.of k))) (b : Z ⟶ Y)
      (A : {i : Fin 2 // (foldTupleHom (P := P) U v).index i = some j} →
        (isKFlatDModuleComplex Y).FullSubcategory)
      (B : (isKFlatDModuleComplex Z).FullSubcategory),
      ComplexMultilinearMap b.left (fun i => (U Y (A i)).obj) (U Z B).obj → Prop) :
    H (⟨X, 2, K⟩ : DModuleTuple P).base.obj (⟨X, 1, fun _ => L⟩ : DModuleTuple P).base.obj
        (foldTupleHom (P := P) U v).base (fun i => (⟨X, 2, K⟩ : DModuleTuple P).complex i.1)
        ((⟨X, 1, fun _ => L⟩ : DModuleTuple P).complex j)
        ((foldTupleHom (P := P) U v).map j) ↔
      H X.obj X.obj (𝟙 X.obj) (fun i => K i.1) L
        (v.extendAll (KFlatTuple.fold_eq_some.{u} j)) :=
  Iff.rfl

end Generic

section

variable {k : Type u} [Field k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {X : P.FullSubcategory} {K : Fin 2 → (isKFlatDModuleComplex X.obj).FullSubcategory}
  {L : (isKFlatDModuleComplex X.obj).FullSubcategory}
  {K' : Fin 2 → (isKFlatDModuleComplex X.obj).FullSubcategory}
  {L' : (isKFlatDModuleComplex X.obj).FullSubcategory}
  {v : ComplexMultilinearMap (𝟙 X.obj.left) (fun a => (forgetActionComplex X.obj).obj (K a).obj)
    ((forgetActionComplex X.obj).obj L.obj)}
  {v' : ComplexMultilinearMap (𝟙 X.obj.left) (fun a => (forgetActionComplex X.obj).obj (K' a).obj)
    ((forgetActionComplex X.obj).obj L'.obj)}

/-- A horizontal bilinear map is a map of tuples of D-modules. -/
theorem isHorizontal_foldTupleHom
    (hv : IsHorizontalMultilinear (f := 𝟙 X.obj) (K := fun a => (K a).obj) (L := L.obj) v) :
    IsHorizontal (A := (⟨X, 2, K⟩ : DModuleTuple P)) (B := ⟨X, 1, fun _ => L⟩)
      (foldTupleHom (fun Y => (underlyingKFlat Y).obj) v) :=
  fun j => (foldTupleHom_component_iff (P := P) (fun Y => (underlyingKFlat Y).obj) v (j := j)
    (fun _ _ _ A B m => IsHorizontalMultilinear (K := fun i => (A i).obj) (L := B.obj) m)).2
      (isHorizontalMultilinear_extendAll (K := fun a => (K a).obj) (L := L.obj)
        (KFlatTuple.fold_eq_some.{u} j) hv)

/-- A horizontal bilinear map as a map from a pair of complexes of D-modules. -/
def bilinearHom (v : ComplexMultilinearMap (𝟙 X.obj.left)
      (fun a => (forgetActionComplex X.obj).obj (K a).obj) ((forgetActionComplex X.obj).obj L.obj))
    (hv : IsHorizontalMultilinear (f := 𝟙 X.obj) (K := fun a => (K a).obj) (L := L.obj) v) :
    (⟨X, 2, K⟩ : DModuleTuple P) ⟶ ⟨X, 1, fun _ => L⟩ :=
  ⟨foldTupleHom (fun Y => (underlyingKFlat Y).obj) v, isHorizontal_foldTupleHom hv⟩

/-- Maps that commute with bilinear maps give a commuting square of tuples. -/
theorem tupleMap_bilinearHom
    (hv : IsHorizontalMultilinear (f := 𝟙 X.obj) (K := fun a => (K a).obj) (L := L.obj) v)
    (hv' : IsHorizontalMultilinear (f := 𝟙 X.obj) (K := fun a => (K' a).obj) (L := L'.obj) v')
    (φ : ∀ i, K i ⟶ K' i) (g : L ⟶ L')
    (h : ∀ (W : X.obj.left.Opens)
      (x : ∀ a, GradedSection ((forgetActionComplex X.obj).obj (K a).obj) W) (q : ℤ),
      (((forgetActionComplex X.obj).map g.hom).f q).app W (v.app W x q) =
        v'.app W (fun a => (x a).mapHom ((forgetActionComplex X.obj).map (φ a).hom)) q) :
    tupleMap φ ≫ bilinearHom (P := P) v' hv' = bilinearHom v hv ≫
      tupleMap (K := fun _ : Fin 1 => L) (L := fun _ => L') fun _ => g :=
  Subtype.ext (tupleHom_foldTupleHom (fun Y => (underlyingKFlat Y).obj) v v'
    (fun i => (underlyingKFlat X.obj).map (φ i)) ((underlyingKFlat X.obj).map g) h)

/-- A universal bilinear map is strongly coCartesian over the fold map. -/
theorem isStronglyCocartesian_bilinearHom [CharZero k] (hP : ∀ X, P X → Smooth X.hom)
    (hv : IsHorizontalMultilinear (f := 𝟙 X.obj) (K := fun a => (K a).obj) (L := L.obj) v)
    (hu : v.IsUniversal) :
    (proj.{u} (P := P)).IsStronglyCocartesian
      ((𝟙 (op X), FinPtd.fold.{u + 1} 2) :
        ((op X, FinPtd.of 2) : _ × FinPtd.{u + 1}) ⟶ (op X, FinPtd.of 1)) (bilinearHom v hv) :=
  isStronglyCocartesian_of_isUniversal hP (bilinearHom v hv)
    (isUniversal_foldTupleHom_map (fun Y => (underlyingKFlat Y).obj) v hu)

/-- **Natural universal horizontal bilinear maps are natural coCartesian maps of tuples** over the
fold map. -/
theorem exists_foldHom [CharZero k] (hP : ∀ X, P X → Smooth X.hom)
    {R : (Fin 2 → (isKFlatDModuleComplex X.obj).FullSubcategory) ⥤
      (isKFlatDModuleComplex X.obj).FullSubcategory}
    (h : ∃ v : ∀ K, ComplexMultilinearMap (𝟙 X.obj.left)
        (fun a => (forgetActionComplex X.obj).obj (K a).obj)
        ((forgetActionComplex X.obj).obj (R.obj K).obj),
      (∀ K, IsHorizontalMultilinear (f := 𝟙 X.obj) (K := fun a => (K a).obj) (L := (R.obj K).obj)
        (v K)) ∧ (∀ K, (v K).IsUniversal) ∧
      ∀ {K L : Fin 2 → (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : K ⟶ L)
        (U : X.obj.left.Opens)
        (x : ∀ a, GradedSection ((forgetActionComplex X.obj).obj (K a).obj) U) (n : ℤ),
        (((forgetActionComplex X.obj).map (R.map φ).hom).f n).app U ((v K).app U x n) =
          (v L).app U (fun a => (x a).mapHom ((forgetActionComplex X.obj).map (φ a).hom)) n) :
    ∃ μ : ∀ K, (⟨X, 2, K⟩ : DModuleTuple P) ⟶ ⟨X, 1, fun _ => R.obj K⟩,
      (∀ K, (proj.{u} (P := P)).IsStronglyCocartesian
        ((𝟙 (op X), FinPtd.fold.{u + 1} 2) :
          ((op X, FinPtd.of 2) : _ × FinPtd.{u + 1}) ⟶ (op X, FinPtd.of 1)) (μ K)) ∧
      ∀ {K L : Fin 2 → (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : K ⟶ L),
        tupleMap φ ≫ μ L =
          μ K ≫ tupleMap (K := fun _ : Fin 1 => R.obj K) (L := fun _ => R.obj L) fun _ => R.map φ :=
  h.elim fun v hv => ⟨fun K => bilinearHom (v K) (hv.1 K),
    fun K => isStronglyCocartesian_bilinearHom hP (hv.1 K) (hv.2.1 K),
    fun {K L} φ => tupleMap_bilinearHom (hv.1 K) (hv.1 L) φ (R.map φ) (hv.2.2 φ)⟩

end

end SatakeTheory

end
