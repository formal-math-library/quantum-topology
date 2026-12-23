import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Slots
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.HorizontalUnary
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.InverseImageTensor.Lifts

/-!
# Tuples of complexes of D-modules are powers

On a smooth scheme over a field of characteristic zero the tuples of complexes of D-modules over
`{*, 1, …, n}` are the `n`-th power of the complexes of D-modules with K-flat underlying
complexes, and taking an entry is strongly coCartesian over `ρ^j`.

## Main definitions and results

* `DerivedGeometry.DModuleTuple.powers`, `DerivedGeometry.DModuleTuple.tupleFunctor`,
  `DerivedGeometry.DModuleTuple.slot`;
* `DerivedGeometry.DModuleTuple.isEquivalence_tupleFunctor`;
* `DerivedGeometry.DModuleTuple.isStronglyCocartesian_slot`.
-/

universe u

open CategoryTheory Opposite InfinityCat AlgebraicGeometry
open AlgebraicGeometry.Scheme (ComplexMultilinearMap KFlatTuple)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.DModuleTuple

open _root_.DerivedGeometry _root_.DerivedGeometry.DModuleTuple

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u}

section Powers

variable [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} {X : P.FullSubcategory}
  {n : ℕ}

section Generic

/-! The lemmas of this section keep the functor `U` general: then identifying `X` with the schemes
of literal tuples is immediate. -/

variable (U : ∀ Y : Over (Spec (CommRingCat.of k)), (isKFlatDModuleComplex Y).FullSubcategory →
    (Scheme.isKFlatQuasicoherent Y.left).FullSubcategory)
  {K L M : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory}

/-- The values of `U` at the entries of a tuple. -/
@[reducible] def valueTuple (A : DModuleTuple P) : KFlatTuple P :=
  ⟨A.base, A.arity, fun i => U A.base.obj (A.complex i)⟩

/-- Maps of values at entries as a map of tuples. -/
def tupleHom (f : ∀ i, U X.obj (K i) ⟶ U X.obj (L i)) :
    valueTuple (P := P) U ⟨X, n, K⟩ ⟶ valueTuple U ⟨X, n, L⟩ :=
  KFlatTuple.ofHoms (X := X) f

theorem tupleHom_id :
    tupleHom (P := P) U (fun i => 𝟙 (U X.obj (K i))) = 𝟙 (valueTuple U ⟨X, n, K⟩) :=
  KFlatTuple.ofHoms_id (K := fun i => U X.obj (K i))

theorem tupleHom_comp (f : ∀ i, U X.obj (K i) ⟶ U X.obj (L i))
    (g : ∀ i, U X.obj (L i) ⟶ U X.obj (M i)) :
    tupleHom (P := P) (K := K) (L := M) U (fun i => f i ≫ g i) =
      tupleHom (P := P) U f ≫ tupleHom U g :=
  KFlatTuple.ofHoms_comp f g

theorem tupleHom_injective {f g : ∀ i, U X.obj (K i) ⟶ U X.obj (L i)}
    (h : tupleHom (P := P) U f = tupleHom U g) : f = g :=
  KFlatTuple.ofHoms_injective h

theorem exists_tupleHom_eq (φ : valueTuple (P := P) U ⟨X, n, K⟩ ⟶ valueTuple U ⟨X, n, L⟩)
    (hb : φ.base = 𝟙 X.obj) (hi : φ.index = some) :
    ∃ f : ∀ i, U X.obj (K i) ⟶ U X.obj (L i), tupleHom U f = φ :=
  KFlatTuple.exists_ofHoms_eq (X := X) (K := fun i => U X.obj (K i))
    (L := fun i => U X.obj (L i)) φ hb hi

theorem verticalQuasiIso_tupleHom_iff (f : ∀ i, U X.obj (K i) ⟶ U X.obj (L i)) :
    KFlatTuple.verticalQuasiIso P (tupleHom U f) ↔ ∀ i, QuasiIso (f i).hom :=
  KFlatTuple.verticalQuasiIso_ofHoms_iff f

/-- The map from the values at the entries to the value at one entry. -/
def tupleSlot (K : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory) (a : Fin n) :
    valueTuple (P := P) U ⟨X, n, K⟩ ⟶ valueTuple U ⟨X, 1, fun _ => K a⟩ :=
  KFlatTuple.slot (fun i => U X.obj (K i)) a

theorem tupleHom_tupleSlot (f : ∀ i, U X.obj (K i) ⟶ U X.obj (L i)) (a : Fin n) :
    tupleHom (P := P) U f ≫ tupleSlot U L a =
      tupleSlot U K a ≫ tupleHom (K := fun _ : Fin 1 => K a) (L := fun _ => L a) U fun _ => f a :=
  KFlatTuple.ofHoms_slot f a

theorem isUniversal_tupleSlot_map (a : Fin n) (j : Fin 1) :
    ((tupleSlot (P := P) U K a).map j).IsUniversal :=
  let : Unique {i : Fin n // FinPtd.rho.{u + 1} n a i = some j} :=
    KFlatTuple.uniqueRhoFiber.{u} a j
  ComplexMultilinearMap.isUniversal_ofUnique
    fun i : {i : Fin n // FinPtd.rho.{u + 1} n a i = some j} => (U X.obj (K i.1)).obj

/-- A property of a component of maps of tuples, read on the schemes of the tuples or on `X`. -/
theorem tupleHom_component_iff {j : Fin n} (f : ∀ i, U X.obj (K i) ⟶ U X.obj (L i))
    (H : ∀ (Y Z : Over (Spec (CommRingCat.of k))) (b : Z ⟶ Y)
      (A : {i : Fin n // (tupleHom (P := P) U f).index i = some j} →
        (isKFlatDModuleComplex Y).FullSubcategory)
      (B : (isKFlatDModuleComplex Z).FullSubcategory),
      ComplexMultilinearMap b.left (fun i => (U Y (A i)).obj) (U Z B).obj → Prop) :
    H (⟨X, n, K⟩ : DModuleTuple P).base.obj (⟨X, n, L⟩ : DModuleTuple P).base.obj
        (tupleHom (P := P) U f).base (fun i => (⟨X, n, K⟩ : DModuleTuple P).complex i.1)
        ((⟨X, n, L⟩ : DModuleTuple P).complex j) ((tupleHom (P := P) U f).map j) ↔
      letI := KFlatTuple.uniqueFiber j
      H X.obj X.obj (𝟙 X.obj) (fun i => K i.1) (L j)
        (ComplexMultilinearMap.ofHom
          (K := fun i : {i : Fin n // some i = some j} => (U X.obj (K i.1)).obj) (f j).hom) :=
  Iff.rfl

/-- A property of the component of the map to an entry, read on the schemes of the tuples or on
`X`. -/
theorem tupleSlot_component_iff {a : Fin n} {j : Fin 1}
    (H : ∀ (Y Z : Over (Spec (CommRingCat.of k))) (b : Z ⟶ Y)
      (A : {i : Fin n // (tupleSlot (P := P) U K a).index i = some j} →
        (isKFlatDModuleComplex Y).FullSubcategory)
      (B : (isKFlatDModuleComplex Z).FullSubcategory),
      ComplexMultilinearMap b.left (fun i => (U Y (A i)).obj) (U Z B).obj → Prop) :
    H (⟨X, n, K⟩ : DModuleTuple P).base.obj (⟨X, 1, fun _ => K a⟩ : DModuleTuple P).base.obj
        (tupleSlot (P := P) U K a).base (fun i => (⟨X, n, K⟩ : DModuleTuple P).complex i.1)
        ((⟨X, 1, fun _ => K a⟩ : DModuleTuple P).complex j)
        ((tupleSlot (P := P) U K a).map j) ↔
      letI := KFlatTuple.uniqueRhoFiber.{u} a j
      H X.obj X.obj (𝟙 X.obj) (fun i => K i.1) (K a)
        (ComplexMultilinearMap.ofUnique fun i : {i : Fin n // FinPtd.rho.{u + 1} n a i = some j} =>
          (U X.obj (K i.1)).obj) :=
  Iff.rfl

end Generic

/-- A tuple of maps of complexes of D-modules as a map of the underlying tuples. -/
abbrev underlyingHom {K L : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory}
    (φ : ∀ i, K i ⟶ L i) :
    (⟨X, n, K⟩ : DModuleTuple P).toKFlatTuple ⟶ (⟨X, n, L⟩ : DModuleTuple P).toKFlatTuple :=
  tupleHom (fun Y => (underlyingKFlat Y).obj) fun i => (underlyingKFlat X.obj).map (φ i)

/-- Being horizontal, read on the schemes of the tuples. -/
theorem isHorizontal_tupleHom_iff_components
    {K L : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory}
    (g : ∀ i, (underlyingKFlat X.obj).obj (K i) ⟶ (underlyingKFlat X.obj).obj (L i)) :
    IsHorizontal (A := (⟨X, n, K⟩ : DModuleTuple P)) (B := (⟨X, n, L⟩ : DModuleTuple P))
        (tupleHom (fun Y => (underlyingKFlat Y).obj) g) ↔
      ∀ j : Fin n, IsHorizontalMultilinear (X := (⟨X, n, K⟩ : DModuleTuple P).base.obj)
        (Y := (⟨X, n, L⟩ : DModuleTuple P).base.obj) (f :=
          (tupleHom (P := P) (fun Y => (underlyingKFlat Y).obj) g).base)
        (K := fun i : {i : Fin n // (tupleHom (P := P) (fun Y => (underlyingKFlat Y).obj) g).index i
                         = some j} =>
          ((⟨X, n, K⟩ : DModuleTuple P).complex i.1).obj)
        (L := ((⟨X, n, L⟩ : DModuleTuple P).complex j).obj)
        ((tupleHom (P := P) (fun Y => (underlyingKFlat Y).obj) g).map j) :=
  Iff.rfl

/-- A map of the underlying tuples over identities is horizontal exactly when its components
are. -/
theorem isHorizontal_tupleHom_iff {K L : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory}
    (g : ∀ i, (underlyingKFlat X.obj).obj (K i) ⟶ (underlyingKFlat X.obj).obj (L i)) :
    IsHorizontal (A := (⟨X, n, K⟩ : DModuleTuple P)) (B := (⟨X, n, L⟩ : DModuleTuple P))
        (tupleHom (fun Y => (underlyingKFlat Y).obj) g) ↔
      ∀ j : Fin n, letI := KFlatTuple.uniqueFiber j
        IsHorizontalMultilinear (f := 𝟙 X.obj)
          (K := fun i : {i : Fin n // some i = some j} => (K i.1).obj) (L := (L j).obj)
          (ComplexMultilinearMap.ofHom (K := fun i : {i : Fin n // some i = some j} =>
            (forgetActionComplex X.obj).obj (K i.1).obj) (g j).hom) :=
  (isHorizontal_tupleHom_iff_components g).trans <| forall_congr' fun j =>
    tupleHom_component_iff (P := P) (j := j) (fun Y => (underlyingKFlat Y).obj) g
      (fun Y Z b A B m =>
        IsHorizontalMultilinear (X := Y) (Y := Z) (f := b) (K := fun a => (A a).obj) (L := B.obj) m)

theorem isHorizontal_underlyingHom
    {K L : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : ∀ i, K i ⟶ L i) :
    IsHorizontal (A := (⟨X, n, K⟩ : DModuleTuple P)) (B := ⟨X, n, L⟩) (underlyingHom φ) :=
  (isHorizontal_tupleHom_iff fun i => (underlyingKFlat X.obj).map (φ i)).2 fun j =>
    letI := KFlatTuple.uniqueFiber j
    isHorizontalMultilinear_ofHom
      (K := fun i : {i : Fin n // some i = some j} => (K i.1).obj) (φ j).hom

/-- A tuple of maps of complexes of D-modules as a map of tuples. -/
def tupleMap {K L : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : ∀ i, K i ⟶ L i) :
    (⟨X, n, K⟩ : DModuleTuple P) ⟶ ⟨X, n, L⟩ :=
  ⟨underlyingHom φ, isHorizontal_underlyingHom φ⟩

theorem underlyingHom_id (K : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory) :
    underlyingHom (P := P) (fun i => 𝟙 (K i)) = 𝟙 (⟨X, n, K⟩ : DModuleTuple P).toKFlatTuple :=
  (congrArg (tupleHom (P := P) (fun Y => (underlyingKFlat Y).obj))
    (funext fun i => (underlyingKFlat X.obj).map_id (K i))).trans
      (tupleHom_id (fun Y => (underlyingKFlat Y).obj))

theorem underlyingHom_comp {K L M : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory}
    (φ : ∀ i, K i ⟶ L i) (ψ : ∀ i, L i ⟶ M i) :
    underlyingHom (P := P) (fun i => φ i ≫ ψ i) = underlyingHom φ ≫ underlyingHom ψ :=
  (congrArg (tupleHom (P := P) (fun Y => (underlyingKFlat Y).obj))
    (funext fun i => (underlyingKFlat X.obj).map_comp (φ i) (ψ i))).trans
      (tupleHom_comp (fun Y => (underlyingKFlat Y).obj) _ _)

theorem tupleMap_id (K : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory) :
    tupleMap (fun i => 𝟙 (K i)) = 𝟙 (⟨X, n, K⟩ : DModuleTuple P) :=
  Subtype.ext (underlyingHom_id K)

theorem tupleMap_comp {K L M : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory}
    (φ : ∀ i, K i ⟶ L i) (ψ : ∀ i, L i ⟶ M i) :
    tupleMap (fun i => φ i ≫ ψ i) = tupleMap (P := P) φ ≫ tupleMap ψ :=
  Subtype.ext (underlyingHom_comp φ ψ)

variable (X n) in
/-- Tuples of complexes of D-modules on a scheme, as a functor to tuples. -/
def powers : (Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory) ⥤ DModuleTuple P where
  obj := DModuleTuple.mk X n
  map φ := tupleMap φ
  map_id K := tupleMap_id K
  map_comp φ ψ := tupleMap_comp φ ψ

/-- The tuples lie over `n` points and identities. -/
theorem powers_comp_proj :
    powers X n ⋙ proj.{u} (P := P) =
      (Functor.const _).obj ((op X, FinPtd.of n) : _ × FinPtd.{u + 1}) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun K L φ => by
    have e : (proj.{u} (P := P)).map (tupleMap φ) =
        𝟙 ((op X, FinPtd.of n) : _ × FinPtd.{u + 1}) := rfl
    exact e.trans (by simp)

variable (X n) in
/-- Tuples of complexes of D-modules on a scheme as objects over `n` points. -/
def tupleFunctor :
    (Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory) ⥤
      (proj.{u} (P := P)).Fiber ((op X, FinPtd.of n) : _ × FinPtd.{u + 1}) :=
  Functor.Fiber.inducedFunctor (powers_comp_proj (X := X) (n := n))

theorem isHorizontal_tupleSlot (K : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory)
    (a : Fin n) :
    IsHorizontal (A := (⟨X, n, K⟩ : DModuleTuple P)) (B := ⟨X, 1, fun _ => K a⟩)
      (tupleSlot (fun Y => (underlyingKFlat Y).obj) K a) :=
  fun j =>
    letI := KFlatTuple.uniqueRhoFiber.{u} a j
    (tupleSlot_component_iff (P := P) (K := K) (a := a) (j := j)
      (fun Y => (underlyingKFlat Y).obj) (fun _ _ _ A B m =>
        IsHorizontalMultilinear (K := fun i => (A i).obj) (L := B.obj) m)).2
      (isHorizontalMultilinear_ofUnique
        (K := fun i : {i : Fin n // FinPtd.rho.{u + 1} n a i = some j} => (K i.1).obj))

/-- The map from a tuple of complexes of D-modules to an entry. -/
def slot (K : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory) (a : Fin n) :
    (⟨X, n, K⟩ : DModuleTuple P) ⟶ ⟨X, 1, fun _ => K a⟩ :=
  ⟨tupleSlot (fun Y => (underlyingKFlat Y).obj) K a, isHorizontal_tupleSlot K a⟩

/-- The maps to the entries are natural. -/
theorem tupleMap_slot {K L : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory}
    (φ : K ⟶ L) (a : Fin n) :
    tupleMap (fun i => φ i) ≫ slot L a = slot K a ≫ tupleMap fun _ : Fin 1 => φ a :=
  Subtype.ext (tupleHom_tupleSlot (P := P) (fun Y => (underlyingKFlat Y).obj)
    (fun i => (underlyingKFlat X.obj).map (φ i)) a)

end Powers

variable [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {X : P.FullSubcategory} {n : ℕ}

/-- The maps to the entries are strongly coCartesian. -/
theorem isStronglyCocartesian_slot (hP : ∀ X, P X → Smooth X.hom)
    (K : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory) (a : Fin n) :
    (proj.{u} (P := P)).IsStronglyCocartesian
      ((𝟙 (op X), FinPtd.rho.{u + 1} n a) :
        ((op X, FinPtd.of n) : _ × FinPtd.{u + 1}) ⟶ (op X, FinPtd.of 1))
      (slot K a) :=
  isStronglyCocartesian_of_isUniversal hP (slot K a)
    (isUniversal_tupleSlot_map (fun Y => (underlyingKFlat Y).obj) a)

omit [CharZero k] in
/-- The underlying maps determine the maps of complexes of D-modules. -/
theorem underlyingHom_injective {K L : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory}
    {φ ψ : ∀ i, K i ⟶ L i} (h : underlyingHom (P := P) φ = underlyingHom ψ) : φ = ψ := by
  have : (forgetAction X.obj).Faithful :=
    have : (forgetAction X.obj ⋙ Scheme.Modules.toAbSheaf (X := X.obj.left)).Faithful :=
      inferInstanceAs (SheafOfModules.toSheaf (differentialOperatorSheaf X.obj)).Faithful
    Functor.Faithful.of_comp _ (Scheme.Modules.toAbSheaf (X := X.obj.left))
  funext i
  have h' : (underlyingKFlat X.obj).map (φ i) = (underlyingKFlat X.obj).map (ψ i) :=
    congrFun (tupleHom_injective (P := P) (fun Y => (underlyingKFlat Y).obj) h) i
  have h'' := congrArg (fun f : (underlyingKFlat X.obj).obj (K i) ⟶
    (underlyingKFlat X.obj).obj (L i) => f.hom) h'
  exact ObjectProperty.hom_ext _ ((forgetActionComplex X.obj).map_injective h'')

/-- On a smooth scheme every horizontal tuple of maps underlies maps of complexes of D-modules. -/
theorem exists_underlyingHom_eq [Smooth X.obj.hom]
    {K L : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory}
    (g : ∀ i, (underlyingKFlat X.obj).obj (K i) ⟶ (underlyingKFlat X.obj).obj (L i))
    (h : IsHorizontal (A := (⟨X, n, K⟩ : DModuleTuple P)) (B := (⟨X, n, L⟩ : DModuleTuple P))
      (tupleHom (fun Y => (underlyingKFlat Y).obj) g)) :
    ∃ φ : ∀ i, K i ⟶ L i,
      underlyingHom (P := P) φ = tupleHom (fun Y => (underlyingKFlat Y).obj) g := by
  choose φ hφ using fun j =>
    letI := KFlatTuple.uniqueFiber j
    exists_underlyingKFlat_map_eq (K := fun i : {i : Fin n // some i = some j} => K i.1)
      (L := L j) (g j)
      ((isHorizontal_tupleHom_iff g).1 h j)
  exact ⟨φ, congrArg (tupleHom (P := P) (fun Y => (underlyingKFlat Y).obj)) (funext hφ)⟩

omit [CharZero k] in
/-- Tuples of maps are determined by their maps of tuples. -/
instance faithful_tupleFunctor : (tupleFunctor X n).Faithful where
  map_injective {K L} φ ψ h :=
    have h₁ : tupleMap (K := K) (L := L) φ = tupleMap ψ := congrArg Subtype.val h
    underlyingHom_injective (congrArg Subtype.val h₁)

/-- On a smooth scheme a map of tuples over identities is a tuple of maps of complexes of
D-modules. -/
theorem exists_tupleMap_eq [Smooth X.obj.hom]
    {K L : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory}
    (f : (⟨X, n, K⟩ : DModuleTuple P) ⟶ ⟨X, n, L⟩)
    (hb : f.1.base = 𝟙 X.obj) (hi : f.1.index = some) : ∃ φ, tupleMap φ = f := by
  obtain ⟨F, hF⟩ := f
  obtain ⟨g, rfl⟩ := exists_tupleHom_eq (P := P) (K := K) (L := L)
    (fun Y => (underlyingKFlat Y).obj) F hb hi
  obtain ⟨φ, hφ⟩ := exists_underlyingHom_eq (P := P) g hF
  exact ⟨φ, Subtype.ext hφ⟩

/-- On smooth schemes every vertical map of tuples is a tuple of maps of complexes of D-modules. -/
theorem full_tupleFunctor (hP : ∀ X, P X → Smooth X.hom) : (tupleFunctor X n).Full where
  map_surjective {K L} f := by
    have := hP _ X.property
    obtain ⟨f, hf⟩ := f
    have e : (proj.{u} (P := P)).map f = 𝟙 _ :=
      (IsHomLift.fac' (proj.{u} (P := P)) (𝟙 ((op X, FinPtd.of n) : _ × FinPtd.{u + 1})) f).trans
        ((Category.id_comp _).trans (Category.id_comp _))
    obtain ⟨φ, hφ⟩ := exists_tupleMap_eq (P := P) (X := X) (K := K) (L := L) f
      (congrArg (fun t : _ × _ => t.1.unop.hom) e) (congrArg Prod.snd e)
    exact ⟨φ, Subtype.ext hφ⟩

omit [CharZero k] in
instance essSurj_tupleFunctor : (tupleFunctor X n).EssSurj where
  mem_essImage a := by
    obtain ⟨⟨X', n', K⟩, h⟩ := a
    obtain rfl : X' = X := congrArg (fun t : _ × _ => t.1.unop) h
    obtain rfl : n' = n := congrArg (fun t : _ × FinPtd.{u + 1} => t.2.card) h
    exact ⟨K, ⟨eqToIso rfl⟩⟩

/-- On smooth schemes tuples are the powers of the complexes of D-modules. -/
theorem isEquivalence_tupleFunctor (hP : ∀ X, P X → Smooth X.hom) :
    (tupleFunctor X n).IsEquivalence :=
  have := full_tupleFunctor (X := X) (n := n) hP
  {}

end SatakeTheory.RankOne.DerivedGeometry.DModuleTuple
